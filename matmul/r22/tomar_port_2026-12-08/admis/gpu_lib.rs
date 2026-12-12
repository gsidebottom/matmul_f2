// gpu_lib.rs: the rank-one phase of the search of admis on the GPU, with Apple's Metal (macOS).  Included by
// admis.rs as `mod gpu` and used with `admis search --gpu`.  The kernel is version gpu5 of ../gpu/tailgpu.rs,
// gated there against admis's nodes, sets and check values; here it also writes every set it finds.
//
// A subproblem is a node of the rank-one phase (admis.rs, dfs_tail):
//   need   the number of matrices still to choose, all of rank one (bits 14..62 of the last word of a set);
//   cand   the candidates (a word);
//   t0     the rank-one matrices chosen above the node (a word);
//   rows   the rows that can still bind, each a mask of the word with what is left of its capacity;
//   perms  the live group elements other than the identity, as permutations of the 64 bits of the word.
// Below it the GPU finds every set X of `need` candidates that respects the rows and that no permutation maps,
// together with t0, to a smaller set; it returns each set as the word t0 | X, and the nodes below the
// subproblem, which admis counts as its own search would.
//
// How the GPU searches: one SIMD group (32 lanes) for each node; the lanes go over the node's rows, 32
// consecutive rows at a time, and each row is read once for all the children of the node.  Four passes:
// what each candidate forbids; the look-ahead; the two-row bound; the rows of each child that survives, written
// by a prefix sum over the lanes.  A node that needs one or two more matrices writes its sets.  The host keeps
// the nodes by level (matrices still to choose); every child gets its own list of rows in the region of a row
// arena for its level, released as soon as its batch is searched; the deepest level with a full batch goes
// first.  A batch that does not fit (states, rows or sets) is run again with fewer nodes.
//
// The calls into Metal go through the Objective-C runtime, as in sim_gpu.rs of the and_i_try repository.

use std::ffi::{c_char, c_void, CStr};

type Id = *mut c_void;
type Sel = *const c_void;

#[repr(C)]
#[derive(Clone, Copy)]
struct MtlSize {
    width: usize,
    height: usize,
    depth: usize,
}

#[link(name = "objc")]
extern "C" {
    fn objc_getClass(name: *const c_char) -> Id;
    fn sel_registerName(name: *const c_char) -> Sel;
    fn objc_msgSend();
    fn objc_autoreleasePoolPush() -> *mut c_void;
    fn objc_autoreleasePoolPop(pool: *mut c_void);
}

#[link(name = "Metal", kind = "framework")]
extern "C" {
    fn MTLCreateSystemDefaultDevice() -> Id;
}

#[link(name = "Foundation", kind = "framework")]
extern "C" {}

// [obj selector:arg ...] with the argument and result types written out: on arm64 objc_msgSend must be called
// through a pointer of the method's own type
macro_rules! msg {
    ($ret:ty; $obj:expr, $sel:literal $(, $arg:expr => $t:ty)*) => {{
        let f: unsafe extern "C" fn(Id, Sel $(, $t)*) -> $ret = std::mem::transmute(objc_msgSend as unsafe extern "C" fn());
        f($obj, sel_registerName(concat!($sel, "\0").as_ptr() as *const c_char) $(, $arg)*)
    }};
}

// an object this code owns, released when dropped
struct Obj(Id);
impl Drop for Obj {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe { msg![(); self.0, "release"] }
        }
    }
}

struct Pool(*mut c_void);
impl Pool {
    fn new() -> Pool {
        Pool(unsafe { objc_autoreleasePoolPush() })
    }
}
impl Drop for Pool {
    fn drop(&mut self) {
        unsafe { objc_autoreleasePoolPop(self.0) }
    }
}

fn ns_string(s: &str) -> Obj {
    unsafe {
        let a: Id = msg![Id; objc_getClass(b"NSString\0".as_ptr() as *const c_char), "alloc"];
        // 4 = NSUTF8StringEncoding
        Obj(msg![Id; a, "initWithBytes:length:encoding:", s.as_ptr() as *const c_void => *const c_void, s.len() => usize, 4usize => usize])
    }
}

fn rust_string(ns: Id) -> String {
    if ns.is_null() {
        return "(none)".into();
    }
    unsafe {
        let p: *const c_char = msg![*const c_char; ns, "UTF8String"];
        if p.is_null() { "(none)".into() } else { CStr::from_ptr(p).to_string_lossy().into_owned() }
    }
}

fn error_text(err: Id) -> String {
    if err.is_null() {
        return "no error object".into();
    }
    unsafe { rust_string(msg![Id; err, "localizedDescription"]) }
}

struct Metal {
    dev: Obj,
    queue: Obj,
    name: String,
}

impl Metal {
    fn new() -> Result<Metal, String> {
        unsafe {
            let dev = Obj(MTLCreateSystemDefaultDevice());
            if dev.0.is_null() {
                return Err("no Metal device".into());
            }
            let name = rust_string(msg![Id; dev.0, "name"]);
            let queue = Obj(msg![Id; dev.0, "newCommandQueue"]);
            if queue.0.is_null() {
                return Err("no command queue".into());
            }
            Ok(Metal { dev, queue, name })
        }
    }
    // the pipeline of kernel `func` in the Metal source `src`, and the most threads it takes in a threadgroup
    fn pipeline(&self, src: &str, func: &str) -> Result<(Obj, usize), String> {
        unsafe {
            let mut err: Id = std::ptr::null_mut();
            let source = ns_string(src);
            let lib = Obj(msg![Id; self.dev.0, "newLibraryWithSource:options:error:", source.0 => Id, std::ptr::null_mut::<c_void>() => Id, &mut err => *mut Id]);
            if lib.0.is_null() {
                return Err(format!("the kernel does not compile: {}", error_text(err)));
            }
            let name = ns_string(func);
            let f = Obj(msg![Id; lib.0, "newFunctionWithName:", name.0 => Id]);
            if f.0.is_null() {
                return Err(format!("no kernel {} in the library", func));
            }
            let pso = Obj(msg![Id; self.dev.0, "newComputePipelineStateWithFunction:error:", f.0 => Id, &mut err => *mut Id]);
            if pso.0.is_null() {
                return Err(format!("no pipeline: {}", error_text(err)));
            }
            let most: usize = msg![usize; pso.0, "maxTotalThreadsPerThreadgroup"];
            Ok((pso, most))
        }
    }
    // a buffer that the CPU and the GPU share, filled with zeros
    fn buffer(&self, bytes: usize) -> Result<Obj, String> {
        let b = Obj(unsafe { msg![Id; self.dev.0, "newBufferWithLength:options:", bytes.max(16) => usize, 0usize => usize] });
        if b.0.is_null() {
            return Err(format!("no buffer of {} bytes", bytes));
        }
        Ok(b)
    }
    // one dispatch of `threads` threads in threadgroups of `tg`; the buffers at their indices, the parameters as
    // bytes at `params_index`; returns the seconds on the GPU
    fn run(&self, pso: &Obj, tg: usize, threads: usize, bufs: &[(&Obj, usize)], params: &[u8], params_index: usize) -> Result<f64, String> {
        let _pool = Pool::new();
        unsafe {
            let cb: Id = msg![Id; self.queue.0, "commandBuffer"];
            let enc: Id = msg![Id; cb, "computeCommandEncoder"];
            msg![(); enc, "setComputePipelineState:", pso.0 => Id];
            for &(b, i) in bufs.iter() {
                msg![(); enc, "setBuffer:offset:atIndex:", b.0 => Id, 0usize => usize, i => usize];
            }
            msg![(); enc, "setBytes:length:atIndex:", params.as_ptr() as *const c_void => *const c_void, params.len() => usize, params_index => usize];
            let groups = (threads + tg - 1) / tg;
            msg![(); enc, "dispatchThreadgroups:threadsPerThreadgroup:",
                 MtlSize { width: groups.max(1), height: 1, depth: 1 } => MtlSize, MtlSize { width: tg, height: 1, depth: 1 } => MtlSize];
            msg![(); enc, "endEncoding"];
            msg![(); cb, "commit"];
            msg![(); cb, "waitUntilCompleted"];
            let status: usize = msg![usize; cb, "status"];
            if status != 4 {
                // 4 = MTLCommandBufferStatusCompleted
                return Err(format!("a command buffer ended with status {}: {}", status, error_text(msg![Id; cb, "error"])));
            }
            Ok(msg![f64; cb, "GPUEndTime"] - msg![f64; cb, "GPUStartTime"])
        }
    }
}

fn contents<T>(b: &Obj) -> *mut T {
    unsafe { msg![*mut c_void; b.0, "contents"] as *mut T }
}

fn as_bytes<T>(v: &T) -> &[u8] {
    unsafe { std::slice::from_raw_parts(v as *const T as *const u8, std::mem::size_of::<T>()) }
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct State {
    cand: u64,
    x: u64, // the rank-one matrices chosen
    row_off: u32,
    nrows: u32,
    perm_off: u32,
    nperm: u32,
    need: u32,
    sub: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Params {
    n_in: u32,
    out_cap: u32,
    row_cap: u32,
    dual2: u32,
    leaf_cap: u32,
    pad0: u32,
    pad1: u32,
    pad2: u32,
}

const KERNEL: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct State { ulong cand; ulong x; uint row_off; uint nrows; uint perm_off; uint nperm; uint need; uint sub; };
struct Params { uint n_in; uint out_cap; uint row_cap; uint dual2; uint leaf_cap; uint pad0; uint pad1; uint pad2; };
struct Res { uint leaves; uint children; };

// a row is one word: the mask in bits 14..62, what is left of its capacity in bits 0..4
#define MASK(r) ((r) & ~0x3FFFul)
#define LEFT(r) ((uint)((r) & 31ul))

// no live permutation maps the set x of rank-one matrices to a smaller one
static inline bool canonical(device const uchar* perms, uint perm_off, uint nperm, ulong x)
{
    for (uint j = 0u; j < nperm; j++) {
        device const uchar* pm = perms + (ulong)(perm_off + j) * 64ul;
        ulong im = 0ul;
        ulong bits = x;
        while (bits != 0ul) { uint e = (uint)ctz(bits); bits &= bits - 1ul; im |= 1ul << (uint)pm[e]; }
        ulong d = im ^ x;
        if (d != 0ul && (im & (d & (~d + 1ul))) != 0ul) return false;
    }
    return true;
}

// the value of lane src, in every lane
static inline ulong bc64(ulong v, uint src)
{
    uint2 u = as_type<uint2>(v);
    u.x = simd_broadcast(u.x, (ushort)src);
    u.y = simd_broadcast(u.y, (ushort)src);
    return as_type<ulong>(u);
}

// a 64-bit mask from two predicates of each lane: bit l from p0 of lane l, bit l + 32 from p1 of lane l
static inline ulong ballot2(bool p0, bool p1, uint lane)
{
    return (ulong)simd_or(p0 ? (1u << lane) : 0u) | ((ulong)simd_or(p1 ? (1u << lane) : 0u) << 32);
}

// counters: [0] states written, [1] top of the region that takes the children's rows, [2] set when something
// did not fit, [3] sets written
kernel void expand(device const State* sin [[buffer(0)]],
                   device State* sout [[buffer(1)]],
                   device const ulong* rows [[buffer(2)]],
                   device const uchar* perms [[buffer(3)]],
                   device atomic_uint* counters [[buffer(4)]],
                   device Res* res [[buffer(5)]],
                   constant Params& p [[buffer(6)]],
                   device ulong* rows_out [[buffer(7)]],
                   device ulong* leaf_words [[buffer(8)]],
                   device uint* leaf_subs [[buffer(9)]],
                   uint gid [[thread_position_in_grid]],
                   uint lane [[thread_index_in_simdgroup]])
{
    const uint sidx = gid >> 5;
    if (sidx >= p.n_in) return;
    const State s = sin[sidx];
    const ulong cand = s.cand;
    const uint need2 = s.need - 1u;
    const uint nrows = s.nrows;
    device const ulong* L = rows + s.row_off;
    // pass 1: what each candidate forbids; lane l holds bit l and bit l + 32
    ulong forb0 = 0ul, forb1 = 0ul;
    if (need2 > 0u) {
        for (uint i = 0u; i < nrows; i += 32u) {
            const uint ri = i + lane;
            const ulong r = (ri < nrows) ? L[ri] : 0ul;
            uint bal = simd_or((ri < nrows && LEFT(r) == 1u && (MASK(r) & cand) != 0ul) ? (1u << lane) : 0u);
            while (bal != 0u) {
                const uint k = ctz(bal);
                bal &= bal - 1u;
                const ulong m = MASK(bc64(r, k));
                if (((m >> lane) & 1ul) != 0ul) forb0 |= m;
                if (((m >> (lane + 32u)) & 1ul) != 0ul) forb1 |= m;
            }
        }
    }
    const uint b0 = lane, b1 = lane + 32u;
    const bool has0 = ((cand >> b0) & 1ul) != 0ul;
    const bool has1 = ((cand >> b1) & 1ul) != 0ul;
    const ulong cu0 = cand & (~0ul << (b0 + 1u)) & ~forb0;
    const ulong cu1 = (b1 == 63u) ? 0ul : (cand & (~0ul << (b1 + 1u)) & ~forb1);
    const uint cnt0 = (uint)popcount(cu0), cnt1 = (uint)popcount(cu1);
    const bool ok0 = has0 && cnt0 >= need2 && canonical(perms, s.perm_off, s.nperm, s.x | (1ul << b0));
    const bool ok1 = has1 && cnt1 >= need2 && canonical(perms, s.perm_off, s.nperm, s.x | (1ul << b1));
    Res o;
    if (need2 <= 1u) {
        // the children need at most one more matrix: their sets are counted, then written
        uint lv = 0u, ch = 0u;
        if (need2 == 0u) {
            lv = (ok0 ? 1u : 0u) + (ok1 ? 1u : 0u);
        } else {
            for (uint slot = 0u; slot < 2u; slot++) {
                const bool ok = (slot == 0u) ? ok0 : ok1;
                if (!ok) continue;
                ch++;
                const ulong x = s.x | (1ul << ((slot == 0u) ? b0 : b1));
                if (s.nperm == 0u) {
                    lv += (slot == 0u) ? cnt0 : cnt1;
                } else {
                    ulong last = (slot == 0u) ? cu0 : cu1;
                    while (last != 0ul) {
                        const uint e = (uint)ctz(last);
                        last &= last - 1ul;
                        if (canonical(perms, s.perm_off, s.nperm, x | (1ul << e))) lv++;
                    }
                }
            }
        }
        const uint total = simd_sum(lv);
        uint base = 0u;
        if (lane == 0u && total > 0u) base = atomic_fetch_add_explicit(&counters[3], total, memory_order_relaxed);
        base = simd_broadcast(base, (ushort)0);
        if (base + total > p.leaf_cap) {
            if (lane == 0u) atomic_store_explicit(&counters[2], 1u, memory_order_relaxed);
        } else if (total > 0u) {
            uint w = base + simd_prefix_exclusive_sum(lv);
            if (need2 == 0u) {
                if (ok0) { leaf_words[w] = s.x | (1ul << b0); leaf_subs[w] = s.sub; w++; }
                if (ok1) { leaf_words[w] = s.x | (1ul << b1); leaf_subs[w] = s.sub; w++; }
            } else {
                for (uint slot = 0u; slot < 2u; slot++) {
                    const bool ok = (slot == 0u) ? ok0 : ok1;
                    if (!ok) continue;
                    const ulong x = s.x | (1ul << ((slot == 0u) ? b0 : b1));
                    ulong last = (slot == 0u) ? cu0 : cu1;
                    while (last != 0ul) {
                        const uint e = (uint)ctz(last);
                        last &= last - 1ul;
                        const ulong y = x | (1ul << e);
                        if (s.nperm == 0u || canonical(perms, s.perm_off, s.nperm, y)) {
                            leaf_words[w] = y;
                            leaf_subs[w] = s.sub;
                            w++;
                        }
                    }
                }
            }
        }
        o.leaves = total;
        o.children = simd_sum(ch);
        if (lane == 0u) res[sidx] = o;
        return;
    }
    const ulong okmask = ballot2(ok0, ok1, lane);
    ulong dead = 0ul;
    uint nk0 = 0u, nk1 = 0u, g10 = 0u, g11 = 0u;
    ulong m10 = 0ul, m11 = 0ul;
    // pass 2: the look-ahead
    for (uint i = 0u; i < nrows; i += 32u) {
        ulong tm = okmask & ~dead;
        if (tm == 0ul) break;
        const uint ri = i + lane;
        const ulong r = (ri < nrows) ? L[ri] : 0ul;
        const ulong m = MASK(r);
        const uint lf = LEFT(r);
        while (tm != 0ul) {
            const uint t = (uint)ctz(tm);
            tm &= tm - 1ul;
            const bool hi = t >= 32u;
            const uint src = t & 31u;
            const ulong cu = bc64(hi ? cu1 : cu0, src);
            const uint cnt = simd_broadcast(hi ? cnt1 : cnt0, (ushort)src);
            const uint left2 = lf - (uint)((m >> t) & 1ul);
            const uint inc = (uint)popcount(m & cu);
            const bool valid = left2 != 0u && left2 < need2 && inc > left2;
            const bool kill = valid && need2 > cnt - inc + left2;
            if (simd_any(kill)) { dead |= 1ul << t; continue; }
            const uint k = simd_sum(valid ? 1u : 0u);
            const uint g = valid ? inc - left2 : 0u;
            const uint gmax = simd_max(g);
            ulong mm = 0ul;
            if (gmax > 0u) {
                // the first row of the block with the largest saving
                const uint first = ctz(simd_or(g == gmax ? (1u << lane) : 0u));
                mm = bc64(m, first);
            }
            if (lane == src) {
                if (hi) { nk1 += k; if (gmax > g11) { g11 = gmax; m11 = mm; } }
                else    { nk0 += k; if (gmax > g10) { g10 = gmax; m10 = mm; } }
            }
        }
    }
    // pass 3: the two-row bound
    if (p.dual2 != 0u) {
        const bool d0 = ok0 && ((dead >> b0) & 1ul) == 0ul && 2u * g10 > cnt0 - need2;
        const bool d1 = ok1 && ((dead >> b1) & 1ul) == 0ul && 2u * g11 > cnt1 - need2;
        const ulong tm2 = ballot2(d0, d1, lane);
        if (tm2 != 0ul) {
            uint g20 = 0u, g21 = 0u;
            for (uint i = 0u; i < nrows; i += 32u) {
                const uint ri = i + lane;
                const ulong r = (ri < nrows) ? L[ri] : 0ul;
                const ulong m = MASK(r);
                const uint lf = LEFT(r);
                ulong tm = tm2;
                while (tm != 0ul) {
                    const uint t = (uint)ctz(tm);
                    tm &= tm - 1ul;
                    const bool hi = t >= 32u;
                    const uint src = t & 31u;
                    const ulong cu = bc64(hi ? cu1 : cu0, src);
                    const ulong fr = cu & ~bc64(hi ? m11 : m10, src);
                    const uint left2 = lf - (uint)((m >> t) & 1ul);
                    const bool valid = left2 != 0u && left2 < need2 && (uint)popcount(m & cu) > left2;
                    const uint f = (uint)popcount(m & fr);
                    const uint gmax = simd_max((valid && f > left2) ? f - left2 : 0u);
                    if (lane == src) { if (hi) g21 = max(g21, gmax); else g20 = max(g20, gmax); }
                }
            }
            dead |= ballot2(d0 && g10 + g20 > cnt0 - need2, d1 && g11 + g21 > cnt1 - need2, lane);
        }
    }
    // pass 4: room for each child that survives, then its rows, block by block
    const ulong alive = okmask & ~dead;
    const bool a0 = ((alive >> b0) & 1ul) != 0ul, a1 = ((alive >> b1) & 1ul) != 0ul;
    uint ro0 = 0u, ro1 = 0u, kx0 = 0u, kx1 = 0u;
    bool fail = false;
    if (a0) {
        ro0 = atomic_fetch_add_explicit(&counters[1], nk0, memory_order_relaxed);
        kx0 = atomic_fetch_add_explicit(&counters[0], 1u, memory_order_relaxed);
        fail = fail || ro0 + nk0 > p.row_cap || kx0 >= p.out_cap;
    }
    if (a1) {
        ro1 = atomic_fetch_add_explicit(&counters[1], nk1, memory_order_relaxed);
        kx1 = atomic_fetch_add_explicit(&counters[0], 1u, memory_order_relaxed);
        fail = fail || ro1 + nk1 > p.row_cap || kx1 >= p.out_cap;
    }
    if (fail) atomic_store_explicit(&counters[2], 1u, memory_order_relaxed);
    if (!simd_any(fail) && alive != 0ul) {
        uint w0 = ro0, w1 = ro1;
        for (uint i = 0u; i < nrows; i += 32u) {
            const uint ri = i + lane;
            const ulong r = (ri < nrows) ? L[ri] : 0ul;
            const ulong m = MASK(r);
            const uint lf = LEFT(r);
            ulong tm = alive;
            while (tm != 0ul) {
                const uint t = (uint)ctz(tm);
                tm &= tm - 1ul;
                const bool hi = t >= 32u;
                const uint src = t & 31u;
                const ulong cu = bc64(hi ? cu1 : cu0, src);
                const uint w = simd_broadcast(hi ? w1 : w0, (ushort)src);
                const uint left2 = lf - (uint)((m >> t) & 1ul);
                const bool keep = left2 != 0u && left2 < need2 && (uint)popcount(m & cu) > left2;
                const uint pos = simd_prefix_exclusive_sum(keep ? 1u : 0u);
                if (keep) rows_out[w + pos] = m | (ulong)left2;
                const uint kept = simd_sum(keep ? 1u : 0u);
                if (lane == src) { if (hi) w1 += kept; else w0 += kept; }
            }
        }
        if (a0) {
            State c;
            c.cand = cu0; c.x = s.x | (1ul << b0); c.row_off = ro0; c.nrows = nk0;
            c.perm_off = s.perm_off; c.nperm = s.nperm; c.need = need2; c.sub = s.sub;
            sout[kx0] = c;
        }
        if (a1) {
            State c;
            c.cand = cu1; c.x = s.x | (1ul << b1); c.row_off = ro1; c.nrows = nk1;
            c.perm_off = s.perm_off; c.nperm = s.nperm; c.need = need2; c.sub = s.sub;
            sout[kx1] = c;
        }
    }
    o.leaves = 0u;
    o.children = (uint)popcount(alive);
    if (lane == 0u) res[sidx] = o;
}
"#;

// a subproblem, as the GPU takes it
pub struct GSub<'a> {
    pub need: u32,
    pub cand: u64,
    pub t0: u64,
    pub rows: &'a [(u64, u8)],
    pub perms: &'a [[u8; 64]],
}

// what a batch gave besides its sets
pub struct BatchResult {
    pub nodes: Vec<u64>,          // per subproblem: the nodes below its root (the root itself not counted)
    pub sets: Vec<u64>,           // per subproblem: the sets
    pub depth_nodes: [u64; 24],   // the nodes by depth of the search (22 less the matrices still to choose)
    pub gpu_s: f64,
    pub dispatches: u64,
    pub retries: u64,
}

pub struct Solver {
    mtl: Metal,
    pso: Obj,
    tg: usize,
    arena_rows: usize,
    chunk: usize,
    out_cap: usize,
    leaf_cap: usize,
    b_rows: Obj,
    b_in: Obj,
    b_out: Obj,
    b_cnt: Obj,
    b_res: Obj,
    b_lw: Obj,
    b_ls: Obj,
    pub name: String,
}

// the sets of a subproblem are handed out when this many have come
const FLUSH: usize = 16384;
const L: usize = 24;

impl Solver {
    // arena_mb: the row arena (MB, 8 bytes a row); chunk: the most nodes in a dispatch
    pub fn new(arena_mb: usize, chunk: usize) -> Result<Solver, String> {
        let mtl = Metal::new()?;
        let (pso, most) = mtl.pipeline(KERNEL, "expand")?;
        let tg = (most.min(256) / 32 * 32).max(32);
        let arena_rows = (arena_mb << 20) / 8;
        assert!(arena_rows < (1usize << 32), "the row arena has more rows than a 32-bit offset reaches");
        let chunk = chunk.max(1);
        let out_cap = chunk * 8;
        let leaf_cap = chunk * 16;
        let b_rows = mtl.buffer(arena_rows * 8)?;
        let b_in = mtl.buffer(chunk * std::mem::size_of::<State>())?;
        let b_out = mtl.buffer(out_cap * std::mem::size_of::<State>())?;
        let b_cnt = mtl.buffer(16)?;
        let b_res = mtl.buffer(chunk * 8)?;
        let b_lw = mtl.buffer(leaf_cap * 8)?;
        let b_ls = mtl.buffer(leaf_cap * 4)?;
        let name = mtl.name.clone();
        Ok(Solver { mtl, pso, tg, arena_rows, chunk, out_cap, leaf_cap, b_rows, b_in, b_out, b_cnt, b_res, b_lw, b_ls, name })
    }

    // the most rows of subproblems that one batch takes: a quarter of a level's region, so that the roots leave
    // room for the nodes below them
    pub fn batch_rows(&self, max_need: usize) -> usize {
        self.arena_rows / max_need.max(2) / 4
    }

    // searches every subproblem; emit(i, words) is called with sets of subproblem i, at most FLUSH at a time,
    // as they come; stop() ends the batch early (the result is then an error)
    pub fn solve(&mut self, subs: &[GSub], dual2: bool, emit: &mut dyn FnMut(usize, &[u64]), stop: &dyn Fn() -> bool) -> Result<BatchResult, String> {
        let max_need = subs.iter().map(|s| s.need as usize).max().unwrap_or(1);
        assert!(max_need < L);
        let region = self.arena_rows / max_need.max(2);
        let start = |d: usize| (d - 1) * region; // level d: [start(d), start(d) + region)
        let nperms: usize = subs.iter().map(|s| s.perms.len()).sum();
        let b_perms = self.mtl.buffer(nperms * 64)?;
        let chunk_max = self.chunk;
        let (p_in, p_out, p_cnt, p_res) = (contents::<State>(&self.b_in), contents::<State>(&self.b_out), contents::<u32>(&self.b_cnt), contents::<u32>(&self.b_res));
        let (p_lw, p_ls) = (contents::<u64>(&self.b_lw), contents::<u32>(&self.b_ls));
        let mut top: Vec<usize> = (0..L).map(|d| if d >= 1 { start(d.min(max_need)) } else { 0 }).collect();
        let mut stack: Vec<Vec<State>> = (0..L).map(|_| Vec::new()).collect();
        let mut batches: Vec<Vec<(usize, usize)>> = (0..L).map(|_| Vec::new()).collect();
        let mut r = BatchResult { nodes: vec![0; subs.len()], sets: vec![0; subs.len()], depth_nodes: [0; 24], gpu_s: 0.0, dispatches: 0, retries: 0 };
        let mut pend: Vec<Vec<u64>> = (0..subs.len()).map(|_| Vec::new()).collect();
        unsafe {
            let pr = contents::<u64>(&self.b_rows);
            let pp = contents::<u8>(&b_perms);
            let mut poff = 0usize;
            for (i, s) in subs.iter().enumerate() {
                let d = s.need as usize;
                assert!(d >= 1, "a subproblem that needs no matrix");
                if top[d] + s.rows.len() > start(d.min(max_need)) + region / 2 {
                    return Err(format!("the subproblems of level {} have more rows than half its region ({} rows)", d, region / 2));
                }
                stack[d].push(State { cand: s.cand, x: s.t0, row_off: top[d] as u32, nrows: s.rows.len() as u32, perm_off: poff as u32, nperm: s.perms.len() as u32, need: s.need, sub: i as u32 });
                for &(m, left) in s.rows.iter() {
                    assert!(m & 0x3FFF == 0 && left < 32, "a row outside the rank-one bits, or a capacity over 31");
                    *pr.add(top[d]) = m | left as u64;
                    top[d] += 1;
                }
                for pm in s.perms.iter() {
                    std::ptr::copy_nonoverlapping(pm.as_ptr(), pp.add(64 * poff), 64);
                    poff += 1;
                }
            }
        }
        let mut limit = [chunk_max; L];
        loop {
            if stop() {
                return Err("stopped".into());
            }
            let full = |l: usize| !stack[l].is_empty() && (stack[l].len() >= chunk_max || (l >= 2 && l <= max_need && top[l] - start(l) >= region / 2));
            let d = match (1..L).find(|&l| full(l)) {
                Some(l) => l,
                None => match (1..L).rev().find(|&l| !stack[l].is_empty()) {
                    Some(l) => l,
                    None => break,
                },
            };
            // the newest nodes of the level: within the wrap guard of the row counter, and with room in half of
            // what is free in the region of the next level for children with as many rows as the nodes have
            // (on the 15 sampled jobs the children of a node have about that many rows; a dispatch that needs
            // more is run again with fewer nodes)
            let free = if d >= 3 { start(d - 1) + region - top[d - 1] } else { usize::MAX };
            let mut n = 0usize;
            let (mut worst, mut likely) = (0u64, 0u64);
            while n < limit[d].min(stack[d].len()) {
                let st = &stack[d][stack[d].len() - 1 - n];
                let w = st.cand.count_ones() as u64 * st.nrows as u64;
                if n > 0 && (worst + w > (1u64 << 31) || likely + st.nrows as u64 > (free / 2) as u64) {
                    break;
                }
                worst += w;
                likely += st.nrows as u64;
                n += 1;
            }
            let base = stack[d].len() - n;
            let out_top = if d >= 3 { top[d - 1] } else { 0 };
            let row_cap = if d >= 3 { start(d - 1) + region } else { 0 };
            unsafe {
                std::ptr::copy_nonoverlapping(stack[d].as_ptr().add(base), p_in, n);
                *p_cnt = 0;
                *p_cnt.add(1) = out_top as u32;
                *p_cnt.add(2) = 0;
                *p_cnt.add(3) = 0;
            }
            let params = Params { n_in: n as u32, out_cap: self.out_cap as u32, row_cap: row_cap as u32, dual2: dual2 as u32, leaf_cap: self.leaf_cap as u32, pad0: 0, pad1: 0, pad2: 0 };
            let gs = self.mtl.run(&self.pso, self.tg, n * 32,
                &[(&self.b_in, 0), (&self.b_out, 1), (&self.b_rows, 2), (&b_perms, 3), (&self.b_cnt, 4), (&self.b_res, 5), (&self.b_rows, 7), (&self.b_lw, 8), (&self.b_ls, 9)],
                as_bytes(&params), 6)?;
            r.gpu_s += gs;
            r.dispatches += 1;
            let (produced, new_top, flag, nl) = unsafe {
                (std::ptr::read_volatile(p_cnt) as usize, std::ptr::read_volatile(p_cnt.add(1)) as usize, std::ptr::read_volatile(p_cnt.add(2)), std::ptr::read_volatile(p_cnt.add(3)) as usize)
            };
            if flag != 0 || produced > self.out_cap || (d >= 3 && new_top > row_cap) || nl > self.leaf_cap {
                if n == 1 {
                    return Err(format!("one node of level {} does not fit: {} children, region top {} of {}, {} sets", d, produced, new_top, row_cap, nl));
                }
                limit[d] = (n / 2).max(1);
                r.retries += 1;
                continue;
            }
            for i in 0..n {
                let sub = stack[d][base + i].sub as usize;
                let (lv, ch) = unsafe { (*p_res.add(2 * i) as u64, *p_res.add(2 * i + 1) as u64) };
                r.nodes[sub] += lv + ch;
                r.sets[sub] += lv;
                r.depth_nodes[22 - d + 1] += ch;
                r.depth_nodes[22] += lv;
            }
            // the sets of the dispatch, by subproblem
            for k in 0..nl {
                let (w, sub) = unsafe { (*p_lw.add(k), *p_ls.add(k) as usize) };
                pend[sub].push(w);
                if pend[sub].len() >= FLUSH {
                    emit(sub, &pend[sub]);
                    pend[sub].clear();
                }
            }
            stack[d].truncate(base);
            while let Some(&(b0, t0)) = batches[d].last() {
                if stack[d].len() <= b0 {
                    top[d] = t0;
                    batches[d].pop();
                } else {
                    break;
                }
            }
            if stack[d].is_empty() {
                top[d] = start(d.min(max_need));
            }
            if produced > 0 {
                batches[d - 1].push((stack[d - 1].len(), top[d - 1]));
                unsafe {
                    stack[d - 1].extend_from_slice(std::slice::from_raw_parts(p_out, produced));
                }
                top[d - 1] = new_top;
            }
            if limit[d] < chunk_max {
                limit[d] = (limit[d] * 2).min(chunk_max);
            }
        }
        for (i, p) in pend.iter().enumerate() {
            if !p.is_empty() {
                emit(i, p);
            }
        }
        Ok(r)
    }
}

extern "C" {
    fn pthread_set_qos_class_self_np(qos_class: u32, relative_priority: i32) -> i32;
}

// the calling thread gets the scheduling class of user-interactive work (QOS_CLASS_USER_INTERACTIVE): the thread
// that feeds the GPU sleeps while a dispatch runs, and on a loaded machine it would otherwise wait for a core
pub fn raise_thread_priority() {
    unsafe {
        pthread_set_qos_class_self_np(0x21, 0);
    }
}
