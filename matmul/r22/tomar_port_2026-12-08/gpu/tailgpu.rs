// tailgpu: subproblems of the rank-one phase of the rank-22 search (../admis/admis.rs, dfs_tail), solved on the
// CPU and on the GPU with Apple's Metal.  A prototype, to measure the GPU against the CPU at equal counts.
//
// A subproblem is what admis has at a node of its rank-one phase:
//   need   the number of elements still to choose (all of rank one: bits of one 64-bit word);
//   cand   the candidates, a 64-bit mask;
//   rows   pairs (mask, left): at most `left` more elements of `mask` can be chosen;
//   t0     the rank-one elements chosen above the node;
//   perms  the group elements of the node's live list, as permutations of the bits of the word.  In the
//          rank-one phase the live list keeps its elements: they are the stabilizer of the part of the set
//          that has rank two and three.
// A solution is a set X of `need` candidates that respects every row and is canonical: no permutation maps
// t0 + X to a smaller set (smaller: the smallest element of the symmetric difference lies in it).  admis counts
// the solutions as "sets".  It tests canonicity step by step with first differences; here every child is
// tested against every permutation from scratch, which rejects the same children.
// The file of subproblems is written by admis_probe (make_probe.py) with --dump; each record carries the nodes,
// the sets and the check value of the sets that admis counted below the node, and they are the gate here.  The
// check value of a set is admis's (FNV-1a over its 22 matrices in the order of the search); the record holds
// the matrices of the set chosen before its rank-one part and the matrix of each bit of the word.
//
// The search of admis, per node with candidates C and need n: taking the candidate b leaves the candidates
// cu = C above b, less the masks of the rows that b fills.  The child is rejected when cu has fewer than n - 1
// elements (count), when it is not canonical, when some row must take more than it has room for (look-ahead),
// or by the two-row bound.
//
//   tailgpu cpu  DUMP [--no-dual2] [--threads N]   the recursion of admis on every subproblem; nodes and sets
//                                                   against the records
//   tailgpu gpu  DUMP [--no-dual2] [--chunk N]     the same tree on the GPU, every state against the whole row
//                                                   list of its subproblem (the first version: slow)
//   tailgpu gpu2 DUMP [--no-dual2] [--chunk N] [--arena-mb N]
//                                                   the same tree on the GPU, every state with its own row list,
//                                                   as admis keeps one per level
//   tailgpu gpu4 DUMP [--no-dual2] [--chunk N] [--arena-mb N]
//                                                   two kernels a level and a region of the arena for each level
//   tailgpu gpu5 DUMP [--no-dual2] [--chunk N] [--arena-mb N]
//                                                   one kernel a level: a SIMD group of 32 lanes for each state,
//                                                   the lanes over the rows, every row read once for all the
//                                                   children of the state; the hosting of gpu4
//   tailgpu stream THREADS ROWS PASSES              how fast the GPU reads rows
//   tailgpu selftest                                compiles and runs a small kernel
// Every mode compares its sets and its nodes with the records, subproblem by subproblem.
//
// The GPU versions: one GPU thread expands one state (a node of the search): it scans rows and appends the
// children that survive to an output buffer.  The host keeps a stack of states and feeds the GPU the newest
// states first, so the memory stays bounded.  A child that needs one more element is not written: its sets
// are counted by its parent.
// gpu:  a state is (chosen since the root, candidates, subproblem, need); the rows are those of the subproblem.
// gpu2: a state has its own list of rows, the rows that can still bind with what is left of their capacity,
//       8 bytes a row.  A thread that keeps a child counts the child's rows, takes room for them at the top of
//       a row arena with an atomic add, and writes them.  The arena is a stack: the lists of a batch of states
//       are released when the batch and everything made from it are done.
//
// The calls into Metal go through the Objective-C runtime, as in sim_gpu.rs of the and_i_try repository.
//
// build: rustc --edition 2021 -O -C target-cpu=native tailgpu.rs -o tailgpu     (macOS)

use std::env;
use std::ffi::{c_char, c_void, CStr};
use std::fs;
use std::time::Instant;

// ---------------------------------------------------------------------------------------------------------
// subproblems

struct Sub {
    need: u32,
    cand: u64,
    rows: Vec<(u64, u8)>,
    t0: u64,
    perms: Vec<[u8; 64]>,
    hpre: u64,        // FNV-1a over the matrices chosen before the rank-one part
    table: [u16; 64], // the matrix of each bit of the word
    hash: u64,        // the check value of the sets below the node, by admis
    nodes: u64,  // counted by admis below this node (with its two-row bound)
    leaves: u64, // sets counted by admis below this node
}

fn load_dump(path: &str) -> Vec<Sub> {
    let b = fs::read(path).expect("cannot read the dump");
    let u32_at = |p: usize| u32::from_le_bytes(b[p..p + 4].try_into().unwrap());
    let u64_at = |p: usize| u64::from_le_bytes(b[p..p + 8].try_into().unwrap());
    let mut out = Vec::new();
    let mut p = 0usize;
    while p < b.len() {
        let (need, nr) = (u32_at(p), u32_at(p + 4) as usize);
        let (cand, nodes, leaves) = (u64_at(p + 8), u64_at(p + 16), u64_at(p + 24));
        let (t0, np, npre, hash) = (u64_at(p + 32), u32_at(p + 40) as usize, u32_at(p + 44) as usize, u64_at(p + 48));
        p += 56;
        let mut hpre: u64 = 0xcbf29ce484222325;
        for k in 0..npre {
            let v = u16::from_le_bytes(b[p + 2 * k..p + 2 * k + 2].try_into().unwrap()) as u64;
            hpre = (hpre ^ v).wrapping_mul(0x100000001b3);
        }
        p += 2 * ((npre + 3) / 4 * 4);
        let mut table = [0u16; 64];
        for k in 0..64 {
            table[k] = u16::from_le_bytes(b[p + 2 * k..p + 2 * k + 2].try_into().unwrap());
        }
        p += 128;
        let mut rows = Vec::with_capacity(nr);
        for _ in 0..nr {
            rows.push((u64_at(p), u64_at(p + 8) as u8));
            p += 16;
        }
        let mut perms = Vec::with_capacity(np);
        for _ in 0..np {
            let pm: [u8; 64] = b[p..p + 64].try_into().unwrap();
            p += 64;
            perms.push(pm);
        }
        out.push(Sub { need, cand, rows, t0, perms, hpre, table, hash, nodes, leaves });
    }
    assert_eq!(p, b.len(), "the dump ends inside a record");
    out
}

// ---------------------------------------------------------------------------------------------------------
// the CPU reference: dfs_tail of admis without the canonicity test (it cannot fail in these subproblems)

struct Cpu {
    dual2: bool,
    tact: Vec<Vec<(u64, u8)>>,
    tforb: Vec<[u64; 64]>,
    nodes: u64,
    leaves: u64,
    hash: u64,
}

// the check value of the set whose rank-one part is x
fn leaf_hash(s: &Sub, x: u64) -> u64 {
    let mut h = s.hpre;
    let mut bits = x;
    while bits != 0 {
        let e = bits.trailing_zeros() as usize;
        bits &= bits - 1;
        h = (h ^ s.table[e] as u64).wrapping_mul(0x100000001b3);
    }
    h
}

impl Cpu {
    fn new(dual2: bool) -> Cpu {
        Cpu { dual2, tact: (0..24).map(|_| Vec::new()).collect(), tforb: vec![[0u64; 64]; 24], nodes: 0, leaves: 0, hash: 0 }
    }
    fn solve(&mut self, s: &Sub) {
        self.tact[s.need as usize].clear();
        self.tact[s.need as usize].extend_from_slice(&s.rows);
        self.dfs(s, s.need as usize, s.cand, s.t0);
    }
    // n: elements still to choose at this node (the depth of admis is 22 - n); t: the rank-one elements chosen
    fn dfs(&mut self, s: &Sub, n: usize, cand: u64, t: u64) {
        self.nodes += 1;
        if n == 0 {
            self.leaves += 1;
            self.hash = self.hash.wrapping_add(leaf_hash(s, t));
            return;
        }
        let need2 = (n - 1) as u32;
        if need2 > 0 {
            let mut bits = cand;
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                self.tforb[n][b] = 0;
            }
            for i in 0..self.tact[n].len() {
                let (m, res) = self.tact[n][i];
                if res == 1 {
                    let mut bits = m & cand;
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        self.tforb[n][b] |= m;
                    }
                }
            }
        }
        let mut bits = cand;
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let ubit = 1u64 << b;
            let mut cu = 0u64;
            let mut cnt = 0u32;
            if need2 > 0 {
                let above = if b == 63 { 0 } else { !0u64 << (b + 1) };
                cu = cand & above & !self.tforb[n][b];
                cnt = cu.count_ones();
                if cnt < need2 {
                    continue;
                }
            }
            if !canonical(s, t | ubit) {
                continue;
            }
            if need2 > 0 {
                let (hi, lo) = self.tact.split_at_mut(n);
                let act_in = &lo[0];
                let act_out = &mut hi[n - 1];
                act_out.clear();
                let mut dead = false;
                let mut g1 = 0u32;
                let mut m1 = 0u64;
                for &(m, res) in act_in.iter() {
                    let res2 = res - ((m & ubit != 0) as u8);
                    if res2 == 0 || res2 as u32 >= need2 {
                        continue;
                    }
                    let inc = (m & cu).count_ones();
                    if inc <= res2 as u32 {
                        continue;
                    }
                    if need2 > cnt - inc + res2 as u32 {
                        dead = true;
                        break;
                    }
                    act_out.push((m, res2));
                    if inc - res2 as u32 > g1 {
                        g1 = inc - res2 as u32;
                        m1 = m;
                    }
                }
                if dead {
                    continue;
                }
                let slack = cnt - need2;
                if self.dual2 && 2 * g1 > slack {
                    let free = cu & !m1;
                    let mut g2 = 0u32;
                    for &(m, res2) in act_out.iter() {
                        let g = (m & free).count_ones().saturating_sub(res2 as u32);
                        if g > g2 {
                            g2 = g;
                        }
                    }
                    if g1 + g2 > slack {
                        continue;
                    }
                }
            }
            self.dfs(s, n - 1, cu, t | ubit);
        }
    }
}

// no permutation of the subproblem maps the set t of rank-one elements to a smaller one
fn canonical(s: &Sub, t: u64) -> bool {
    for pm in s.perms.iter() {
        let mut im = 0u64;
        let mut bits = t;
        while bits != 0 {
            let e = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            im |= 1u64 << pm[e];
        }
        let d = im ^ t;
        if d != 0 && im & (d & d.wrapping_neg()) != 0 {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------------------------------------
// Metal through the Objective-C runtime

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
    // one dispatch of `threads` threads (rounded up to whole threadgroups of `tg`); returns the seconds on the GPU
    fn run(&self, pso: &Obj, tg: usize, threads: usize, bufs: &[&Obj], params: &[u8], params_index: usize, more: &[(&Obj, usize)]) -> Result<f64, String> {
        let _pool = Pool::new();
        unsafe {
            let cb: Id = msg![Id; self.queue.0, "commandBuffer"];
            let enc: Id = msg![Id; cb, "computeCommandEncoder"];
            msg![(); enc, "setComputePipelineState:", pso.0 => Id];
            for (i, b) in bufs.iter().enumerate() {
                msg![(); enc, "setBuffer:offset:atIndex:", b.0 => Id, 0usize => usize, i => usize];
            }
            msg![(); enc, "setBytes:length:atIndex:", params.as_ptr() as *const c_void => *const c_void, params.len() => usize, params_index => usize];
            for &(b, i) in more.iter() {
                msg![(); enc, "setBuffer:offset:atIndex:", b.0 => Id, 0usize => usize, i => usize];
            }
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

// ---------------------------------------------------------------------------------------------------------
// the kernel

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct State {
    t: u64,    // chosen since the root of the subproblem
    cand: u64, // candidates
    sub: u32,
    need: u32, // elements still to choose
}

#[repr(C)]
#[derive(Clone, Copy)]
struct GRow {
    m: u64,
    left: u32,
    pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct GSub {
    row_off: u32,
    nrows: u32,
    perm_off: u32,
    nperm: u32,
    t0: u64,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Params {
    n_in: u32,
    out_cap: u32,
    dual2: u32,
    pad: u32,
}

const KERNEL: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct State { ulong t; ulong cand; uint sub; uint need; };
struct Row { ulong m; uint left; uint pad; };
struct Sub { uint row_off; uint nrows; uint perm_off; uint nperm; ulong t0; };
struct Params { uint n_in; uint out_cap; uint dual2; uint pad; };
struct Res { uint leaves; uint children; };

// no permutation of the subproblem maps the set x of rank-one elements to a smaller one
static inline bool canonical(device const uchar* perms, Sub sb, ulong x)
{
    for (uint j = 0u; j < sb.nperm; j++) {
        device const uchar* pm = perms + (ulong)(sb.perm_off + j) * 64ul;
        ulong im = 0ul;
        ulong bits = x;
        while (bits != 0ul) { uint e = (uint)ctz(bits); bits &= bits - 1ul; im |= 1ul << (uint)pm[e]; }
        ulong d = im ^ x;
        if (d != 0ul && (im & (d & (~d + 1ul))) != 0ul) return false;
    }
    return true;
}

// one state: the children that survive go to the output.  A child that needs one more element is not written:
// its sets are counted here.
kernel void expand(device const Sub* subs [[buffer(0)]],
                   device const Row* rows [[buffer(1)]],
                   device const State* sin [[buffer(2)]],
                   device State* sout [[buffer(3)]],
                   device atomic_uint* counter [[buffer(4)]],
                   device Res* res [[buffer(5)]],
                   constant Params& p [[buffer(6)]],
                   device const uchar* perms [[buffer(7)]],
                   uint gid [[thread_position_in_grid]])
{
    if (gid >= p.n_in) return;
    State s = sin[gid];
    Sub sb = subs[s.sub];
    const ulong t = s.t, cand = s.cand;
    const uint need2 = s.need - 1u;
    uint leaves = 0u, children = 0u;
    if (need2 == 0u) {
        // a root that needs one element: each canonical candidate is a set
        ulong bits = cand;
        while (bits != 0ul) {
            uint b = (uint)ctz(bits);
            bits &= bits - 1ul;
            if (canonical(perms, sb, sb.t0 | t | (1ul << b))) leaves++;
        }
        res[gid].leaves = leaves;
        res[gid].children = 0u;
        return;
    }
    // what each candidate forbids: the rows with one place left that hold it
    ulong forb[64];
    {
        ulong bits = cand;
        while (bits != 0ul) { uint b = (uint)ctz(bits); bits &= bits - 1ul; forb[b] = 0ul; }
    }
    for (uint i = 0u; i < sb.nrows; i++) {
        Row r = rows[sb.row_off + i];
        uint left = r.left - (uint)popcount(r.m & t);
        if (left == 1u) {
            ulong bits = r.m & cand;
            while (bits != 0ul) { uint b = (uint)ctz(bits); bits &= bits - 1ul; forb[b] |= r.m; }
        }
    }
    ulong bits = cand;
    while (bits != 0ul) {
        uint b = (uint)ctz(bits);
        bits &= bits - 1ul;
        ulong above = (b == 63u) ? 0ul : (~0ul << (b + 1u));
        ulong cu = cand & above & ~forb[b];
        uint cnt = (uint)popcount(cu);
        if (cnt < need2) continue;
        const ulong x = sb.t0 | t | (1ul << b);
        if (!canonical(perms, sb, x)) continue;
        bool dead = false;
        uint g1 = 0u;
        ulong m1 = 0ul;
        for (uint i = 0u; i < sb.nrows; i++) {
            Row r = rows[sb.row_off + i];
            uint left2 = r.left - (uint)popcount(r.m & t) - (uint)((r.m >> b) & 1ul);
            if (left2 == 0u || left2 >= need2) continue;
            uint inc = (uint)popcount(r.m & cu);
            if (inc <= left2) continue;
            if (need2 > cnt - inc + left2) { dead = true; break; }
            if (inc - left2 > g1) { g1 = inc - left2; m1 = r.m; }
        }
        if (dead) continue;
        uint slack = cnt - need2;
        if (p.dual2 != 0u && 2u * g1 > slack) {
            // two rows: the row that loses most, and the row that loses most on the candidates outside it
            ulong fr = cu & ~m1;
            uint g2 = 0u;
            for (uint i = 0u; i < sb.nrows; i++) {
                Row r = rows[sb.row_off + i];
                uint left2 = r.left - (uint)popcount(r.m & t) - (uint)((r.m >> b) & 1ul);
                if (left2 == 0u || left2 >= need2) continue;
                if ((uint)popcount(r.m & cu) <= left2) continue;
                uint f = (uint)popcount(r.m & fr);
                if (f > left2 && f - left2 > g2) g2 = f - left2;
            }
            if (g1 + g2 > slack) continue;
        }
        children++;
        if (need2 == 1u) {
            if (sb.nperm == 0u) {
                leaves += cnt;
            } else {
                ulong last = cu;
                while (last != 0ul) {
                    uint e = (uint)ctz(last);
                    last &= last - 1ul;
                    if (canonical(perms, sb, x | (1ul << e))) leaves++;
                }
            }
        } else {
            uint k = atomic_fetch_add_explicit(counter, 1u, memory_order_relaxed);
            if (k < p.out_cap) {
                State c;
                c.t = t | (1ul << b);
                c.cand = cu;
                c.sub = s.sub;
                c.need = need2;
                sout[k] = c;
            }
        }
    }
    res[gid].leaves = leaves;
    res[gid].children = children;
}
"#;

// ---------------------------------------------------------------------------------------------------------
// the second kernel: every state has its own list of rows

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct State2 {
    cand: u64,
    x: u64, // the rank-one elements chosen
    row_off: u32,
    nrows: u32,
    perm_off: u32,
    nperm: u32,
    need: u32,
    sub: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Params2 {
    n_in: u32,
    out_cap: u32,
    row_cap: u32,
    dual2: u32,
}

const KERNEL2: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct State2 { ulong cand; ulong x; uint row_off; uint nrows; uint perm_off; uint nperm; uint need; uint sub; };
struct Params2 { uint n_in; uint out_cap; uint row_cap; uint dual2; };
struct Res { uint leaves; uint children; uint reads; uint writes; };

// a row is one word: the mask in bits 14..62 (the rank-one matrices), what is left of its capacity in bits 0..4
#define MASK(r) ((r) & ~0x3FFFul)
#define LEFT(r) ((uint)((r) & 31ul))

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

// counters: [0] states written, [1] top of the row arena that takes the children's lists, [2] set when
// something did not fit.  rows: the lists of the states; rows_out: the arena for the lists of their children
// (the same buffer in gpu2, the arena of the next level in gpu3).
kernel void expand2(device const State2* sin [[buffer(0)]],
                    device State2* sout [[buffer(1)]],
                    device const ulong* rows [[buffer(2)]],
                    device const uchar* perms [[buffer(3)]],
                    device atomic_uint* counters [[buffer(4)]],
                    device Res* res [[buffer(5)]],
                    constant Params2& p [[buffer(6)]],
                    device ulong* rows_out [[buffer(7)]],
                    uint gid [[thread_position_in_grid]])
{
    if (gid >= p.n_in) return;
    State2 s = sin[gid];
    const ulong cand = s.cand;
    const uint need2 = s.need - 1u;
    uint leaves = 0u, children = 0u, reads = 0u, writes = 0u;
    if (need2 == 0u) {
        ulong bits = cand;
        while (bits != 0ul) {
            uint b = (uint)ctz(bits);
            bits &= bits - 1ul;
            if (canonical(perms, s.perm_off, s.nperm, s.x | (1ul << b))) leaves++;
        }
        res[gid].leaves = leaves;
        res[gid].children = 0u;
        res[gid].reads = 0u;
        res[gid].writes = 0u;
        return;
    }
    // what each candidate forbids: the rows with one place left that hold it
    ulong forb[64];
    {
        ulong bits = cand;
        while (bits != 0ul) { uint b = (uint)ctz(bits); bits &= bits - 1ul; forb[b] = 0ul; }
    }
    for (uint i = 0u; i < s.nrows; i++) {
        ulong r = rows[s.row_off + i];
        if (LEFT(r) == 1u) {
            ulong m = MASK(r);
            ulong bits = m & cand;
            while (bits != 0ul) { uint b = (uint)ctz(bits); bits &= bits - 1ul; forb[b] |= m; }
        }
    }
    reads += s.nrows;
    ulong bits = cand;
    while (bits != 0ul) {
        uint b = (uint)ctz(bits);
        bits &= bits - 1ul;
        ulong above = (b == 63u) ? 0ul : (~0ul << (b + 1u));
        ulong cu = cand & above & ~forb[b];
        uint cnt = (uint)popcount(cu);
        if (cnt < need2) continue;
        const ulong x = s.x | (1ul << b);
        if (!canonical(perms, s.perm_off, s.nperm, x)) continue;
        // the look-ahead, and the number of rows that can still bind in the child
        bool dead = false;
        uint g1 = 0u, nkeep = 0u;
        ulong m1 = 0ul;
        uint i = 0u;
        for (; i < s.nrows; i++) {
            ulong r = rows[s.row_off + i];
            ulong m = MASK(r);
            uint left2 = LEFT(r) - (uint)((m >> b) & 1ul);
            if (left2 == 0u || left2 >= need2) continue;
            uint inc = (uint)popcount(m & cu);
            if (inc <= left2) continue;
            if (need2 > cnt - inc + left2) { dead = true; break; }
            nkeep++;
            if (inc - left2 > g1) { g1 = inc - left2; m1 = m; }
        }
        reads += i;
        if (dead) continue;
        uint slack = cnt - need2;
        if (p.dual2 != 0u && 2u * g1 > slack) {
            ulong fr = cu & ~m1;
            uint g2 = 0u;
            for (uint i = 0u; i < s.nrows; i++) {
                ulong r = rows[s.row_off + i];
                ulong m = MASK(r);
                uint left2 = LEFT(r) - (uint)((m >> b) & 1ul);
                if (left2 == 0u || left2 >= need2) continue;
                if ((uint)popcount(m & cu) <= left2) continue;
                uint f = (uint)popcount(m & fr);
                if (f > left2 && f - left2 > g2) g2 = f - left2;
            }
            reads += s.nrows;
            if (g1 + g2 > slack) continue;
        }
        children++;
        if (need2 == 1u) {
            if (s.nperm == 0u) {
                leaves += cnt;
            } else {
                ulong last = cu;
                while (last != 0ul) {
                    uint e = (uint)ctz(last);
                    last &= last - 1ul;
                    if (canonical(perms, s.perm_off, s.nperm, x | (1ul << e))) leaves++;
                }
            }
            continue;
        }
        // room for the child's rows and for the child
        uint ro = atomic_fetch_add_explicit(&counters[1], nkeep, memory_order_relaxed);
        uint k = atomic_fetch_add_explicit(&counters[0], 1u, memory_order_relaxed);
        if (ro + nkeep > p.row_cap || k >= p.out_cap) {
            atomic_store_explicit(&counters[2], 1u, memory_order_relaxed);
            continue;
        }
        uint w = ro;
        for (uint i = 0u; i < s.nrows; i++) {
            ulong r = rows[s.row_off + i];
            ulong m = MASK(r);
            uint left2 = LEFT(r) - (uint)((m >> b) & 1ul);
            if (left2 == 0u || left2 >= need2) continue;
            if ((uint)popcount(m & cu) <= left2) continue;
            rows_out[w++] = m | (ulong)left2;
        }
        reads += s.nrows;
        writes += nkeep;
        State2 c;
        c.cand = cu;
        c.x = x;
        c.row_off = ro;
        c.nrows = nkeep;
        c.perm_off = s.perm_off;
        c.nperm = s.nperm;
        c.need = need2;
        c.sub = s.sub;
        sout[k] = c;
    }
    res[gid].leaves = leaves;
    res[gid].children = children;
    res[gid].reads = reads;
    res[gid].writes = writes;
}
"#;

fn gpu2_solve(mtl: &Metal, subs: &[Sub], dual2: bool, chunk0: usize, arena_rows: usize) -> Result<GpuResult, String> {
    let (pso, most) = mtl.pipeline(KERNEL2, "expand2")?;
    let mut tg = 1usize;
    while tg * 2 <= most.min(1024) {
        tg *= 2;
    }
    let nrows0: usize = subs.iter().map(|s| s.rows.len()).sum();
    let nperms: usize = subs.iter().map(|s| s.perms.len()).sum();
    assert!(nrows0 < arena_rows / 2, "the row arena is too small for the subproblems");
    let chunk_max = chunk0.max(tg);
    let out_cap = chunk_max * 8;
    let b_rows = mtl.buffer(arena_rows * 8)?;
    let b_perms = mtl.buffer(nperms * 64)?;
    let b_in = mtl.buffer(chunk_max * std::mem::size_of::<State2>())?;
    let b_out = mtl.buffer(out_cap * std::mem::size_of::<State2>())?;
    let b_cnt = mtl.buffer(16)?;
    let b_res = mtl.buffer(chunk_max * 16)?;
    let (p_in, p_out, p_cnt, p_res) = (contents::<State2>(&b_in), contents::<State2>(&b_out), contents::<u32>(&b_cnt), contents::<u32>(&b_res));
    let mut leaves = vec![0u64; subs.len()];
    let mut nodes = vec![1u64; subs.len()]; // the root
    let (mut reads, mut writes) = (0u64, 0u64);
    let trace = env::var("TAILGPU_TRACE").is_ok();
    let mut stack: Vec<State2> = Vec::new();
    let mut top = 0usize; // top of the row arena
    unsafe {
        let pr = contents::<u64>(&b_rows);
        let pp = contents::<u8>(&b_perms);
        let mut poff = 0usize;
        for (i, s) in subs.iter().enumerate() {
            assert!(s.need >= 1, "a subproblem that needs no element");
            stack.push(State2 { cand: s.cand, x: s.t0, row_off: top as u32, nrows: s.rows.len() as u32, perm_off: poff as u32, nperm: s.perms.len() as u32, need: s.need, sub: i as u32 });
            for &(m, left) in s.rows.iter() {
                assert!(m & 0x3FFF == 0 && left < 32);
                *pr.add(top) = m | left as u64;
                top += 1;
            }
            for pm in s.perms.iter() {
                std::ptr::copy_nonoverlapping(pm.as_ptr(), pp.add(64 * poff), 64);
                poff += 1;
            }
        }
    }
    let mut r = GpuResult { leaves: Vec::new(), nodes: Vec::new(), hashes: None, dispatches: 0, gpu_s: 0.0, states: 0, max_stack: stack.len(), retries: 0 };
    // batches of states in the order they were made: (length of the stack before, top of the arena before)
    let mut batches: Vec<(usize, usize)> = Vec::new();
    let mut chunk = chunk_max;
    let mut max_top = top;
    loop {
        while let Some(&(base, top_before)) = batches.last() {
            if stack.len() <= base {
                top = top_before;
                batches.pop();
            } else {
                break;
            }
        }
        if stack.is_empty() {
            break;
        }
        // the newest states, at least one: no more than the arena counter can take without wrapping (every
        // child has at most nrows rows), and no more than a third of the free arena if every state kept two
        // children with all their rows
        let mut n = 0usize;
        let (mut worst, mut likely) = (0u64, 0u64);
        let budget = ((arena_rows - top) / 3) as u64;
        while n < chunk.min(stack.len()) {
            let st = &stack[stack.len() - 1 - n];
            let w = st.cand.count_ones() as u64 * st.nrows as u64;
            if n > 0 && (worst + w > (1u64 << 31) || likely + 2 * st.nrows as u64 > budget) {
                break;
            }
            worst += w;
            likely += 2 * st.nrows as u64;
            n += 1;
        }
        let base = stack.len() - n;
        unsafe {
            std::ptr::copy_nonoverlapping(stack.as_ptr().add(base), p_in, n);
            *p_cnt = 0;
            *p_cnt.add(1) = top as u32;
            *p_cnt.add(2) = 0;
        }
        let params = Params2 { n_in: n as u32, out_cap: out_cap as u32, row_cap: arena_rows as u32, dual2: dual2 as u32 };
        let gs = mtl.run(&pso, tg, n, &[&b_in, &b_out, &b_rows, &b_perms, &b_cnt, &b_res], as_bytes(&params), 6, &[(&b_rows, 7)])?;
        r.gpu_s += gs;
        r.dispatches += 1;
        let (produced, new_top, flag) = unsafe { (std::ptr::read_volatile(p_cnt) as usize, std::ptr::read_volatile(p_cnt.add(1)) as usize, std::ptr::read_volatile(p_cnt.add(2))) };
        if flag != 0 || produced > out_cap || new_top > arena_rows {
            // something did not fit: the same states again, fewer at a time
            if n == 1 {
                return Err(format!("one state does not fit: {} children, arena top {} of {} rows", produced, new_top, arena_rows));
            }
            chunk = (n / 2).max(1);
            r.retries += 1;
            continue;
        }
        let (mut rd, mut wr, mut lens, mut need_sum) = (0u64, 0u64, 0u64, 0u64);
        for i in 0..n {
            let s = stack[base + i].sub as usize;
            let (lv, ch) = unsafe { (*p_res.add(4 * i), *p_res.add(4 * i + 1)) };
            leaves[s] += lv as u64;
            nodes[s] += lv as u64 + ch as u64;
            unsafe {
                rd += *p_res.add(4 * i + 2) as u64;
                wr += *p_res.add(4 * i + 3) as u64;
            }
            lens += stack[base + i].nrows as u64;
            need_sum += stack[base + i].need as u64;
        }
        reads += rd;
        writes += wr;
        if trace {
            eprintln!("dispatch {:>5}: {:>8} states, mean need {:>5.2}, mean list {:>7.1}, {:>9} children, rows read {:>12} written {:>11}, {:>8.4} s on the GPU, {:>6.1} GB/s read+written, arena {:>5.0} MB",
                      r.dispatches, n, need_sum as f64 / n as f64, lens as f64 / n as f64, produced, rd, wr, gs, (rd + wr) as f64 * 8.0 / 1e9 / gs.max(1e-9), new_top as f64 * 8.0 / 1e6);
        }
        r.states += n as u64;
        stack.truncate(base);
        batches.push((base, top));
        unsafe {
            stack.extend_from_slice(std::slice::from_raw_parts(p_out, produced));
        }
        top = new_top;
        max_top = max_top.max(top);
        r.max_stack = r.max_stack.max(stack.len());
        if chunk < chunk_max {
            chunk = (chunk * 2).min(chunk_max);
        }
    }
    eprintln!("gpu2: the row arena reached {} of {} rows ({:.0} MB); rows read {} ({:.1} GB), written {} ({:.1} GB): {:.1} GB/s of GPU time",
              max_top, arena_rows, max_top as f64 * 8.0 / 1e6, reads, reads as f64 * 8.0 / 1e9, writes, writes as f64 * 8.0 / 1e9, (reads + writes) as f64 * 8.0 / 1e9 / r.gpu_s.max(1e-9));
    r.leaves = leaves;
    r.nodes = nodes;
    Ok(r)
}

// ---------------------------------------------------------------------------------------------------------
// the third version: two kernels a level, so that the threads of a dispatch do the same kind of work
//
// stage A, one thread a state: what each candidate forbids (one pass over the state's rows); every candidate
//   that passes the count test and the canonicity test becomes a task;
// stage B, one thread a task: the look-ahead (one pass, left at the first row that kills), the two-row bound
//   (one pass, where it can decide), then room for the child's rows and the rows (one pass).
// The host keeps the states by level (the number of elements still needed).  The row arena is one buffer with a
// region for each level; the lists of a batch of states are released as soon as the batch is expanded, because
// every child has its own list in the region of the next level.  A level is full when it has a chunk of states
// or when its region is half full.  The deepest full level is expanded first; when no level is full, the
// level with the most elements still needed, so that the levels below it fill up.

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Task {
    cu: u64,
    x: u64,
    row_off: u32,
    nrows: u32,
    perm_off: u32,
    nperm: u32,
    need2: u32,
    sub: u32,
    b: u32,
    pad: u32,
}

const KERNEL4: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct State2 { ulong cand; ulong x; uint row_off; uint nrows; uint perm_off; uint nperm; uint need; uint sub; };
struct Task { ulong cu; ulong x; uint row_off; uint nrows; uint perm_off; uint nperm; uint need2; uint sub; uint b; uint pad; };
struct ParamsA { uint n_in; uint task_cap; uint pad0; uint pad1; };
struct ParamsB { uint n_in; uint out_cap; uint row_cap; uint dual2; };
struct ResB { uint leaves; uint alive; uint reads; uint writes; };

#define MASK(r) ((r) & ~0x3FFFul)
#define LEFT(r) ((uint)((r) & 31ul))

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

// counters: [0] tasks written, [2] set when a task did not fit
kernel void stage_a(device const State2* sin [[buffer(0)]],
                    device Task* tasks [[buffer(1)]],
                    device const ulong* rows [[buffer(2)]],
                    device const uchar* perms [[buffer(3)]],
                    device atomic_uint* counters [[buffer(4)]],
                    constant ParamsA& p [[buffer(5)]],
                    uint gid [[thread_position_in_grid]])
{
    if (gid >= p.n_in) return;
    State2 s = sin[gid];
    const ulong cand = s.cand;
    const uint need2 = s.need - 1u;
    ulong forb[64];
    {
        ulong bits = cand;
        while (bits != 0ul) { uint b = (uint)ctz(bits); bits &= bits - 1ul; forb[b] = 0ul; }
    }
    if (need2 > 0u) {
        for (uint i = 0u; i < s.nrows; i++) {
            ulong r = rows[s.row_off + i];
            if (LEFT(r) == 1u) {
                ulong m = MASK(r);
                ulong bits = m & cand;
                while (bits != 0ul) { uint b = (uint)ctz(bits); bits &= bits - 1ul; forb[b] |= m; }
            }
        }
    }
    ulong bits = cand;
    while (bits != 0ul) {
        uint b = (uint)ctz(bits);
        bits &= bits - 1ul;
        ulong above = (b == 63u) ? 0ul : (~0ul << (b + 1u));
        ulong cu = cand & above & ~forb[b];
        if ((uint)popcount(cu) < need2) continue;
        const ulong x = s.x | (1ul << b);
        if (!canonical(perms, s.perm_off, s.nperm, x)) continue;
        uint k = atomic_fetch_add_explicit(&counters[0], 1u, memory_order_relaxed);
        if (k >= p.task_cap) { atomic_store_explicit(&counters[2], 1u, memory_order_relaxed); continue; }
        Task t;
        t.cu = cu; t.x = x; t.row_off = s.row_off; t.nrows = s.nrows; t.perm_off = s.perm_off; t.nperm = s.nperm;
        t.need2 = need2; t.sub = s.sub; t.b = b; t.pad = 0u;
        tasks[k] = t;
    }
}

// counters: [0] states written, [1] top of the region that takes the children's lists, [2] set when something
// did not fit
kernel void stage_b(device const Task* tasks [[buffer(0)]],
                    device State2* sout [[buffer(1)]],
                    device const ulong* rows [[buffer(2)]],
                    device const uchar* perms [[buffer(3)]],
                    device atomic_uint* counters [[buffer(4)]],
                    device ResB* res [[buffer(5)]],
                    constant ParamsB& p [[buffer(6)]],
                    device ulong* rows_out [[buffer(7)]],
                    uint gid [[thread_position_in_grid]])
{
    if (gid >= p.n_in) return;
    Task t = tasks[gid];
    const uint need2 = t.need2, b = t.b;
    const ulong cu = t.cu;
    ResB o;
    o.leaves = 0u; o.alive = 0u; o.reads = 0u; o.writes = 0u;
    if (need2 == 0u) {
        // the child of a root that needed one element: a set
        o.leaves = 1u;
        res[gid] = o;
        return;
    }
    const uint cnt = (uint)popcount(cu);
    bool dead = false;
    uint g1 = 0u, nkeep = 0u;
    ulong m1 = 0ul;
    uint i = 0u;
    for (; i < t.nrows; i++) {
        ulong r = rows[t.row_off + i];
        ulong m = MASK(r);
        uint left2 = LEFT(r) - (uint)((m >> b) & 1ul);
        if (left2 == 0u || left2 >= need2) continue;
        uint inc = (uint)popcount(m & cu);
        if (inc <= left2) continue;
        if (need2 > cnt - inc + left2) { dead = true; break; }
        nkeep++;
        if (inc - left2 > g1) { g1 = inc - left2; m1 = m; }
    }
    o.reads = i;
    if (dead) { res[gid] = o; return; }
    uint slack = cnt - need2;
    if (p.dual2 != 0u && 2u * g1 > slack) {
        ulong fr = cu & ~m1;
        uint g2 = 0u;
        for (uint j = 0u; j < t.nrows; j++) {
            ulong r = rows[t.row_off + j];
            ulong m = MASK(r);
            uint left2 = LEFT(r) - (uint)((m >> b) & 1ul);
            if (left2 == 0u || left2 >= need2) continue;
            if ((uint)popcount(m & cu) <= left2) continue;
            uint f = (uint)popcount(m & fr);
            if (f > left2 && f - left2 > g2) g2 = f - left2;
        }
        o.reads += t.nrows;
        if (g1 + g2 > slack) { res[gid] = o; return; }
    }
    o.alive = 1u;
    if (need2 == 1u) {
        if (t.nperm == 0u) {
            o.leaves = cnt;
        } else {
            ulong last = cu;
            while (last != 0ul) {
                uint e = (uint)ctz(last);
                last &= last - 1ul;
                if (canonical(perms, t.perm_off, t.nperm, t.x | (1ul << e))) o.leaves++;
            }
        }
        res[gid] = o;
        return;
    }
    uint ro = atomic_fetch_add_explicit(&counters[1], nkeep, memory_order_relaxed);
    uint k = atomic_fetch_add_explicit(&counters[0], 1u, memory_order_relaxed);
    if (ro + nkeep > p.row_cap || k >= p.out_cap) {
        atomic_store_explicit(&counters[2], 1u, memory_order_relaxed);
        res[gid] = o;
        return;
    }
    uint w = ro;
    for (uint j = 0u; j < t.nrows; j++) {
        ulong r = rows[t.row_off + j];
        ulong m = MASK(r);
        uint left2 = LEFT(r) - (uint)((m >> b) & 1ul);
        if (left2 == 0u || left2 >= need2) continue;
        if ((uint)popcount(m & cu) <= left2) continue;
        rows_out[w++] = m | (ulong)left2;
    }
    o.reads += t.nrows;
    o.writes = nkeep;
    State2 c;
    c.cand = cu; c.x = t.x; c.row_off = ro; c.nrows = nkeep; c.perm_off = t.perm_off; c.nperm = t.nperm; c.need = need2; c.sub = t.sub;
    sout[k] = c;
    res[gid] = o;
}
"#;

fn gpu4_solve(mtl: &Metal, subs: &[Sub], dual2: bool, chunk0: usize, arena_rows: usize) -> Result<GpuResult, String> {
    let (pso_a, most_a) = mtl.pipeline(KERNEL4, "stage_a")?;
    let (pso_b, most_b) = mtl.pipeline(KERNEL4, "stage_b")?;
    let tg = most_a.min(most_b).min(1024);
    const L: usize = 24;
    let max_need = subs.iter().map(|s| s.need as usize).max().unwrap_or(1);
    assert!(max_need < L);
    // the regions of the arena: one for each level 2..=max_need (a state that needs one element has no list)
    let region = arena_rows / max_need.max(2);
    let start = |d: usize| (d - 1) * region; // level d: [start(d), start(d) + region)
    let nperms: usize = subs.iter().map(|s| s.perms.len()).sum();
    let chunk_max = chunk0.max(tg);
    let task_cap = chunk_max * 8;
    let out_cap = task_cap;
    let b_rows = mtl.buffer(arena_rows * 8)?;
    let b_perms = mtl.buffer(nperms * 64)?;
    let b_in = mtl.buffer(chunk_max * std::mem::size_of::<State2>())?;
    let b_tasks = mtl.buffer(task_cap * std::mem::size_of::<Task>())?;
    let b_out = mtl.buffer(out_cap * std::mem::size_of::<State2>())?;
    let b_cnt = mtl.buffer(16)?;
    let b_res = mtl.buffer(task_cap * 16)?;
    let (p_in, p_tasks, p_out, p_cnt, p_res) = (contents::<State2>(&b_in), contents::<Task>(&b_tasks), contents::<State2>(&b_out), contents::<u32>(&b_cnt), contents::<u32>(&b_res));
    let mut top: Vec<usize> = (0..L).map(|d| if d >= 1 { start(d.min(max_need)) } else { 0 }).collect();
    let mut stack: Vec<Vec<State2>> = (0..L).map(|_| Vec::new()).collect();
    // per level, batches of states in the order they were made: (length of the stack before, top of the region before)
    let mut batches: Vec<Vec<(usize, usize)>> = (0..L).map(|_| Vec::new()).collect();
    let mut leaves = vec![0u64; subs.len()];
    let mut nodes = vec![1u64; subs.len()]; // the root
    let (mut reads_a, mut reads_b, mut writes) = (0u64, 0u64, 0u64);
    let (mut gs_a, mut gs_b, mut ntasks) = (0f64, 0f64, 0u64);
    let trace = env::var("TAILGPU_TRACE").is_ok();
    let mut by_level = [(0u64, 0u64, 0u64, 0u64, 0f64, 0f64, 0u64, 0u64); L]; // dispatches, states, tasks, children, A s, B s, rows read, rows written
    let mut host_s = [0f64; 3]; // copy in, tally, push
    let mut t_host;
    unsafe {
        let pr = contents::<u64>(&b_rows);
        let pp = contents::<u8>(&b_perms);
        let mut poff = 0usize;
        for (i, s) in subs.iter().enumerate() {
            let d = s.need as usize;
            assert!(d >= 1, "a subproblem that needs no element");
            assert!(top[d] + s.rows.len() <= start(d) + region / 2, "the arena is too small for the subproblems");
            stack[d].push(State2 { cand: s.cand, x: s.t0, row_off: top[d] as u32, nrows: s.rows.len() as u32, perm_off: poff as u32, nperm: s.perms.len() as u32, need: s.need, sub: i as u32 });
            for &(m, left) in s.rows.iter() {
                assert!(m & 0x3FFF == 0 && left < 32);
                *pr.add(top[d]) = m | left as u64;
                top[d] += 1;
            }
            for pm in s.perms.iter() {
                std::ptr::copy_nonoverlapping(pm.as_ptr(), pp.add(64 * poff), 64);
                poff += 1;
            }
        }
    }
    let mut r = GpuResult { leaves: Vec::new(), nodes: Vec::new(), hashes: None, dispatches: 0, gpu_s: 0.0, states: 0, max_stack: 0, retries: 0 };
    let mut limit = [chunk_max; L];
    let mut max_rows = 0usize;
    loop {
        // the deepest full level; without one, the level with the most elements still needed
        let full = |l: usize| !stack[l].is_empty() && (stack[l].len() >= chunk_max || (l >= 2 && l <= max_need && top[l] - start(l) >= region / 2));
        let d = match (1..L).find(|&l| full(l)) {
            Some(l) => l,
            None => match (1..L).rev().find(|&l| !stack[l].is_empty()) {
                Some(l) => l,
                None => break,
            },
        };
        // the newest states of the level: within the wrap guard of the arena counter, and with room for two
        // children a state with all their rows in half of what is free in the region of the next level
        let free = if d >= 3 { start(d - 1) + region - top[d - 1] } else { usize::MAX };
        let mut n = 0usize;
        let (mut worst, mut likely) = (0u64, 0u64);
        while n < limit[d].min(stack[d].len()) {
            let st = &stack[d][stack[d].len() - 1 - n];
            let w = st.cand.count_ones() as u64 * st.nrows as u64;
            if n > 0 && (worst + w > (1u64 << 31) || likely + 2 * st.nrows as u64 > (free / 2) as u64) {
                break;
            }
            worst += w;
            likely += 2 * st.nrows as u64;
            n += 1;
        }
        let base = stack[d].len() - n;
        // stage A
        t_host = Instant::now();
        unsafe {
            std::ptr::copy_nonoverlapping(stack[d].as_ptr().add(base), p_in, n);
            *p_cnt = 0;
            *p_cnt.add(2) = 0;
        }
        host_s[0] += t_host.elapsed().as_secs_f64();
        let pa = [n as u32, task_cap as u32, 0u32, 0u32];
        let ga = mtl.run(&pso_a, tg, n, &[&b_in, &b_tasks, &b_rows, &b_perms, &b_cnt], as_bytes(&pa), 5, &[])?;
        r.dispatches += 1;
        let (nt, flag_a) = unsafe { (std::ptr::read_volatile(p_cnt) as usize, std::ptr::read_volatile(p_cnt.add(2))) };
        let mut fits = flag_a == 0 && nt <= task_cap;
        let (mut produced, mut new_top, mut gb) = (0usize, 0usize, 0f64);
        if fits && nt > 0 {
            // stage B
            let out_top = if d >= 3 { top[d - 1] } else { 0 };
            let row_cap = if d >= 3 { start(d - 1) + region } else { 0 };
            unsafe {
                *p_cnt = 0;
                *p_cnt.add(1) = out_top as u32;
                *p_cnt.add(2) = 0;
            }
            let pb = Params2 { n_in: nt as u32, out_cap: out_cap as u32, row_cap: row_cap as u32, dual2: dual2 as u32 };
            gb = mtl.run(&pso_b, tg, nt, &[&b_tasks, &b_out, &b_rows, &b_perms, &b_cnt, &b_res], as_bytes(&pb), 6, &[(&b_rows, 7)])?;
            r.dispatches += 1;
            let flag_b = unsafe { std::ptr::read_volatile(p_cnt.add(2)) };
            produced = unsafe { std::ptr::read_volatile(p_cnt) as usize };
            new_top = unsafe { std::ptr::read_volatile(p_cnt.add(1)) as usize };
            fits = flag_b == 0 && produced <= out_cap && (d < 3 || new_top <= row_cap);
        }
        r.gpu_s += ga + gb;
        if !fits {
            if n == 1 {
                return Err(format!("one state of level {} does not fit: {} tasks, {} children, region top {} of {}", d, nt, produced, new_top, start(d.max(3) - 1) + region));
            }
            limit[d] = (n / 2).max(1);
            r.retries += 1;
            continue;
        }
        gs_a += ga;
        gs_b += gb;
        ntasks += nt as u64;
        t_host = Instant::now();
        let (mut ra, mut rb, mut wr) = (0u64, 0u64, 0u64);
        for i in 0..n {
            if stack[d][base + i].need > 1 {
                ra += stack[d][base + i].nrows as u64;
            }
        }
        for i in 0..nt {
            let (sub, lv, alive) = unsafe { ((*p_tasks.add(i)).sub as usize, *p_res.add(4 * i), *p_res.add(4 * i + 1)) };
            leaves[sub] += lv as u64;
            nodes[sub] += lv as u64 + alive as u64;
            unsafe {
                rb += *p_res.add(4 * i + 2) as u64;
                wr += *p_res.add(4 * i + 3) as u64;
            }
        }
        reads_a += ra;
        reads_b += rb;
        writes += wr;
        r.states += n as u64;
        host_s[1] += t_host.elapsed().as_secs_f64();
        {
            let e = &mut by_level[d];
            e.0 += 1;
            e.1 += n as u64;
            e.2 += nt as u64;
            e.3 += produced as u64;
            e.4 += ga;
            e.5 += gb;
            e.6 += ra + rb;
            e.7 += wr;
        }
        t_host = Instant::now();
        // the states are expanded: the lists of a batch are free once every state of the batch is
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
            top[d] = start(d.min(max_need)); // also the lists of the roots of this level
        }
        if produced > 0 {
            batches[d - 1].push((stack[d - 1].len(), top[d - 1]));
            unsafe {
                stack[d - 1].extend_from_slice(std::slice::from_raw_parts(p_out, produced));
            }
            top[d - 1] = new_top;
        }
        host_s[2] += t_host.elapsed().as_secs_f64();
        let pending: usize = stack.iter().map(|v| v.len()).sum();
        let rows_now: usize = (2..=max_need).map(|l| top[l] - start(l)).sum();
        max_rows = max_rows.max(rows_now);
        r.max_stack = r.max_stack.max(pending);
        if trace && env::var("TAILGPU_TRACE").as_deref() == Ok("2") {
            eprintln!("level {:>2}: {:>8} states, {:>9} tasks, {:>9} children | A: {:>11} rows read, {:>7.4} s, {:>6.1} GB/s | B: {:>12} read {:>11} written, {:>7.4} s, {:>6.1} GB/s | pending {:>8}, lists {:>6.0} MB",
                      d, n, nt, produced, ra, ga, ra as f64 * 8.0 / 1e9 / ga.max(1e-9), rb, wr, gb, (rb + wr) as f64 * 8.0 / 1e9 / gb.max(1e-9), pending, rows_now as f64 * 8.0 / 1e6);
        }
        if limit[d] < chunk_max {
            limit[d] = (limit[d] * 2).min(chunk_max);
        }
    }
    if trace {
        eprintln!("need: rounds | states | tasks | children | stage A s | stage B s | rows read | rows written");
        for l in (1..L).rev() {
            let e = by_level[l];
            if e.0 > 0 {
                eprintln!("  {:>2}: {:>5} | {:>9} | {:>9} | {:>9} | {:>7.3} | {:>7.3} | {:>12} | {:>11}", l, e.0, e.1, e.2, e.3, e.4, e.5, e.6, e.7);
            }
        }
        eprintln!("host seconds: states to the GPU {:.3}, tally of the results {:.3}, children to the stacks {:.3}", host_s[0], host_s[1], host_s[2]);
    }
    eprintln!("gpu4: lists held at most {} rows ({:.0} MB; a region has {} rows); {} tasks; stage A read {} rows in {:.3} s ({:.1} GB/s), stage B read {} and wrote {} rows in {:.3} s ({:.1} GB/s)",
              max_rows, max_rows as f64 * 8.0 / 1e6, region, ntasks, reads_a, gs_a, reads_a as f64 * 8.0 / 1e9 / gs_a.max(1e-9), reads_b, writes, gs_b, (reads_b + writes) as f64 * 8.0 / 1e9 / gs_b.max(1e-9));
    r.leaves = leaves;
    r.nodes = nodes;
    Ok(r)
}

// ---------------------------------------------------------------------------------------------------------
// the fifth version: one SIMD group (32 lanes) for each state.  The lanes go over the rows of the state's list,
// 32 consecutive rows at a time, so that a read is coalesced and every row is read once for all the children of
// the state.  Lane l keeps what belongs to the candidates b = l and b = l + 32: what b forbids, its candidates
// cu, their count, and the sums of the look-ahead.  For each block of 32 rows the group loops over the children
// still alive (a uniform loop) and reduces over the lanes (any, sum, max).
//   pass 1: what each candidate forbids (only the rows with one place left);
//   pass 2: the look-ahead, ended when every child is dead;
//   pass 3: the two-row bound, for the children where it can decide;
//   pass 4: for each child that survives, its rows, written in place by a prefix sum over the lanes.
// A state that needs one or two elements reads its rows at most once (pass 1) and writes nothing.

const KERNEL5: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct State2 { ulong cand; ulong x; uint row_off; uint nrows; uint perm_off; uint nperm; uint need; uint sub; };
struct P5 { uint n_in; uint out_cap; uint row_cap; uint dual2; };
struct Res5 { uint leaves; uint children; uint reads; uint writes; uint hlo; uint hhi; };

#define MASK(r) ((r) & ~0x3FFFul)
#define LEFT(r) ((uint)((r) & 31ul))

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

// the check value of the set whose rank-one part is x (admis: FNV-1a over the 22 matrices in order)
static inline ulong leaf_hash(ulong h, ulong x, device const ushort* table)
{
    ulong bits = x;
    while (bits != 0ul) { uint e = (uint)ctz(bits); bits &= bits - 1ul; h = (h ^ (ulong)table[e]) * 0x100000001b3ul; }
    return h;
}

// the sum over the lanes, in lane 0
static inline ulong sum64(ulong v)
{
    for (ushort d = 16; d > 0; d >>= 1) {
        uint2 u = as_type<uint2>(v);
        uint2 o;
        o.x = simd_shuffle_down(u.x, d);
        o.y = simd_shuffle_down(u.y, d);
        v += as_type<ulong>(o);
    }
    return v;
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

kernel void expand5(device const State2* sin [[buffer(0)]],
                    device State2* sout [[buffer(1)]],
                    device const ulong* rows [[buffer(2)]],
                    device const uchar* perms [[buffer(3)]],
                    device atomic_uint* counters [[buffer(4)]],
                    device Res5* res [[buffer(5)]],
                    constant P5& p [[buffer(6)]],
                    device ulong* rows_out [[buffer(7)]],
                    device const ulong* hpre [[buffer(8)]],
                    device const ushort* table [[buffer(9)]],
                    uint gid [[thread_position_in_grid]],
                    uint lane [[thread_index_in_simdgroup]])
{
    const uint sidx = gid >> 5;
    if (sidx >= p.n_in) return;
    const State2 s = sin[sidx];
    const ulong cand = s.cand;
    const uint need2 = s.need - 1u;
    const uint nrows = s.nrows;
    device const ulong* L = rows + s.row_off;
    uint reads = 0u;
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
        reads += nrows;
    }
    const uint b0 = lane, b1 = lane + 32u;
    const bool has0 = ((cand >> b0) & 1ul) != 0ul;
    const bool has1 = ((cand >> b1) & 1ul) != 0ul;
    const ulong cu0 = cand & (~0ul << (b0 + 1u)) & ~forb0;
    const ulong cu1 = (b1 == 63u) ? 0ul : (cand & (~0ul << (b1 + 1u)) & ~forb1);
    const uint cnt0 = (uint)popcount(cu0), cnt1 = (uint)popcount(cu1);
    const bool ok0 = has0 && cnt0 >= need2 && canonical(perms, s.perm_off, s.nperm, s.x | (1ul << b0));
    const bool ok1 = has1 && cnt1 >= need2 && canonical(perms, s.perm_off, s.nperm, s.x | (1ul << b1));
    Res5 o;
    if (need2 <= 1u) {
        // the children need at most one element: their sets are counted here, with their check value
        const ulong h0 = hpre[s.sub];
        uint lv = 0u, ch = 0u;
        ulong hs = 0ul;
        if (need2 == 0u) {
            if (ok0) { lv++; hs += leaf_hash(h0, s.x | (1ul << b0), table); }
            if (ok1) { lv++; hs += leaf_hash(h0, s.x | (1ul << b1), table); }
        } else {
            for (uint slot = 0u; slot < 2u; slot++) {
                const bool ok = (slot == 0u) ? ok0 : ok1;
                if (!ok) continue;
                const ulong cu = (slot == 0u) ? cu0 : cu1;
                const ulong x = s.x | (1ul << ((slot == 0u) ? b0 : b1));
                ch++;
                ulong last = cu;
                while (last != 0ul) {
                    const uint e = (uint)ctz(last);
                    last &= last - 1ul;
                    const ulong y = x | (1ul << e);
                    if (s.nperm == 0u || canonical(perms, s.perm_off, s.nperm, y)) {
                        lv++;
                        hs += leaf_hash(h0, y, table);
                    }
                }
            }
        }
        o.leaves = simd_sum(lv);
        o.children = simd_sum(ch);
        o.reads = reads;
        o.writes = 0u;
        const ulong ht = sum64(hs);
        o.hlo = (uint)ht;
        o.hhi = (uint)(ht >> 32);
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
        reads += min(32u, nrows - i);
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
            reads += nrows;
            dead |= ballot2(d0 && g10 + g20 > cnt0 - need2, d1 && g11 + g21 > cnt1 - need2, lane);
        }
    }
    // pass 4: room for each child that survives, then its rows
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
        // the rows of every child, block by block: each row is read once for all the children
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
        reads += nrows;
        ulong tm = alive;
        while (tm != 0ul) {
            const uint t = (uint)ctz(tm);
            tm &= tm - 1ul;
            const bool hi = t >= 32u;
            const uint src = t & 31u;
            const ulong cu = bc64(hi ? cu1 : cu0, src);
            if (lane == src) {
                State2 c;
                c.cand = cu;
                c.x = s.x | (1ul << t);
                c.row_off = hi ? ro1 : ro0;
                c.nrows = hi ? nk1 : nk0;
                c.perm_off = s.perm_off;
                c.nperm = s.nperm;
                c.need = need2;
                c.sub = s.sub;
                sout[hi ? kx1 : kx0] = c;
            }
        }
    }
    o.leaves = 0u;
    o.children = (uint)popcount(alive);
    o.reads = reads;
    o.writes = simd_sum((a0 ? nk0 : 0u) + (a1 ? nk1 : 0u));
    o.hlo = 0u;
    o.hhi = 0u;
    if (lane == 0u) res[sidx] = o;
}
"#;

fn gpu5_solve(mtl: &Metal, subs: &[Sub], dual2: bool, chunk0: usize, arena_rows: usize) -> Result<GpuResult, String> {
    // TAILGPU_LIKELY: rows of the children a node is expected to need, in units of its own rows (default 2)
    let likely_f: f64 = env::var("TAILGPU_LIKELY").ok().and_then(|v| v.parse().ok()).unwrap_or(2.0);
    // TAILGPU_ROOTS: the part of a region the roots of a level may fill (default 1/2)
    let roots_f: f64 = env::var("TAILGPU_ROOTS").ok().and_then(|v| v.parse().ok()).unwrap_or(0.5);
    let (pso, most) = mtl.pipeline(KERNEL5, "expand5")?;
    let tg = (most.min(256) / 32 * 32).max(32);
    const L: usize = 24;
    let max_need = subs.iter().map(|s| s.need as usize).max().unwrap_or(1);
    assert!(max_need < L);
    let region = arena_rows / max_need.max(2);
    let start = |d: usize| (d - 1) * region; // level d: [start(d), start(d) + region)
    let nperms: usize = subs.iter().map(|s| s.perms.len()).sum();
    let chunk_max = chunk0.max(1);
    let out_cap = chunk_max * 8;
    let b_rows = mtl.buffer(arena_rows * 8)?;
    let b_perms = mtl.buffer(nperms * 64)?;
    let b_in = mtl.buffer(chunk_max * std::mem::size_of::<State2>())?;
    let b_out = mtl.buffer(out_cap * std::mem::size_of::<State2>())?;
    let b_cnt = mtl.buffer(16)?;
    let b_res = mtl.buffer(chunk_max * 24)?;
    let b_hpre = mtl.buffer(subs.len() * 8)?;
    let b_table = mtl.buffer(128)?;
    unsafe {
        let ph = contents::<u64>(&b_hpre);
        for (i, s) in subs.iter().enumerate() {
            *ph.add(i) = s.hpre;
        }
        let t0 = subs.first().map(|s| s.table).unwrap_or([0u16; 64]);
        assert!(subs.iter().all(|s| s.table == t0), "the subproblems have different tables of matrices");
        std::ptr::copy_nonoverlapping(t0.as_ptr(), contents::<u16>(&b_table), 64);
    }
    let (p_in, p_out, p_cnt, p_res) = (contents::<State2>(&b_in), contents::<State2>(&b_out), contents::<u32>(&b_cnt), contents::<u32>(&b_res));
    let mut top: Vec<usize> = (0..L).map(|d| if d >= 1 { start(d.min(max_need)) } else { 0 }).collect();
    let mut stack: Vec<Vec<State2>> = (0..L).map(|_| Vec::new()).collect();
    let mut batches: Vec<Vec<(usize, usize)>> = (0..L).map(|_| Vec::new()).collect();
    let mut leaves = vec![0u64; subs.len()];
    let mut nodes = vec![1u64; subs.len()]; // the root
    let mut hashes = vec![0u64; subs.len()];
    let (mut reads, mut writes) = (0u64, 0u64);
    let trace = env::var("TAILGPU_TRACE").is_ok();
    let mut by_level = [(0u64, 0u64, 0u64, 0f64, 0u64, 0u64); L]; // rounds, states, children, GPU s, rows read, rows written
    unsafe {
        let pr = contents::<u64>(&b_rows);
        let pp = contents::<u8>(&b_perms);
        let mut poff = 0usize;
        for (i, s) in subs.iter().enumerate() {
            let d = s.need as usize;
            assert!(d >= 1, "a subproblem that needs no element");
            assert!(top[d] + s.rows.len() <= start(d.min(max_need)) + (region as f64 * roots_f) as usize, "the arena is too small for the subproblems");
            stack[d].push(State2 { cand: s.cand, x: s.t0, row_off: top[d] as u32, nrows: s.rows.len() as u32, perm_off: poff as u32, nperm: s.perms.len() as u32, need: s.need, sub: i as u32 });
            for &(m, left) in s.rows.iter() {
                assert!(m & 0x3FFF == 0 && left < 32);
                *pr.add(top[d]) = m | left as u64;
                top[d] += 1;
            }
            for pm in s.perms.iter() {
                std::ptr::copy_nonoverlapping(pm.as_ptr(), pp.add(64 * poff), 64);
                poff += 1;
            }
        }
    }
    let mut r = GpuResult { leaves: Vec::new(), nodes: Vec::new(), hashes: None, dispatches: 0, gpu_s: 0.0, states: 0, max_stack: 0, retries: 0 };
    let mut limit = [chunk_max; L];
    let mut max_rows = 0usize;
    loop {
        let full = |l: usize| !stack[l].is_empty() && (stack[l].len() >= chunk_max || (l >= 2 && l <= max_need && top[l] - start(l) >= region / 2));
        let d = match (1..L).find(|&l| full(l)) {
            Some(l) => l,
            None => match (1..L).rev().find(|&l| !stack[l].is_empty()) {
                Some(l) => l,
                None => break,
            },
        };
        let free = if d >= 3 { start(d - 1) + region - top[d - 1] } else { usize::MAX };
        let mut n = 0usize;
        let (mut worst, mut likely) = (0u64, 0u64);
        while n < limit[d].min(stack[d].len()) {
            let st = &stack[d][stack[d].len() - 1 - n];
            let w = st.cand.count_ones() as u64 * st.nrows as u64;
            let lk = (likely_f * st.nrows as f64) as u64;
            if n > 0 && (worst + w > (1u64 << 31) || likely + lk > (free / 2) as u64) {
                break;
            }
            worst += w;
            likely += lk;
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
        }
        let params = Params2 { n_in: n as u32, out_cap: out_cap as u32, row_cap: row_cap as u32, dual2: dual2 as u32 };
        let gs = mtl.run(&pso, tg, n * 32, &[&b_in, &b_out, &b_rows, &b_perms, &b_cnt, &b_res], as_bytes(&params), 6, &[(&b_rows, 7), (&b_hpre, 8), (&b_table, 9)])?;
        r.gpu_s += gs;
        r.dispatches += 1;
        let (produced, new_top, flag) = unsafe { (std::ptr::read_volatile(p_cnt) as usize, std::ptr::read_volatile(p_cnt.add(1)) as usize, std::ptr::read_volatile(p_cnt.add(2))) };
        if flag != 0 || produced > out_cap || (d >= 3 && new_top > row_cap) {
            if n == 1 {
                return Err(format!("one state of level {} does not fit: {} children, region top {} of {}", d, produced, new_top, row_cap));
            }
            limit[d] = (n / 2).max(1);
            r.retries += 1;
            continue;
        }
        let (mut rd, mut wr, mut ch) = (0u64, 0u64, 0u64);
        for i in 0..n {
            let sub = stack[d][base + i].sub as usize;
            let (lv, c, a, b) = unsafe { (*p_res.add(6 * i), *p_res.add(6 * i + 1), *p_res.add(6 * i + 2), *p_res.add(6 * i + 3)) };
            let h = unsafe { *p_res.add(6 * i + 4) as u64 | (*p_res.add(6 * i + 5) as u64) << 32 };
            leaves[sub] += lv as u64;
            nodes[sub] += lv as u64 + c as u64;
            hashes[sub] = hashes[sub].wrapping_add(h);
            rd += a as u64;
            wr += b as u64;
            ch += c as u64;
        }
        reads += rd;
        writes += wr;
        r.states += n as u64;
        {
            let e = &mut by_level[d];
            e.0 += 1;
            e.1 += n as u64;
            e.2 += ch;
            e.3 += gs;
            e.4 += rd;
            e.5 += wr;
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
        let pending: usize = stack.iter().map(|v| v.len()).sum();
        let rows_now: usize = (2..=max_need).map(|l| top[l] - start(l)).sum();
        max_rows = max_rows.max(rows_now);
        r.max_stack = r.max_stack.max(pending);
        if limit[d] < chunk_max {
            limit[d] = (limit[d] * 2).min(chunk_max);
        }
    }
    if trace {
        eprintln!("need: rounds | states | children | GPU s | rows read | rows written");
        for l in (1..L).rev() {
            let e = by_level[l];
            if e.0 > 0 {
                eprintln!("  {:>2}: {:>5} | {:>9} | {:>9} | {:>7.3} | {:>12} | {:>11}", l, e.0, e.1, e.2, e.3, e.4, e.5);
            }
        }
    }
    eprintln!("gpu5: lists held at most {} rows ({:.0} MB; a region has {} rows); rows read {} and written {}: {:.1} GB/s of GPU time",
              max_rows, max_rows as f64 * 8.0 / 1e6, region, reads, writes, (reads + writes) as f64 * 8.0 / 1e9 / r.gpu_s.max(1e-9));
    r.leaves = leaves;
    r.nodes = nodes;
    r.hashes = Some(hashes);
    Ok(r)
}

fn as_bytes<T>(v: &T) -> &[u8] {
    unsafe { std::slice::from_raw_parts(v as *const T as *const u8, std::mem::size_of::<T>()) }
}

struct GpuResult {
    leaves: Vec<u64>,
    nodes: Vec<u64>,
    hashes: Option<Vec<u64>>, // the check values of the sets, where the version computes them
    dispatches: u64,
    gpu_s: f64,
    states: u64,
    max_stack: usize,
    retries: u64,
}

fn gpu_solve(mtl: &Metal, subs: &[Sub], dual2: bool, chunk0: usize) -> Result<GpuResult, String> {
    let (pso, most) = mtl.pipeline(KERNEL, "expand")?;
    let mut tg = 1usize;
    while tg * 2 <= most.min(1024) {
        tg *= 2;
    }
    // the subproblems and their rows
    let nrows: usize = subs.iter().map(|s| s.rows.len()).sum();
    let nperms: usize = subs.iter().map(|s| s.perms.len()).sum();
    let b_subs = mtl.buffer(subs.len() * std::mem::size_of::<GSub>())?;
    let b_rows = mtl.buffer(nrows * std::mem::size_of::<GRow>())?;
    let b_perms = mtl.buffer(nperms * 64)?;
    unsafe {
        let ps = contents::<GSub>(&b_subs);
        let pr = contents::<GRow>(&b_rows);
        let pp = contents::<u8>(&b_perms);
        let (mut off, mut poff) = (0usize, 0usize);
        for (i, s) in subs.iter().enumerate() {
            *ps.add(i) = GSub { row_off: off as u32, nrows: s.rows.len() as u32, perm_off: poff as u32, nperm: s.perms.len() as u32, t0: s.t0 };
            for &(m, left) in s.rows.iter() {
                *pr.add(off) = GRow { m, left: left as u32, pad: 0 };
                off += 1;
            }
            for pm in s.perms.iter() {
                std::ptr::copy_nonoverlapping(pm.as_ptr(), pp.add(64 * poff), 64);
                poff += 1;
            }
        }
    }
    let chunk_max = chunk0.max(tg);
    let out_cap = chunk_max * 16;
    let b_in = mtl.buffer(chunk_max * std::mem::size_of::<State>())?;
    let b_out = mtl.buffer(out_cap * std::mem::size_of::<State>())?;
    let b_cnt = mtl.buffer(16)?;
    let b_res = mtl.buffer(chunk_max * 8)?;
    let (p_in, p_out, p_cnt, p_res) = (contents::<State>(&b_in), contents::<State>(&b_out), contents::<u32>(&b_cnt), contents::<u32>(&b_res));
    let mut leaves = vec![0u64; subs.len()];
    let mut nodes = vec![1u64; subs.len()]; // the root
    let mut stack: Vec<State> = Vec::new();
    for (i, s) in subs.iter().enumerate() {
        assert!(s.need >= 1, "a subproblem that needs no element");
        {
            stack.push(State { t: 0, cand: s.cand, sub: i as u32, need: s.need });
        }
    }
    let mut r = GpuResult { leaves: Vec::new(), nodes: Vec::new(), hashes: None, dispatches: 0, gpu_s: 0.0, states: 0, max_stack: stack.len(), retries: 0 };
    let mut chunk = chunk_max;
    while !stack.is_empty() {
        let n = chunk.min(stack.len());
        let base = stack.len() - n;
        unsafe {
            std::ptr::copy_nonoverlapping(stack.as_ptr().add(base), p_in, n);
            *p_cnt = 0;
        }
        let params = Params { n_in: n as u32, out_cap: out_cap as u32, dual2: dual2 as u32, pad: 0 };
        r.gpu_s += mtl.run(&pso, tg, n, &[&b_subs, &b_rows, &b_in, &b_out, &b_cnt, &b_res], as_bytes(&params), 6, &[(&b_perms, 7)])?;
        r.dispatches += 1;
        let produced = unsafe { std::ptr::read_volatile(p_cnt) } as usize;
        if produced > out_cap {
            // the children did not fit: the same states again, fewer at a time
            assert!(chunk > 1, "one state has more children than the output buffer holds");
            chunk = (chunk / 2).max(1);
            r.retries += 1;
            continue;
        }
        for i in 0..n {
            let s = stack[base + i].sub as usize;
            let (lv, ch) = unsafe { (*p_res.add(2 * i), *p_res.add(2 * i + 1)) };
            leaves[s] += lv as u64;
            nodes[s] += lv as u64 + ch as u64;
        }
        r.states += n as u64;
        stack.truncate(base);
        unsafe {
            stack.extend_from_slice(std::slice::from_raw_parts(p_out, produced));
        }
        r.max_stack = r.max_stack.max(stack.len());
        if chunk < chunk_max {
            chunk = (chunk * 2).min(chunk_max);
        }
    }
    r.leaves = leaves;
    r.nodes = nodes;
    Ok(r)
}

const SELFTEST: &str = r#"
#include <metal_stdlib>
using namespace metal;
kernel void st(device ulong* out [[buffer(0)]], device atomic_uint* counter [[buffer(1)]], constant uint& n [[buffer(2)]], uint gid [[thread_position_in_grid]])
{
    if (gid >= n) return;
    ulong x = 0x8000000000000001ul * (ulong)(gid + 1u);
    ulong a[64];
    for (uint i = 0u; i < 64u; i++) a[i] = x >> i;
    ulong acc = 0ul;
    for (uint i = 0u; i < 64u; i++) acc += (ulong)popcount(a[i]) + (ulong)ctz(a[i] | (1ul << 63));
    out[gid] = acc;
    atomic_fetch_add_explicit(counter, 1u, memory_order_relaxed);
}
"#;

// how fast the GPU reads rows: every thread reads its own list of `len` rows `passes` times and adds up what the
// look-ahead computes for a row (two shifts, a population count, compares); or only the population count
const STREAM: &str = r#"
#include <metal_stdlib>
using namespace metal;
struct P { uint n; uint len; uint passes; uint mode; };
kernel void stream(device const ulong* rows [[buffer(0)]], device uint* out [[buffer(1)]], constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]])
{
    if (gid >= p.n) return;
    uint acc = 0u;
    const ulong cu = 0x7FFFFFFFFFFFC000ul >> (gid & 7u);
    const uint b = 14u + (gid % 49u);
    for (uint k = 0u; k < p.passes; k++) {
        for (uint i = 0u; i < p.len; i++) {
            ulong r = rows[(ulong)gid * (ulong)p.len + (ulong)i];
            if (p.mode == 0u) {
                acc += (uint)popcount(r);
            } else {
                ulong m = r & ~0x3FFFul;
                uint left2 = (uint)(r & 31ul) - (uint)((m >> b) & 1ul);
                if (left2 == 0u || left2 >= 9u) continue;
                uint inc = (uint)popcount(m & cu);
                if (inc <= left2) continue;
                acc += inc - left2;
            }
        }
    }
    out[gid] = acc;
}
"#;

fn stream_test(n: usize, len: usize, passes: usize) -> Result<(), String> {
    let mtl = Metal::new()?;
    let (pso, most) = mtl.pipeline(STREAM, "stream")?;
    let tg = most.min(1024);
    let b_rows = mtl.buffer(n * len * 8)?;
    let b_out = mtl.buffer(n * 4)?;
    unsafe {
        let pr = contents::<u64>(&b_rows);
        let mut x = 0x9E3779B97F4A7C15u64;
        for i in 0..n * len {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            *pr.add(i) = (x & !0x3FFF & 0x7FFF_FFFF_FFFF_FFFF & (x >> 3) & (x >> 5)) | (1 + (x >> 59) % 6);
        }
    }
    for mode in 0..2u32 {
        let p = [n as u32, len as u32, passes as u32, mode];
        let _ = mtl.run(&pso, tg, n, &[&b_rows, &b_out], as_bytes(&p), 2, &[])?;
        let gs = mtl.run(&pso, tg, n, &[&b_rows, &b_out], as_bytes(&p), 2, &[])?;
        let gb = (n * len * passes * 8) as f64 / 1e9;
        println!("stream, {}: {} threads, {} rows each, {} passes: {:.1} GB read in {:.4} s on the GPU = {:.1} GB/s, {:.2e} rows/s",
                 if mode == 0 { "population count only" } else { "the look-ahead's test" }, n, len, passes, gb, gs, gb / gs, (n * len * passes) as f64 / gs);
    }
    Ok(())
}

fn selftest() -> Result<(), String> {
    let t0 = Instant::now();
    let mtl = Metal::new()?;
    let (pso, most) = mtl.pipeline(SELFTEST, "st")?;
    let n = 100_000usize;
    let b_out = mtl.buffer(n * 8)?;
    let b_cnt = mtl.buffer(16)?;
    let nn = n as u32;
    let tg = most.min(1024).next_power_of_two().min(most);
    let gs = mtl.run(&pso, tg, n, &[&b_out, &b_cnt], as_bytes(&nn), 2, &[])?;
    let po = contents::<u64>(&b_out);
    let mut bad = 0usize;
    for g in 0..n {
        let x = 0x8000000000000001u64.wrapping_mul(g as u64 + 1);
        let mut acc = 0u64;
        for i in 0..64 {
            let a = x >> i;
            acc += a.count_ones() as u64 + (a | 1u64 << 63).trailing_zeros() as u64;
        }
        if unsafe { *po.add(g) } != acc {
            bad += 1;
        }
    }
    let cnt = unsafe { *contents::<u32>(&b_cnt) };
    println!("selftest: device {}, {} threads a threadgroup at most, used {}; {} threads counted of {}, {} wrong values (must be 0); {:.3} s on the GPU, {:.3} s in all",
             mtl.name, most, tg, cnt, n, bad, gs, t0.elapsed().as_secs_f64());
    if bad != 0 || cnt as usize != n { Err("the self test failed".into()) } else { Ok(()) }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: tailgpu cpu|gpu DUMP [options] | tailgpu selftest   (see the head of the source)");
        std::process::exit(1);
    }
    if args[1] == "selftest" {
        if let Err(e) = selftest() {
            eprintln!("error: {}", e);
            std::process::exit(1);
        }
        return;
    }
    if args[1] == "stream" {
        // tailgpu stream THREADS ROWS PASSES
        let v: Vec<usize> = args[2..5].iter().map(|a| a.parse().unwrap()).collect();
        if let Err(e) = stream_test(v[0], v[1], v[2]) {
            eprintln!("error: {}", e);
            std::process::exit(1);
        }
        return;
    }
    let mode = args[1].as_str();
    let mut dual2 = true;
    let mut threads = 1usize;
    let mut chunk = 1usize << 16;
    let mut max_subs = usize::MAX;
    let mut arena_mb = 8192usize;
    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--no-dual2" => dual2 = false,
            "--threads" => { i += 1; threads = args[i].parse().unwrap(); }
            "--chunk" => { i += 1; chunk = args[i].parse().unwrap(); }
            "--max" => { i += 1; max_subs = args[i].parse().unwrap(); }
            "--arena-mb" => { i += 1; arena_mb = args[i].parse().unwrap(); }
            x => panic!("unknown option {}", x),
        }
        i += 1;
    }
    let t0 = Instant::now();
    let mut subs = load_dump(&args[2]);
    subs.truncate(max_subs);
    let nrows: usize = subs.iter().map(|s| s.rows.len()).sum();
    let (rn, rl): (u64, u64) = (subs.iter().map(|s| s.nodes).sum(), subs.iter().map(|s| s.leaves).sum());
    let np: usize = subs.iter().map(|s| s.perms.len()).sum();
    println!("subproblems: {}; rows {} ({:.0} a subproblem); permutations {} ({:.1} a subproblem); admis counted {} nodes and {} sets below them; loaded in {:.2} s",
             subs.len(), nrows, nrows as f64 / subs.len().max(1) as f64, np, np as f64 / subs.len().max(1) as f64, rn, rl, t0.elapsed().as_secs_f64());
    match mode {
        "cpu" => {
            let t1 = Instant::now();
            let next = std::sync::atomic::AtomicUsize::new(0);
            let parts: Vec<Vec<(usize, u64, u64, u64)>> = std::thread::scope(|sc| {
                let hs: Vec<_> = (0..threads.max(1)).map(|_| {
                    let (subs, next) = (&subs, &next);
                    sc.spawn(move || {
                        let mut c = Cpu::new(dual2);
                        let mut out = Vec::new();
                        loop {
                            let j = next.fetch_add(16, std::sync::atomic::Ordering::Relaxed);
                            if j >= subs.len() {
                                break;
                            }
                            for k in j..(j + 16).min(subs.len()) {
                                let (n0, l0, h0) = (c.nodes, c.leaves, c.hash);
                                c.solve(&subs[k]);
                                out.push((k, c.nodes - n0, c.leaves - l0, c.hash.wrapping_sub(h0)));
                            }
                        }
                        out
                    })
                }).collect();
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let el = t1.elapsed().as_secs_f64();
            let (mut nodes, mut leaves, mut bad_l, mut bad_n, mut bad_h) = (0u64, 0u64, 0usize, 0usize, 0usize);
            for part in parts.iter() {
                for &(k, n, l, h) in part.iter() {
                    nodes += n;
                    leaves += l;
                    bad_l += (l != subs[k].leaves) as usize;
                    bad_n += (n != subs[k].nodes) as usize;
                    bad_h += (h != subs[k].hash) as usize;
                }
            }
            println!("cpu, two-row bound {}: {} nodes, {} sets; {:.3} s wall on {} threads, {:.1} ns a node on a thread",
                     if dual2 { "on" } else { "off" }, nodes, leaves, el, threads, 1e9 * el * threads as f64 / nodes.max(1) as f64);
            println!("gate: subproblems whose number of sets differs from the record: {} (must be 0); whose check value of the sets differs: {} (must be 0); whose nodes differ: {}{}",
                     bad_l, bad_h, bad_n, if dual2 { " (must be 0)" } else { " (the record has the two-row bound)" });
            if bad_l != 0 || bad_h != 0 || (dual2 && bad_n != 0) {
                std::process::exit(2);
            }
        }
        "gpu" | "gpu2" | "gpu4" | "gpu5" => {
            let mtl = match Metal::new() { Ok(m) => m, Err(e) => { eprintln!("error: {}", e); std::process::exit(1); } };
            let t1 = Instant::now();
            let res = match mode {
                "gpu" => gpu_solve(&mtl, &subs, dual2, chunk),
                "gpu2" => gpu2_solve(&mtl, &subs, dual2, chunk, arena_mb << 17),
                "gpu4" => gpu4_solve(&mtl, &subs, dual2, chunk, arena_mb << 17),
                _ => gpu5_solve(&mtl, &subs, dual2, chunk, arena_mb << 17),
            };
            let r = match res { Ok(r) => r, Err(e) => { eprintln!("error: {}", e); std::process::exit(1); } };
            let el = t1.elapsed().as_secs_f64();
            let (nodes, leaves): (u64, u64) = (r.nodes.iter().sum(), r.leaves.iter().sum());
            let bad_l = (0..subs.len()).filter(|&k| r.leaves[k] != subs[k].leaves).count();
            let bad_n = (0..subs.len()).filter(|&k| r.nodes[k] != subs[k].nodes).count();
            let bad_h = r.hashes.as_ref().map(|h| (0..subs.len()).filter(|&k| h[k] != subs[k].hash).count());
            println!("{} ({}), two-row bound {}: {} nodes, {} sets; {:.3} s wall, {:.3} s on the GPU; {} dispatches of at most {} states, {} states expanded, stack at most {}, {} retries",
                     mode, mtl.name, if dual2 { "on" } else { "off" }, nodes, leaves, el, r.gpu_s, r.dispatches, chunk, r.states, r.max_stack, r.retries);
            println!("     {:.1} ns a node of wall time, {:.1} ns a node on the GPU", 1e9 * el / nodes.max(1) as f64, 1e9 * r.gpu_s / nodes.max(1) as f64);
            println!("gate: subproblems whose number of sets differs from the record: {} (must be 0); whose check value of the sets differs: {}; whose nodes differ: {}{}",
                     bad_l, bad_h.map(|x| format!("{} (must be 0)", x)).unwrap_or("not computed by this version".into()), bad_n, if dual2 { " (must be 0)" } else { " (the record has the two-row bound)" });
            if bad_l != 0 || bad_h.unwrap_or(0) != 0 || (dual2 && bad_n != 0) {
                std::process::exit(2);
            }
        }
        _ => panic!("unknown mode"),
    }
}
