// lcgpu.rs: the dead-node test of the completion search on the GPU, with Apple's Metal (macOS).  Used by leafcheck.rs.
//
// A node of the completion search (ccore.rs) below the root: a leaf (its first factors) and the pairs (b, c) assigned
// to some of its terms.  The node is dead when some unassigned term has no candidate pair under the rules of Lemma 6.1
// of Tomar's <3,3,4> paper; most nodes below the root are dead (98% at depth 1 on plane 658).  The kernel makes this
// test for one node per GPU thread, with the same rules as count(l, 0, false) of ccore.rs:
//   - the residual of every functional X that holds an assigned term is T(X) plus the assigned pairs; its rank by
//     elimination; a functional is tight when the number u_X of unassigned terms in it equals the rank, and has
//     slack 1 when u_X is one more;
//   - a term is tested when it has a tight functional (without one it always has a candidate): the b orthogonal to the
//     left kernels of its tight functionals go by a Gray code; for each b the c must solve c . x_X(b) = 1 for every
//     tight X and lie in the row space of every slack-1 X whose column space does not hold b.
// The answer for a node: 0 dead, 1 not dead, 2 not decided (more tight or slack-1 functionals than the kernel keeps);
// the caller searches the nodes with answers 1 and 2 on the CPU, so a wrong "not dead" costs time only, and a "dead"
// must be right: leafcheck --gputest compares every answer with the CPU's.
//
// For classes whose quotient has at most 6 coordinates (64 functionals: the planes).  The calls into Metal go through
// the Objective-C runtime, as in gpu_lib.rs of the <3,3,3> search (matmul/r22/.../admis).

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

pub const LSTRIDE: usize = 96;      // a leaf: 32 bytes of first factors (coset coordinates), then 64 bytes: the number of
                                    // terms, and u_X at the root for X = 1 .. 63
pub const NSTRIDE: usize = 4;       // a node: the place of its leaf, then up to 3 assigned pairs, each l << 24 | b << 12 | c

const KERNEL: &str = r#"
#include <metal_stdlib>
using namespace metal;
#define NT 16
#define NS 16
struct Params { uint n_nodes; uint depth; uint pad0; uint pad1; };
struct Sys { ushort m[12]; uint r; uint bad; };
struct Mat { ushort row[12]; ushort col[12]; };
struct Asg { uint n; uint a[3]; uint b[3]; uint c[3]; };

static inline uint par(uint v) { return popcount(v) & 1u; }

static inline void sys_add(thread Sys &s, uint mask, uint rhs)
{
    while (mask != 0u) {
        uint h = 31u - clz(mask);
        if (s.m[h] == 0) { s.m[h] = (ushort)mask; s.r |= rhs << h; return; }
        mask ^= (uint)s.m[h]; rhs ^= (s.r >> h) & 1u;
    }
    if (rhs != 0u) s.bad = 1u;
}

// the residual of the functional X at the node: T(X) plus b c^T for the assigned terms with X(a) = 1
static inline Mat residual(device const ushort *tab, uint X, Asg A)
{
    Mat M;
    for (uint y = 0; y < 12; y++) M.row[y] = tab[X * 24u + y];
    for (uint z = 0; z < 12; z++) M.col[z] = tab[X * 24u + 12u + z];
    for (uint i = 0; i < A.n; i++) {
        if (par(A.a[i] & X) != 0u) {
            uint b = A.b[i], c = A.c[i];
            for (uint y = 0; y < 12; y++) if (((b >> y) & 1u) != 0u) M.row[y] ^= (ushort)c;
            for (uint z = 0; z < 12; z++) if (((c >> z) & 1u) != 0u) M.col[z] ^= (ushort)b;
        }
    }
    return M;
}

kernel void node_dead(device const uchar *leaves [[buffer(0)]],
                      device const uint *nodes [[buffer(1)]],
                      device const ushort *tab [[buffer(2)]],
                      device const ulong *xsm [[buffer(3)]],
                      device const uchar *crank [[buffer(4)]],
                      device uchar *out [[buffer(5)]],
                      constant Params &P [[buffer(6)]],
                      uint gid [[thread_position_in_grid]])
{
    if (gid >= P.n_nodes) return;
    uint lf = nodes[gid * 4u];
    device const uchar *L = leaves + (size_t)lf * 96u;
    uint r = (uint)L[32];
    Asg A; A.n = P.depth;
    uint amask = 0u;                              // the assigned terms
    ulong chg = 0ul;                              // the functionals that hold an assigned term
    uint al[3];                                   // the terms of the assigned pairs
    for (uint i = 0; i < 3u; i++) { A.a[i] = 0u; A.b[i] = 0u; A.c[i] = 0u; al[i] = 255u; }
    for (uint i = 0; i < A.n; i++) {
        uint w = nodes[gid * 4u + 1u + i];
        uint l = w >> 24;
        al[i] = l;
        A.a[i] = (uint)L[l]; A.b[i] = (w >> 12) & 4095u; A.c[i] = w & 4095u;
        amask |= 1u << l; chg |= xsm[A.a[i]];
    }
    // the tight functionals and those with slack 1
    ulong tight = 0ul, s1 = 0ul;
    for (uint X = 1; X < 64u; X++) {
        int u = (int)L[32u + X];
        int rk;
        if (((chg >> X) & 1ul) != 0ul) {
            for (uint i = 0; i < A.n; i++) u -= (int)par(A.a[i] & X);
            ushort row[12];
            for (uint y = 0; y < 12; y++) row[y] = tab[X * 24u + y];
            for (uint i = 0; i < A.n; i++) if (par(A.a[i] & X) != 0u) { uint b = A.b[i]; ushort c = (ushort)A.c[i]; for (uint y = 0; y < 12; y++) if (((b >> y) & 1u) != 0u) row[y] ^= c; }
            ushort bas[12];
            for (uint h = 0; h < 12; h++) bas[h] = 0;
            rk = 0;
            for (uint y = 0; y < 12; y++) {
                uint v = (uint)row[y];
                while (v != 0u) { uint h = 31u - clz(v); if (bas[h] == 0) { bas[h] = (ushort)v; rk++; break; } v ^= (uint)bas[h]; }
            }
        } else rk = (int)crank[X];
        if (u == rk) tight |= 1ul << X; else if (u == rk + 1) s1 |= 1ul << X;
    }
    // the unassigned terms, one of every coset, those with more tight functionals first
    bool dead = false, unknown = false;
    ulong donev = 0ul;                            // the cosets that are tested or need no test
    for (uint round = 0; round < r && !dead; round++) {
        int bestn = -1; uint bl = 0u;
        for (uint l = 0; l < r; l++) {
            if (((amask >> l) & 1u) != 0u) continue;
            uint v = (uint)L[l];
            if (((donev >> v) & 1ul) != 0ul) continue;
            int n = (int)popcount(tight & xsm[v]);
            if (n > bestn) { bestn = n; bl = l; }
        }
        if (bestn <= 0) break;                    // no term is left, or none with a tight functional: they have candidates
        uint v = (uint)L[bl];
        donev |= 1ul << v;
        ulong xm = xsm[v];
        ulong tl = tight & xm, sl = s1 & xm;
        uint nt = (uint)popcount(tl), ns = (uint)popcount(sl);
        if (nt > NT || ns > NS) { unknown = true; continue; }
        // the tight functionals: b is orthogonal to the left kernels, c to the right kernels; the column bases are kept
        Sys bs, base;
        for (uint h = 0; h < 12; h++) { bs.m[h] = 0; base.m[h] = 0; }
        bs.r = 0u; bs.bad = 0u; base.r = 0u; base.bad = 0u;
        ushort tbv[NT][12], tbc[NT][12];
        uint q = 0u;
        for (ulong m = tl; m != 0ul; m &= m - 1ul) {
            uint X = (uint)ctz(m);
            Mat M = residual(tab, X, A);
            for (uint h = 0; h < 12; h++) { tbv[q][h] = 0; tbc[q][h] = 0; }
            for (uint z = 0; z < 12; z++) {
                uint a = (uint)M.col[z], k = 1u << z;
                while (true) {
                    if (a == 0u) { sys_add(base, k, 0u); break; }
                    uint h = 31u - clz(a);
                    if (tbv[q][h] == 0) { tbv[q][h] = (ushort)a; tbc[q][h] = (ushort)k; break; }
                    a ^= (uint)tbv[q][h]; k ^= (uint)tbc[q][h];
                }
            }
            ushort lv[12], lc[12];
            for (uint h = 0; h < 12; h++) { lv[h] = 0; lc[h] = 0; }
            for (uint y = 0; y < 12; y++) {
                uint a = (uint)M.row[y], k = 1u << y;
                while (true) {
                    if (a == 0u) { sys_add(bs, k, 0u); break; }
                    uint h = 31u - clz(a);
                    if (lv[h] == 0) { lv[h] = (ushort)a; lc[h] = (ushort)k; break; }
                    a ^= (uint)lv[h]; k ^= (uint)lc[h];
                }
            }
            q++;
        }
        // the gauge of ccore.rs (gauge_of) for the term bl, when the caller asks for it and the term's first factor
        // occurs more than once: b has no leading bit of an assigned term of the group before it (more equations for
        // b), and its own leading bit is in 'allowed'
        uint allowed = 0xfffu; bool gz = false;
        if (P.pad0 != 0u) {
            int below = 0, above = 0;
            for (uint t = 0; t < r; t++) if (t != bl && (uint)L[t] == v) { if (t < bl) below++; else above++; }
            if (below + above > 0) {
                gz = true;
                int lo = below, hi = 11 - above, p = 0; uint zero = 0u, forbid = 0u;
                for (uint t = 0; t < r; t++) {
                    if ((uint)L[t] != v) continue;
                    if (t != bl && ((amask >> t) & 1u) != 0u) {
                        uint bt = 0u;
                        for (uint i = 0; i < A.n; i++) if (al[i] == t) bt = A.b[i];
                        int h2 = 31 - (int)clz(bt);
                        if (t < bl) { zero |= 1u << (uint)h2; lo = max(lo, h2 + (below - p)); }
                        else { forbid |= bt; hi = min(hi, h2 - (p - below)); }
                    }
                    p++;
                }
                if (lo > hi) { dead = true; break; }
                allowed = (((1u << (uint)(hi + 1)) - 1u) & ~((1u << (uint)lo) - 1u)) & ~forbid;
                for (uint h = 0; h < 12; h++) if (((zero >> h) & 1u) != 0u) sys_add(bs, 1u << h, 0u);
            }
        }
        // a basis of the b
        ushort basis[12]; uint nf = 0u;
        for (uint f = 0; f < 12; f++) {
            if (bs.m[f] != 0) continue;
            uint c = 1u << f;
            for (uint h = 0; h < 12; h++) if (bs.m[h] != 0 && par((uint)bs.m[h] & c & ((1u << h) - 1u)) != 0u) c |= 1u << h;
            basis[nf++] = (ushort)c;
        }
        if (nf == 0u) { dead = true; break; }
        // per basis vector: its combination in every tight X
        ushort xb[NT][12];
        for (uint qq = 0; qq < nt; qq++) {
            for (uint j = 0; j < nf; j++) {
                uint a = (uint)basis[j], x = 0u;
                for (int h = 11; h >= 0; h--) if (tbv[qq][h] != 0 && ((a >> h) & 1u) != 0u) { a ^= (uint)tbv[qq][h]; x ^= (uint)tbc[qq][h]; }
                xb[qq][j] = (ushort)x;
            }
        }
        // the slack-1 functionals: the products of the basis with the left kernel (b is in the column space when all
        // are 0), and the right kernel
        ushort mb[NS][12], rkp[NS][12]; uint nrk[NS];
        q = 0u;
        for (ulong m = sl; m != 0ul; m &= m - 1ul) {
            uint X = (uint)ctz(m);
            Mat M = residual(tab, X, A);
            ushort bv[12], bc[12];
            for (uint h = 0; h < 12; h++) { bv[h] = 0; bc[h] = 0; }
            uint n = 0u;
            for (uint z = 0; z < 12; z++) {
                uint a = (uint)M.col[z], k = 1u << z;
                while (true) {
                    if (a == 0u) { rkp[q][n++] = (ushort)k; break; }
                    uint h = 31u - clz(a);
                    if (bv[h] == 0) { bv[h] = (ushort)a; bc[h] = (ushort)k; break; }
                    a ^= (uint)bv[h]; k ^= (uint)bc[h];
                }
            }
            nrk[q] = n;
            for (uint j = 0; j < 12; j++) mb[q][j] = 0;
            for (uint h = 0; h < 12; h++) { bv[h] = 0; bc[h] = 0; }
            uint nl = 0u;
            for (uint y = 0; y < 12; y++) {
                uint a = (uint)M.row[y], k = 1u << y;
                while (true) {
                    if (a == 0u) { for (uint j = 0; j < nf; j++) mb[q][j] |= (ushort)(par((uint)basis[j] & k) << nl); nl++; break; }
                    uint h = 31u - clz(a);
                    if (bv[h] == 0) { bv[h] = (ushort)a; bc[h] = (ushort)k; break; }
                    a ^= (uint)bv[h]; k ^= (uint)bc[h];
                }
            }
            q++;
        }
        // the nonzero b by a Gray code, until one has a c
        ushort xcur[NT], mcur[NS];
        for (uint qq = 0; qq < NT; qq++) xcur[qq] = 0;
        for (uint qq = 0; qq < NS; qq++) mcur[qq] = 0;
        bool cand = false;
        uint bcur = 0u;
        for (uint g = 1u; g < (1u << nf); g++) {
            uint j = (uint)ctz(g);
            bcur ^= (uint)basis[j];
            for (uint qq = 0; qq < nt; qq++) xcur[qq] ^= xb[qq][j];
            for (uint qq = 0; qq < ns; qq++) mcur[qq] ^= mb[qq][j];
            if (gz && ((allowed >> (31u - clz(bcur))) & 1u) == 0u) continue;
            Sys s = base;
            for (uint qq = 0; qq < nt && s.bad == 0u; qq++) sys_add(s, (uint)xcur[qq], 1u);
            if (s.bad != 0u) continue;
            for (uint qq = 0; qq < ns && s.bad == 0u; qq++) if (mcur[qq] != 0) { for (uint k = 0; k < nrk[qq]; k++) sys_add(s, (uint)rkp[qq][k], 0u); }
            if (s.bad != 0u) continue;
            cand = true; break;
        }
        if (!cand) dead = true;
    }
    out[gid] = dead ? (uchar)0 : (unknown ? (uchar)2 : (uchar)1);
}
"#;

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Params { n_nodes: u32, depth: u32, pad0: u32, pad1: u32 }

pub struct Gpu {
    metal: Metal, pso: Obj, tg: usize,
    leaves: Obj, nodes: Obj, tab: Obj, xsm: Obj, crank: Obj, out: Obj,
    pub cap_nodes: usize, pub cap_leaves: usize,
    pub gpu_secs: f64, pub wall_secs: f64, pub dispatches: u64, pub nodes_done: u64,
    pub gauge: bool,                    // the kernel applies the gauge of ccore.rs (the caller's premise, as --gauge)
}
// the Metal objects are used by one thread at a time (the GPU service of leafcheck)
unsafe impl Send for Gpu {}

impl Gpu {
    // tx, txt: the rows and the columns of T(X) for X < 64 (ccore's Class); rank: their ranks
    pub fn new(tx: &[[u16; 16]], txt: &[[u16; 16]], rank: &[u32], cap_nodes: usize) -> Result<Gpu, String> {
        assert!(tx.len() >= 64, "the GPU kernel is for classes with 64 functionals");
        let metal = Metal::new()?;
        let (pso, most) = metal.pipeline(KERNEL, "node_dead")?;
        let cap_leaves = cap_nodes;
        let (leaves, nodes, out) = (metal.buffer(cap_leaves * LSTRIDE)?, metal.buffer(cap_nodes * NSTRIDE * 4)?, metal.buffer(cap_nodes)?);
        let (tab, xsm, crank) = (metal.buffer(64 * 24 * 2)?, metal.buffer(64 * 8)?, metal.buffer(64)?);
        unsafe {
            let t = contents::<u16>(&tab);
            for x in 0..64 { for k in 0..12 { *t.add(x * 24 + k) = tx[x][k]; *t.add(x * 24 + 12 + k) = txt[x][k]; } }
            let m = contents::<u64>(&xsm);
            for v in 0..64usize { let mut w = 0u64; for x in 1..64usize { if (v & x).count_ones() & 1 == 1 { w |= 1u64 << x; } } *m.add(v) = w; }
            let c = contents::<u8>(&crank);
            for x in 0..64 { *c.add(x) = rank[x] as u8; }
        }
        Ok(Gpu { metal, pso, tg: most.min(64), leaves, nodes, tab, xsm, crank, out, cap_nodes, cap_leaves, gpu_secs: 0.0, wall_secs: 0.0, dispatches: 0, nodes_done: 0, gauge: false })
    }
    pub fn name(&self) -> &str { &self.metal.name }

    // leaves: LSTRIDE bytes each; nodes: NSTRIDE words each, all at the same depth (1 to 3); the answers go to out
    pub fn run(&mut self, leaves: &[u8], nodes: &[u32], depth: usize, out: &mut [u8]) -> Result<(), String> {
        let n = nodes.len() / NSTRIDE;
        assert!(n <= self.cap_nodes && leaves.len() <= self.cap_leaves * LSTRIDE && out.len() >= n && depth >= 1 && depth <= 3);
        if n == 0 { return Ok(()); }
        let t0 = std::time::Instant::now();
        unsafe {
            std::ptr::copy_nonoverlapping(leaves.as_ptr(), contents::<u8>(&self.leaves), leaves.len());
            std::ptr::copy_nonoverlapping(nodes.as_ptr(), contents::<u32>(&self.nodes), nodes.len());
        }
        let p = Params { n_nodes: n as u32, depth: depth as u32, pad0: self.gauge as u32, pad1: 0 };
        let secs = self.metal.run(&self.pso, self.tg, n, &[(&self.leaves, 0), (&self.nodes, 1), (&self.tab, 2), (&self.xsm, 3), (&self.crank, 4), (&self.out, 5)], as_bytes(&p), 6)?;
        unsafe { std::ptr::copy_nonoverlapping(contents::<u8>(&self.out), out.as_mut_ptr(), n); }
        self.gpu_secs += secs; self.wall_secs += t0.elapsed().as_secs_f64(); self.dispatches += 1; self.nodes_done += n as u64;
        Ok(())
    }
}

extern "C" {
    fn pthread_set_qos_class_self_np(qos_class: u32, relative_priority: i32) -> i32;
}

// the calling thread gets the scheduling class of user-interactive work: the thread that feeds the GPU sleeps while a
// dispatch runs, and on a loaded machine it would otherwise wait for a core
pub fn raise_thread_priority() {
    unsafe { pthread_set_qos_class_self_np(0x21, 0); }
}
