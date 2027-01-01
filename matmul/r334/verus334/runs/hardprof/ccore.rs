// ccore.rs: the completion search of csolve.rs and leafcheck.rs (csolve.rs describes the search and what is Tomar's).
//
// What this module adds to the search of csolve.rs as first written, with the same tree:
//   - the information of the root (ranks, bases and kernels of every T(X)) is computed once for the class, not per leaf;
//   - at the root, a term whose coset occurs once takes only the 15 nonzero b that are the smallest of their orbit
//     under GL4: the counts and the list go over these 15, not over all 4,095 b (the same candidates, in his order);
//   - at the root, the pair symmetry of --pairsym is a table (per orbit-minimal b, the c that its stabilizer does not
//     lower);
//   - a node first tests every term for one candidate (most nodes end there), and counts only when all have one;
//   - one solver per thread serves every leaf (no allocation per leaf or per node).
//   - a node below the root first updates the functionals that the term without a candidate of the last dead node of
//     its depth reads, and tests that term (lastdead: most dead children of one node end at the same term, so the
//     other half of the functionals and the other terms are not touched; the test is that of choose, so the tree is
//     the same).
// Since 2026-12-24, with the same tree and the same node counts (measured: 3 times as fast on point leaves, 5 times
// on a large point leaf, 1.5 to 2 times on plane leaves; README, and runs/gate/ccore_fast_2026-12-24.txt):
//   - a child's pair (b, c) does not go into the residuals before the child has children itself (child, expand);
//   - the rank of a functional of the child comes from the node's information by the rank-one rule (update_lazy):
//     no elimination;
//   - for the functionals that the first test of a child reads (the term that ended its last sibling), the kernels
//     and the solutions of M + b c^T come from those of M as well (VInfo, update_virtual, lker_of, rker_of,
//     solve_of): a child that ends at this test, as most do, has no elimination at all;
//   - the count of the candidates of a term below the root ends at once when no b or no c is left, and reduces the
//     equations of the tight functionals as bilinear forms first: most dead nodes end there (count);
//   - the pair symmetry is applied while the candidates are listed: a b that an element of the group lowers is
//     dropped before its c are made (list);
//   - a count reads the functionals with slack 1 per b for its first 16 b, and builds its table for them only in a
//     longer run (count); the choice of the branching term makes one pass of counts, not two, at a depth where
//     the last four nodes all lived on (choose).
// Test switches (environment): CSOLVE_CHECK (every rank, information and virtual information against eliminations,
// and his after-step rank check), CSOLVE_NOVIRT (no virtual information), CSOLVE_FULLMIN (expand).
// Not the same tree: set_gauge (--gauge of the three programs), the reduced echelon form of the second factors of the
// terms with one first factor.  It needs a premise (gauge_of below) and replaces his order of equal first factors.
// Entry points: begin (a leaf; false on a hyperplane fail), solve (the whole search), and for a caller that sends the
// children of a node elsewhere (the GPU): root_expand, expand_at, solve_at, dead_at.
#![allow(dead_code)]
use std::sync::atomic::{AtomicUsize, Ordering};

pub const NB: usize = 12;
pub const NC: usize = 12;
pub const MAXR: usize = 32;
pub static CHECK_FAILS: AtomicUsize = AtomicUsize::new(0);
pub static HSTAT: [std::sync::atomic::AtomicU64; 8] = [const { std::sync::atomic::AtomicU64::new(0) }; 8];
pub const NOCOL: u16 = 0xffff;

#[derive(Clone, Copy, Default)]
pub struct Info { pub rk: u32, pub cb: [u16; 16], pub cc: [u16; 16], pub ncb: usize, pub rker: [u16; 16], pub nrk: usize, pub lker: [u16; 16], pub nlk: usize,
                  pub rb: [u16; 16], pub rc: [u16; 16], pub nrb: usize }   // a basis of the row space, each vector with the rows that sum to it

// The information of M + b c^T from that of M without an elimination (the functionals of a child that the test of
// one term reads; Solver::update_virtual).  case 1: b outside the column space and c outside the row space (rank + 1);
// 2: b = M v inside, c outside (v chosen with c . v = 0); 3: b outside, c^T = w^T M inside (w chosen with w . b = 1);
// 4: both inside and c . v = 0; 5: both inside and c . v = 1 (rank - 1).  y0: a vector of the left kernel of M with
// y0 . b = 1 (cases 1 and 3); k0: one of the right kernel with c . k0 = 1 (cases 1 and 2).
#[derive(Clone, Copy, Default)]
pub struct VInfo { pub case: u8, pub v: u16, pub w: u16, pub k0: u16, pub y0: u16 }

pub fn rank_rows(m: &[u16]) -> u32 {
    let mut bas = [0u16; 16]; let mut rk = 0;
    for &r in m { let mut v = r; while v != 0 { let h = 15 - v.leading_zeros() as usize; if bas[h] == 0 { bas[h] = v; rk += 1; break; } v ^= bas[h]; } }
    rk
}

#[inline]
pub fn info(res: &[u16; 16], rest: &[u16; 16]) -> Info {
    let mut i = Info::default();
    let (mut bv, mut bc) = ([0u16; 16], [0u16; 16]);
    let mut rk = 0;
    for z in 0..NC {
        let (mut a, mut k) = (rest[z], 1u16 << z);
        loop {
            if a == 0 { i.rker[i.nrk] = k; i.nrk += 1; break; }
            let h = 15 - a.leading_zeros() as usize;
            if bv[h] == 0 { bv[h] = a; bc[h] = k; rk += 1; break; }
            a ^= bv[h]; k ^= bc[h];
        }
    }
    i.rk = rk;
    for h in (0..16).rev() { if bv[h] != 0 { i.cb[i.ncb] = bv[h]; i.cc[i.ncb] = bc[h]; i.ncb += 1; } }
    let (mut lv, mut lc) = ([0u16; 16], [0u16; 16]);
    for y in 0..NB {
        let (mut a, mut k) = (res[y], 1u16 << y);
        loop {
            if a == 0 { i.lker[i.nlk] = k; i.nlk += 1; break; }
            let h = 15 - a.leading_zeros() as usize;
            if lv[h] == 0 { lv[h] = a; lc[h] = k; break; }
            a ^= lv[h]; k ^= lc[h];
        }
    }
    for h in (0..16).rev() { if lv[h] != 0 { i.rb[i.nrb] = lv[h]; i.rc[i.nrb] = lc[h]; i.nrb += 1; } }
    i
}

// w with w^T M = c^T, when c is in the row space
#[inline]
pub fn in_row(i: &Info, c: u16) -> Option<u16> {
    let (mut a, mut w) = (c, 0u16);
    for k in 0..i.nrb { let h = 15 - i.rb[k].leading_zeros(); if (a >> h) & 1 == 1 { a ^= i.rb[k]; w ^= i.rc[k]; } }
    if a == 0 { Some(w) } else { None }
}

#[inline]
pub fn in_col(i: &Info, b: u16) -> Option<u16> {
    let (mut a, mut x) = (b, 0u16);
    for k in 0..i.ncb { let h = 15 - i.cb[k].leading_zeros(); if (a >> h) & 1 == 1 { a ^= i.cb[k]; x ^= i.cc[k]; } }
    if a == 0 { Some(x) } else { None }
}

#[derive(Clone, Copy)]
pub struct Sys { pub m: [u16; 16], pub r: [u8; 16], pub bad: bool, pub n: usize }
impl Sys {
    #[inline] pub fn new(n: usize) -> Sys { Sys { m: [0; 16], r: [0; 16], bad: false, n } }
    #[inline] pub fn add(&mut self, mask: u16, rhs: u8) {
        if self.bad { return; }
        let (mut mask, mut rhs) = (mask, rhs);
        while mask != 0 { let h = 15 - mask.leading_zeros() as usize; if self.m[h] == 0 { self.m[h] = mask; self.r[h] = rhs; return; } mask ^= self.m[h]; rhs ^= self.r[h]; }
        if rhs != 0 { self.bad = true; }
    }
    #[inline] pub fn rank(&self) -> usize { let mut k = 0; for h in 0..self.n { if self.m[h] != 0 { k += 1; } } k }
    // his solutions(), in his order
    pub fn solutions(&self, out: &mut Vec<u16>) {
        out.clear(); if self.bad { return; }
        let mut fr = [0usize; 16]; let mut nf = 0; for h in 0..self.n { if self.m[h] == 0 { fr[nf] = h; nf += 1; } }
        for s in 0u32..(1 << nf) {
            let mut c = 0u16; for i in 0..nf { if (s >> i) & 1 == 1 { c |= 1 << fr[i]; } }
            for h in 0..self.n { if self.m[h] != 0 { let v = self.r[h] ^ ((self.m[h] & c & ((1u16 << h).wrapping_sub(1))).count_ones() & 1) as u8; if v != 0 { c |= 1 << h; } } }
            out.push(c);
        }
    }
    // a basis of the solutions when every rhs is 0 (free bit f, then the back substitution)
    #[inline] pub fn null_basis(&self, out: &mut [u16; 16]) -> usize {
        let mut nf = 0;
        for f in 0..self.n { if self.m[f] == 0 {
            let mut c = 1u16 << f;
            for h in 0..self.n { if self.m[h] != 0 && (self.m[h] & c & ((1u16 << h).wrapping_sub(1))).count_ones() & 1 == 1 { c |= 1 << h; } }
            out[nf] = c; nf += 1; } }
        nf
    }
}

pub struct Class { pub tx: Vec<[u16; 16]>, pub txt: Vec<[u16; 16]>, pub rank: Vec<u32>, pub xlt: usize, pub orbit_min: Vec<bool>, pub usesym: bool,
               pub gl4: Vec<[u16; 4]>, pub gl4i: Vec<[u16; 4]>,   // S and the rows e of S^-1 (his Gauss-Jordan), for (b, c) -> (b S, S^-1 c)
               pub stab_b: Vec<Vec<u32>>,                // per b: the S with b S = b
               pub inf: Vec<Info>,                       // the information of T(X) itself, for every X (the root of every leaf)
               pub omin: Vec<u16>,                       // the nonzero b that are the smallest of their orbit under GL4, increasing
               pub omin_idx: Vec<u8>,                    // b -> its place in omin, or 255
               pub cmin: Vec<[u64; 64]>,                 // per place in omin: the c that no element of the stabilizer of b lowers
               pub xcol: Vec<[u16; 16]>,                 // per X and place in omin: the x with T(X) x = b, or NOCOL when b is outside the column space
               pub xs: Vec<Vec<Vec<u16>>> }              // [k][v]: the functionals X < 2^k with X(v) = 1

impl Class {
    #[inline] pub fn act_b(&self, g: usize, b: u16) -> u16 { mul_b(b, &self.gl4[g]) }
    #[inline] pub fn act_c(&self, g: usize, c: u16) -> u16 {
        let e = &self.gl4i[g]; let mut r = 0u16;
        for rr in 0..4 { let mut o = 0u16; for k in 0..4 { if (e[rr] >> k) & 1 == 1 { o ^= (c >> (3 * k)) & 7; } } r |= o << (3 * rr); }
        r
    }
}

pub fn mul_b(b: u16, s: &[u16; 4]) -> u16 {
    let mut r = 0u16;
    for j in 0..3 { let row = (b >> (4 * j)) & 15; let mut o = 0u16; for k in 0..4 { if (row >> k) & 1 == 1 { o ^= s[k]; } } r |= o << (4 * j); }
    r
}

pub fn setup(target: &str) -> Class {
    let mut tt = vec![[[0u8; 16]; 16]; 16];
    let mut mx = 0;
    for ln in target.lines() {
        let v: Vec<usize> = ln.split_whitespace().map(|x| x.parse().unwrap()).collect();
        if v.len() == 3 { tt[v[0]][v[1]][v[2]] ^= 1; mx = mx.max(v[0]); }
    }
    let na = 9;
    let mut tx = vec![[0u16; 16]; 1 << na]; let mut txt = vec![[0u16; 16]; 1 << na];
    for x in 1..(1usize << na) {
        for y in 0..NB { let mut row = 0u16; for z in 0..NC { let mut v = 0; for xx in 0..na { if (x >> xx) & 1 == 1 { v ^= tt[xx][y][z]; } } row |= (v as u16) << z; } tx[x][y] = row; }
        for z in 0..NC { let mut row = 0u16; for y in 0..NB { if (tx[x][y] >> z) & 1 == 1 { row |= 1 << y; } } txt[x][z] = row; }
    }
    let rank: Vec<u32> = tx.iter().map(|m| rank_rows(&m[..NB])).collect();
    let mut gl4: Vec<[u16; 4]> = vec![];
    for a in 1u16..16 { for b in 1u16..16 { for c in 1u16..16 { for d in 1u16..16 { if rank_rows(&[a, b, c, d]) == 4 { gl4.push([a, b, c, d]); } } } } }
    assert_eq!(gl4.len(), 20160);
    let orbit_min: Vec<bool> = (0u16..4096).map(|b| gl4.iter().all(|s| mul_b(b, s) >= b)).collect();
    let mut gl4i: Vec<[u16; 4]> = Vec::with_capacity(gl4.len());
    for s in gl4.iter() {
        let (mut a, mut e) = (*s, [1u16, 2, 4, 8]);
        for col in 0..4 {
            let pv = (col..4).find(|&r| (a[r] >> col) & 1 == 1).unwrap();
            a.swap(col, pv); e.swap(col, pv);
            for r in 0..4 { if r != col && (a[r] >> col) & 1 == 1 { a[r] ^= a[col]; e[r] ^= e[col]; } }
        }
        gl4i.push(e);
    }
    let mut stab_b: Vec<Vec<u32>> = vec![Vec::new(); 4096];
    for (g, s) in gl4.iter().enumerate() { for b in 0u16..4096 { if mul_b(b, s) == b { stab_b[b as usize].push(g as u32); } } }
    let mut inv = true;
    'outer: for s in gl4.iter() {
        let (mut a, mut e) = (*s, [1u16, 2, 4, 8]);
        for col in 0..4 {
            let pv = (col..4).find(|&r| (a[r] >> col) & 1 == 1).unwrap();
            a.swap(col, pv); e.swap(col, pv);
            for r in 0..4 { if r != col && (a[r] >> col) & 1 == 1 { a[r] ^= a[col]; e[r] ^= e[col]; } }
        }
        let mul_c = |c: u16| -> u16 { let mut r = 0u16; for rr in 0..4 { let mut o = 0u16; for k in 0..4 { if (e[rr] >> k) & 1 == 1 { o ^= (c >> (3 * k)) & 7; } } r |= o << (3 * rr); } r };
        for x in 0..na {
            let mut img = [[0u8; 16]; 16];
            for y in 0..NB { for z in 0..NC { if tt[x][y][z] == 1 { let by = mul_b(1 << y, s); let cz = mul_c(1 << z);
                for y2 in 0..NB { if (by >> y2) & 1 == 1 { for z2 in 0..NC { if (cz >> z2) & 1 == 1 { img[y2][z2] ^= 1; } } } } } } }
            for y in 0..NB { for z in 0..NC { if img[y][z] != tt[x][y][z] { inv = false; break 'outer; } } }
        }
    }
    let inf: Vec<Info> = (0..(1usize << na)).map(|x| info(&tx[x], &txt[x])).collect();
    let omin: Vec<u16> = (1u16..4096).filter(|&b| orbit_min[b as usize]).collect();
    let mut omin_idx = vec![255u8; 4096]; for (i, &b) in omin.iter().enumerate() { omin_idx[b as usize] = i as u8; }
    let xs: Vec<Vec<Vec<u16>>> = (0..10).map(|k| { let xl = 1usize << k;
        (0..512usize).map(|v| (1..xl).filter(|&x| (v & x).count_ones() & 1 == 1).map(|x| x as u16).collect()).collect() }).collect();
    assert!(omin.len() <= 16);
    let xcol: Vec<[u16; 16]> = inf.iter().map(|i| { let mut r = [NOCOL; 16]; for (k, &b) in omin.iter().enumerate() { if let Some(x) = in_col(i, b) { r[k] = x; } } r }).collect();
    let mut cl = Class { tx, txt, rank, xlt: 1usize << (mx + 1), orbit_min, usesym: inv, gl4, gl4i, stab_b, inf, omin, omin_idx, cmin: vec![], xcol, xs };
    let mut cmin = vec![[0u64; 64]; cl.omin.len()];
    for (i, &b) in cl.omin.iter().enumerate() {
        for c in 0u16..4096 { if cl.stab_b[b as usize].iter().all(|&g| cl.act_c(g as usize, c) >= c) { cmin[i][(c >> 6) as usize] |= 1u64 << (c & 63); } }
    }
    cl.cmin = cmin;
    cl
}
impl Sys {
    // does b solve every equation (all with right side 0)?
    #[inline] pub fn holds0(&self, b: u16) -> bool { for h in 0..self.n { if self.m[h] != 0 && (self.m[h] & b).count_ones() & 1 == 1 { return false; } } true }
}

pub struct Solver<'a> {
    pub cl: &'a Class, pub r: usize, a: [usize; MAXR], pub xl: usize, grp: [usize; MAXR], gsz: [usize; MAXR],
    xs: [&'a [u16]; MAXR],               // the functionals X < XL with X(a_l) = 1
    res: Vec<[u16; 16]>, rest: Vec<[u16; 16]>, pub u: Vec<u32>, inf: Vec<Info>,
    rkf: Vec<u16>,                       // per functional: its rank (low byte), bit 8: inf[x] describes its residual, bit 9:
                                         // inf[x] describes the parent's residual and vinf[x] the step to the node's (only
                                         // during the test of one term in child)
    vinf: Vec<VInfo>, pb: u16, pc: u16,  // the pair of the child that the virtual information belongs to
    novirt: bool,                        // CSOLVE_NOVIRT: no virtual information (the eliminations of update_lazy for all)
    assigned: u32, pub bb: [u16; MAXR], pub cc: [u16; MAXR],
    pub nodes: u64, pub maxnodes: u64, pub aborted: bool, pub found: bool, pub t0: std::time::Instant, pub tlim: f64,
    check: bool,                         // CSOLVE_CHECK: also run his after-step rank check (it never fails: Lemma 6.1)
    pairsym: bool,                       // --pairsym: the symmetry of the pairs (b, c) under GL4 beyond his root rule
    gauge: bool,                         // --gauge: the terms with one first factor have their b in reduced echelon form (set_gauge)
    fullmin: usize,                      // expand: from this number of children on, the functionals of the branching term get their information
    lastdead: [std::cell::Cell<u8>; MAXR + 1], // per depth: the term without a candidate at the last dead node (255: none)
    alive_run: [std::cell::Cell<u8>; MAXR + 1], // per depth: how many nodes in a row had a candidate for every term (choose)
    bl: Vec<u16>, cl_buf: Vec<u16>, bsys: Vec<(u32, Sys)>,
    saved: Vec<(u16, Info)>,             // the information that the nodes on the path replaced
    saved_rk: Vec<u32>,                  // the entries of rkf that they replaced (x << 16 | old entry)
    hf: Vec<usize>, hb: Vec<usize>,      // buffers of children and list
    bcache: Vec<(u16, u16, u16)>,        // per depth of a node and functional x: for the b of its last child that read x,
                                         // (b, a left kernel vector y0 with y0 . b = 1 or 0, v with M v = b when y0 = 0)
    cands: Vec<Vec<(u16, u16)>>,         // the candidate lists, by depth
    // the all-completions mode (exp/allcomp.rs): every completion goes to allsol with (a, b, c), and the search goes on
    // unless it returns true; nsol counts them.  None (the default): the first completion ends the search.
    pub allsol: Option<Box<dyn FnMut(&[usize], &[u16], &[u16]) -> bool + Send + 'a>>,
    pub nsol: u64,
    pub prof: Option<Box<Prof>>,          // runs/hardprof: counters (None: off)
    pub cst: [std::cell::Cell<u64>; 16], pub pretest: std::cell::Cell<bool>, pub al: std::cell::Cell<usize>,
}

impl<'a> Solver<'a> {
    pub fn new(cl: &'a Class, maxnodes: u64, tlim: f64, pairsym: bool) -> Solver<'a> {
        Solver { cl, r: 0, a: [0; MAXR], xl: 0, grp: [0; MAXR], gsz: [0; MAXR], xs: [&[]; MAXR], res: vec![], rest: vec![], u: vec![], inf: vec![], rkf: vec![], saved_rk: Vec::with_capacity(1 << 14),
                 vinf: vec![], pb: 0, pc: 0, novirt: std::env::var("CSOLVE_NOVIRT").is_ok(), hf: Vec::new(), hb: Vec::new(), bcache: vec![],
                 assigned: 0, bb: [0; MAXR], cc: [0; MAXR], nodes: 0, maxnodes, aborted: false, found: false, t0: std::time::Instant::now(), tlim,
                 check: std::env::var("CSOLVE_CHECK").is_ok(), pairsym, gauge: false, fullmin: std::env::var("CSOLVE_FULLMIN").ok().and_then(|s| s.parse().ok()).unwrap_or(4), lastdead: std::array::from_fn(|_| std::cell::Cell::new(255u8)), alive_run: std::array::from_fn(|_| std::cell::Cell::new(0u8)), bl: Vec::with_capacity(4096), cl_buf: Vec::with_capacity(4096), bsys: Vec::with_capacity(4096),
                 saved: Vec::with_capacity(4096), cands: (0..MAXR + 1).map(|_| Vec::new()).collect(), allsol: None, nsol: 0, prof: None, cst: std::array::from_fn(|_| std::cell::Cell::new(0)), pretest: std::cell::Cell::new(false), al: std::cell::Cell::new(0) }
    }

    // a new leaf with the first factors a; false: some functional X has rank T(X) > u_X (a hyperplane fail)
    pub fn begin(&mut self, a: &[usize]) -> bool {
        let cl = self.cl; let r = a.len(); assert!(r >= 1 && r <= MAXR);
        let or_a = a.iter().fold(0usize, |s, &x| s | x);
        let mut xl = cl.xlt; while xl < 512 && (or_a >> xl.trailing_zeros()) != 0 { xl <<= 1; }
        if xl != self.xl {
            self.res.clear(); self.res.extend_from_slice(&cl.tx[..xl]); self.rest.clear(); self.rest.extend_from_slice(&cl.txt[..xl]);
            self.inf.clear(); self.inf.extend_from_slice(&cl.inf[..xl]); self.u.clear(); self.u.resize(xl, 0); self.xl = xl;
            self.rkf.clear(); self.rkf.extend(cl.inf[..xl].iter().map(|i| i.rk as u16 | 0x100));
            self.vinf.clear(); self.vinf.resize(xl, VInfo::default());
            self.bcache.clear(); self.bcache.resize((MAXR + 2) * xl, (0, 0, 0));
        } else if self.check {
            // every search leaves the residuals and the information as the class has them
            for x in 0..xl { assert!(self.res[x] == cl.tx[x] && self.rest[x] == cl.txt[x] && self.rkf[x] == cl.inf[x].rk as u16 | 0x100 && self.inf[x].rk == cl.inf[x].rk && self.inf[x].lker == cl.inf[x].lker
                && self.inf[x].cb == cl.inf[x].cb && self.inf[x].cc == cl.inf[x].cc && self.inf[x].rker == cl.inf[x].rker, "the state of the solver was not restored"); }
        }
        self.r = r; self.a[..r].copy_from_slice(a);
        for l in 0..r { self.grp[l] = l; for l2 in 0..l { if a[l2] == a[l] { self.grp[l] = self.grp[l2]; break; } } }
        for l in 0..r { self.gsz[l] = 0; }
        for l in 0..r { self.gsz[self.grp[l]] += 1; }
        let k = xl.trailing_zeros() as usize;
        for l in 0..r { self.xs[l] = &cl.xs[k][a[l]]; }
        for x in self.u.iter_mut() { *x = 0; }
        for l in 0..r { for &x in self.xs[l].iter() { self.u[x as usize] += 1; } }
        self.assigned = 0; self.nodes = 0; self.aborted = false; self.found = false; self.saved.clear(); self.saved_rk.clear(); self.t0 = std::time::Instant::now();
        self.nsol = 0;
        for c in self.lastdead.iter() { c.set(255); }
        for c in self.alive_run.iter() { c.set(0); }
        (1..xl).all(|x| cl.rank[x] <= self.u[x])
    }

    #[inline] fn outer(b: u16, c: u16) -> ([u16; 16], [u16; 16]) {
        let mut r = [0u16; 16]; let mut q = [0u16; 16];
        for y in 0..NB { r[y] = if (b >> y) & 1 == 1 { c } else { 0 }; }
        for z in 0..NC { q[z] = if (c >> z) & 1 == 1 { b } else { 0 }; }
        (r, q)
    }
    // b c^T into the residuals of the functionals of term l (and out of them: the same XOR)
    #[inline] fn apply_res(&mut self, l: usize, b: u16, c: u16) {
        let (r, q) = Self::outer(b, c);
        for &x in self.xs[l].iter() {
            let x = x as usize;
            let (rx, qx) = (&mut self.res[x], &mut self.rest[x]);
            for k in 0..16 { rx[k] ^= r[k]; qx[k] ^= q[k]; }
        }
    }
    // the unassigned terms of the functionals of term l, when l becomes assigned and when it is free again
    #[inline] fn dec_u(&mut self, l: usize) { for &x in self.xs[l].iter() { self.u[x as usize] -= 1; } }
    #[inline] fn inc_u(&mut self, l: usize) { for &x in self.xs[l].iter() { self.u[x as usize] += 1; } }
    #[inline] fn apply(&mut self, l: usize, b: u16, c: u16) { self.apply_res(l, b, c); self.dec_u(l); }
    #[inline] fn unapply(&mut self, l: usize, b: u16, c: u16) { self.apply_res(l, b, c); self.inc_u(l); }
    #[inline] fn check_after(&self, l: usize) -> bool { self.xs[l].iter().all(|&x| rank_rows(&self.res[x as usize][..NB]) <= self.u[x as usize]) }

    pub fn set_gauge(&mut self, on: bool) { self.gauge = on; }

    // --gauge.  The terms of a group (one first factor a, k terms) enter the equations only through the matrix
    // M = sum b_i c_i^T.  When no decomposition with fewer terms than the leaf exists (a raise: the length of the leaf is
    // the proved bound of the class), M has rank k in every completion, and the pairs with this M are exactly the
    // (B G, C G^-T), G in GL_k.  One of them has the b_i, in the order of the terms, as the reduced echelon basis of
    // their span: the leading bits increase, and no b_i has the leading bit of another.  Only that one is searched.
    // For term l this gives: the bits that b must not have (the leading bits of the assigned terms of the group before
    // l), and the places that the leading bit of b may take (room for the terms before and after it, above the leading
    // bits of the assigned ones before it, below those of the assigned ones after it and at none of their bits).
    #[inline] fn gauge_of(&self, l: usize) -> (u16, u16) {
        let g = self.grp[l];
        let (mut below, mut above) = (0i32, 0i32);
        for t in 0..self.r { if t != l && self.grp[t] == g { if t < l { below += 1; } else { above += 1; } } }
        let (mut lo, mut hi) = (below, NB as i32 - 1 - above);
        let (mut zero, mut forbid) = (0u16, 0u16);
        let mut p = 0i32;
        for t in 0..self.r { if self.grp[t] == g {
            if t != l && (self.assigned >> t) & 1 == 1 {
                let h2 = 15 - self.bb[t].leading_zeros() as i32;
                if t < l { zero |= 1 << h2; lo = lo.max(h2 + (below - p)); }
                else { forbid |= self.bb[t]; hi = hi.min(h2 - (p - below)); }
            }
            p += 1;
        } }
        if lo > hi { return (zero, 0); }
        let allowed = ((((1u32 << (hi + 1)) - 1) as u16) & !(((1u32 << lo) - 1) as u16)) & !forbid;
        (zero, allowed)
    }

    // the tight functionals of term l (u_X = rank) and those with slack 1, and the two linear systems of the tight ones:
    // b is orthogonal to every left kernel, c to every right kernel
    #[inline] fn systems(&self, l: usize, tight: &mut [u16; 256], s1: &mut [u16; 256]) -> (usize, usize, Sys, Sys) {
        let (mut nt, mut ns) = (0, 0);
        for &x in self.xs[l].iter() { let s = self.u[x as usize] as i64 - (self.rkf[x as usize] & 255) as i64; if s == 0 { tight[nt] = x; nt += 1; } else if s == 1 { s1[ns] = x; ns += 1; } }
        let mut bs = Sys::new(NB);
        for &x in &tight[..nt] { let i = &self.inf[x as usize]; for k in 0..i.nlk { bs.add(i.lker[k], 0); } }
        if self.gauge && self.gsz[self.grp[l]] > 1 { let (mut z, _) = self.gauge_of(l); while z != 0 { let h = z.trailing_zeros(); bs.add(1 << h, 0); z &= z - 1; } }
        let mut base = Sys::new(NC);
        for &x in &tight[..nt] { let i = &self.inf[x as usize]; for k in 0..i.nrk { base.add(i.rker[k], 0); } }
        (nt, ns, bs, base)
    }

    // the rank of the first of the two systems alone (choose orders the terms by it)
    #[inline] fn bs_rank(&self, l: usize) -> usize {
        let mut bs = Sys::new(NB);
        for &x in self.xs[l].iter() { let x = x as usize; if self.u[x] == (self.rkf[x] & 255) as u32 { let i = &self.inf[x]; for k in 0..i.nlk { bs.add(i.lker[k], 0); } } }
        if self.gauge && self.gsz[self.grp[l]] > 1 { let (mut z, _) = self.gauge_of(l); while z != 0 { let h = z.trailing_zeros(); bs.add(1 << h, 0); z &= z - 1; } }
        bs.rank()
    }

    // the system of the c that go with b: for a tight X the combination x_X(b) has c . x = 1; for an X with slack 1 and
    // b outside its column space, c lies in its row space.  Here at the root, for the orbit-minimal b at place bi: the
    // combinations come from the class's table
    #[inline] fn csys_root(&self, bi: usize, base: &Sys, tight: &[u16], s1: &[u16]) -> Option<Sys> {
        let mut s = *base; let cl = self.cl;
        for &x in tight { let xx = cl.xcol[x as usize][bi]; if xx == NOCOL { return None; } s.add(xx, 1); if s.bad { return None; } }
        for &x in s1 { if cl.xcol[x as usize][bi] == NOCOL { let i = &cl.inf[x as usize]; for k in 0..i.nrk { s.add(i.rker[k], 0); } if s.bad { return None; } } }
        Some(s)
    }

    // the number of candidate pairs of term l, as his candidates(l, nullptr, cap, sym): exact up to cap, else > cap.
    // sym (the root): only the b that are the smallest of their orbit, 15 of them.  Else the b run over the solutions
    // of the system of the tight functionals by a Gray code; along it, the combination x_X(b) of each tight X and the
    // left-kernel products of each slack-1 X change by one XOR (both are linear in b).
    fn count(&self, l: usize, cap: u64, sym: bool) -> u64 {
        let mut tight = [0u16; 256]; let mut s1 = [0u16; 256];
        if sym {
            let (nt, ns, bs, base) = self.systems(l, &mut tight, &mut s1);
            if bs.bad { return 0; }
            let mut tot = 0u64;
            for (bi, &b) in self.cl.omin.iter().enumerate() {
                if !bs.holds0(b) { continue; }
                if let Some(s) = self.csys_root(bi, &base, &tight[..nt], &s1[..ns]) { tot += 1u64 << (NC - s.rank()); if tot > cap { return tot; } }
            }
            return tot;
        }
        // Below the root.  The same numbers as the first version of this routine (a Gray code over the b, and for each
        // b the system of its c in the 12 coordinates), with less work:
        //  - no b (the left kernels of the tight functionals span everything): 0, before anything else is built;
        //  - the c live in the null space of the right kernels of the tight functionals: with coordinates in a basis
        //    of it (cbas; nc of them) every system of a b is a system in nc unknowns; no such c and a tight
        //    functional: 0;
        //  - the equation of a tight functional X is bilinear: c . x_X(b) = 1 with x_X linear in b.  As forms on
        //    (the b) x (the c) the equations are reduced by elimination once: a combination that gives the zero form
        //    with right side 1 means 0 for every b (most dead nodes end here), and the dependent ones are dropped;
        //  - the right kernel of a functional with slack 1 enters as its nonzero coordinates only, made at its first
        //    use.
        let (mut nt, mut ns) = (0usize, 0usize);
        for &x in self.xs[l].iter() { let s = self.u[x as usize] as i64 - (self.rkf[x as usize] & 255) as i64; if s == 0 { tight[nt] = x; nt += 1; } else if s == 1 { s1[ns] = x; ns += 1; } }
        if self.pretest.get() { let al = self.al.get(); for &x in &tight[..nt] { let q = if (al & x as usize).count_ones() & 1 == 1 { 15 } else { 14 }; self.cst[q].set(self.cst[q].get() + 1); } }
        let mut bs = Sys::new(NB); let mut kv = [0u16; 16];
        for &x in &tight[..nt] { let lk = self.lker_ref(x as usize, &mut kv); for &y in lk { bs.add(y, 0); } if !lk.is_empty() && bs.rank() == NB { self.st(4); return 0; } }
        let gz = self.gauge && self.gsz[self.grp[l]] > 1;
        let (gzero, allowed) = if gz { self.gauge_of(l) } else { (0, 0) };
        if gz { let mut z = gzero; while z != 0 { let h = z.trailing_zeros(); bs.add(1 << h, 0); z &= z - 1; } }
        let mut basis = [0u16; 16]; let nf = bs.null_basis(&mut basis);
        if nf == 0 { self.st(5); return 0; }
        if gz && allowed == 0 { self.st(6); return 0; }
        let mut base = Sys::new(NC);
        for &x in &tight[..nt] { let rk = self.rker_ref(x as usize, &mut kv); for &z in rk { base.add(z, 0); } if !rk.is_empty() && base.rank() == NC { self.st(7); return 0; } }
        let mut cbas = [0u16; 16]; let nc = base.null_basis(&mut cbas);
        // as the first version: at most 64 tight functionals and 64 with slack 1 are read per b
        let nt = nt.min(64); let ns = ns.min(64);
        if nt > 0 && nc == 0 { self.st(8); return 0; }
        // the forms: g[q][j] has, at bit i, cbas[i] . x_q(basis[j]); a row of the elimination is the nf pieces of nc
        // bits in three words, with its right side
        let mut g = [[0u16; 16]; 64]; let mut rho = [0u8; 64]; let mut m = 0usize;
        {
            let mut rows = [[0u64; 3]; 64]; let mut piv = [255u8; 192];
            for q in 0..nt {
                let xq = tight[q] as usize;
                let mut gq = [0u16; 16]; let mut v = [0u64; 3];
                for j in 0..nf {
                    let xv = self.solve_of(xq, basis[j]);
                    let mut w = 0u16; for k in 0..nc { w |= (((cbas[k] & xv).count_ones() & 1) as u16) << k; }
                    gq[j] = w;
                    let bit = j * nc; v[bit >> 6] |= (w as u64) << (bit & 63); if (bit & 63) + nc > 64 { v[(bit >> 6) + 1] |= (w as u64) >> (64 - (bit & 63)); }
                }
                let mut r = 1u8;
                loop {
                    let h = if v[2] != 0 { 191 - v[2].leading_zeros() as usize } else if v[1] != 0 { 127 - v[1].leading_zeros() as usize } else if v[0] != 0 { 63 - v[0].leading_zeros() as usize } else { 255 };
                    if h == 255 { if r == 1 { self.st(9); return 0; } break; }
                    let pq = piv[h] as usize;
                    if pq == 255 { piv[h] = m as u8; rows[m] = v; g[m] = gq; rho[m] = r; m += 1; break; }
                    for k in 0..3 { v[k] ^= rows[pq][k]; }
                    for j in 0..nf { gq[j] ^= g[pq][j]; }
                    r ^= rho[pq];
                }
            }
        }
        // the functionals with slack 1: b is outside the column space when it is not orthogonal to the left kernel; then
        // c must be orthogonal to the right kernel (ks: its nonzero coordinates, made at the first use).  Most counts
        // end after a few b: the first DIRECT of them read the left kernels themselves; a longer run makes the table
        // mb (per basis vector of the b its products with the left kernels) and goes on by one XOR a functional
        const DIRECT: u32 = 16;
        let mut mb = [[0u16; 16]; 64]; let mut table = false;
        let mut ks = [[0u16; 12]; 64]; let mut nks = [255u8; 64];
        let mut wcur = [0u16; 64]; let mut mcur = [0u16; 64];
        let mut tot = 0u64; let mut b = 0u16;
        for gc in 1u32..(1u32 << nf) {
            let j = gc.trailing_zeros() as usize;
            b ^= basis[j];
            for q in 0..m { wcur[q] ^= g[q][j]; }
            if table { for q in 0..ns { mcur[q] ^= mb[q][j]; } }
            else if gc > DIRECT {
                for q in 0..ns { let lk = self.lker_ref(s1[q] as usize, &mut kv);
                    for jj in 0..nf { let mut w = 0u16; for (k, &y) in lk.iter().enumerate() { w |= (((basis[jj] & y).count_ones() & 1) as u16) << k; } mb[q][jj] = w; }
                    let mut w = 0u16; for (k, &y) in lk.iter().enumerate() { w |= (((b & y).count_ones() & 1) as u16) << k; } mcur[q] = w; }
                table = true;
            }
            if gz && (allowed >> (15 - b.leading_zeros())) & 1 == 0 { continue; }
            // the system of the coordinates of c: echelon rows by leading bit, with their right sides
            let mut sm = [0u16; 16]; let mut sr = 0u16; let mut rank = 0usize; let mut bad = false;
            for q in 0..m {
                let (mut w, mut r) = (wcur[q], rho[q] as u16);
                while w != 0 { let h = 15 - w.leading_zeros() as usize; if sm[h] == 0 { sm[h] = w; sr |= r << h; rank += 1; break; } w ^= sm[h]; r ^= (sr >> h) & 1; }
                if w == 0 && r != 0 { bad = true; break; }
            }
            if bad { continue; }
            for q in 0..ns { if if table { mcur[q] != 0 } else { self.lker_ref(s1[q] as usize, &mut kv).iter().any(|&y| (b & y).count_ones() & 1 == 1) } {
                if nks[q] == 255 {
                    // the right kernel of this functional in the coordinates, as independent rows
                    let nk = self.rker_of(s1[q] as usize, &mut kv); let mut e = [0u16; 16]; let mut n = 0usize;
                    for k in 0..nk {
                        let mut w = 0u16; for kk in 0..nc { w |= (((cbas[kk] & kv[k]).count_ones() & 1) as u16) << kk; }
                        while w != 0 { let h = 15 - w.leading_zeros() as usize; if e[h] == 0 { e[h] = w; ks[q][n] = w; n += 1; break; } w ^= e[h]; }
                    }
                    nks[q] = n as u8;
                }
                for k in 0..nks[q] as usize {
                    let (mut w, mut r) = (ks[q][k], 0u16);
                    while w != 0 { let h = 15 - w.leading_zeros() as usize; if sm[h] == 0 { sm[h] = w; sr |= r << h; rank += 1; break; } w ^= sm[h]; r ^= (sr >> h) & 1; }
                    if w == 0 && r != 0 { bad = true; break; }
                }
                if bad { break; }
            } }
            if bad { continue; }
            tot += 1u64 << (nc - rank);
            if tot > cap { self.st(11); return tot; }
        }
        if tot == 0 { self.st(10); } else { self.st(11); }
        tot
    }
    #[inline] fn st(&self, k: usize) { if self.pretest.get() { self.cst[k].set(self.cst[k].get() + 1); } }

    // the candidate pairs of term l in his order (b in his solutions order, then c in his solutions order, c != 0);
    // rootsym: the pair symmetry at the root (b is orbit-minimal: keep the c that the stabilizer of b does not lower)
    // hf (below the root): the elements of GL4 that fix every assigned pair, when the pair symmetry holds for l and
    // there is more than the identity: a pair is listed only when none of them lowers it (key b * 4096 + c).  An
    // element that lowers b ends all pairs with this b before their c are made; one that raises b cannot lower a pair
    fn list(&mut self, l: usize, sym: bool, rootsym: bool, hf: &[usize], out: &mut Vec<(u16, u16)>) {
        let mut tight = [0u16; 256]; let mut s1 = [0u16; 256];
        let (nt, ns, bs, base) = self.systems(l, &mut tight, &mut s1);
        let mut bl = std::mem::take(&mut self.bl); let mut cl = std::mem::take(&mut self.cl_buf);
        bl.clear();
        if sym {
            // his order of the solutions of bs: by the bits of b at the free places, the lowest place first
            if !bs.bad {
                let mut key = [0u32; 16]; let mut n = 0;
                for &b in self.cl.omin.iter() { if bs.holds0(b) {
                    let (mut k, mut i) = (0u32, 0); for h in 0..NB { if bs.m[h] == 0 { k |= (((b >> h) & 1) as u32) << i; i += 1; } }
                    key[n] = (k << 12) | b as u32; n += 1; } }
                key[..n].sort_unstable();
                for &k in &key[..n] { bl.push((k & 4095) as u16); }
            }
        } else {
            // the b with a c by the Gray code of count(); then his order of the b: by their bits at the free places
            // as count(): at most 64 tight functionals and 64 with slack 1 are read (the tables below); the others are left
            // out, which keeps every pair that all of them allow (a quotient by a line or a point has terms with more)
            let nt = nt.min(64); let ns = ns.min(64);
            let mut bsys = std::mem::take(&mut self.bsys); bsys.clear();
            let mut basis = [0u16; 16]; let nf = bs.null_basis(&mut basis);
            let mut xb = [[0u16; 16]; 64]; let mut mb = [[0u16; 16]; 64];
            for j in 0..nf {
                for (q, &x) in tight[..nt].iter().enumerate() { xb[q][j] = in_col(&self.inf[x as usize], basis[j]).expect("a solution of bs lies in every tight column space"); }
                for (q, &x) in s1[..ns].iter().enumerate() { let i = &self.inf[x as usize]; let mut m = 0u16; for k in 0..i.nlk { m |= (((basis[j] & i.lker[k]).count_ones() & 1) as u16) << k; } mb[q][j] = m; }
            }
            let mut xcur = [0u16; 64]; let mut mcur = [0u16; 64]; let mut b = 0u16;
            let gz = self.gauge && self.gsz[self.grp[l]] > 1; let allowed = if gz { self.gauge_of(l).1 } else { 0 };
            for g in 1u32..(1u32 << nf) {
                let j = g.trailing_zeros() as usize;
                b ^= basis[j];
                for q in 0..nt { xcur[q] ^= xb[q][j]; }
                for q in 0..ns { mcur[q] ^= mb[q][j]; }
                if gz && (allowed >> (15 - b.leading_zeros())) & 1 == 0 { continue; }
                let mut s = base;
                for q in 0..nt { s.add(xcur[q], 1); if s.bad { break; } }
                if s.bad { continue; }
                for q in 0..ns { if mcur[q] != 0 { let i = &self.inf[s1[q] as usize]; for k in 0..i.nrk { s.add(i.rker[k], 0); } if s.bad { break; } } }
                if s.bad { continue; }
                let (mut k, mut i) = (0u32, 0); for h in 0..NB { if bs.m[h] == 0 { k |= (((b >> h) & 1) as u32) << i; i += 1; } }
                bsys.push(((k << 12) | b as u32, s));
            }
            bsys.sort_unstable_by_key(|e| e.0);
            let mut hb = std::mem::take(&mut self.hb);
            for &(k, s) in bsys.iter() {
                let b = (k & 4095) as u16;
                if hf.is_empty() {
                    s.solutions(&mut cl);
                    for &c in cl.iter() { if c != 0 { out.push((b, c)); } }
                } else {
                    hb.clear(); let mut lower = false;
                    for &g in hf.iter() { let b2 = self.cl.act_b(g, b); if b2 < b { lower = true; break; } if b2 == b { hb.push(g); } }
                    if lower { continue; }
                    s.solutions(&mut cl);
                    for &c in cl.iter() { if c != 0 && hb.iter().all(|&g| self.cl.act_c(g, c) >= c) { out.push((b, c)); } }
                }
            }
            self.hb = hb;
            self.bsys = bsys; self.bl = bl; self.cl_buf = cl;
            return;
        }
        for &b in bl.iter() {
            if b == 0 { continue; }
            if let Some(s) = self.csys_root(self.cl.omin_idx[b as usize] as usize, &base, &tight[..nt], &s1[..ns]) {
                s.solutions(&mut cl);
                if rootsym { let m = &self.cl.cmin[self.cl.omin_idx[b as usize] as usize]; for &c in cl.iter() { if c != 0 && (m[(c >> 6) as usize] >> (c & 63)) & 1 == 1 { out.push((b, c)); } } }
                else { for &c in cl.iter() { if c != 0 { out.push((b, c)); } } }
            }
        }
        self.bl = bl; self.cl_buf = cl;
    }

    // a group of equal cosets with assigned and unassigned members
    fn mixed_group(&self) -> bool {
        (0..self.r).any(|g| self.grp[g] == g && self.gsz[g] > 1 && {
            let mut na = 0; let mut n = 0;
            for t in 0..self.r { if self.grp[t] == g { n += 1; if (self.assigned >> t) & 1 == 1 { na += 1; } } }
            na > 0 && na < n })
    }

    // The information of a functional has two parts: its rank with the mark "inf[x] describes the residual" (rkf), and
    // inf[x] itself (bases and kernels), which the counts read only at slack 0 or 1.  Every write keeps the old value
    // on a stack of the node that writes (restore gives it back when the node ends).
    #[inline] fn set_rk(&mut self, x: usize, v: u16) { self.saved_rk.push((x as u32) << 16 | self.rkf[x] as u32); self.rkf[x] = v; }
    #[inline] fn set_full(&mut self, x: usize, i: Info) { self.saved.push((x as u16, self.inf[x])); self.set_rk(x, i.rk as u16 | 0x100); self.inf[x] = i; }
    #[inline] fn frame(&self) -> (usize, usize) { (self.saved_rk.len(), self.saved.len()) }
    #[inline] fn restore(&mut self, sb: (usize, usize)) {
        while self.saved_rk.len() > sb.0 { let e = self.saved_rk.pop().unwrap(); self.rkf[(e >> 16) as usize] = e as u16; }
        while self.saved.len() > sb.1 { let (x, i) = self.saved.pop().unwrap(); self.inf[x as usize] = i; }
    }
    // the residual of x is the state's
    #[inline] fn update_info(&mut self, x: usize) {
        if self.u[x] == 0 { self.set_rk(x, 0); return; }
        let rk = rank_rows(&self.res[x][..NB]);
        if self.u[x] <= rk + 1 { let i = info(&self.res[x], &self.rest[x]); debug_assert_eq!(i.rk, rk); self.set_full(x, i); }
        else { self.set_rk(x, rk as u16); }
    }
    // the residual of x is the state's plus b c^T (a child whose pair is not in the residuals yet).  When inf[x]
    // describes M, the state's residual, the rank of M + b c^T follows without an elimination: with b = M v when b is
    // in the column space, it is rank M + 1 when b is outside the column space and c outside the row space,
    // rank M - 1 when both are inside and c . v = 1, and rank M otherwise.  (c is in the row space when it is
    // orthogonal to the right kernel; c . v does not depend on the choice of v then.)
    #[inline] fn update_lazy(&mut self, x: usize, b: u16, c: u16) {
        if self.u[x] == 0 { self.set_rk(x, 0); return; }
        let e = self.rkf[x];
        let rk = if e & 0x100 != 0 {
            let p = &self.inf[x];
            let mut bin = true; for k in 0..p.nlk { if (b & p.lker[k]).count_ones() & 1 == 1 { bin = false; break; } }
            let mut cin = true; for k in 0..p.nrk { if (c & p.rker[k]).count_ones() & 1 == 1 { cin = false; break; } }
            let r0 = (e & 255) as u32;
            if bin != cin { r0 } else if !bin { r0 + 1 } else if (c & in_col(p, b).expect("b is orthogonal to the left kernel")).count_ones() & 1 == 1 { r0 - 1 } else { r0 }
        } else {
            let mut row = self.res[x]; for y in 0..NB { if (b >> y) & 1 == 1 { row[y] ^= c; } }
            rank_rows(&row[..NB])
        };
        if self.u[x] <= rk + 1 {
            let (mut row, mut col) = (self.res[x], self.rest[x]);
            for y in 0..NB { if (b >> y) & 1 == 1 { row[y] ^= c; } }
            for z in 0..NC { if (c >> z) & 1 == 1 { col[z] ^= b; } }
            let i = info(&row, &col); assert_eq!(i.rk, rk, "the rank-one rule and the elimination disagree");
            self.set_full(x, i);
        } else { self.set_rk(x, rk as u16); }
    }
    // As update_lazy, but at slack 0 or 1 no elimination: the information stays the parent's, and vinf[x] says how
    // the kernels and the solutions of M + b c^T follow from it (lker_of, rker_of, solve_of read it).  Only for the
    // functionals that the test of one term reads; materialize replaces it when the child lives on.
    #[inline] fn update_virtual(&mut self, x: usize, b: u16, c: u16, pd: usize) {
        if self.u[x] == 0 { self.set_rk(x, 0); return; }
        let e = self.rkf[x];
        if e & 0x100 == 0 || self.novirt { self.update_lazy(x, b, c); return; }
        let p = &self.inf[x]; let r0 = (e & 255) as u32;
        // what depends on b alone is kept: the children of a node come in runs of one b
        let ce = &mut self.bcache[pd * self.xl + x];
        if ce.0 != b {
            let mut y0 = 0u16; for k in 0..p.nlk { if (b & p.lker[k]).count_ones() & 1 == 1 { y0 = p.lker[k]; break; } }
            *ce = (b, y0, if y0 == 0 { in_col(p, b).expect("b is orthogonal to the left kernel") } else { 0 });
        }
        let (y0, mut v) = (ce.1, ce.2);
        let mut k0 = 0u16; for k in 0..p.nrk { if (c & p.rker[k]).count_ones() & 1 == 1 { k0 = p.rker[k]; break; } }
        let (bin, cin) = (y0 == 0, k0 == 0);
        let (case, rk) = if !bin && !cin { (1u8, r0 + 1) } else if !bin { (3, r0) } else if !cin { (2, r0) } else if (c & v).count_ones() & 1 == 1 { (5, r0 - 1) } else { (4, r0) };
        if self.u[x] > rk + 1 { self.set_rk(x, rk as u16); return; }
        if case == 2 && (c & v).count_ones() & 1 == 1 { v ^= k0; }
        let mut w = 0u16;
        if case == 3 || case == 5 { w = in_row(p, c).expect("c is orthogonal to the right kernel"); if case == 3 && (w & b).count_ones() & 1 == 0 { w ^= y0; } }
        self.vinf[x] = VInfo { case, v, w, k0, y0 };
        self.set_rk(x, rk as u16 | 0x200);
    }
    // the virtual information of x becomes that of an elimination on the child's residual
    #[inline] fn materialize(&mut self, x: usize, b: u16, c: u16) {
        if self.rkf[x] & 0x200 == 0 { return; }
        let (mut row, mut col) = (self.res[x], self.rest[x]);
        for y in 0..NB { if (b >> y) & 1 == 1 { row[y] ^= c; } }
        for z in 0..NC { if (c >> z) & 1 == 1 { col[z] ^= b; } }
        let i = info(&row, &col); assert_eq!(i.rk as u16, self.rkf[x] & 255, "the rank-one rule and the elimination disagree");
        self.set_full(x, i);
    }
    // a basis of the left kernel of the functional x at the node; of its right kernel; x with (residual) x = bq for
    // a bq in its column space
    #[inline] fn lker_of(&self, x: usize, out: &mut [u16; 16]) -> usize {
        let p = &self.inf[x];
        if self.rkf[x] & 0x200 == 0 { *out = p.lker; return p.nlk; }
        let vi = &self.vinf[x];
        match vi.case {
            1 | 3 => {
                let mut n = 0; let mut first = true;
                for k in 0..p.nlk { let y = p.lker[k];
                    if (y & self.pb).count_ones() & 1 == 0 { out[n] = y; n += 1; } else if first { first = false; } else { out[n] = y ^ vi.y0; n += 1; } }
                if vi.case == 3 { out[n] = vi.w; n += 1; }
                n }
            5 => { *out = p.lker; out[p.nlk] = vi.w; p.nlk + 1 }
            _ => { *out = p.lker; p.nlk }
        }
    }
    #[inline] fn lker_ref<'b>(&'b self, x: usize, buf: &'b mut [u16; 16]) -> &'b [u16] {
        if self.rkf[x] & 0x200 == 0 { let p = &self.inf[x]; &p.lker[..p.nlk] } else { let n = self.lker_of(x, buf); &buf[..n] }
    }
    #[inline] fn rker_ref<'b>(&'b self, x: usize, buf: &'b mut [u16; 16]) -> &'b [u16] {
        if self.rkf[x] & 0x200 == 0 { let p = &self.inf[x]; &p.rker[..p.nrk] } else { let n = self.rker_of(x, buf); &buf[..n] }
    }
    #[inline] fn rker_of(&self, x: usize, out: &mut [u16; 16]) -> usize {
        let p = &self.inf[x];
        if self.rkf[x] & 0x200 == 0 { *out = p.rker; return p.nrk; }
        let vi = &self.vinf[x];
        match vi.case {
            1 => {
                let mut n = 0; let mut first = true;
                for k in 0..p.nrk { let z = p.rker[k];
                    if (z & self.pc).count_ones() & 1 == 0 { out[n] = z; n += 1; } else if first { first = false; } else { out[n] = z ^ vi.k0; n += 1; } }
                n }
            2 => { for k in 0..p.nrk { let z = p.rker[k]; out[k] = if (z & self.pc).count_ones() & 1 == 1 { z ^ vi.v } else { z }; } p.nrk }
            5 => { *out = p.rker; out[p.nrk] = vi.v; p.nrk + 1 }
            _ => { *out = p.rker; p.nrk }
        }
    }
    #[inline] fn solve_of(&self, x: usize, bq: u16) -> u16 {
        let p = &self.inf[x];
        if self.rkf[x] & 0x200 == 0 { return in_col(p, bq).expect("a solution of bs lies in every tight column space"); }
        let vi = &self.vinf[x];
        match vi.case {
            1 => { let beta = (vi.y0 & bq).count_ones() & 1;
                   let x0 = in_col(p, if beta == 1 { bq ^ self.pb } else { bq }).expect("a solution of bs lies in every tight column space");
                   if beta ^ ((self.pc & x0).count_ones() & 1) == 1 { x0 ^ vi.k0 } else { x0 } }
            2 | 4 => { let x0 = in_col(p, bq).expect("a solution of bs lies in every tight column space"); if (self.pc & x0).count_ones() & 1 == 1 { x0 ^ vi.v } else { x0 } }
            3 => match in_col(p, bq) { Some(x0) => x0, None => in_col(p, bq ^ self.pb).expect("a solution of bs lies in every tight column space") },
            _ => in_col(p, bq).expect("a solution of bs lies in every tight column space"),
        }
    }
    // CSOLVE_CHECK: the virtual information of the functionals of term l against eliminations on the child's residuals
    fn check_virtual(&self, l: usize, b: u16, c: u16) {
        for &x in self.xs[l].iter() { let x = x as usize;
            if self.rkf[x] & 0x200 == 0 { continue; }
            let (mut row, mut col) = (self.res[x], self.rest[x]);
            for y in 0..NB { if (b >> y) & 1 == 1 { row[y] ^= c; } }
            for z in 0..NC { if (c >> z) & 1 == 1 { col[z] ^= b; } }
            let i = info(&row, &col);
            assert_eq!((self.rkf[x] & 255) as u32, i.rk, "virtual: the rank is wrong (case {})", self.vinf[x].case);
            let mut kv = [0u16; 16];
            let n = self.lker_of(x, &mut kv);
            assert_eq!(n, NB - i.rk as usize, "virtual: the size of the left kernel (case {})", self.vinf[x].case);
            assert_eq!(rank_rows(&kv[..n]) as usize, n, "virtual: the left kernel is dependent (case {})", self.vinf[x].case);
            for k in 0..n { let mut s = 0u16; for y in 0..NB { if (kv[k] >> y) & 1 == 1 { s ^= row[y]; } } assert_eq!(s, 0, "virtual: a left kernel vector is none (case {})", self.vinf[x].case); }
            let n = self.rker_of(x, &mut kv);
            assert_eq!(n, NC - i.rk as usize, "virtual: the size of the right kernel (case {})", self.vinf[x].case);
            assert_eq!(rank_rows(&kv[..n]) as usize, n, "virtual: the right kernel is dependent (case {})", self.vinf[x].case);
            for k in 0..n { let mut s = 0u16; for z in 0..NC { if (kv[k] >> z) & 1 == 1 { s ^= col[z]; } } assert_eq!(s, 0, "virtual: a right kernel vector is none (case {})", self.vinf[x].case); }
            for k in 0..i.ncb { let xv = self.solve_of(x, i.cb[k]); let mut s = 0u16; for z in 0..NC { if (xv >> z) & 1 == 1 { s ^= col[z]; } } assert_eq!(s, i.cb[k], "virtual: a solution is none (case {})", self.vinf[x].case); }
        }
    }
    // CSOLVE_CHECK: the ranks and the information of the functionals of term l against eliminations on the child's
    // residuals (the state's plus b c^T)
    fn check_lazy(&self, l: usize, b: u16, c: u16) {
        for &x in self.xs[l].iter() { let x = x as usize;
            if self.u[x] == 0 { assert_eq!(self.rkf[x], 0); continue; }
            let (mut row, mut col) = (self.res[x], self.rest[x]);
            for y in 0..NB { if (b >> y) & 1 == 1 { row[y] ^= c; } }
            for z in 0..NC { if (c >> z) & 1 == 1 { col[z] ^= b; } }
            let i = info(&row, &col);
            assert_eq!((self.rkf[x] & 255) as u32, i.rk, "a rank of the rank-one rule is wrong");
            assert!(self.u[x] > i.rk + 1 || self.rkf[x] & 0x100 != 0, "a functional of slack 0 or 1 without its information");
            assert!(self.rkf[x] & 0x200 == 0, "a virtual information is left");
            if self.rkf[x] & 0x100 != 0 { let j = &self.inf[x]; assert!(j.rk == i.rk && j.cb == i.cb && j.cc == i.cc && j.ncb == i.ncb && j.rker == i.rker && j.nrk == i.nrk && j.lker == i.lker && j.nlk == i.nlk && j.rb == i.rb && j.rc == i.rc && j.nrb == i.nrb, "an information is not that of the residual"); }
        }
    }

    // changed: the term that the parent assigned (its functionals are the only ones whose residual changed); none at
    // the root, where the information is the class's
    fn dfs_from(&mut self, depth: usize, changed: usize) {
        if self.aborted || self.found { return; }
        self.nodes += 1;
        if let Some(p) = self.prof.as_mut() { p.nodes_depth[depth] += 1; }
        if self.nodes > self.maxnodes { self.aborted = true; return; }
        if self.nodes & 1023 == 0 && self.t0.elapsed().as_secs_f64() > self.tlim { self.aborted = true; return; }
        let full: u32 = if self.r == 32 { u32::MAX } else { (1u32 << self.r) - 1 };
        if self.assigned == full {
            for x in 1..self.xl { for y in 0..NB { if self.res[x][y] != 0 { return; } } }
            self.completion(); return;
        }
        // the rank of every changed functional; the bases only when its slack u - rank is 0 or 1 (the counts read
        // them only then)
        let sbase = self.frame();
        if changed != usize::MAX {
            // most dead nodes of one parent have the same term without a candidate: its functionals first, then its
            // test (the same test as in choose, so the node is dead exactly when it was before), then the others
            let t = self.lastdead[depth].get() as usize;
            let pre = t < self.r && (self.assigned >> t) & 1 == 0;
            if pre {
                let at = self.a[t];
                for k in 0..self.xs[changed].len() {
                    let x = self.xs[changed][k] as usize;
                    if (at & x).count_ones() & 1 == 1 { self.update_info(x); }
                }
                if self.count(t, 0, false) == 0 { self.restore(sbase); return; }
                for k in 0..self.xs[changed].len() {
                    let x = self.xs[changed][k] as usize;
                    if (at & x).count_ones() & 1 == 0 { self.update_info(x); }
                }
            } else {
            for k in 0..self.xs[changed].len() { let x = self.xs[changed][k] as usize; self.update_info(x); }
            }
        }
        self.node_body(depth);
        self.restore(sbase);
    }

    // A child of a node.  The pair (b, c) of the node's branching term l is in bb and cc, the term is marked as assigned
    // and u counts it out (expand), but the residuals are still the node's: the ranks of the child's functionals come
    // from the node's information (update_lazy), and b c^T goes into the residuals only when the child has children
    // itself.  The tests and their order are those of dfs_from, so the tree is the same.
    fn child(&mut self, depth: usize, l: usize, b: u16, c: u16) {
        if self.aborted || self.found { return; }
        self.nodes += 1;
        if let Some(p) = self.prof.as_mut() { p.nodes_depth[depth] += 1; }
        if self.nodes > self.maxnodes { self.aborted = true; return; }
        if self.nodes & 1023 == 0 && self.t0.elapsed().as_secs_f64() > self.tlim { self.aborted = true; return; }
        let full: u32 = if self.r == 32 { u32::MAX } else { (1u32 << self.r) - 1 };
        if self.assigned == full {
            self.apply_res(l, b, c);
            let mut zero = true;
            'z: for x in 1..self.xl { for y in 0..NB { if self.res[x][y] != 0 { zero = false; break 'z; } } }
            self.apply_res(l, b, c);
            if zero { self.completion(); }
            return;
        }
        let sbase = self.frame();
        self.cst[0].set(self.cst[0].get() + 1);
        let t = self.lastdead[depth].get() as usize;
        let pre = t < self.r && (self.assigned >> t) & 1 == 0;
        if pre {
            let at = self.a[t];
            self.pb = b; self.pc = c;
            // The test of t reads the functionals of slack 0 and 1.  A functional of slack 4 or more at the node
            // (its u is one less here) has slack 2 or more at the child, since the rank moves by one at most: it
            // waits (its entry keeps the node's rank, which shows a slack of 3 or more), and gets its rank when the
            // child lives on
            let mut later = [0u16; 256]; let mut nl = 0usize;
            for k in 0..self.xs[l].len() { let x = self.xs[l][k] as usize; if (at & x).count_ones() & 1 == 1 {
                if self.u[x] >= (self.rkf[x] & 255) as u32 + 3 { later[nl] = x as u16; nl += 1; } else { self.update_virtual(x, b, c, depth - 1); } } }
            if self.check { self.check_virtual(l, b, c); }
            self.al.set(self.a[l]); self.pretest.set(true); let pc = self.count(t, 0, false); self.pretest.set(false);
            if self.a[t] == self.a[l] { self.cst[2].set(self.cst[2].get() + 1); if pc == 0 { self.cst[3].set(self.cst[3].get() + 1); } }
            if pc == 0 { self.cst[1].set(self.cst[1].get() + 1); self.restore(sbase); return; }
            for k in 0..self.xs[l].len() { let x = self.xs[l][k] as usize; if (at & x).count_ones() & 1 == 1 { self.materialize(x, b, c); } else { self.update_lazy(x, b, c); } }
            for k in 0..nl { self.update_lazy(later[k] as usize, b, c); }
        } else {
            for k in 0..self.xs[l].len() { let x = self.xs[l][k] as usize; self.update_lazy(x, b, c); }
        }
        if self.check { self.check_lazy(l, b, c); }
        self.cst[12].set(self.cst[12].get() + 1);
        if let Some((l2, sym_now)) = self.choose(depth, false) {
            self.cst[13].set(self.cst[13].get() + 1);
            self.apply_res(l, b, c);
            self.expand(depth, l2, sym_now);
            self.apply_res(l, b, c);
        }
        self.restore(sbase);
    }

    // the branching term: his choice (the least count, ties to the lowest term; a term without candidates ends the
    // node: None), with the likely-small terms counted first so that the cap is small early.  The second value: the
    // root rule holds (the terms whose coset occurs once, with b orbit-minimal).
    // alive: the caller knows that every term has a candidate (the GPU's answer), so the test for one is skipped.
    fn choose(&self, depth: usize, alive: bool) -> Option<(usize, bool)> {
        let mut ord = [0usize; MAXR]; let mut key = [0usize; MAXR]; let mut n = 0; let mut sym_now = false;
        if self.cl.usesym && depth == 0 {
            for l in 0..self.r { if self.gsz[self.grp[l]] == 1 { ord[n] = l; n += 1; } }
            sym_now = n > 0;
        }
        if !sym_now { n = 0; for l in 0..self.r { if (self.assigned >> l) & 1 == 0 { ord[n] = l; n += 1; } } }
        for i in 0..n { key[i] = self.xs[ord[i]].iter().filter(|&&x| self.u[x as usize] == (self.rkf[x as usize] & 255) as u32).count(); }
        for i in 1..n { let (o, k) = (ord[i], key[i]); let mut j = i; while j > 0 && key[j - 1] < k { ord[j] = ord[j - 1]; key[j] = key[j - 1]; j -= 1; } ord[j] = o; key[j] = k; }
        // Most nodes end here: a term without any candidate (a count with cap 0 stops at the first candidate).  At a
        // depth where the last nodes all lived on (four in a row), this pass is left out: it would make every count
        // twice, and the pass below finds a term without a candidate as well.
        let single = !sym_now && self.alive_run[depth].get() >= 4;
        if !alive && !single { for &l in &ord[..n] { if self.count(l, 0, sym_now) == 0 { self.lastdead[depth].set(l as u8); self.alive_run[depth].set(0); return None; } } }
        if !sym_now {
            // the exact counts: the terms with the fewest b first (the first count is not capped, the later ones stop
            // at the least count so far); the choice does not depend on the order
            for i in 0..n { key[i] = self.bs_rank(ord[i]); }
            for i in 1..n { let (o, k) = (ord[i], key[i]); let mut j = i; while j > 0 && key[j - 1] < k { ord[j] = ord[j - 1]; key[j] = key[j - 1]; j -= 1; } ord[j] = o; key[j] = k; }
        }
        let mut best: i64 = -1; let mut bc = u64::MAX;
        for &l in &ord[..n] {
            let c = self.count(l, bc, sym_now);
            if c == 0 { self.lastdead[depth].set(l as u8); self.alive_run[depth].set(0); return None; }
            if c < bc || (c == bc && (l as i64) < best) { bc = c; best = l as i64; }
        }
        self.alive_run[depth].set(self.alive_run[depth].get().saturating_add(1));
        if best < 0 || bc == 0 { return None; }
        Some((best as usize, sym_now))
    }

    // the children of the node for its branching term l.  --pairsym: a pair is kept only when it is the smallest of
    // its orbit (key b * 4096 + c) under H, the elements of GL4 that fix every assigned pair; only for a branching
    // term whose coset occurs once, and when no group of equal cosets is partly assigned (so his ordering of equal
    // first factors and this rule do not interfere)
    fn children(&mut self, l: usize, sym_now: bool, cand: &mut Vec<(u16, u16)>) {
        cand.clear();
        let psym = self.pairsym && self.cl.usesym && self.gsz[self.grp[l]] == 1 && !self.mixed_group();
        let t0 = (0..self.r).find(|&t| (self.assigned >> t) & 1 == 1);
        // the root: b is already the smallest of its GL4 orbit, so only the stabilizer of b can lower the pair
        let rootsym = psym && t0.is_none() && sym_now;
        let cl = self.cl;
        let mut h = std::mem::take(&mut self.hf); h.clear();
        if psym && !rootsym { if let Some(t0) = t0 {
            h.extend(cl.stab_b[self.bb[t0] as usize].iter().map(|&g| g as usize).filter(|&g| {
                (0..self.r).all(|t| (self.assigned >> t) & 1 == 0 || (cl.act_b(g, self.bb[t]) == self.bb[t] && cl.act_c(g, self.cc[t]) == self.cc[t])) }));
            if h.len() <= 1 { h.clear(); }
        } }
        // below the root the listing applies h itself; a listing by the root rule (sym_now) does not
        let inlist = !h.is_empty() && !sym_now;
        self.list(l, sym_now, rootsym, if inlist { &h[..] } else { &[] }, cand);
        if psym && !rootsym {
            match t0 {
                None => { cand.retain(|&(b, c)| cl.stab_b[b as usize].iter().all(|&g| cl.act_c(g as usize, c) >= c)); }
                Some(_) => {
                    if !h.is_empty() && !inlist {
                        cand.retain(|&(b, c)| { let key = ((b as u32) << 12) | c as u32;
                            h.iter().all(|&g| ((cl.act_b(g, b) as u32) << 12 | cl.act_c(g, c) as u32) >= key) });
                    }
                }
            }
        }
        self.hf = h;
    }

    // his ordering of equal first factors: the pairs of the assigned terms with the coset of l are in increasing order
    #[inline] fn order_bad(&self, l: usize, b: u16, c: u16) -> bool {
        if self.gauge { let (zero, allowed) = self.gauge_of(l); return b & zero != 0 || (allowed >> (15 - b.leading_zeros())) & 1 == 0; }
        let key = ((b as u64) << NC) | c as u64;
        for l2 in 0..self.r {
            if l2 != l && self.grp[l2] == self.grp[l] && (self.assigned >> l2) & 1 == 1 {
                let k2 = ((self.bb[l2] as u64) << NC) | self.cc[l2] as u64;
                if (l2 < l && key < k2) || (l2 > l && key > k2) { return true; }
            }
        }
        false
    }

    fn node_body(&mut self, depth: usize) {
        if let Some((l, sym_now)) = self.choose(depth, false) { self.expand(depth, l, sym_now); }
    }

    // the children of the node (the residuals are the node's) for its branching term l.  With FULLMIN children or
    // more, the functionals of l get their information first (a write of the node that calls: its restore undoes
    // it), so that every child has its ranks by the rank-one rule.
    fn expand(&mut self, depth: usize, l: usize, sym_now: bool) {
        let n0 = self.nodes; let mut mine = 0u32;
        if self.prof.is_some() {
            let mask = { let p = self.prof.as_ref().unwrap(); let mut m = p.mask; for i in 0..NTEST { if p.active[i] { m &= !(1 << i); } } m };
            let f = if mask != 0 { self.prof_fails(mask) } else { 0 };
            let p = self.prof.as_mut().unwrap();
            p.evals += 1; p.internal_depth[depth] += 1;
            for i in 0..NTEST { if (f >> i) & 1 == 1 { p.active[i] = true; p.fails[i] += 1; p.fails_depth[i][depth] += 1; mine |= 1 << i; } }
        }
        let mut cand = std::mem::take(&mut self.cands[depth]);
        self.children(l, sym_now, &mut cand);
        if let Some(p) = self.prof.as_mut() { p.kids_depth[depth] += cand.len() as u64; }
        if depth == 1 && self.prof.is_some() {
            let t0 = (0..self.r).find(|&t| (self.assigned >> t) & 1 == 1).unwrap();
            let (b0, c0) = (self.bb[t0], self.cc[t0]);
            let hn = self.cl.stab_b[b0 as usize].iter().filter(|&&g| self.cl.act_c(g as usize, c0) == c0).count();
            let psym = self.pairsym && self.cl.usesym && self.gsz[self.grp[l]] == 1 && !self.mixed_group();
            eprintln!("ROOT assigned term {} (group size {}) b {} c {} stabilizer {} | branching term {} (group size {}) mixed {} pairsym {} | children {}",
                      t0, self.gsz[self.grp[t0]], b0, c0, hn, l, self.gsz[self.grp[l]], self.mixed_group(), psym, cand.len());
        }
        self.assigned |= 1 << l;
        self.dec_u(l);
        { let base = depth * self.xl; for &x in self.xs[l].iter() { self.bcache[base + x as usize].0 = 0; } }
        if cand.len() >= self.fullmin {
            for k in 0..self.xs[l].len() { let x = self.xs[l][k] as usize;
                if self.rkf[x] & 0x100 == 0 && self.u[x] > 0 { let i = info(&self.res[x], &self.rest[x]); assert_eq!(i.rk as u16, self.rkf[x] & 255, "a kept rank is not that of the residual"); self.set_full(x, i); } }
        }
        let hroot: Vec<usize> = if depth == 1 && self.prof.is_some() {
            let t0 = (0..self.r).find(|&t| (self.assigned >> t) & 1 == 1 && t != l).unwrap();
            let (b0, c0) = (self.bb[t0], self.cc[t0]);
            self.cl.stab_b[b0 as usize].iter().map(|&g| g as usize).filter(|&g| self.cl.act_c(g, c0) == c0).collect()
        } else { vec![] };
        if !hroot.is_empty() { HSTAT[6].fetch_add(hroot.len() as u64, Ordering::Relaxed); }
        for &(b, c) in cand.iter() {
            if self.gsz[self.grp[l]] > 1 && self.order_bad(l, b, c) { continue; }
            let nb0 = self.nodes;
            let ok = !self.check || { self.apply_res(l, b, c); let k = self.check_after(l); self.apply_res(l, b, c); k };
            if !ok { CHECK_FAILS.fetch_add(1, Ordering::Relaxed); }
            if ok { self.bb[l] = b; self.cc[l] = c; self.child(depth + 1, l, b, c); }
            if !hroot.is_empty() {
                let sub = self.nodes - nb0; let cl = self.cl;
                let bmin = hroot.iter().all(|&g| cl.act_b(g, b) >= b);
                let key = ((b as u32) << 12) | c as u32;
                let pmin = hroot.iter().all(|&g| (((cl.act_b(g, b) as u32) << 12) | cl.act_c(g, c) as u32) >= key);
                HSTAT[0].fetch_add(1, Ordering::Relaxed); HSTAT[1].fetch_add(sub, Ordering::Relaxed);
                if bmin { HSTAT[2].fetch_add(1, Ordering::Relaxed); HSTAT[3].fetch_add(sub, Ordering::Relaxed); }
                if pmin { HSTAT[4].fetch_add(1, Ordering::Relaxed); HSTAT[5].fetch_add(sub, Ordering::Relaxed); }
            }
            if self.found || self.aborted { break; }
        }
        self.inc_u(l);
        self.assigned &= !(1 << l);
        self.cands[depth] = cand;
        if mine != 0 {
            let sub = self.nodes - n0; let p = self.prof.as_mut().unwrap();
            for i in 0..NTEST { if (mine >> i) & 1 == 1 { p.pruned[i] += sub; p.pruned_depth[i][depth] += sub; p.active[i] = false; } }
        }
    }

    // the whole search of the leaf of begin
    pub fn solve(&mut self) { self.dfs_from(0, usize::MAX); }

    // a completion in bb and cc (every term assigned, every residual zero): it ends the search, or in the
    // all-completions mode goes to allsol, which ends the search only when it returns true
    #[inline] fn completion(&mut self) {
        let r = self.r;
        match self.allsol.as_mut() {
            None => { self.found = true; }
            Some(f) => { self.nsol += 1; if f(&self.a[..r], &self.bb[..r], &self.cc[..r]) { self.found = true; } }
        }
    }

    // the root node alone: None when a term has no candidates (the leaf is refuted with one node); else the branching
    // term, with its children in out
    pub fn root_expand(&mut self, out: &mut Vec<(u16, u16)>) -> Option<usize> {
        self.nodes += 1;
        let (l, sym_now) = self.choose(0, false)?;
        self.children(l, sym_now, out);
        Some(l)
    }

    // a pair (b, c) for term l on top of the state; upd: also the information of its functionals.  pop_pair undoes it.
    fn push_pair(&mut self, l: usize, b: u16, c: u16, upd: bool) -> (usize, usize) {
        self.assigned |= 1 << l;
        self.apply(l, b, c); self.bb[l] = b; self.cc[l] = c;
        let sbase = self.frame();
        if upd { for k in 0..self.xs[l].len() { let x = self.xs[l][k] as usize; self.update_info(x); } }
        sbase
    }
    fn pop_pair(&mut self, l: usize, sbase: (usize, usize)) {
        self.restore(sbase);
        let (b, c) = (self.bb[l], self.cc[l]);
        self.unapply(l, b, c);
        self.assigned &= !(1 << l);
    }

    // The node below the root that a path gives (the pairs (l, b, c) assigned from the root down; leafcheck gives
    // one or two, exp/oneleaf.rs up to all but the last term):
    // dead_at: is it dead (some unassigned term without a candidate)?  The test of the GPU kernel of lcgpu.rs.
    pub fn dead_at(&mut self, path: &[(usize, u16, u16)]) -> bool {
        let mut bases = [(0usize, 0usize); MAXR];
        for (i, &(l, b, c)) in path.iter().enumerate() { bases[i] = self.push_pair(l, b, c, true); }
        let dead = (0..self.r).any(|t| (self.assigned >> t) & 1 == 0 && self.count(t, 0, false) == 0);
        for (i, &(l, _, _)) in path.iter().enumerate().rev() { self.pop_pair(l, bases[i]); }
        dead
    }
    // expand_at: the node alone: None when it is dead; else its branching term, with its children in out.  alive: the
    // caller knows that the node is not dead.  (Not for a node with every term assigned: the callers keep r > 4.)
    pub fn expand_at(&mut self, path: &[(usize, u16, u16)], alive: bool, out: &mut Vec<(u16, u16)>) -> Option<usize> {
        self.nodes += 1;
        let mut bases = [(0usize, 0usize); MAXR];
        for (i, &(l, b, c)) in path.iter().enumerate() { bases[i] = self.push_pair(l, b, c, true); }
        let res = match self.choose(path.len(), alive) {
            None => None,
            Some((l2, sym_now)) => {
                self.children(l2, sym_now, out);
                if self.gsz[self.grp[l2]] > 1 { let s = &*self; out.retain(|&(b2, c2)| !s.order_bad(l2, b2, c2)); }
                Some(l2)
            }
        };
        for (i, &(l, _, _)) in path.iter().enumerate().rev() { self.pop_pair(l, bases[i]); }
        res
    }
    // solve_at: the search below the node, the node included
    pub fn solve_at(&mut self, path: &[(usize, u16, u16)]) {
        let n = path.len(); assert!(n >= 1 && n <= MAXR);
        let mut bases = [(0usize, 0usize); MAXR];
        for (i, &(l, b, c)) in path[..n - 1].iter().enumerate() { bases[i] = self.push_pair(l, b, c, true); }
        let (l, b, c) = path[n - 1];
        bases[n - 1] = self.push_pair(l, b, c, false);
        self.dfs_from(n, l);
        for (i, &(l, _, _)) in path.iter().enumerate().rev() { self.pop_pair(l, bases[i]); }
    }

    // a found completion, checked: for every functional X, T(X) = sum over the terms with X(a) = 1 of b c^T
    pub fn verified(&self) -> bool {
        let tt = &self.cl.tx; let mut ok = true;
        for x in 1..(1usize << 9) { let mut m = [0u16; 16]; for l in 0..self.r { if (self.a[l] & x).count_ones() & 1 == 1 { for y in 0..NB { if (self.bb[l] >> y) & 1 == 1 { m[y] ^= self.cc[l]; } } } } if m[..NB] != tt[x][..NB] { ok = false; } }
        ok
    }
}

// ---- runs/hardprof (2026-12-28): conditions that every completion below a node meets and that the search does not
// test, evaluated at every internal node (a node with a branching term).  The descendants of the topmost node where
// a condition fails are what a test of it would cut.  Test 0 is the search's own condition (rank T(X) <= u_X for
// every functional): it holds at every node, so it is a control of the reading of the state.  Test 1: for every
// line {X, Y, X+Y} of functionals, dim(col M_X + col M_Y) and dim(row M_X + row M_Y) are at most the number of
// unassigned terms t with X(a_t) = 1 or Y(a_t) = 1, (u_X + u_Y + u_{X+Y}) / 2 (the flattenings of the residual on
// the line: each such term adds one b_t, one c_t).  Test 2: the same for the whole space of functionals: the span of
// all column spaces, and of all row spaces, has dimension at most the number of unassigned terms.
pub const NTEST: usize = 4;
pub struct Prof {
    pub mask: u32,
    pub nodes_depth: [u64; MAXR + 2], pub internal_depth: [u64; MAXR + 2], pub kids_depth: [u64; MAXR + 2],
    pub active: [bool; NTEST], pub pruned: [u64; NTEST], pub fails: [u64; NTEST],
    pub pruned_depth: [[u64; MAXR + 2]; NTEST], pub fails_depth: [[u64; MAXR + 2]; NTEST], pub evals: u64,
}
impl Prof {
    pub fn new(mask: u32) -> Prof {
        Prof { mask, nodes_depth: [0; MAXR + 2], internal_depth: [0; MAXR + 2], kids_depth: [0; MAXR + 2], active: [false; NTEST],
               pruned: [0; NTEST], fails: [0; NTEST], pruned_depth: [[0; MAXR + 2]; NTEST], fails_depth: [[0; MAXR + 2]; NTEST], evals: 0 }
    }
}
fn rank_v32(v: &[u32]) -> u32 { let mut bas = [0u32; 32]; let mut rk = 0; for &r in v { let mut x = r; while x != 0 { let h = 31 - x.leading_zeros() as usize; if bas[h] == 0 { bas[h] = x; rk += 1; break; } x ^= bas[h]; } } rk }
fn rank_v128(v: &[u128]) -> u32 { let mut bas = [0u128; 128]; let mut rk = 0; for &r in v { let mut x = r; while x != 0 { let h = 127 - x.leading_zeros() as usize; if bas[h] == 0 { bas[h] = x; rk += 1; break; } x ^= bas[h]; } } rk }
impl<'a> Solver<'a> {
    pub fn prof_fails(&self, mask: u32) -> u32 {
        let xl = self.xl; let mut out = 0u32;
        let nu = self.r as u32 - self.assigned.count_ones();
        let mut rk = [0u32; 512];
        for x in 1..xl { rk[x] = rank_rows(&self.res[x][..NB]); }
        if mask & 1 != 0 { for x in 1..xl { if rk[x] > self.u[x] { out |= 1; break; } } }
        if mask & 2 != 0 {
            'l: for x in 1..xl { for y in (x + 1)..xl { let z = x ^ y; if z <= y { continue; }
                let uu = (self.u[x] + self.u[y] + self.u[z]) / 2;
                let ub = (rk[x] + rk[y]).min(rk[x] + rk[z]).min(rk[y] + rk[z]).min(12);
                if ub <= uu { continue; }
                let mut m = [0u32; 12];
                for i in 0..NB { m[i] = self.res[x][i] as u32 | (self.res[y][i] as u32) << 12; }
                if rank_v32(&m) > uu { out |= 2; break 'l; }
                for i in 0..NC { m[i] = self.rest[x][i] as u32 | (self.rest[y][i] as u32) << 12; }
                if rank_v32(&m) > uu { out |= 2; break 'l; }
            } }
        }
        if mask & 4 != 0 && nu < 12 {
            let k = xl.trailing_zeros() as usize;
            let mut m = [0u128; 12];
            for i in 0..NB { let mut v = 0u128; for j in 0..k { v |= (self.res[1 << j][i] as u128) << (12 * j); } m[i] = v; }
            if rank_v128(&m) > nu { out |= 4; } else {
                for i in 0..NC { let mut v = 0u128; for j in 0..k { v |= (self.rest[1 << j][i] as u128) << (12 * j); } m[i] = v; }
                if rank_v128(&m) > nu { out |= 4; }
            }
        }
        out
    }
}
