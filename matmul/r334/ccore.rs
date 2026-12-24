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
pub const NOCOL: u16 = 0xffff;

#[derive(Clone, Copy, Default)]
pub struct Info { pub rk: u32, pub cb: [u16; 16], pub cc: [u16; 16], pub ncb: usize, pub rker: [u16; 16], pub nrk: usize, pub lker: [u16; 16], pub nlk: usize }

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
    i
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
    assigned: u32, pub bb: [u16; MAXR], pub cc: [u16; MAXR],
    pub nodes: u64, pub maxnodes: u64, pub aborted: bool, pub found: bool, pub t0: std::time::Instant, pub tlim: f64,
    check: bool,                         // CSOLVE_CHECK: also run his after-step rank check (it never fails: Lemma 6.1)
    pairsym: bool,                       // --pairsym: the symmetry of the pairs (b, c) under GL4 beyond his root rule
    gauge: bool,                         // --gauge: the terms with one first factor have their b in reduced echelon form (set_gauge)
    lastdead: [std::cell::Cell<u8>; MAXR + 1], // per depth: the term without a candidate at the last dead node (255: none)
    bl: Vec<u16>, cl_buf: Vec<u16>, bsys: Vec<(u32, Sys)>,
    saved: Vec<(u16, Info)>,             // the information that the nodes on the path replaced
    cands: Vec<Vec<(u16, u16)>>,         // the candidate lists, by depth
}

impl<'a> Solver<'a> {
    pub fn new(cl: &'a Class, maxnodes: u64, tlim: f64, pairsym: bool) -> Solver<'a> {
        Solver { cl, r: 0, a: [0; MAXR], xl: 0, grp: [0; MAXR], gsz: [0; MAXR], xs: [&[]; MAXR], res: vec![], rest: vec![], u: vec![], inf: vec![],
                 assigned: 0, bb: [0; MAXR], cc: [0; MAXR], nodes: 0, maxnodes, aborted: false, found: false, t0: std::time::Instant::now(), tlim,
                 check: std::env::var("CSOLVE_CHECK").is_ok(), pairsym, gauge: false, lastdead: std::array::from_fn(|_| std::cell::Cell::new(255u8)), bl: Vec::with_capacity(4096), cl_buf: Vec::with_capacity(4096), bsys: Vec::with_capacity(4096),
                 saved: Vec::with_capacity(4096), cands: (0..MAXR + 1).map(|_| Vec::new()).collect() }
    }

    // a new leaf with the first factors a; false: some functional X has rank T(X) > u_X (a hyperplane fail)
    pub fn begin(&mut self, a: &[usize]) -> bool {
        let cl = self.cl; let r = a.len(); assert!(r >= 1 && r <= MAXR);
        let or_a = a.iter().fold(0usize, |s, &x| s | x);
        let mut xl = cl.xlt; while xl < 512 && (or_a >> xl.trailing_zeros()) != 0 { xl <<= 1; }
        if xl != self.xl {
            self.res.clear(); self.res.extend_from_slice(&cl.tx[..xl]); self.rest.clear(); self.rest.extend_from_slice(&cl.txt[..xl]);
            self.inf.clear(); self.inf.extend_from_slice(&cl.inf[..xl]); self.u.clear(); self.u.resize(xl, 0); self.xl = xl;
        } else if self.check {
            // every search leaves the residuals and the information as the class has them
            for x in 0..xl { assert!(self.res[x] == cl.tx[x] && self.rest[x] == cl.txt[x] && self.inf[x].rk == cl.inf[x].rk && self.inf[x].lker == cl.inf[x].lker, "the state of the solver was not restored"); }
        }
        self.r = r; self.a[..r].copy_from_slice(a);
        for l in 0..r { self.grp[l] = l; for l2 in 0..l { if a[l2] == a[l] { self.grp[l] = self.grp[l2]; break; } } }
        for l in 0..r { self.gsz[l] = 0; }
        for l in 0..r { self.gsz[self.grp[l]] += 1; }
        let k = xl.trailing_zeros() as usize;
        for l in 0..r { self.xs[l] = &cl.xs[k][a[l]]; }
        for x in self.u.iter_mut() { *x = 0; }
        for l in 0..r { for &x in self.xs[l].iter() { self.u[x as usize] += 1; } }
        self.assigned = 0; self.nodes = 0; self.aborted = false; self.found = false; self.saved.clear(); self.t0 = std::time::Instant::now();
        for c in self.lastdead.iter() { c.set(255); }
        (1..xl).all(|x| cl.rank[x] <= self.u[x])
    }

    #[inline] fn outer(b: u16, c: u16) -> ([u16; 16], [u16; 16]) {
        let mut r = [0u16; 16]; let mut q = [0u16; 16];
        for y in 0..NB { r[y] = if (b >> y) & 1 == 1 { c } else { 0 }; }
        for z in 0..NC { q[z] = if (c >> z) & 1 == 1 { b } else { 0 }; }
        (r, q)
    }
    #[inline] fn apply(&mut self, l: usize, b: u16, c: u16) {
        let (r, q) = Self::outer(b, c);
        for &x in self.xs[l].iter() {
            let x = x as usize;
            let (rx, qx) = (&mut self.res[x], &mut self.rest[x]);
            for k in 0..16 { rx[k] ^= r[k]; qx[k] ^= q[k]; }
            self.u[x] -= 1;
        }
    }
    #[inline] fn unapply(&mut self, l: usize, b: u16, c: u16) {
        let (r, q) = Self::outer(b, c);
        for &x in self.xs[l].iter() {
            let x = x as usize;
            let (rx, qx) = (&mut self.res[x], &mut self.rest[x]);
            for k in 0..16 { rx[k] ^= r[k]; qx[k] ^= q[k]; }
            self.u[x] += 1;
        }
    }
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
    #[inline] fn systems(&self, l: usize, tight: &mut [u16; 512], s1: &mut [u16; 512]) -> (usize, usize, Sys, Sys) {
        let (mut nt, mut ns) = (0, 0);
        for &x in self.xs[l].iter() { let s = self.u[x as usize] as i64 - self.inf[x as usize].rk as i64; if s == 0 { tight[nt] = x; nt += 1; } else if s == 1 { s1[ns] = x; ns += 1; } }
        let mut bs = Sys::new(NB);
        for &x in &tight[..nt] { let i = &self.inf[x as usize]; for k in 0..i.nlk { bs.add(i.lker[k], 0); } }
        if self.gauge && self.gsz[self.grp[l]] > 1 { let (mut z, _) = self.gauge_of(l); while z != 0 { let h = z.trailing_zeros(); bs.add(1 << h, 0); z &= z - 1; } }
        let mut base = Sys::new(NC);
        for &x in &tight[..nt] { let i = &self.inf[x as usize]; for k in 0..i.nrk { base.add(i.rker[k], 0); } }
        (nt, ns, bs, base)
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
        let mut tight = [0u16; 512]; let mut s1 = [0u16; 512];
        let (nt, ns, bs, base) = self.systems(l, &mut tight, &mut s1);
        if sym {
            if bs.bad { return 0; }
            let mut tot = 0u64;
            for (bi, &b) in self.cl.omin.iter().enumerate() {
                if !bs.holds0(b) { continue; }
                if let Some(s) = self.csys_root(bi, &base, &tight[..nt], &s1[..ns]) { tot += 1u64 << (NC - s.rank()); if tot > cap { return tot; } }
            }
            return tot;
        }
        let mut basis = [0u16; 16]; let nf = bs.null_basis(&mut basis);
        // per basis vector: its combination for every tight X, and its left-kernel products for every slack-1 X
        let mut xb = [[0u16; 16]; 64]; let mut mb = [[0u16; 16]; 64];
        let nt = nt.min(64); let ns = ns.min(64);
        for j in 0..nf {
            for (q, &x) in tight[..nt].iter().enumerate() { xb[q][j] = in_col(&self.inf[x as usize], basis[j]).expect("a solution of bs lies in every tight column space"); }
            for (q, &x) in s1[..ns].iter().enumerate() { let i = &self.inf[x as usize]; let mut m = 0u16; for k in 0..i.nlk { m |= (((basis[j] & i.lker[k]).count_ones() & 1) as u16) << k; } mb[q][j] = m; }
        }
        let mut xcur = [0u16; 64]; let mut mcur = [0u16; 64];
        let mut tot = 0u64;
        let gz = self.gauge && self.gsz[self.grp[l]] > 1; let allowed = if gz { self.gauge_of(l).1 } else { 0 }; let mut b = 0u16;
        if gz && allowed == 0 { return 0; }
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
            tot += 1u64 << (NC - s.rank());
            if tot > cap { return tot; }
        }
        tot
    }

    // the candidate pairs of term l in his order (b in his solutions order, then c in his solutions order, c != 0);
    // rootsym: the pair symmetry at the root (b is orbit-minimal: keep the c that the stabilizer of b does not lower)
    fn list(&mut self, l: usize, sym: bool, rootsym: bool, out: &mut Vec<(u16, u16)>) {
        let mut tight = [0u16; 512]; let mut s1 = [0u16; 512];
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
            for &(k, s) in bsys.iter() {
                let b = (k & 4095) as u16;
                s.solutions(&mut cl);
                for &c in cl.iter() { if c != 0 { out.push((b, c)); } }
            }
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

    #[inline] fn update_info(&mut self, x: usize) {
        if self.u[x] == 0 { self.inf[x].rk = 0; return; }
        let rk = rank_rows(&self.res[x][..NB]);
        if self.u[x] <= rk + 1 { self.inf[x] = info(&self.res[x], &self.rest[x]); debug_assert_eq!(self.inf[x].rk, rk); }
        else { self.inf[x].rk = rk; }
    }

    // changed: the term that the parent assigned (its functionals are the only ones whose residual changed); none at
    // the root, where the information is the class's
    fn dfs_from(&mut self, depth: usize, changed: usize) {
        if self.aborted || self.found { return; }
        self.nodes += 1;
        if self.nodes > self.maxnodes { self.aborted = true; return; }
        if self.nodes & 1023 == 0 && self.t0.elapsed().as_secs_f64() > self.tlim { self.aborted = true; return; }
        let full: u32 = if self.r == 32 { u32::MAX } else { (1u32 << self.r) - 1 };
        if self.assigned == full {
            for x in 1..self.xl { for y in 0..NB { if self.res[x][y] != 0 { return; } } }
            self.found = true; return;
        }
        // the rank of every changed functional; the bases only when its slack u - rank is 0 or 1 (the counts read
        // them only then)
        let sbase = self.saved.len();
        if changed != usize::MAX {
            // most dead nodes of one parent have the same term without a candidate: its functionals first, then its
            // test (the same test as in choose, so the node is dead exactly when it was before), then the others
            let t = self.lastdead[depth].get() as usize;
            let pre = t < self.r && (self.assigned >> t) & 1 == 0;
            if pre {
                let at = self.a[t];
                for k in 0..self.xs[changed].len() {
                    let x = self.xs[changed][k] as usize;
                    if (at & x).count_ones() & 1 == 1 { self.saved.push((x as u16, self.inf[x])); self.update_info(x); }
                }
                if self.count(t, 0, false) == 0 {
                    while self.saved.len() > sbase { let (x, i) = self.saved.pop().unwrap(); self.inf[x as usize] = i; }
                    return;
                }
                for k in 0..self.xs[changed].len() {
                    let x = self.xs[changed][k] as usize;
                    if (at & x).count_ones() & 1 == 0 { self.saved.push((x as u16, self.inf[x])); self.update_info(x); }
                }
            } else {
            for k in 0..self.xs[changed].len() {
                let x = self.xs[changed][k] as usize;
                self.saved.push((x as u16, self.inf[x]));
                self.update_info(x);
            }
            }
        }
        self.node_body(depth);
        while self.saved.len() > sbase { let (x, i) = self.saved.pop().unwrap(); self.inf[x as usize] = i; }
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
        for i in 0..n { key[i] = self.xs[ord[i]].iter().filter(|&&x| self.u[x as usize] == self.inf[x as usize].rk).count(); }
        for i in 1..n { let (o, k) = (ord[i], key[i]); let mut j = i; while j > 0 && key[j - 1] < k { ord[j] = ord[j - 1]; key[j] = key[j - 1]; j -= 1; } ord[j] = o; key[j] = k; }
        // most nodes end here: a term without any candidate (a count with cap 0 stops at the first candidate)
        if !alive { for &l in &ord[..n] { if self.count(l, 0, sym_now) == 0 { self.lastdead[depth].set(l as u8); return None; } } }
        if !sym_now {
            // the exact counts: the terms with the fewest b first (the first count is not capped, the later ones stop
            // at the least count so far); the choice does not depend on the order
            let mut tight = [0u16; 512]; let mut s1 = [0u16; 512];
            for i in 0..n { let (_, _, bs, _) = self.systems(ord[i], &mut tight, &mut s1); key[i] = bs.rank(); }
            for i in 1..n { let (o, k) = (ord[i], key[i]); let mut j = i; while j > 0 && key[j - 1] < k { ord[j] = ord[j - 1]; key[j] = key[j - 1]; j -= 1; } ord[j] = o; key[j] = k; }
        }
        let mut best: i64 = -1; let mut bc = u64::MAX;
        for &l in &ord[..n] {
            let c = self.count(l, bc, sym_now);
            if c == 0 { return None; }
            if c < bc || (c == bc && (l as i64) < best) { bc = c; best = l as i64; }
        }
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
        self.list(l, sym_now, rootsym, cand);
        if psym && !rootsym {
            let cl = self.cl;
            match t0 {
                None => { cand.retain(|&(b, c)| cl.stab_b[b as usize].iter().all(|&g| cl.act_c(g as usize, c) >= c)); }
                Some(t0) => {
                    let h: Vec<usize> = cl.stab_b[self.bb[t0] as usize].iter().map(|&g| g as usize).filter(|&g| {
                        (0..self.r).all(|t| (self.assigned >> t) & 1 == 0 || (cl.act_b(g, self.bb[t]) == self.bb[t] && cl.act_c(g, self.cc[t]) == self.cc[t])) }).collect();
                    if h.len() > 1 {
                        cand.retain(|&(b, c)| { let key = ((b as u32) << 12) | c as u32;
                            h.iter().all(|&g| ((cl.act_b(g, b) as u32) << 12 | cl.act_c(g, c) as u32) >= key) });
                    }
                }
            }
        }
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
        let (l, sym_now) = match self.choose(depth, false) { Some(x) => x, None => return };
        let mut cand = std::mem::take(&mut self.cands[depth]);
        self.children(l, sym_now, &mut cand);
        self.assigned |= 1 << l;
        for &(b, c) in cand.iter() {
            if self.gsz[self.grp[l]] > 1 && self.order_bad(l, b, c) { continue; }
            self.apply(l, b, c);
            let ok = !self.check || self.check_after(l);
            if !ok { CHECK_FAILS.fetch_add(1, Ordering::Relaxed); }
            if ok { self.bb[l] = b; self.cc[l] = c; self.dfs_from(depth + 1, l); }
            self.unapply(l, b, c);
            if self.found || self.aborted { break; }
        }
        self.assigned &= !(1 << l);
        self.cands[depth] = cand;
    }

    // the whole search of the leaf of begin
    pub fn solve(&mut self) { self.dfs_from(0, usize::MAX); }

    // the root node alone: None when a term has no candidates (the leaf is refuted with one node); else the branching
    // term, with its children in out
    pub fn root_expand(&mut self, out: &mut Vec<(u16, u16)>) -> Option<usize> {
        self.nodes += 1;
        let (l, sym_now) = self.choose(0, false)?;
        self.children(l, sym_now, out);
        Some(l)
    }

    // a pair (b, c) for term l on top of the state; upd: also the information of its functionals.  pop_pair undoes it.
    fn push_pair(&mut self, l: usize, b: u16, c: u16, upd: bool) -> usize {
        self.assigned |= 1 << l;
        self.apply(l, b, c); self.bb[l] = b; self.cc[l] = c;
        let sbase = self.saved.len();
        if upd { for k in 0..self.xs[l].len() { let x = self.xs[l][k] as usize; self.saved.push((x as u16, self.inf[x])); self.update_info(x); } }
        sbase
    }
    fn pop_pair(&mut self, l: usize, sbase: usize) {
        while self.saved.len() > sbase { let (x, i) = self.saved.pop().unwrap(); self.inf[x as usize] = i; }
        let (b, c) = (self.bb[l], self.cc[l]);
        self.unapply(l, b, c);
        self.assigned &= !(1 << l);
    }

    // The node below the root that a path gives (the pairs (l, b, c) assigned from the root down; leafcheck gives
    // one or two, exp/oneleaf.rs up to all but the last term):
    // dead_at: is it dead (some unassigned term without a candidate)?  The test of the GPU kernel of lcgpu.rs.
    pub fn dead_at(&mut self, path: &[(usize, u16, u16)]) -> bool {
        let mut bases = [0usize; MAXR];
        for (i, &(l, b, c)) in path.iter().enumerate() { bases[i] = self.push_pair(l, b, c, true); }
        let dead = (0..self.r).any(|t| (self.assigned >> t) & 1 == 0 && self.count(t, 0, false) == 0);
        for (i, &(l, _, _)) in path.iter().enumerate().rev() { self.pop_pair(l, bases[i]); }
        dead
    }
    // expand_at: the node alone: None when it is dead; else its branching term, with its children in out.  alive: the
    // caller knows that the node is not dead.  (Not for a node with every term assigned: the callers keep r > 4.)
    pub fn expand_at(&mut self, path: &[(usize, u16, u16)], alive: bool, out: &mut Vec<(u16, u16)>) -> Option<usize> {
        self.nodes += 1;
        let mut bases = [0usize; MAXR];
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
        let mut bases = [0usize; MAXR];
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
