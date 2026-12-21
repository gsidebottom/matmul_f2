// csolve: Tomar's completion search tsolve334 (B334 archive, search/leaves/tsolve334.cc) in Rust, with the same tree.
//
// A leaf question: the first factors a_1..a_R (coset coordinates of T mod S) of a decomposition; find second and third
// factors b_t (3 x 4, 12 bits) and c_t (4 x 3, 12 bits) with sum_t a_t (x) b_t (x) c_t = T mod S, or prove there are none.
// The search is his: at a node it computes, for every functional X on the first-factor space, the rank and the bases of
// the residual T(X) - sum over the assigned terms; it branches on the unassigned term with the fewest candidate pairs
// (b, c) under the rules of Lemma 6.1 of his <3,3,4> paper (at the root, among the terms whose coset occurs once, with b
// restricted to the smallest of its orbit under b -> b S, S in GL4, when T is invariant); a pair is kept when every
// functional with X(a) = 1 keeps rank T(X) <= u_X after it; equal first factors take their pairs in increasing order.
// The same branching term at every node, so on a leaf without a completion the number of nodes is his, whatever the
// order of the candidates; the candidates are also listed in his order.
//
// What is faster: the count of the candidates of a term enumerates the b of its linear system by a Gray code and does
// not build lists, stops as soon as the count exceeds the best count so far (his cap), and the terms are counted with
// the likely-small ones first (the choice is the same: the least count, ties to the lowest term).
//
// --pairsym: also the symmetry of the pairs (b, c) under GL4 beyond his root rule (a smaller tree; not his).
//
// usage: csolve TARGET INSTANCES [--threads T] [--timelimit S] [--maxnodes N] [--pairsym]
//   TARGET: lines "x y z" (T mod S); INSTANCES: lines "tag: v1 .. vR" (as leafq.py writes).  Output lines as tsolve334:
//   "UNSAT|SAT|ABORT <line>| nodes N time Ts", in the order of the input.
// build: rustc --edition 2021 -O -C target-cpu=native csolve.rs -o csolve
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};

const NB: usize = 12;
const NC: usize = 12;
const MAXR: usize = 32;
static CHECK_FAILS: AtomicUsize = AtomicUsize::new(0);

#[derive(Clone, Copy, Default)]
struct Info { rk: u32, cb: [u16; 16], cc: [u16; 16], ncb: usize, rker: [u16; 16], nrk: usize, lker: [u16; 16], nlk: usize }

fn rank_rows(m: &[u16]) -> u32 {
    let mut bas = [0u16; 16]; let mut rk = 0;
    for &r in m { let mut v = r; while v != 0 { let h = 15 - v.leading_zeros() as usize; if bas[h] == 0 { bas[h] = v; rk += 1; break; } v ^= bas[h]; } }
    rk
}

#[inline]
fn info(res: &[u16; 16], rest: &[u16; 16]) -> Info {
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
fn in_col(i: &Info, b: u16) -> Option<u16> {
    let (mut a, mut x) = (b, 0u16);
    for k in 0..i.ncb { let h = 15 - i.cb[k].leading_zeros(); if (a >> h) & 1 == 1 { a ^= i.cb[k]; x ^= i.cc[k]; } }
    if a == 0 { Some(x) } else { None }
}

#[derive(Clone, Copy)]
struct Sys { m: [u16; 16], r: [u8; 16], bad: bool, n: usize }
impl Sys {
    #[inline] fn new(n: usize) -> Sys { Sys { m: [0; 16], r: [0; 16], bad: false, n } }
    #[inline] fn add(&mut self, mask: u16, rhs: u8) {
        if self.bad { return; }
        let (mut mask, mut rhs) = (mask, rhs);
        while mask != 0 { let h = 15 - mask.leading_zeros() as usize; if self.m[h] == 0 { self.m[h] = mask; self.r[h] = rhs; return; } mask ^= self.m[h]; rhs ^= self.r[h]; }
        if rhs != 0 { self.bad = true; }
    }
    #[inline] fn rank(&self) -> usize { let mut k = 0; for h in 0..self.n { if self.m[h] != 0 { k += 1; } } k }
    // his solutions(), in his order
    fn solutions(&self, out: &mut Vec<u16>) {
        out.clear(); if self.bad { return; }
        let mut fr = [0usize; 16]; let mut nf = 0; for h in 0..self.n { if self.m[h] == 0 { fr[nf] = h; nf += 1; } }
        for s in 0u32..(1 << nf) {
            let mut c = 0u16; for i in 0..nf { if (s >> i) & 1 == 1 { c |= 1 << fr[i]; } }
            for h in 0..self.n { if self.m[h] != 0 { let v = self.r[h] ^ ((self.m[h] & c & ((1u16 << h).wrapping_sub(1))).count_ones() & 1) as u8; if v != 0 { c |= 1 << h; } } }
            out.push(c);
        }
    }
    // a basis of the solutions when every rhs is 0 (free bit f, then the back substitution)
    #[inline] fn null_basis(&self, out: &mut [u16; 16]) -> usize {
        let mut nf = 0;
        for f in 0..self.n { if self.m[f] == 0 {
            let mut c = 1u16 << f;
            for h in 0..self.n { if self.m[h] != 0 && (self.m[h] & c & ((1u16 << h).wrapping_sub(1))).count_ones() & 1 == 1 { c |= 1 << h; } }
            out[nf] = c; nf += 1; } }
        nf
    }
}

struct Class { tx: Vec<[u16; 16]>, txt: Vec<[u16; 16]>, rank: Vec<u32>, xlt: usize, orbit_min: Vec<bool>, usesym: bool,
               gl4: Vec<[u16; 4]>, gl4i: Vec<[u16; 4]>,   // S and the rows e of S^-1 (his Gauss-Jordan), for (b, c) -> (b S, S^-1 c)
               stab_b: Vec<Vec<u32>> }                   // per b: the S with b S = b

impl Class {
    #[inline] fn act_b(&self, g: usize, b: u16) -> u16 { mul_b(b, &self.gl4[g]) }
    #[inline] fn act_c(&self, g: usize, c: u16) -> u16 {
        let e = &self.gl4i[g]; let mut r = 0u16;
        for rr in 0..4 { let mut o = 0u16; for k in 0..4 { if (e[rr] >> k) & 1 == 1 { o ^= (c >> (3 * k)) & 7; } } r |= o << (3 * rr); }
        r
    }
}

fn mul_b(b: u16, s: &[u16; 4]) -> u16 {
    let mut r = 0u16;
    for j in 0..3 { let row = (b >> (4 * j)) & 15; let mut o = 0u16; for k in 0..4 { if (row >> k) & 1 == 1 { o ^= s[k]; } } r |= o << (4 * j); }
    r
}

fn setup(target: &str) -> Class {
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
    Class { tx, txt, rank, xlt: 1usize << (mx + 1), orbit_min, usesym: inv, gl4, gl4i, stab_b }
}

struct Solver<'a> {
    cl: &'a Class, r: usize, a: [usize; MAXR], xl: usize, grp: [usize; MAXR], gsz: [usize; MAXR],
    xs: Vec<Vec<usize>>,                 // the functionals X < XL with X(a_l) = 1
    res: Vec<[u16; 16]>, rest: Vec<[u16; 16]>, u: Vec<u32>, inf: Vec<Info>,
    assigned: u32, bb: [u16; MAXR], cc: [u16; MAXR],
    nodes: u64, maxnodes: u64, aborted: bool, found: bool, t0: std::time::Instant, tlim: f64,
    check: bool,                         // CSOLVE_CHECK: also run his after-step rank check (it never fails: Lemma 6.1)
    pairsym: bool,                       // --pairsym: the symmetry of the pairs (b, c) under GL4 beyond his root rule
    bl: Vec<u16>, cl_buf: Vec<u16>,
}

impl<'a> Solver<'a> {
    fn new(cl: &'a Class, a: &[usize], maxnodes: u64, tlim: f64, pairsym: bool) -> Solver<'a> {
        let r = a.len(); assert!(r <= MAXR);
        let or_a = a.iter().fold(0usize, |s, &x| s | x);
        let mut xl = cl.xlt; while xl < 512 && (or_a >> xl.trailing_zeros()) != 0 { xl <<= 1; }
        let mut aa = [0usize; MAXR]; aa[..r].copy_from_slice(a);
        let (mut grp, mut gsz) = ([0usize; MAXR], [0usize; MAXR]);
        for l in 0..r { grp[l] = l; for l2 in 0..l { if a[l2] == a[l] { grp[l] = grp[l2]; break; } } }
        for l in 0..r { gsz[grp[l]] += 1; }
        let xs: Vec<Vec<usize>> = (0..r).map(|l| (1..xl).filter(|&x| (a[l] & x).count_ones() & 1 == 1).collect()).collect();
        let mut u = vec![0u32; xl];
        for l in 0..r { for &x in xs[l].iter() { u[x] += 1; } }
        let res = cl.tx[..xl].to_vec(); let rest = cl.txt[..xl].to_vec();
        Solver { cl, r, a: aa, xl, grp, gsz, xs, res, rest, u, inf: vec![Info::default(); xl], assigned: 0, bb: [0; MAXR], cc: [0; MAXR],
                 nodes: 0, maxnodes, aborted: false, found: false, t0: std::time::Instant::now(), tlim, check: std::env::var("CSOLVE_CHECK").is_ok(), pairsym,
                 bl: Vec::with_capacity(4096), cl_buf: Vec::with_capacity(4096) }
    }

    fn pre(&self) -> bool { (1..self.xl).all(|x| self.cl.rank[x] <= self.u[x]) }

    #[inline] fn outer(b: u16, c: u16) -> ([u16; 16], [u16; 16]) {
        let mut r = [0u16; 16]; let mut q = [0u16; 16];
        for y in 0..NB { r[y] = if (b >> y) & 1 == 1 { c } else { 0 }; }
        for z in 0..NC { q[z] = if (c >> z) & 1 == 1 { b } else { 0 }; }
        (r, q)
    }
    #[inline] fn apply(&mut self, l: usize, b: u16, c: u16) {
        let (r, q) = Self::outer(b, c);
        for &x in self.xs[l].iter() {
            let (rx, qx) = (&mut self.res[x], &mut self.rest[x]);
            for k in 0..16 { rx[k] ^= r[k]; qx[k] ^= q[k]; }
            self.u[x] -= 1;
        }
    }
    #[inline] fn unapply(&mut self, l: usize, b: u16, c: u16) {
        let (r, q) = Self::outer(b, c);
        for &x in self.xs[l].iter() {
            let (rx, qx) = (&mut self.res[x], &mut self.rest[x]);
            for k in 0..16 { rx[k] ^= r[k]; qx[k] ^= q[k]; }
            self.u[x] += 1;
        }
    }
    #[inline] fn check_after(&self, l: usize) -> bool { self.xs[l].iter().all(|&x| rank_rows(&self.res[x][..NB]) <= self.u[x]) }

    // the number of candidate pairs of term l, as his candidates(l, nullptr, cap, sym): exact up to cap, else > cap.
    // The b run over the solutions of the system of the tight functionals by a Gray code; along it, the combination
    // x_X(b) of each tight X and the left-kernel products of each slack-1 X change by one XOR (both are linear in b).
    fn count(&self, l: usize, cap: u64, sym: bool) -> u64 {
        let mut tight = [0usize; 512]; let mut nt = 0; let mut s1 = [0usize; 512]; let mut ns = 0;
        for &x in self.xs[l].iter() { let s = self.u[x] as i64 - self.inf[x].rk as i64; if s == 0 { tight[nt] = x; nt += 1; } else if s == 1 { s1[ns] = x; ns += 1; } }
        let mut bs = Sys::new(NB);
        for &x in &tight[..nt] { let i = &self.inf[x]; for k in 0..i.nlk { bs.add(i.lker[k], 0); } }
        let mut base = Sys::new(NC);
        for &x in &tight[..nt] { let i = &self.inf[x]; for k in 0..i.nrk { base.add(i.rker[k], 0); } }
        let mut basis = [0u16; 16]; let nf = bs.null_basis(&mut basis);
        // per basis vector: its combination for every tight X, and its left-kernel products for every slack-1 X
        let mut xb = [[0u16; 16]; 64]; let mut mb = [[0u16; 16]; 64];
        let nt = nt.min(64); let ns = ns.min(64);
        for j in 0..nf {
            for (q, &x) in tight[..nt].iter().enumerate() { xb[q][j] = in_col(&self.inf[x], basis[j]).expect("a solution of bs lies in every tight column space"); }
            for (q, &x) in s1[..ns].iter().enumerate() { let i = &self.inf[x]; let mut m = 0u16; for k in 0..i.nlk { m |= (((basis[j] & i.lker[k]).count_ones() & 1) as u16) << k; } mb[q][j] = m; }
        }
        let mut xcur = [0u16; 64]; let mut mcur = [0u16; 64];
        let mut tot = 0u64; let mut b = 0u16;
        for g in 1u32..(1u32 << nf) {
            let j = g.trailing_zeros() as usize;
            b ^= basis[j];
            for q in 0..nt { xcur[q] ^= xb[q][j]; }
            for q in 0..ns { mcur[q] ^= mb[q][j]; }
            if sym && !self.cl.orbit_min[b as usize] { continue; }
            let mut s = base;
            for q in 0..nt { s.add(xcur[q], 1); if s.bad { break; } }
            if s.bad { continue; }
            for q in 0..ns { if mcur[q] != 0 { let i = &self.inf[s1[q]]; for k in 0..i.nrk { s.add(i.rker[k], 0); } if s.bad { break; } } }
            if s.bad { continue; }
            tot += 1u64 << (NC - s.rank());
            if tot > cap { return tot; }
        }
        tot
    }

    // the candidate pairs of term l in his order (b in his solutions order, then c in his solutions order, c != 0)
    fn list(&mut self, l: usize, sym: bool, out: &mut Vec<(u16, u16)>) {
        let mut tight: Vec<usize> = vec![]; let mut s1: Vec<usize> = vec![];
        for &x in self.xs[l].iter() { let s = self.u[x] as i64 - self.inf[x].rk as i64; if s == 0 { tight.push(x); } else if s == 1 { s1.push(x); } }
        let mut bs = Sys::new(NB);
        for &x in tight.iter() { let i = &self.inf[x]; for k in 0..i.nlk { bs.add(i.lker[k], 0); } }
        let mut base = Sys::new(NC);
        for &x in tight.iter() { let i = &self.inf[x]; for k in 0..i.nrk { base.add(i.rker[k], 0); } }
        let mut bl = std::mem::take(&mut self.bl); let mut cl = std::mem::take(&mut self.cl_buf);
        bs.solutions(&mut bl);
        for &b in bl.iter() {
            if b == 0 { continue; }
            if sym && !self.cl.orbit_min[b as usize] { continue; }
            let mut s = base; let mut ok = true;
            for &x in tight.iter() { match in_col(&self.inf[x], b) { Some(xx) => { s.add(xx, 1); if s.bad { ok = false; break; } } None => { ok = false; break; } } }
            if !ok { continue; }
            for &x in s1.iter() { if in_col(&self.inf[x], b).is_none() { let i = &self.inf[x]; for k in 0..i.nrk { s.add(i.rker[k], 0); } if s.bad { break; } } }
            if s.bad { continue; }
            s.solutions(&mut cl);
            for &c in cl.iter() { if c != 0 { out.push((b, c)); } }
        }
        self.bl = bl; self.cl_buf = cl;
    }

    fn dfs(&mut self, depth: usize) { self.dfs_from(depth, usize::MAX); }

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

    // changed: the term that the parent assigned (its functionals are the only ones whose residual changed)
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
        let mut saved: Vec<(usize, Info)> = Vec::new();
        // the rank of every changed functional; the bases only when its slack u - rank is 0 or 1 (the counts read
        // them only then)
        if changed == usize::MAX {
            for x in 1..self.xl { self.update_info(x); }
        } else {
            saved.reserve(self.xs[changed].len());
            for k in 0..self.xs[changed].len() {
                let x = self.xs[changed][k];
                saved.push((x, self.inf[x]));
                self.update_info(x);
            }
        }
        self.node_body(depth);
        for (x, i) in saved.into_iter() { self.inf[x] = i; }
    }

    fn node_body(&mut self, depth: usize) {
        // the branching term: his choice (the least count, ties to the lowest term; a term without candidates ends the
        // node), with the likely-small terms counted first so that the cap is small early
        let mut best: i64 = -1; let mut bc = u64::MAX; let mut sym_now = false;
        let tight_n = |s: &Solver, l: usize| s.xs[l].iter().filter(|&&x| s.u[x] == s.inf[x].rk).count();
        if self.cl.usesym && depth == 0 {
            let mut ord: Vec<usize> = (0..self.r).filter(|&l| self.gsz[self.grp[l]] == 1).collect();
            if !ord.is_empty() {
                ord.sort_by_cached_key(|&l| std::cmp::Reverse(tight_n(self, l)));
                for &l in ord.iter() {
                    let c = self.count(l, bc, true);
                    if c == 0 { return; }
                    if c < bc || (c == bc && (l as i64) < best) { bc = c; best = l as i64; }
                }
                sym_now = true;
            }
        }
        if !sym_now {
            let mut ord: Vec<usize> = (0..self.r).filter(|&l| (self.assigned >> l) & 1 == 0).collect();
            ord.sort_by_cached_key(|&l| std::cmp::Reverse(tight_n(self, l)));
            for &l in ord.iter() {
                let c = self.count(l, bc, false);
                if c == 0 { return; }
                if c < bc || (c == bc && (l as i64) < best) { bc = c; best = l as i64; }
            }
        }
        if best < 0 || bc == 0 { return; }
        let l = best as usize;
        let mut cand: Vec<(u16, u16)> = Vec::new();
        self.list(l, sym_now, &mut cand);
        // --pairsym: keep a pair only when it is the smallest of its orbit (key b * 4096 + c) under H, the elements of
        // GL4 that fix every assigned pair; only for a branching term whose coset occurs once, and when no group of
        // equal cosets is partly assigned (so his ordering of equal first factors and this rule do not interfere)
        if self.pairsym && self.cl.usesym && self.gsz[self.grp[l]] == 1 && !self.mixed_group() {
            let cl = self.cl;
            match (0..self.r).find(|&t| (self.assigned >> t) & 1 == 1) {
                None => {
                    // the root: b is already the smallest of its GL4 orbit, so only the stabilizer of b can lower the pair
                    cand.retain(|&(b, c)| cl.stab_b[b as usize].iter().all(|&g| cl.act_c(g as usize, c) >= c));
                }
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
        self.assigned |= 1 << l;
        for &(b, c) in cand.iter() {
            if self.gsz[self.grp[l]] > 1 {
                let key = ((b as u64) << NC) | c as u64; let mut bad = false;
                for l2 in 0..self.r {
                    if l2 != l && self.grp[l2] == self.grp[l] && (self.assigned >> l2) & 1 == 1 {
                        let k2 = ((self.bb[l2] as u64) << NC) | self.cc[l2] as u64;
                        if (l2 < l && key < k2) || (l2 > l && key > k2) { bad = true; break; }
                    }
                }
                if bad { continue; }
            }
            self.apply(l, b, c);
            let ok = !self.check || self.check_after(l);
            if !ok { CHECK_FAILS.fetch_add(1, Ordering::Relaxed); }
            if ok { self.bb[l] = b; self.cc[l] = c; self.dfs_from(depth + 1, l); }
            self.unapply(l, b, c);
            if self.found || self.aborted { break; }
        }
        self.assigned &= !(1 << l);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut pos: Vec<String> = vec![]; let mut th = 1usize; let mut tlim = 1e30f64; let mut maxnodes = u64::MAX; let mut pairsym = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => { i += 1; th = args[i].parse().unwrap(); }
            "--timelimit" => { i += 1; tlim = args[i].parse().unwrap(); }
            "--maxnodes" => { i += 1; maxnodes = args[i].parse().unwrap(); }
            "--pairsym" => { pairsym = true; }
            _ => pos.push(args[i].clone()),
        }
        i += 1;
    }
    if pos.len() != 2 { eprintln!("usage: csolve TARGET INSTANCES [--threads T] [--timelimit S] [--maxnodes N] [--pairsym]"); std::process::exit(2); }
    let cl = setup(&std::fs::read_to_string(&pos[0]).unwrap());
    eprintln!("target: XLT {}, GL4 symmetry {}", cl.xlt, if cl.usesym { "on" } else { "off" });
    // the leaves stream through in batches; the results are written in the order of the input
    use std::io::BufRead;
    let mut rd = std::io::BufReader::with_capacity(1 << 22, std::fs::File::open(&pos[1]).unwrap());
    let mut w = std::io::BufWriter::with_capacity(1 << 22, std::io::stdout().lock());
    let batch = 1usize << 16;
    loop {
        let mut lines: Vec<String> = Vec::with_capacity(batch);
        let mut ln = String::new();
        while lines.len() < batch {
            ln.clear();
            if rd.read_line(&mut ln).unwrap() == 0 { break; }
            let s = ln.trim_end();
            if !s.trim().is_empty() { lines.push(s.to_string()); }
        }
        if lines.is_empty() { break; }
        let next = AtomicUsize::new(0);
        let out: Vec<std::sync::Mutex<String>> = (0..lines.len()).map(|_| std::sync::Mutex::new(String::new())).collect();
        std::thread::scope(|sc| {
            for _ in 0..th.max(1) {
                sc.spawn(|| loop {
                    let k = next.fetch_add(1, Ordering::Relaxed); if k >= lines.len() { break; }
                    let ln = lines[k].as_str();
                    let body = match ln.find(':') { Some(p) => &ln[p + 1..], None => ln };
                    let v: Vec<usize> = body.split_whitespace().map(|x| x.parse().unwrap()).collect();
                    let mut s = Solver::new(&cl, &v, maxnodes, tlim, pairsym);
                    let pre = s.pre();
                    if pre { s.dfs(0); }
                    let dt = s.t0.elapsed().as_secs_f64();
                    let res = if s.found { "SAT" } else if s.aborted { "ABORT" } else { "UNSAT" };
                    let mut line = format!("{} {}| nodes {} time {:.4}s{}", res, ln, s.nodes, dt, if pre { "" } else { " (hyperplane fail)" });
                    if s.found {
                        let mut ok = true; let tt = &cl.tx;
                        // verify: for every functional X, T(X) = sum over the terms with X(a) = 1 of b c^T
                        for x in 1..(1usize << 9) { let mut m = [0u16; 16]; for l in 0..s.r { if (v[l] & x).count_ones() & 1 == 1 { for y in 0..NB { if (s.bb[l] >> y) & 1 == 1 { m[y] ^= s.cc[l]; } } } } if m[..NB] != tt[x][..NB] { ok = false; } }
                        line.push_str(&format!(" | verified {} | B", ok as u8)); for l in 0..s.r { line.push_str(&format!(" {}", s.bb[l])); }
                        line.push_str(" C"); for l in 0..s.r { line.push_str(&format!(" {}", s.cc[l])); }
                    }
                    *out[k].lock().unwrap() = line;
                });
            }
        });
        for o in out.iter() { writeln!(w, "{}", o.lock().unwrap()).unwrap(); }
    }
    w.flush().unwrap();
    eprintln!("check_after failed {} times", CHECK_FAILS.load(Ordering::Relaxed));
}
