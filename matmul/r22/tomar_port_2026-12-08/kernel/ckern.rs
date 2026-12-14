// ckern: the completion search of Tomar's tsolve4 (rank333-f2/cpp/tsolve/tsolve4.cc), the same tree, a faster node.
//
// Given first factors a_1..a_R (elements of F2^9, or cosets of a subspace E in quotient coordinates) and a target
// tensor T', decide whether there are nonzero b_l, c_l in F2^9 with sum_l a_l (x) b_l (x) c_l = T'.
//
// The search is his: for every functional X the residual Res(X) = T'(X) - sum_{assigned l, X(a_l)=1} b_l c_l^T and the
// number u(X) of unassigned terms with X(a_l) = 1; a term is chosen by the smallest number of candidate pairs (the
// first such term), every candidate pair is tried; a functional with rank Res(X) = u(X) ("tight") forces b in the
// column space, c in the row space and c.x = 1 for Res x = b; one with rank Res(X) = u(X) - 1 forces b in the column
// space or c in the row space.  The first branching uses the symmetry b -> bS, c -> S^-1 c when the target has it,
// and terms with equal first factors take their pairs in non-decreasing order.  Node counts are his.
//
// What is different is how a node is computed:
//  - a subspace of F2^9 is a 512-bit set: intersections are ANDs, sizes are popcounts, c.x = 1 is one table mask;
//  - the candidates of a term are counted from the smaller side (b or c), and a term with an empty side costs nothing;
//  - ranks, kernels and the sets of a functional are computed when a term needs them and kept per level of the
//    search: a functional changes only when a term through it is assigned; at the root they belong to the target.
//
// build: rustc --edition 2021 -O -C target-cpu=native ckern.rs -o ckern
// usage: ckern [--target TENSORFILE | --E e1,e2,..] [--maxnodes N] [--nodes-out FILE] [--schemes-out FILE]
//              [--hints-out FILE] [--max N] INSTANCES
//   INSTANCES: one line per instance, "v1 .. vR" or "tag: v1 .. vR"; with --E the values are 9-bit matrices
//   and are reduced modulo E; with --target (lines "x y z") they are in the coordinates of the target.
//   Without --target and --E the target is <3,3,3>.
// threads: CKERN_THREADS (default 10); the threads take the instances one at a time (par_map)
//
// A satisfiable instance gives a scheme: the first factors of its line with the b and c that the search found.
// ckern prints each scheme with two checks (report_scheme), on stderr and with --schemes-out also in a file.  The
// first check is the kernel's own (verify), in its coordinates.  The second is independent of the kernel: with --E,
// and without --target, IsDecomp of Tomar's Lean files modulo E (is_decomp_mod, E = {0} without --E); with --target,
// the sum of the terms against the lines of the target file (is_decomp_target).
//
// --hints-out FILE writes, for each instance, the hints of the search of ../leancal/Leancal/KNat.lean in the Lean
// kernel (nodeFollow): one line "NODES HEX", HEX the hints as one hexadecimal number, 6 bits a node in the order of
// the search (node i at bits 6i .. 6i + 5).  The hint of a node that branches on term l is 2l; that of a dead node is
// 2l + 1 for a term l with no candidate pair; a node with all terms assigned has none (0).  Of the dead terms of a
// node, the hint names the one whose count costs the kernel least (hint_dead): 2 for each value that the count visits,
// 3 for each functional whose information it must compute; on a tie, the lowest term.  The kernel search computes
// the information of a functional only when a count reads it, and `stale` follows that.  The option changes neither
// the tree nor the counts; it costs extra counts at the dead nodes.

use std::env;
use std::fs;
use std::io::Write;
use std::time::Instant;

type M512 = [u64; 8];
const ALL: M512 = [!0u64; 8];

#[inline(always)]
fn m_and(a: &mut M512, b: &M512) {
    for k in 0..8 {
        a[k] &= b[k];
    }
}
#[inline(always)]
fn m_andn(a: &mut M512, b: &M512) {
    for k in 0..8 {
        a[k] &= !b[k];
    }
}
#[inline(always)]
fn m_pop(a: &M512) -> u32 {
    let mut s = 0;
    for k in 0..8 {
        s += a[k].count_ones();
    }
    s
}
#[inline(always)]
fn m_is_zero(a: &M512) -> bool {
    (a[0] | a[1] | a[2] | a[3] | a[4] | a[5] | a[6] | a[7]) == 0
}
#[inline(always)]
fn m_tst(a: &M512, i: usize) -> bool {
    (a[i >> 6] >> (i & 63)) & 1 == 1
}
#[inline(always)]
fn par16(x: u16) -> u16 {
    (x.count_ones() & 1) as u16
}

fn rank9(m: &[u16; 9]) -> u8 {
    let mut bas = [0u16; 9];
    let mut rk = 0u8;
    for i in 0..9 {
        let mut v = m[i];
        while v != 0 {
            let h = (15 - v.leading_zeros()) as usize;
            if bas[h] == 0 {
                bas[h] = v;
                rk += 1;
                break;
            }
            v ^= bas[h];
        }
    }
    rk
}

// what a functional's residual gives: its rank, echelon bases of the column and the row space with the
// combinations that produce them, and the two kernels
#[derive(Clone, Copy)]
struct Info {
    rk: u8,
    ncb: u8,
    nrb: u8,
    nlk: u8,
    nrk: u8,
    cb: [u16; 9], // column space, pivots descending (vectors over the b coordinates)
    cc: [u16; 9], // Res * cc[i] = cb[i]
    ch: [u8; 9],
    rb: [u16; 9], // row space, pivots descending (vectors over the c coordinates)
    rc: [u16; 9], // rc[i]^T * Res = rb[i]^T
    rh: [u8; 9],
    lker: [u16; 9],
    rker: [u16; 9],
}

impl Info {
    fn zero() -> Info {
        Info { rk: 0, ncb: 0, nrb: 0, nlk: 0, nrk: 0, cb: [0; 9], cc: [0; 9], ch: [0; 9], rb: [0; 9], rc: [0; 9], rh: [0; 9], lker: [0; 9], rker: [0; 9] }
    }
    // res: rows over c (index b coordinate); rest: the transpose
    fn compute(res: &[u16; 9], rest: &[u16; 9]) -> Info {
        let mut inf = Info::zero();
        let mut bv = [0u16; 9];
        let mut bc = [0u16; 9];
        for z in 0..9 {
            let mut a = rest[z];
            let mut k = 1u16 << z;
            while a != 0 {
                let h = (15 - a.leading_zeros()) as usize;
                if bv[h] == 0 {
                    bv[h] = a;
                    bc[h] = k;
                    break;
                }
                a ^= bv[h];
                k ^= bc[h];
            }
            if a == 0 {
                inf.rker[inf.nrk as usize] = k;
                inf.nrk += 1;
            }
        }
        for h in (0..9).rev() {
            if bv[h] != 0 {
                let i = inf.ncb as usize;
                inf.cb[i] = bv[h];
                inf.cc[i] = bc[h];
                inf.ch[i] = h as u8;
                inf.ncb += 1;
            }
        }
        inf.rk = inf.ncb;
        let mut lv = [0u16; 9];
        let mut lc = [0u16; 9];
        for y in 0..9 {
            let mut a = res[y];
            let mut k = 1u16 << y;
            while a != 0 {
                let h = (15 - a.leading_zeros()) as usize;
                if lv[h] == 0 {
                    lv[h] = a;
                    lc[h] = k;
                    break;
                }
                a ^= lv[h];
                k ^= lc[h];
            }
            if a == 0 {
                inf.lker[inf.nlk as usize] = k;
                inf.nlk += 1;
            }
        }
        for h in (0..9).rev() {
            if lv[h] != 0 {
                let i = inf.nrb as usize;
                inf.rb[i] = lv[h];
                inf.rc[i] = lc[h];
                inf.rh[i] = h as u8;
                inf.nrb += 1;
            }
        }
        inf
    }
    // x with Res x = b, for b in the column space
    #[inline(always)]
    fn pre_x(&self, b: u16) -> u16 {
        let mut a = b;
        let mut x = 0u16;
        for i in 0..self.ncb as usize {
            let m = 0u16.wrapping_sub((a >> self.ch[i]) & 1);
            a ^= self.cb[i] & m;
            x ^= self.cc[i] & m;
        }
        x
    }
    // y with y^T Res = c^T, for c in the row space
    #[inline(always)]
    fn pre_y(&self, c: u16) -> u16 {
        let mut a = c;
        let mut y = 0u16;
        for i in 0..self.nrb as usize {
            let m = 0u16.wrapping_sub((a >> self.rh[i]) & 1);
            a ^= self.rb[i] & m;
            y ^= self.rc[i] & m;
        }
        y
    }
}

struct Tables {
    hyp0: Vec<M512>, // hyp0[k] = { v : v.k = 0 }
    orbit_min: M512, // b that is the smallest of { bS : S in GL3 }
    gl3: Vec<[u16; 3]>,
}

fn mul_b(b: u16, s: &[u16; 3]) -> u16 {
    let mut r = 0u16;
    for j in 0..3 {
        let row = (b >> (3 * j)) & 7;
        let mut o = 0u16;
        for k in 0..3 {
            if (row >> k) & 1 == 1 {
                o ^= s[k];
            }
        }
        r |= o << (3 * j);
    }
    r
}

impl Tables {
    fn new() -> Tables {
        let mut hyp0 = vec![[0u64; 8]; 512];
        for k in 0..512usize {
            for v in 0..512usize {
                if (v & k).count_ones() & 1 == 0 {
                    hyp0[k][v >> 6] |= 1u64 << (v & 63);
                }
            }
        }
        let mut gl3: Vec<[u16; 3]> = Vec::new();
        for r0 in 1..8u16 {
            for r1 in 1..8u16 {
                for r2 in 1..8u16 {
                    let m = [r0, r1, r2];
                    let mut bas = [0u16; 3];
                    let mut rk = 0;
                    for i in 0..3 {
                        let mut v = m[i];
                        while v != 0 {
                            let h = (15 - v.leading_zeros()) as usize;
                            if bas[h] == 0 {
                                bas[h] = v;
                                rk += 1;
                                break;
                            }
                            v ^= bas[h];
                        }
                    }
                    if rk == 3 {
                        gl3.push(m);
                    }
                }
            }
        }
        assert_eq!(gl3.len(), 168);
        let mut orbit_min: M512 = [0; 8];
        for b in 0..512u16 {
            if gl3.iter().all(|s| mul_b(b, s) >= b) {
                orbit_min[(b >> 6) as usize] |= 1u64 << (b & 63);
            }
        }
        Tables { hyp0, orbit_min, gl3 }
    }
}

struct Target {
    xl: usize,
    tt: Vec<u8>,        // x * 81 + y * 9 + z
    tx: Vec<[u16; 9]>,  // T(X): rows over c, index b coordinate
    txt: Vec<[u16; 9]>, // transpose
    sym: bool,
    info0: Vec<Info>,
    col0: Vec<M512>,
    row0: Vec<M512>,
    xs_of: Vec<Vec<u16>>, // coset a -> the functionals X with X(a) = 1
}

fn masks_of(inf: &Info, tb: &Tables) -> (M512, M512) {
    let mut col = ALL;
    for i in 0..inf.nlk as usize {
        m_and(&mut col, &tb.hyp0[inf.lker[i] as usize]);
    }
    let mut row = ALL;
    for i in 0..inf.nrk as usize {
        m_and(&mut row, &tb.hyp0[inf.rker[i] as usize]);
    }
    (col, row)
}

impl Target {
    fn new(tt: Vec<u8>, xl: usize, want_sym: bool, tb: &Tables) -> Target {
        let mut tx = vec![[0u16; 9]; xl];
        let mut txt = vec![[0u16; 9]; xl];
        for x in 1..xl {
            for y in 0..9 {
                let mut row = 0u16;
                for z in 0..9 {
                    let mut v = 0u8;
                    for xb in 0..9 {
                        if (x >> xb) & 1 == 1 {
                            v ^= tt[xb * 81 + y * 9 + z];
                        }
                    }
                    row |= (v as u16) << z;
                }
                tx[x][y] = row;
            }
            for z in 0..9 {
                let mut col = 0u16;
                for y in 0..9 {
                    if (tx[x][y] >> z) & 1 == 1 {
                        col |= 1 << y;
                    }
                }
                txt[x][z] = col;
            }
        }
        // the symmetry (b, c) -> (b S, S^-1 c) for every S in GL3 (his check, tsolve3)
        let mut sym = want_sym;
        if sym {
            'outer: for s in tb.gl3.iter() {
                let mut si: Option<[u16; 3]> = None;
                for t in tb.gl3.iter() {
                    let mut id = true;
                    for r in 0..3 {
                        let mut row = 0u16;
                        for k in 0..3 {
                            if (s[r] >> k) & 1 == 1 {
                                row ^= t[k];
                            }
                        }
                        if row != 1 << r {
                            id = false;
                            break;
                        }
                    }
                    if id {
                        si = Some(*t);
                        break;
                    }
                }
                let si = si.expect("no inverse in GL3");
                let mul_c = |c: u16| -> u16 {
                    let mut r = 0u16;
                    for rr in 0..3 {
                        let mut o = 0u16;
                        for k in 0..3 {
                            if (si[rr] >> k) & 1 == 1 {
                                o ^= (c >> (3 * k)) & 7;
                            }
                        }
                        r |= o << (3 * rr);
                    }
                    r
                };
                for x in 0..9 {
                    let mut img = [[0u8; 9]; 9];
                    for y in 0..9 {
                        for z in 0..9 {
                            if tt[x * 81 + y * 9 + z] != 0 {
                                let by = mul_b(1 << y, s);
                                let cz = mul_c(1 << z);
                                for y2 in 0..9 {
                                    if (by >> y2) & 1 == 1 {
                                        for z2 in 0..9 {
                                            if (cz >> z2) & 1 == 1 {
                                                img[y2][z2] ^= 1;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    for y in 0..9 {
                        for z in 0..9 {
                            if img[y][z] != tt[x * 81 + y * 9 + z] {
                                sym = false;
                                break 'outer;
                            }
                        }
                    }
                }
            }
        }
        let mut info0 = vec![Info::zero(); xl];
        let mut col0 = vec![ALL; xl];
        let mut row0 = vec![ALL; xl];
        for x in 1..xl {
            info0[x] = Info::compute(&tx[x], &txt[x]);
            let (c, r) = masks_of(&info0[x], tb);
            col0[x] = c;
            row0[x] = r;
        }
        let mut xs_of: Vec<Vec<u16>> = vec![Vec::new(); xl];
        for a in 1..xl {
            for x in 1..xl {
                if (a & x).count_ones() & 1 == 1 {
                    xs_of[a].push(x as u16);
                }
            }
        }
        Target { xl, tt, tx, txt, sym, info0, col0, row0, xs_of }
    }
}

const MAXR: usize = 32;

struct Solver<'a> {
    t: &'a Target,
    tb: &'a Tables,
    r: usize,
    a: [u16; MAXR],
    grp: [u8; MAXR],
    gsz: [u8; MAXR],
    res: Vec<[u16; 9]>,
    rest: Vec<[u16; 9]>,
    u: Vec<i16>,
    assigned: u32,
    bsel: [u16; MAXR],
    csel: [u16; MAXR],
    nodes: u64,
    maxnodes: u64,
    aborted: bool,
    found: bool,
    // per level of the search and functional: rank, info and the two sets; a functional's current state is kept
    // at the level of the last assignment through it (level 0: the target)
    lvl: Vec<u8>,
    prev: Vec<u8>,       // (level, X) -> the level X had before
    nw: usize,           // 64-bit words per level in the valid sets
    rk_valid: Vec<u64>,
    info_valid: Vec<u64>,
    rk_c: Vec<u8>,
    info_c: Vec<Info>,
    col_c: Vec<M512>,
    row_c: Vec<M512>,
    tl: Vec<u32>, // scratch: slots of the tight functionals of a term
    sl: Vec<u32>, // scratch: slots of its slack-1 functionals
    cands: Vec<Vec<(u16, u16)>>,
    killer: [u8; MAXR + 1], // per depth: the term that had no candidate at the last dead node
    fast_dead: bool,
    // --hints-out (see the top of this file)
    hints_on: bool,
    hints: Vec<u8>,   // the hint of each node of the instance
    stale: Vec<M512>, // per depth: the functionals whose information the kernel search has not computed at that node
    xsm: Vec<M512>,   // per coset a: the functionals X with X(a) = 1, as a set
}

impl<'a> Solver<'a> {
    fn new(t: &'a Target, tb: &'a Tables) -> Solver<'a> {
        let xl = t.xl;
        let nlev = MAXR + 1;
        let nw = (xl + 63) / 64;
        let mut s = Solver {
            t,
            tb,
            r: 0,
            a: [0; MAXR],
            grp: [0; MAXR],
            gsz: [0; MAXR],
            res: t.tx.clone(),
            rest: t.txt.clone(),
            u: vec![0; xl],
            assigned: 0,
            bsel: [0; MAXR],
            csel: [0; MAXR],
            nodes: 0,
            maxnodes: u64::MAX,
            aborted: false,
            found: false,
            lvl: vec![0; xl],
            prev: vec![0; nlev * xl],
            nw,
            rk_valid: vec![0; nlev * nw],
            info_valid: vec![0; nlev * nw],
            rk_c: vec![0; nlev * xl],
            info_c: vec![Info::zero(); nlev * xl],
            col_c: vec![ALL; nlev * xl],
            row_c: vec![ALL; nlev * xl],
            tl: Vec::new(),
            sl: Vec::new(),
            cands: (0..nlev).map(|_| Vec::new()).collect(),
            killer: [255; MAXR + 1],
            fast_dead: true,
            hints_on: false,
            hints: Vec::new(),
            stale: vec![[0u64; 8]; nlev],
            xsm: (0..xl)
                .map(|a| {
                    let mut m = [0u64; 8];
                    for &x in t.xs_of[a].iter() {
                        m[(x as usize) >> 6] |= 1u64 << (x & 63);
                    }
                    m
                })
                .collect(),
        };
        // level 0 belongs to the target
        for x in 1..xl {
            s.rk_c[x] = t.info0[x].rk;
            s.info_c[x] = t.info0[x];
            s.col_c[x] = t.col0[x];
            s.row_c[x] = t.row0[x];
            s.rk_valid[x >> 6] |= 1u64 << (x & 63);
            s.info_valid[x >> 6] |= 1u64 << (x & 63);
        }
        s
    }

    // returns false when a hyperplane count already fails (his "hyperplane fail": no search)
    fn load(&mut self, inst: &[u16]) -> bool {
        let t = self.t;
        let xl = t.xl;
        self.r = inst.len();
        assert!(self.r <= MAXR);
        self.res.copy_from_slice(&t.tx);
        self.rest.copy_from_slice(&t.txt);
        for x in 0..xl {
            self.u[x] = 0;
            self.lvl[x] = 0;
        }
        for l in 0..self.r {
            self.a[l] = inst[l];
            self.grp[l] = l as u8;
            for l2 in 0..l {
                if inst[l2] == inst[l] {
                    self.grp[l] = self.grp[l2];
                    break;
                }
            }
            for &x in t.xs_of[inst[l] as usize].iter() {
                self.u[x as usize] += 1;
            }
        }
        for l in 0..self.r {
            self.gsz[l] = 0;
        }
        for l in 0..self.r {
            self.gsz[self.grp[l] as usize] += 1;
        }
        self.assigned = 0;
        self.nodes = 0;
        self.aborted = false;
        self.found = false;
        self.hints.clear();
        self.stale[0] = [0u64; 8];
        for x in 1..xl {
            if t.info0[x].rk as i16 > self.u[x] {
                return false;
            }
        }
        true
    }

    #[inline(always)]
    fn rank_of(&mut self, x: usize) -> u8 {
        let lv = self.lvl[x] as usize;
        let slot = lv * self.t.xl + x;
        let w = lv * self.nw + (x >> 6);
        let bit = 1u64 << (x & 63);
        if self.rk_valid[w] & bit == 0 {
            self.rk_c[slot] = rank9(&self.res[x]);
            self.rk_valid[w] |= bit;
        }
        self.rk_c[slot]
    }

    #[inline(always)]
    fn ensure_info(&mut self, x: usize) -> u32 {
        let lv = self.lvl[x] as usize;
        let slot = lv * self.t.xl + x;
        let w = lv * self.nw + (x >> 6);
        let bit = 1u64 << (x & 63);
        if self.info_valid[w] & bit == 0 {
            let inf = Info::compute(&self.res[x], &self.rest[x]);
            let (c, r) = masks_of(&inf, self.tb);
            self.info_c[slot] = inf;
            self.col_c[slot] = c;
            self.row_c[slot] = r;
            self.info_valid[w] |= bit;
        }
        slot as u32
    }

    // the tight and the slack-1 functionals of term l, as slots of the level store
    fn classify(&mut self, l: usize) {
        let t = self.t;
        self.tl.clear();
        self.sl.clear();
        let xs = &t.xs_of[self.a[l] as usize];
        for &x in xs.iter() {
            let x = x as usize;
            let s = self.u[x] as i32 - self.rank_of(x) as i32;
            if s == 0 {
                let slot = self.ensure_info(x);
                self.tl.push(slot);
            } else if s == 1 {
                let slot = self.ensure_info(x);
                self.sl.push(slot);
            }
        }
    }

    // the number of candidate pairs of term l as his program counts them (c = 0 is counted when no functional is
    // tight); exact when at most cap, some number above cap otherwise
    fn count(&mut self, l: usize, cap: u64, sym: bool) -> u64 {
        self.classify(l);
        let tb = self.tb;
        let mut c0 = ALL;
        let mut bl = ALL;
        for &s in self.tl.iter() {
            m_and(&mut c0, &self.row_c[s as usize]);
            m_and(&mut bl, &self.col_c[s as usize]);
        }
        bl[0] &= !1u64;
        if sym {
            m_and(&mut bl, &tb.orbit_min);
        }
        let nb = m_pop(&bl);
        if nb == 0 {
            return 0;
        }
        let nc = m_pop(&c0);
        if !self.tl.is_empty() && nc == 1 {
            return 0;
        }
        let mut tot = 0u64;
        if nb <= nc {
            for w in 0..8 {
                let mut bits = bl[w];
                while bits != 0 {
                    let b = 64 * w + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let mut cb = c0;
                    for &s in self.tl.iter() {
                        let x = self.info_c[s as usize].pre_x(b as u16);
                        m_andn(&mut cb, &tb.hyp0[x as usize]);
                    }
                    if m_is_zero(&cb) {
                        continue;
                    }
                    for &s in self.sl.iter() {
                        if !m_tst(&self.col_c[s as usize], b) {
                            m_and(&mut cb, &self.row_c[s as usize]);
                        }
                    }
                    tot += m_pop(&cb) as u64;
                    if tot > cap {
                        return tot;
                    }
                }
            }
        } else {
            for w in 0..8 {
                let mut bits = c0[w];
                while bits != 0 {
                    let c = 64 * w + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let mut bc = bl;
                    for &s in self.tl.iter() {
                        let y = self.info_c[s as usize].pre_y(c as u16);
                        m_andn(&mut bc, &tb.hyp0[y as usize]);
                    }
                    if m_is_zero(&bc) {
                        continue;
                    }
                    for &s in self.sl.iter() {
                        if !m_tst(&self.row_c[s as usize], c) {
                            m_and(&mut bc, &self.col_c[s as usize]);
                        }
                    }
                    tot += m_pop(&bc) as u64;
                    if tot > cap {
                        return tot;
                    }
                }
            }
        }
        tot
    }

    // the candidate pairs of term l, c nonzero
    fn list(&mut self, l: usize, sym: bool, depth: usize) {
        self.classify(l);
        let tb = self.tb;
        let mut c0 = ALL;
        let mut bl = ALL;
        for &s in self.tl.iter() {
            m_and(&mut c0, &self.row_c[s as usize]);
            m_and(&mut bl, &self.col_c[s as usize]);
        }
        bl[0] &= !1u64;
        c0[0] &= !1u64;
        if sym {
            m_and(&mut bl, &tb.orbit_min);
        }
        let mut out = std::mem::take(&mut self.cands[depth]);
        out.clear();
        for w in 0..8 {
            let mut bits = bl[w];
            while bits != 0 {
                let b = 64 * w + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let mut cb = c0;
                for &s in self.tl.iter() {
                    let x = self.info_c[s as usize].pre_x(b as u16);
                    m_andn(&mut cb, &tb.hyp0[x as usize]);
                }
                for &s in self.sl.iter() {
                    if !m_tst(&self.col_c[s as usize], b) {
                        m_and(&mut cb, &self.row_c[s as usize]);
                    }
                }
                for w2 in 0..8 {
                    let mut cbits = cb[w2];
                    while cbits != 0 {
                        let c = 64 * w2 + cbits.trailing_zeros() as usize;
                        cbits &= cbits - 1;
                        out.push((b as u16, c as u16));
                    }
                }
            }
        }
        self.cands[depth] = out;
    }

    #[inline(always)]
    fn flip(&mut self, l: usize, b: u16, c: u16) {
        let t = self.t;
        for &x in t.xs_of[self.a[l] as usize].iter() {
            let x = x as usize;
            let r = &mut self.res[x];
            for y in 0..9 {
                r[y] ^= c & 0u16.wrapping_sub((b >> y) & 1);
            }
            let rt = &mut self.rest[x];
            for z in 0..9 {
                rt[z] ^= b & 0u16.wrapping_sub((c >> z) & 1);
            }
        }
    }

    fn apply(&mut self, l: usize, b: u16, c: u16, child: usize) {
        self.flip(l, b, c);
        let t = self.t;
        let xl = t.xl;
        for &x in t.xs_of[self.a[l] as usize].iter() {
            let x = x as usize;
            self.u[x] -= 1;
            self.prev[child * xl + x] = self.lvl[x];
            self.lvl[x] = child as u8;
        }
        for w in 0..self.nw {
            self.rk_valid[child * self.nw + w] = 0;
            self.info_valid[child * self.nw + w] = 0;
        }
    }

    fn unapply(&mut self, l: usize, b: u16, c: u16, child: usize) {
        self.flip(l, b, c);
        let t = self.t;
        let xl = t.xl;
        for &x in t.xs_of[self.a[l] as usize].iter() {
            let x = x as usize;
            self.u[x] += 1;
            self.lvl[x] = self.prev[child * xl + x];
        }
    }

    // --hints-out: the stale set of the child of the node at depth that assigned term l (apply done).  The kernel
    // search computes the information of term l at the node (refresh), and the child changes the functionals of l
    // again; then only the tight and the slack functionals stay stale (mkNode).
    fn stale_child(&mut self, depth: usize, l: usize) {
        let mut m = self.stale[depth];
        let xs = self.xsm[self.a[l] as usize];
        for w in 0..8 {
            m[w] |= xs[w];
        }
        let mut out = [0u64; 8];
        for w in 0..8 {
            let mut bits = m[w];
            while bits != 0 {
                let x = 64 * w + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let d = self.u[x] as i32 - self.rank_of(x) as i32;
                if d == 0 || d == 1 {
                    out[w] |= 1u64 << (x & 63);
                }
            }
        }
        self.stale[depth + 1] = out;
    }

    // --hints-out: the cost in the kernel of the count of term l at the node at depth, if that count gives 0 (with the
    // symmetry of the root if sym) and the cost beats bc (below it, or equal with tie): 2 for each value that the
    // count visits (none when a side is empty), 3 for each stale functional of the term.  As leancal's deadCost.
    fn dead_cost(&mut self, depth: usize, l: usize, sym: bool, bc: u64, tie: bool) -> Option<u64> {
        let beats = |c: u64| c < bc || (c == bc && tie);
        let xs = self.xsm[self.a[l] as usize];
        let mut lanes = 0u64;
        for w in 0..8 {
            lanes += (xs[w] & self.stale[depth][w]).count_ones() as u64;
        }
        if !beats(3 * lanes) {
            return None;
        }
        self.classify(l);
        let mut c0 = ALL;
        let mut bl = ALL;
        for &s in self.tl.iter() {
            m_and(&mut c0, &self.row_c[s as usize]);
            m_and(&mut bl, &self.col_c[s as usize]);
        }
        bl[0] &= !1u64;
        if sym {
            m_and(&mut bl, &self.tb.orbit_min);
        }
        let nb = m_pop(&bl) as u64;
        let nc = m_pop(&c0) as u64;
        let visits = if nb == 0 || (!self.tl.is_empty() && nc == 1) { 0 } else if nb <= nc { nb } else { nc };
        let c = 2 * visits + 3 * lanes;
        if !beats(c) {
            return None;
        }
        if self.count(l, 0, sym) == 0 { Some(c) } else { None }
    }

    // --hints-out: the hint of a dead node at depth where term l0 has no candidate pair: the dead term whose count
    // costs the kernel least, the lowest on a tie.  As leancal's cheapestDead.
    fn hint_dead(&mut self, idx: usize, depth: usize, sym_scan: bool, l0: usize) {
        let mut best = l0;
        let s0 = sym_scan && self.gsz[self.grp[l0] as usize] == 1;
        let mut bc = self.dead_cost(depth, l0, s0, u64::MAX, true).unwrap_or(u64::MAX);
        for l in 0..self.r {
            if (self.assigned >> l) & 1 == 1 || l == l0 {
                continue;
            }
            let sym = sym_scan && self.gsz[self.grp[l] as usize] == 1;
            if let Some(c) = self.dead_cost(depth, l, sym, bc, l < best) {
                best = l;
                bc = c;
            }
        }
        self.hints[idx] = (2 * best + 1) as u8;
    }

    fn dfs(&mut self, depth: usize) {
        if self.aborted || self.found {
            return;
        }
        self.nodes += 1;
        if self.nodes > self.maxnodes {
            self.aborted = true;
            return;
        }
        let idx = (self.nodes - 1) as usize; // the index of this node in the order of the search (--hints-out)
        if self.hints_on {
            self.hints.resize(idx + 1, 0);
        }
        let r = self.r;
        let full = if r == 32 { u32::MAX } else { (1u32 << r) - 1 };
        if self.assigned == full {
            for x in 1..self.t.xl {
                for y in 0..9 {
                    if self.res[x][y] != 0 {
                        return;
                    }
                }
            }
            self.found = true;
            return;
        }
        // his scan takes the first term with the fewest candidates and stops at a term with none.  A node with
        // such a term is dead whichever term shows it, so that is tested first, cheaply (a count with cap 0 ends
        // at the first candidate), starting with the term that killed the last node of this depth.
        let sym_scan = self.t.sym && depth == 0 && (0..r).any(|l| self.gsz[self.grp[l] as usize] == 1);
        if self.fast_dead {
            let k = self.killer[depth] as usize;
            if !sym_scan && k < r && (self.assigned >> k) & 1 == 0 && self.count(k, 0, false) == 0 {
                if self.hints_on {
                    self.hint_dead(idx, depth, sym_scan, k);
                }
                return;
            }
            let mut seen: u32 = 0; // groups already tested: equal first factors have equal candidates
            for l in 0..r {
                if (self.assigned >> l) & 1 == 1 {
                    continue;
                }
                let g = self.grp[l] as usize;
                if sym_scan {
                    if self.gsz[g] != 1 {
                        continue;
                    }
                } else {
                    if (seen >> g) & 1 == 1 || l == k {
                        continue;
                    }
                    seen |= 1u32 << g;
                }
                if self.count(l, 0, sym_scan) == 0 {
                    self.killer[depth] = l as u8;
                    if self.hints_on {
                        self.hint_dead(idx, depth, sym_scan, l);
                    }
                    return;
                }
            }
        }
        let mut best = usize::MAX;
        let mut bc = u64::MAX;
        let mut sym_now = false;
        if sym_scan {
            for l in 0..r {
                if self.gsz[self.grp[l] as usize] == 1 {
                    let c = self.count(l, bc, true);
                    if c < bc {
                        bc = c;
                        best = l;
                        sym_now = true;
                        if c == 0 {
                            break;
                        }
                    }
                }
            }
        }
        if !sym_now {
            bc = u64::MAX;
            best = usize::MAX;
            let mut seen: u32 = 0;
            for l in 0..r {
                if (self.assigned >> l) & 1 == 0 {
                    // a later term with the same first factor has the same count and never wins
                    let g = self.grp[l] as usize;
                    if (seen >> g) & 1 == 1 {
                        continue;
                    }
                    seen |= 1u32 << g;
                    let c = self.count(l, bc, false);
                    if c < bc {
                        bc = c;
                        best = l;
                        if c == 0 {
                            break;
                        }
                    }
                }
            }
        }
        if best == usize::MAX || bc == 0 {
            if self.hints_on && best != usize::MAX {
                self.hint_dead(idx, depth, sym_scan, best);
            }
            return;
        }
        let l = best;
        if self.hints_on {
            self.hints[idx] = (2 * l) as u8;
        }
        self.list(l, sym_now, depth);
        self.assigned |= 1u32 << l;
        let n = self.cands[depth].len();
        let in_group = self.gsz[self.grp[l] as usize] > 1;
        for i in 0..n {
            let (b, c) = self.cands[depth][i];
            if in_group {
                // pairs of terms with one first factor are non-decreasing along the term index
                let key = 512 * b as u32 + c as u32;
                let mut bad = false;
                for l2 in 0..r {
                    if l2 != l && self.grp[l2] == self.grp[l] && (self.assigned >> l2) & 1 == 1 {
                        let k2 = 512 * self.bsel[l2] as u32 + self.csel[l2] as u32;
                        if (l2 < l && key < k2) || (l2 > l && key > k2) {
                            bad = true;
                            break;
                        }
                    }
                }
                if bad {
                    continue;
                }
            }
            self.apply(l, b, c, depth + 1);
            self.bsel[l] = b;
            self.csel[l] = c;
            if self.hints_on {
                self.stale_child(depth, l);
            }
            self.dfs(depth + 1);
            self.unapply(l, b, c, depth + 1);
            if self.found || self.aborted {
                break;
            }
        }
        self.assigned &= !(1u32 << l);
    }

    // is the assignment found a decomposition of the target?
    fn verify(&self) -> bool {
        let t = self.t;
        let mut nx = 0;
        while (1usize << nx) < t.xl {
            nx += 1;
        }
        for x in 0..nx {
            for y in 0..9 {
                for z in 0..9 {
                    let mut s = 0u16;
                    for l in 0..self.r {
                        s ^= ((self.a[l] >> x) & 1) & ((self.bsel[l] >> y) & 1) & ((self.csel[l] >> z) & 1);
                    }
                    if s as u8 != t.tt[x * 81 + y * 9 + z] {
                        return false;
                    }
                }
            }
        }
        let _ = par16(0);
        true
    }
}

// The schemes that the search finds.  In the runs of the route there must be none: a scheme would be a
// decomposition of the target with R terms.  How many were found, how many of the printed ones failed the second
// check, the file that --schemes-out names, and the most lines that report_scheme prints.
static SCHEMES_FOUND: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static SCHEMES_FAILED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static SCHEME_FILE: std::sync::OnceLock<std::sync::Mutex<fs::File>> = std::sync::OnceLock::new();
const SCHEMES_PRINTED_MAX: u64 = 100;

// a 3x3 matrix over F2 as 9 characters: character 3r+s is entry (r, s), that is bit 3r+s of its code
fn bits9(v: u16) -> String {
    (0..9).map(|p| if (v >> p) & 1 == 1 { '1' } else { '0' }).collect()
}

// IsDecomp of Tomar's Lean files (lean/RootSound/Tensor.lean) taken modulo E, independent of the kernel and of its
// coordinates.  IsDecomp says: for all i, j, j', k, k', i',  sum_s a_s(i,j) b_s(j',k) c_s(k',i') = [j = j' and
// k = k' and i = i'] over F2, where entry (r, s) of a matrix is bit 3r+s of its code.  Modulo E the sum over i and
// j is weighted by a matrix P with <P, e> = 0 for every e in E, where <P, a> = sum_{i,j} P(i,j) a(i,j):
//   for every such P and all j', k, k', i':  sum_s <P, a_s> b_s(j',k) c_s(k',i') = [k = k'] P(i',j').
// This holds exactly when sum_s a_s x b_s x c_s and <3,3,3> differ by a tensor whose first factors lie in E.
// The matrices P are found by trying all 512.  With E = {0} every P counts; the 9 P with one entry give IsDecomp.
// (The same function as in ../classes/ipenum.rs and, for E = {0}, is_decomp in ../admis/admis.rs.)
fn is_decomp_mod(terms: &[(u16, u16, u16)], e: &[u16]) -> bool {
    let ent = |m: u16, r: usize, s: usize| ((m >> (3 * r + s)) & 1) as u8;
    let dot = |p: u16, a: u16| ((p & a).count_ones() & 1) as u8;
    for p in 0..512u16 {
        if e.iter().any(|&v| dot(p, v) == 1) {
            continue;
        }
        for j2 in 0..3 {
            for k in 0..3 {
                for k2 in 0..3 {
                    for i2 in 0..3 {
                        let mut s = 0u8;
                        for &(a, b, c) in terms {
                            s ^= dot(p, a) & ent(b, j2, k) & ent(c, k2, i2);
                        }
                        let rhs = if k == k2 { ent(p, i2, j2) } else { 0 };
                        if s != rhs {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

// the second check with --target, independent of the kernel: the sum of the terms a x b x c equals the target of the
// file, where each line "x y z" adds the unit tensor e_x x e_y x e_z over F2 (as main reads the file).  The first
// factors are in the coordinates of the target, as in the instance file.
fn is_decomp_target(terms: &[(u16, u16, u16)], triples: &[(usize, usize, usize)]) -> bool {
    let mut d = [0u8; 729];
    for &(x, y, z) in triples {
        d[x * 81 + y * 9 + z] ^= 1;
    }
    for &(a, b, c) in terms {
        for x in 0..9 {
            for y in 0..9 {
                for z in 0..9 {
                    d[x * 81 + y * 9 + z] ^= (((a >> x) & (b >> y) & (c >> z)) & 1) as u8;
                }
            }
        }
    }
    d.iter().all(|&v| v == 0)
}

// the second check of a scheme: modulo E (E = {0} for <3,3,3> itself), or against the lines of a target file
enum Check {
    ModE(Vec<u16>),
    Target(String, Vec<(usize, usize, usize)>),
}

// prints a scheme that the search found, on stderr and in the file of --schemes-out, at most SCHEMES_PRINTED_MAX of
// them: "SCHEME n LABEL terms R E e1,e2,.. kernel-check ok IsDecomp-mod-E-check ok: a:b:c a:b:c ..." or, with
// --target, "SCHEME n LABEL terms R target FILE kernel-check ok target-check ok: ...", with the factors in the form
// of bits9.  The first factors a are those of the instance line.  kernel_ok is the kernel's own check (verify).
fn report_scheme(label: &str, terms: &[(u16, u16, u16)], check: &Check, kernel_ok: bool) {
    let n = SCHEMES_FOUND.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
    if n > SCHEMES_PRINTED_MAX {
        return;
    }
    let (what, name, ok) = match check {
        Check::ModE(e) => {
            let es: Vec<String> = e.iter().map(|v| v.to_string()).collect();
            (format!("E {}", es.join(",")), "IsDecomp-mod-E-check", is_decomp_mod(terms, e))
        }
        Check::Target(f, tr) => (format!("target {}", f), "target-check", is_decomp_target(terms, tr)),
    };
    if !ok {
        SCHEMES_FAILED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
    let mut line = format!("SCHEME {} {} terms {} {} kernel-check {} {} {}:", n, label, terms.len(), what,
                           if kernel_ok { "ok" } else { "FAILED" }, name, if ok { "ok" } else { "FAILED" });
    for &(a, b, c) in terms {
        line.push_str(&format!(" {}:{}:{}", bits9(a), bits9(b), bits9(c)));
    }
    eprintln!("{}", line);
    if let Some(f) = SCHEME_FILE.get() {
        let mut f = f.lock().unwrap();
        writeln!(f, "{}", line).unwrap();
    }
}

// the gate of the two checks, run before the search.  Laderman's scheme reduced mod 2 is the lists LA, LB, LC of
// Tomar's lean/R22B/Corollaries.lean (rank333-f2, Apache 2.0), where Lean proves laderman_isDecomp.  is_decomp_mod
// must accept the scheme with E = {0} and refuse it with one bit changed.  Without its term whose first factor is the
// matrix 1 (entry (0,0) alone) it must accept it modulo E = <1> and refuse it with E = {0} and with E = <2>.
// is_decomp_target must accept the scheme against the 27 lines of <3,3,3> (x = 3i+j, y = 3j+k, z = 3k+i, the target
// that main builds without --target and --E) and refuse the copy with one bit changed.
fn gate_scheme_check() -> bool {
    const LA: [u16; 23] = [415, 9, 16, 25, 24, 1, 193, 65, 192, 247, 128, 388, 260, 4, 384, 52, 36, 48, 2, 32, 8, 64, 256];
    const LB: [u16; 23] = [16, 18, 379, 19, 3, 1, 37, 36, 5, 32, 253, 208, 144, 64, 192, 352, 288, 320, 8, 128, 4, 2, 256];
    const LC: [u16; 23] = [8, 18, 2, 26, 24, 351, 324, 260, 320, 64, 4, 44, 36, 239, 40, 194, 130, 192, 1, 16, 128, 32, 256];
    let lad: Vec<(u16, u16, u16)> = (0..23).map(|s| (LA[s], LB[s], LC[s])).collect();
    let mut changed = lad.clone();
    changed[0].1 ^= 1;
    let short: Vec<(u16, u16, u16)> = lad.iter().filter(|t| t.0 != 1).cloned().collect();
    let t333: Vec<(usize, usize, usize)> = (0..27).map(|n| (n / 9, n / 3 % 3, n % 3)).map(|(i, j, k)| (3 * i + j, 3 * j + k, 3 * k + i)).collect();
    is_decomp_mod(&lad, &[0]) && !is_decomp_mod(&changed, &[0]) && short.len() == 22 && is_decomp_mod(&short, &[1])
        && !is_decomp_mod(&short, &[0]) && !is_decomp_mod(&short, &[2])
        && is_decomp_target(&lad, &t333) && !is_decomp_target(&changed, &t333)
}

// --hints-out: the hints of an instance as one hexadecimal number, hint i at bits 6i .. 6i + 5 ("0" for none)
fn hints_hex(h: &[u8]) -> String {
    let mut words = vec![0u64; (6 * h.len()) / 64 + 2];
    for (i, &v) in h.iter().enumerate() {
        let (w, o) = ((6 * i) / 64, (6 * i) % 64);
        words[w] |= (v as u64 & 63) << o;
        if o > 58 {
            words[w + 1] |= (v as u64 & 63) >> (64 - o);
        }
    }
    let mut out = String::new();
    for w in (0..words.len()).rev() {
        for k in (0..16).rev() {
            let d = (words[w] >> (4 * k)) & 15;
            if d != 0 || !out.is_empty() {
                out.push(std::char::from_digit(d as u32, 16).unwrap());
            }
        }
    }
    if out.is_empty() {
        out.push('0');
    }
    out
}

fn parse_ints(line: &str) -> Vec<i64> {
    let body = match line.find(':') {
        Some(p) => &line[p + 1..],
        None => line,
    };
    body.split(|c: char| c.is_whitespace() || c == ',').filter(|t| !t.is_empty()).filter_map(|t| t.parse::<i64>().ok()).collect()
}

fn par_map<T: Send, F: Fn(usize, usize) -> T + Sync>(n: usize, nthreads: usize, f: F) -> Vec<T> {
    // f(thread, index); results in index order.  A free thread takes the next instance, one at a time.  Until
    // 2026-12-12 it took 64, so a file of at most 64 instances ran on one thread (the files of solutions over the
    // node limit of the route have 1 to 92).  The cost of an instance varies widely: in one such file, one instance
    // of 19 has 35% of the nodes.  An atomic add for each instance costs far less than the cheapest instance.
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut parts: Vec<Vec<(usize, T)>> = Vec::new();
    std::thread::scope(|sc| {
        let mut hs = Vec::new();
        for th in 0..nthreads.max(1) {
            let (nr, fr) = (&next, &f);
            hs.push(sc.spawn(move || {
                let mut out: Vec<(usize, T)> = Vec::new();
                loop {
                    let i = nr.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    out.push((i, fr(th, i)));
                }
                out
            }));
        }
        for h in hs {
            parts.push(h.join().unwrap());
        }
    });
    let mut all: Vec<(usize, T)> = parts.into_iter().flatten().collect();
    all.sort_by_key(|p| p.0);
    all.into_iter().map(|p| p.1).collect()
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut target_file: Option<String> = None;
    let mut e_list: Option<Vec<u16>> = None;
    let mut inst_file: Option<String> = None;
    let mut nodes_out: Option<String> = None;
    let mut schemes_out: Option<String> = None;
    let mut hints_out: Option<String> = None;
    let mut maxnodes: u64 = u64::MAX;
    let mut max_inst = usize::MAX;
    let mut nosym = false;
    let mut plain_scan = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--target" => { i += 1; target_file = Some(args[i].clone()); }
            "--E" => { i += 1; e_list = Some(args[i].split(',').map(|s| s.parse::<u16>().unwrap()).collect()); }
            "--nodes-out" => { i += 1; nodes_out = Some(args[i].clone()); }
            "--schemes-out" => { i += 1; schemes_out = Some(args[i].clone()); }
            "--hints-out" => { i += 1; hints_out = Some(args[i].clone()); }
            "--maxnodes" => { i += 1; maxnodes = args[i].parse().unwrap(); }
            "--max" => { i += 1; max_inst = args[i].parse().unwrap(); }
            "--nosym" => nosym = true,
            "--plain-scan" => plain_scan = true,
            s => inst_file = Some(s.to_string()),
        }
        i += 1;
    }
    let inst_file = inst_file.expect("no instance file");
    let nthreads: usize = env::var("CKERN_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(10);
    if !gate_scheme_check() {
        eprintln!("gate of the checks of found schemes: FAILED");
        std::process::exit(1);
    }
    eprintln!("gate of the checks of found schemes (is_decomp_mod and is_decomp_target on Laderman's scheme, 7 cases): ok");
    if let Some(f) = &schemes_out {
        let fh = fs::OpenOptions::new().create(true).append(true).open(f).expect("cannot open the schemes file");
        let _ = SCHEME_FILE.set(std::sync::Mutex::new(fh));
    }
    let tb = Tables::new();
    // the target, and the map from the values of the instance file to its coordinates
    let mut tt = vec![0u8; 729];
    let mut lt: Vec<u16> = (0..512u16).collect();
    let mut dq = 9usize;
    let mut xl_target = 512usize;
    let mut triples: Vec<(usize, usize, usize)> = Vec::new(); // the lines of the target file, for is_decomp_target
    if let Some(tf) = &target_file {
        let mut mx = 0usize;
        for line in fs::read_to_string(tf).expect("cannot read the target").lines() {
            let v = parse_ints(line);
            if v.len() == 3 {
                tt[(v[0] as usize) * 81 + (v[1] as usize) * 9 + v[2] as usize] ^= 1;
                triples.push((v[0] as usize, v[1] as usize, v[2] as usize));
            }
        }
        for x in 0..9 {
            if (0..81).any(|k| tt[x * 81 + k] != 0) {
                mx = x;
            }
        }
        xl_target = 1 << (mx + 1);
    } else if let Some(e) = &e_list {
        let mut basis: Vec<(usize, u16)> = Vec::new();
        for &v0 in e.iter() {
            let mut v = v0;
            for pb in basis.iter() {
                if (v >> pb.0) & 1 == 1 {
                    v ^= pb.1;
                }
            }
            if v != 0 {
                let p = (15 - v.leading_zeros()) as usize;
                for pb in basis.iter_mut() {
                    if (pb.1 >> p) & 1 == 1 {
                        pb.1 ^= v;
                    }
                }
                basis.push((p, v));
            }
        }
        let piv: Vec<usize> = basis.iter().map(|pb| pb.0).collect();
        let comp: Vec<usize> = (0..9).filter(|x| !piv.contains(x)).collect();
        dq = comp.len();
        for a in 0..512u16 {
            let mut r = a;
            for pb in basis.iter() {
                if (r >> pb.0) & 1 == 1 {
                    r ^= pb.1;
                }
            }
            let mut o = 0u16;
            for (i2, &c) in comp.iter().enumerate() {
                if (r >> c) & 1 == 1 {
                    o |= 1 << i2;
                }
            }
            lt[a as usize] = o;
        }
        for i3 in 0..3 {
            for j in 0..3 {
                for k in 0..3 {
                    let (x, y, z) = (3 * i3 + j, 3 * j + k, 3 * k + i3);
                    let lx = lt[1 << x];
                    for xp in 0..9 {
                        if (lx >> xp) & 1 == 1 {
                            tt[xp * 81 + y * 9 + z] ^= 1;
                        }
                    }
                }
            }
        }
        xl_target = 1 << dq;
    } else {
        for i3 in 0..3 {
            for j in 0..3 {
                for k in 0..3 {
                    tt[(3 * i3 + j) * 81 + (3 * j + k) * 9 + 3 * k + i3] = 1;
                }
            }
        }
    }
    let _ = dq;
    // the instances
    let text = fs::read_to_string(&inst_file).expect("cannot read the instances");
    let mut insts: Vec<Vec<u16>> = Vec::new();
    let mut origs: Vec<Vec<u16>> = Vec::new(); // the values of the line, for the print of a scheme
    let mut lnos: Vec<usize> = Vec::new(); // the number of the line in the file, from 1
    for (ln, line) in text.lines().enumerate() {
        let v = parse_ints(line);
        if v.is_empty() {
            continue;
        }
        let a: Vec<u16> = v.iter().map(|&x| lt[(x as usize) & 511]).collect();
        assert!(a.iter().all(|&x| x != 0), "a first factor inside E");
        insts.push(a);
        origs.push(v.iter().map(|&x| ((x as usize) & 511) as u16).collect());
        lnos.push(ln + 1);
        if insts.len() >= max_inst {
            break;
        }
    }
    let check = match &target_file {
        Some(tf) => Check::Target(tf.clone(), triples),
        None => Check::ModE(e_list.clone().unwrap_or_else(|| vec![0])),
    };
    let mut or_a = 0usize;
    for p in insts.iter() {
        for &v in p {
            or_a |= v as usize;
        }
    }
    let mut xl = xl_target;
    while xl < 512 && or_a >= xl {
        xl <<= 1;
    }
    let t = Target::new(tt, xl, !nosym, &tb);
    eprintln!("target: {} functionals, symmetry {}; {} instances of {} terms", xl - 1, if t.sym { "on" } else { "off" }, insts.len(), insts.first().map_or(0, |p| p.len()));
    let t0 = Instant::now();
    // per instance: verdict (0 UNSAT, 1 SAT, 2 over the node limit), nodes, hyperplane fail, SAT verified, hints
    let hints_on = hints_out.is_some();
    let res: Vec<(u8, u64, bool, bool, String)> = {
        let tr = &t;
        let tbr = &tb;
        let ir = &insts;
        let (or, lr, cr) = (&origs, &lnos, &check);
        let solvers: Vec<std::sync::Mutex<Solver>> = (0..nthreads.max(1)).map(|_| std::sync::Mutex::new(Solver::new(tr, tbr))).collect();
        let sr = &solvers;
        par_map(insts.len(), nthreads, move |th, i| {
            let mut s = sr[th].lock().unwrap();
            s.maxnodes = maxnodes;
            s.fast_dead = !plain_scan;
            s.hints_on = hints_on;
            let pre = s.load(&ir[i]);
            if pre {
                s.dfs(0);
            }
            let verdict = if s.found { 1 } else if s.aborted { 2 } else { 0 };
            let ok = if s.found { s.verify() } else { true };
            if s.found {
                // term l of the solver is value l of the line (load keeps the order); b and c are not reduced
                let terms: Vec<(u16, u16, u16)> = (0..s.r).map(|l| (or[i][l], s.bsel[l], s.csel[l])).collect();
                report_scheme(&format!("line {}", lr[i]), &terms, cr, ok);
            }
            let hx = if hints_on { hints_hex(&s.hints) } else { String::new() };
            (verdict, s.nodes, !pre, ok, hx)
        })
    };
    let el = t0.elapsed().as_secs_f64();
    let n = res.len();
    let nun = res.iter().filter(|r| r.0 == 0).count();
    let nsat = res.iter().filter(|r| r.0 == 1).count();
    let nab = res.iter().filter(|r| r.0 == 2).count();
    let nhp = res.iter().filter(|r| r.2).count();
    let nbad = res.iter().filter(|r| !r.3).count();
    let nodes: u64 = res.iter().map(|r| r.1).sum();
    let le1 = res.iter().filter(|r| r.1 <= 1).count();
    println!("instances {}: UNSAT {} (hyperplane count {}), SAT {} ({} not verified), over the node limit {}; {:.2} s on {} threads", n, nun, nhp, nsat, nbad, nab, el, nthreads);
    println!("nodes {} in all, {:.2} an instance; {} instances ({:.1}%) with at most one node", nodes, nodes as f64 / n.max(1) as f64, le1, 100.0 * le1 as f64 / n.max(1) as f64);
    let nf = SCHEMES_FOUND.load(std::sync::atomic::Ordering::Relaxed);
    if nf > 0 {
        eprintln!("schemes found {}, printed {}, second check failed on {} of the printed", nf, nf.min(SCHEMES_PRINTED_MAX),
                  SCHEMES_FAILED.load(std::sync::atomic::Ordering::Relaxed));
    }
    if let Some(f) = nodes_out {
        let mut fo = std::io::BufWriter::new(fs::File::create(&f).unwrap());
        for r in res.iter() {
            writeln!(fo, "{} {}{}", ["UNSAT", "SAT", "ABORT"][r.0 as usize], r.1, if r.2 { " hp" } else { "" }).unwrap();
        }
    }
    if let Some(f) = hints_out {
        let mut fo = std::io::BufWriter::new(fs::File::create(&f).unwrap());
        for r in res.iter() {
            writeln!(fo, "{} {}", r.1, r.4).unwrap();
        }
    }
}
