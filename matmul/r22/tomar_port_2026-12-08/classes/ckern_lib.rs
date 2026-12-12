// the library part of ../kernel/ckern.rs (generated: the items before its main), with the root test added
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

pub struct Tables {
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
    pub fn new() -> Tables {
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

pub struct Target {
    xl: usize,
    tt: Vec<u8>,        // x * 81 + y * 9 + z
    tx: Vec<[u16; 9]>,  // T(X): rows over c, index b coordinate
    txt: Vec<[u16; 9]>, // transpose
    sym: bool,
    info0: Vec<Info>,
    col0: Vec<M512>,
    row0: Vec<M512>,
    xs_of: Vec<Vec<u16>>, // coset a -> the functionals X with X(a) = 1
    xs_mask: Vec<M512>,   // the same as a set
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
    pub fn new(tt: Vec<u8>, xl: usize, want_sym: bool, tb: &Tables) -> Target {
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
        let mut xs_mask: Vec<M512> = vec![[0u64; 8]; xl];
        for a in 1..xl {
            for &x in xs_of[a].iter() {
                xs_mask[a][(x >> 6) as usize] |= 1u64 << (x & 63);
            }
        }
        Target { xl, tt, tx, txt, sym, info0, col0, row0, xs_of, xs_mask }
    }
}

const MAXR: usize = 32;

pub struct Solver<'a> {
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
    pub nodes: u64,
    pub maxnodes: u64,
    pub aborted: bool,
    pub found: bool,
    // the terms (a, b, c) of the decomposition that the search found, copied when it is found; empty otherwise
    pub sol: Vec<(u16, u16, u16)>,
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
    pub fast_dead: bool,
}

impl<'a> Solver<'a> {
    pub fn new(t: &'a Target, tb: &'a Tables) -> Solver<'a> {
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
            sol: Vec::new(),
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
    pub fn load(&mut self, inst: &[u16]) -> bool {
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
        self.sol.clear();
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

    pub fn dfs(&mut self, depth: usize) {
        if self.aborted || self.found {
            return;
        }
        self.nodes += 1;
        if self.nodes > self.maxnodes {
            self.aborted = true;
            return;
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
            self.sol.clear();
            for l in 0..r {
                self.sol.push((self.a[l], self.bsel[l], self.csel[l]));
            }
            return;
        }
        // his scan takes the first term with the fewest candidates and stops at a term with none.  A node with
        // such a term is dead whichever term shows it, so that is tested first, cheaply (a count with cap 0 ends
        // at the first candidate), starting with the term that killed the last node of this depth.
        let sym_scan = self.t.sym && depth == 0 && (0..r).any(|l| self.gsz[self.grp[l] as usize] == 1);
        if self.fast_dead {
            let k = self.killer[depth] as usize;
            if !sym_scan && k < r && (self.assigned >> k) & 1 == 0 && self.count(k, 0, false) == 0 {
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
            return;
        }
        let l = best;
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
            self.dfs(depth + 1);
            self.unapply(l, b, c, depth + 1);
            if self.found || self.aborted {
                break;
            }
        }
        self.assigned &= !(1u32 << l);
    }

    // his root test (cpp/include/rootcut.h), after load(): does every term have a pair (b, c), both nonzero, that
    // meets the conditions of the tight and slack-1 functionals through its first factor?
    pub fn root_alive(&mut self) -> bool {
        let t = self.t;
        let tb = self.tb;
        let xl = t.xl;
        let mut tm: M512 = [0; 8];
        let mut sm: M512 = [0; 8];
        for x in 1..xl {
            let s = self.u[x] - t.info0[x].rk as i16;
            if s == 0 {
                tm[x >> 6] |= 1u64 << (x & 63);
            } else if s == 1 {
                sm[x >> 6] |= 1u64 << (x & 63);
            }
        }
        for l in 0..self.r {
            if self.grp[l] as usize != l {
                continue; // an equal first factor was tested
            }
            let xm = &t.xs_mask[self.a[l] as usize];
            self.tl.clear();
            self.sl.clear();
            let mut c0 = ALL;
            let mut bl = ALL;
            for w in 0..8 {
                let mut bits = tm[w] & xm[w];
                while bits != 0 {
                    let x = 64 * w + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    self.tl.push(x as u32);
                    m_and(&mut c0, &t.row0[x]);
                    m_and(&mut bl, &t.col0[x]);
                }
                let mut bits = sm[w] & xm[w];
                while bits != 0 {
                    let x = 64 * w + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    self.sl.push(x as u32);
                }
            }
            bl[0] &= !1u64;
            c0[0] &= !1u64;
            let mut found = false;
            'bloop: for w in 0..8 {
                let mut bits = bl[w];
                while bits != 0 {
                    let b = 64 * w + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let mut cb = c0;
                    for &s in self.tl.iter() {
                        let x = t.info0[s as usize].pre_x(b as u16);
                        m_andn(&mut cb, &tb.hyp0[x as usize]);
                    }
                    if m_is_zero(&cb) {
                        continue;
                    }
                    for &s in self.sl.iter() {
                        if !m_tst(&t.col0[s as usize], b) {
                            m_and(&mut cb, &t.row0[s as usize]);
                        }
                    }
                    if !m_is_zero(&cb) {
                        found = true;
                        break 'bloop;
                    }
                }
            }
            if !found {
                return false;
            }
        }
        true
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

    // is the decomposition found (sol) a decomposition of the target?  The kernel's own check, in its coordinates.
    pub fn sol_ok(&self) -> bool {
        if self.sol.is_empty() {
            return false;
        }
        let t = self.t;
        let mut nx = 0;
        while (1usize << nx) < t.xl {
            nx += 1;
        }
        for x in 0..nx {
            for y in 0..9 {
                for z in 0..9 {
                    let mut s = 0u16;
                    for &(a, b, c) in self.sol.iter() {
                        s ^= ((a >> x) & 1) & ((b >> y) & 1) & ((c >> z) & 1);
                    }
                    if s as u8 != t.tt[x * 81 + y * 9 + z] {
                        return false;
                    }
                }
            }
        }
        true
    }
}

