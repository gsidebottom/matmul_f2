// lift.rs: the lift test of a completion of T mod <v> (exp/allcomp.rs, exp/lifttest.rs).
//
// T is <3,3,4> as the trace form tr(XYZ): T = sum over i<3, j<3, k<4 of e_x (x) e_y (x) e_z with x = 3i+j (first
// factor, 3 x 3), y = 4j+k (second, 3 x 4), z = 3k+i (third, 4 x 3), the convention of leafq.py.  A completion of a leaf
// of the point search of v has its first factors in the quotient A / <v> (coset coordinates: the 9 bits of A without
// the pivot p, the highest bit of v, in their order) and second and third factors b_l, c_l.  A lift takes for term l
// the first factor rep_l or rep_l + v (rep_l: the element of the coset with bit p clear; e_l = 1 for rep_l + v).  Then
// T - (sum of the lifted terms) = v (x) M_e with M_e = M_0 + sum over l of e_l b_l c_l^T, and the 26 lifted terms with
// the rank(M_e) terms of a decomposition of M_e (first factor v) are a decomposition of T with 26 + rank(M_e) terms.
// Conversely a decomposition of T with 27 terms of which one has the first factor v gives a completion of a leaf of
// the point search of v and a lift with rank(M_e) = 1.
//
// The test: the lifts give exactly the matrices of the affine space M_0 + S, S = span{b_l c_l^T} (over F2 every sum of
// a subset is a lift).  With red the reduction modulo S (linear; red(X) = 0 iff X is in S):
//   rank 0: red(M_0) = 0;
//   rank <= 1: for some b != 0, red(M_0) is in W(b) = {red(b c^T) : c}, the span of the 12 vectors red(b e_k^T);
//   rank <= 2: for some 2-dimensional space U = <b1, b2>, red(M_0) is in W(b1) + W(b2) (each U once: b1 < b2 < b1 ^ b2).
// Every found lift is checked by the matrix identity M_0 + sum e_l b_l c_l^T = (the found matrix of rank <= 2), and
// the decomposition of T that it gives is multiplied out (scheme_ok).

pub type V3 = [u64; 3]; // a 12 x 12 matrix over F2: bit 12 y + z for row y (second factor) and column z (third)

#[inline] pub fn vx(a: &mut V3, b: &V3) { a[0] ^= b[0]; a[1] ^= b[1]; a[2] ^= b[2]; }
#[inline] pub fn vzero(a: &V3) -> bool { (a[0] | a[1] | a[2]) == 0 }
#[inline] fn vtop(a: &V3) -> usize {
    if a[2] != 0 { 191 - a[2].leading_zeros() as usize } else if a[1] != 0 { 127 - a[1].leading_zeros() as usize } else { 63 - a[0].leading_zeros() as usize }
}
#[inline] fn vbit(a: &V3, i: usize) -> bool { (a[i >> 6] >> (i & 63)) & 1 == 1 }

pub fn of_rows(m: &[u16; 12]) -> V3 {
    let mut v = [0u64; 3];
    for y in 0..12 {
        let i = 12 * y; let w = (m[y] & 0xfff) as u64;
        v[i >> 6] |= w << (i & 63);
        if (i & 63) + 12 > 64 { v[(i >> 6) + 1] |= w >> (64 - (i & 63)); }
    }
    v
}
pub fn rows_of(v: &V3) -> [u16; 12] {
    let mut m = [0u16; 12];
    for y in 0..12 {
        let i = 12 * y; let mut w = v[i >> 6] >> (i & 63);
        if (i & 63) + 12 > 64 { w |= v[(i >> 6) + 1] << (64 - (i & 63)); }
        m[y] = (w & 0xfff) as u16;
    }
    m
}
pub fn outer_rows(b: u16, c: u16) -> [u16; 12] { let mut m = [0u16; 12]; for y in 0..12 { if (b >> y) & 1 == 1 { m[y] = c & 0xfff; } } m }
pub fn rank12(m: &[u16; 12]) -> u32 {
    let mut bas = [0u16; 16]; let mut rk = 0;
    for &row in m.iter() { let mut x = row; while x != 0 { let h = 15 - x.leading_zeros() as usize; if bas[h] == 0 { bas[h] = x; rk += 1; break; } x ^= bas[h]; } }
    rk
}

// an echelon basis with tags (the combination of the input vectors that each basis vector is), pivots descending
pub struct Ech { pub v: Vec<V3>, pub t: Vec<u64>, pub p: Vec<usize> }
impl Ech {
    pub fn new() -> Ech { Ech { v: Vec::with_capacity(40), t: Vec::with_capacity(40), p: Vec::with_capacity(40) } }
    #[inline] pub fn clear(&mut self) { self.v.clear(); self.t.clear(); self.p.clear(); }
    #[inline] pub fn len(&self) -> usize { self.v.len() }
    // x := x + (basis vectors), tag := tag + (their tags), so that x is 0 at every pivot
    #[inline] pub fn reduce(&self, x: &mut V3, tag: &mut u64) {
        for i in 0..self.v.len() { if vbit(x, self.p[i]) { vx(x, &self.v[i]); *tag ^= self.t[i]; } }
    }
    // true when x is independent of the basis (and is then added)
    pub fn insert(&mut self, mut x: V3, mut tag: u64) -> bool {
        self.reduce(&mut x, &mut tag);
        if vzero(&x) { return false; }
        let p = vtop(&x);
        let pos = self.p.iter().position(|&q| q < p).unwrap_or(self.p.len());
        self.v.insert(pos, x); self.t.insert(pos, tag); self.p.insert(pos, p);
        true
    }
}

pub fn t_slices() -> [[u16; 12]; 9] {
    let mut t = [[0u16; 12]; 9];
    for i in 0..3 { for j in 0..3 { for k in 0..4 { t[3 * i + j][4 * j + k] ^= 1 << (3 * k + i); } } }
    t
}
#[inline] pub fn pivot_of(v: u16) -> usize { 15 - v.leading_zeros() as usize }
// the element with bit p clear of the coset with coordinates q
pub fn rep_of(q: usize, v: u16) -> u16 {
    let p = pivot_of(v); let mut a = 0u16; let mut n = 0;
    for x in 0..9 { if x == p { continue; } if (q >> n) & 1 == 1 { a |= 1 << x; } n += 1; }
    a
}

// M_0, the remainder of the lift with every e_l = 0; Err when the terms are not a decomposition of T mod <v>
pub fn remainder(reps: &[u16], v: u16, b: &[u16], c: &[u16]) -> Result<[u16; 12], String> {
    let p = pivot_of(v);
    let mut r = t_slices();
    for l in 0..reps.len() {
        let o = outer_rows(b[l], c[l]);
        for x in 0..9 { if (reps[l] >> x) & 1 == 1 { for y in 0..12 { r[x][y] ^= o[y]; } } }
    }
    let m = r[p];
    for x in 0..9 {
        let want = if (v >> x) & 1 == 1 { m } else { [0u16; 12] };
        if r[x] != want { return Err(format!("not a completion of T mod <{}>: slice {} of T minus the lift is not {} M", v, x, (v >> x) & 1)); }
    }
    Ok(m)
}

// does the decomposition (the lifted terms, e_l = 1 for rep_l + v, and the extra terms v (x) b (x) c) sum to T?
pub fn scheme_ok(reps: &[u16], v: u16, b: &[u16], c: &[u16], e: u64, extra: &[(u16, u16)]) -> bool {
    let mut r = t_slices();
    for l in 0..reps.len() {
        let a = if (e >> l) & 1 == 1 { reps[l] ^ v } else { reps[l] };
        let o = outer_rows(b[l], c[l]);
        for x in 0..9 { if (a >> x) & 1 == 1 { for y in 0..12 { r[x][y] ^= o[y]; } } }
    }
    for &(bb, cc) in extra {
        let o = outer_rows(bb, cc);
        for x in 0..9 { if (v >> x) & 1 == 1 { for y in 0..12 { r[x][y] ^= o[y]; } } }
    }
    r.iter().all(|s| s.iter().all(|&w| w == 0))
}

pub struct Lift {
    pub rank0: u32,                              // rank of M_0
    pub dim: usize,                              // dim S
    pub zero: Option<u64>,                       // an e with M_e = 0 (a decomposition of T with 26 terms)
    pub le1: Option<(u64, u16, u16)>,            // an e with M_e = b c^T
    pub le2: Option<(u64, u16, u16, u16, u16)>,  // an e with M_e = b1 c1^T + b2 c2^T
    pub le2_tested: bool,
}

const KB: u32 = 32; // tag bits: 0..31 the terms l (e), 32..43 the c of b (or b1), 44..55 the c of b2

pub fn lift_test(reps: &[u16], v: u16, b: &[u16], c: &[u16], rank2: bool) -> Result<Lift, String> {
    assert!(reps.len() == b.len() && b.len() == c.len());
    let m0 = remainder(reps, v, b, c)?;
    affine_test(&m0, b, c, rank2)
}

// the test on the affine space M_0 + span{b_l c_l^T} itself
pub fn affine_test(m0: &[u16; 12], b: &[u16], c: &[u16], rank2: bool) -> Result<Lift, String> {
    let n = b.len(); assert!(n <= 32 && c.len() == n);
    let m0 = *m0;
    let mut out = Lift { rank0: rank12(&m0), dim: 0, zero: None, le1: None, le2: None, le2_tested: false };
    let mut s = Ech::new();
    for l in 0..n { if s.insert(of_rows(&outer_rows(b[l], c[l])), 1u64 << l) { out.dim += 1; } }
    let me = |e: u64| -> [u16; 12] { let mut m = m0; for l in 0..n { if (e >> l) & 1 == 1 { let o = outer_rows(b[l], c[l]); for y in 0..12 { m[y] ^= o[y]; } } } m };
    // invariant of every reduction below: vector = M_0 + B(tag & low 32 bits) + (b c^T parts of the high bits)
    let mut t = of_rows(&m0); let mut tt = 0u64; s.reduce(&mut t, &mut tt);
    if vzero(&t) {
        if me(tt) != [0u16; 12] { return Err("rank 0 lift does not check".into()); }
        out.zero = Some(tt); out.le1 = Some((tt, 0, 0)); return Ok(out);
    }
    // red(E_jk) with tags, then W[b][k] = red(b e_k^T) by linearity
    let mut re = [[[0u64; 3]; 12]; 12]; let mut te = [[0u64; 12]; 12];
    for j in 0..12 { for k in 0..12 { let mut x = of_rows(&outer_rows(1 << j, 1 << k)); let mut tg = 0u64; s.reduce(&mut x, &mut tg); re[j][k] = x; te[j][k] = tg; } }
    let mut w: Vec<[V3; 12]> = vec![[[0u64; 3]; 12]; 4096]; let mut tw: Vec<[u64; 12]> = vec![[0u64; 12]; 4096];
    for bb in 1usize..4096 {
        let j = bb.trailing_zeros() as usize; let prev = bb & (bb - 1);
        for k in 0..12 { let mut x = w[prev][k]; vx(&mut x, &re[j][k]); w[bb][k] = x; tw[bb][k] = tw[prev][k] ^ te[j][k]; }
    }
    // rank <= 1
    let mut e1 = Ech::new();
    for bb in 1usize..4096 {
        e1.clear();
        for k in 0..12 { e1.insert(w[bb][k], tw[bb][k] | 1u64 << (KB + k as u32)); }
        let mut x = t; let mut tg = tt; e1.reduce(&mut x, &mut tg);
        if vzero(&x) {
            let e = tg & 0xffff_ffff; let cc = ((tg >> KB) & 0xfff) as u16;
            if me(e) != outer_rows(bb as u16, cc) { return Err(format!("rank 1 lift does not check (b {})", bb)); }
            out.le1 = Some((e, bb as u16, cc)); return Ok(out);
        }
    }
    if !rank2 { return Ok(out); }
    out.le2_tested = true;
    // rank <= 2: U = <b1, b2> with b1 < b2 < b1 ^ b2, that is top(b2) > top(b1) = h and bit h of b2 clear.  For each b1
    // the vectors red(E_jk) are reduced modulo W(b1) as well (r1), and the b2 run through a Gray code over the 11 bits
    // other than h, so that the 12 vectors of W(b2) modulo S + W(b1) change by one row of r1 a step.
    let mut e2 = Ech::new();
    let mut r1 = [[[0u64; 3]; 12]; 12]; let mut tr1 = [[0u64; 12]; 12];
    for b1 in 1usize..2048 {
        let h = 63 - (b1 as u64).leading_zeros() as usize;
        e1.clear();
        for k in 0..12 { e1.insert(w[b1][k], tw[b1][k] | 1u64 << (KB + k as u32)); }
        let mut t1 = t; let mut tg1 = tt; e1.reduce(&mut t1, &mut tg1);
        for j in 0..12 { for k in 0..12 { let mut x = re[j][k]; let mut tg = te[j][k]; e1.reduce(&mut x, &mut tg); r1[j][k] = x; tr1[j][k] = tg; } }
        let mut cw = [[0u64; 3]; 12]; let mut ctw = [0u64; 12]; let mut b2 = 0usize;
        for i in 1usize..2048 {
            let gi = i.trailing_zeros() as usize; let j = if gi < h { gi } else { gi + 1 };
            b2 ^= 1 << j;
            for k in 0..12 { vx(&mut cw[k], &r1[j][k]); ctw[k] ^= tr1[j][k]; }
            if b2 >> (h + 1) == 0 { continue; }
            e2.clear();
            for k in 0..12 { e2.insert(cw[k], ctw[k] | 1u64 << (KB + 12 + k as u32)); }
            let mut x = t1; let mut tg = tg1; e2.reduce(&mut x, &mut tg);
            if vzero(&x) {
                let e = tg & 0xffff_ffff; let c1 = ((tg >> KB) & 0xfff) as u16; let c2 = ((tg >> (KB + 12)) & 0xfff) as u16;
                let mut want = outer_rows(b1 as u16, c1); let o2 = outer_rows(b2 as u16, c2); for y in 0..12 { want[y] ^= o2[y]; }
                if me(e) != want { return Err(format!("rank 2 lift does not check (b1 {} b2 {})", b1, b2)); }
                out.le2 = Some((e, b1 as u16, c1, b2 as u16, c2)); return Ok(out);
            }
        }
    }
    Ok(out)
}

// the least rank of M_e over all 2^n lifts by a Gray code (for tests: n small)
pub fn min_rank_brute(reps: &[u16], v: u16, b: &[u16], c: &[u16]) -> Result<u32, String> {
    let m0 = remainder(reps, v, b, c)?;
    Ok(min_rank_affine(&m0, b, c))
}
pub fn min_rank_affine(m0: &[u16; 12], b: &[u16], c: &[u16]) -> u32 {
    let n = b.len(); assert!(n <= 30);
    let mut m = *m0;
    let mut best = rank12(&m);
    for g in 1u64..(1u64 << n) {
        let l = g.trailing_zeros() as usize; let o = outer_rows(b[l], c[l]);
        for y in 0..12 { m[y] ^= o[y]; }
        let r = rank12(&m); if r < best { best = r; }
    }
    best
}
