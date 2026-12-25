//! Small numbers for many rows, kept by bits (not verified; a part of the oracle).
//!
//! A `Planes` holds one number below 256 for every row, as eight bit planes: bit r of word j of the block of r / 64
//! is bit j of the number of row r.  Adding a set of rows (a bitmap) to all numbers at once is a ripple of carries
//! over the planes, 64 rows a word; so is the comparison of two such arrays.  The counts of the rows of an IP are
//! kept this way (PLANEX of ../../lp/lineenum9vrf.cc), and the separation pass counts the units of an LP point in
//! every row with them (SEPT there): for an IP with 400,000 rows this replaces a pass over the rows by a pass over
//! 6,500 words for every label of the point.

/// The number of planes: the numbers are below 256.
pub const NP: usize = 8;

pub struct Planes {
    /// The number of words of a bitmap of the rows.
    pub nw: usize,
    /// d[w * NP + j]: plane j of the rows 64 w to 64 w + 63.
    pub d: Vec<u64>,
}

impl Planes {
    pub fn new(nr: usize) -> Planes {
        let nw = (nr + 63) / 64;
        Planes { nw, d: vec![0; nw * NP] }
    }

    pub fn from_vals(vals: &[i32]) -> Planes {
        let mut p = Planes::new(vals.len());
        for (i, &v) in vals.iter().enumerate() {
            let v = v.clamp(0, 255) as u64;
            for j in 0..NP {
                p.d[(i >> 6) * NP + j] |= ((v >> j) & 1) << (i & 63);
            }
        }
        p
    }

    pub fn zero(&mut self) {
        for x in self.d.iter_mut() {
            *x = 0;
        }
    }

    /// The number of row i.
    #[inline]
    pub fn get(&self, i: usize) -> i32 {
        let b = &self.d[(i >> 6) * NP..(i >> 6) * NP + NP];
        let s = i & 63;
        let mut v = 0u64;
        for (j, &w) in b.iter().enumerate() {
            v |= ((w >> s) & 1) << j;
        }
        v as i32
    }

    /// One more for every row of the bitmap.
    pub fn add_bits(&mut self, b: &[u64]) {
        for (blk, &bw) in self.d.chunks_exact_mut(NP).zip(b.iter()) {
            let mut c = bw;
            for p in blk.iter_mut() {
                if c == 0 {
                    break;
                }
                let x = *p;
                *p = x ^ c;
                c &= x;
            }
        }
    }

    /// One less for every row of the bitmap.
    pub fn sub_bits(&mut self, b: &[u64]) {
        for (blk, &bw) in self.d.chunks_exact_mut(NP).zip(b.iter()) {
            let mut c = bw;
            for p in blk.iter_mut() {
                if c == 0 {
                    break;
                }
                let x = *p;
                *p = x ^ c;
                c &= !x;
            }
        }
    }
}

/// The rows of the bitmap b whose number in x equals their number in c, appended to `out`.
pub fn rows_eq(x: &Planes, c: &Planes, b: &[u64], out: &mut Vec<u32>) {
    for (w, &bw) in b.iter().enumerate() {
        if bw == 0 {
            continue;
        }
        let (xb, cb) = (&x.d[w * NP..w * NP + NP], &c.d[w * NP..w * NP + NP]);
        let mut e = bw;
        for j in 0..NP {
            e &= !(xb[j] ^ cb[j]);
        }
        while e != 0 {
            out.push((64 * w + e.trailing_zeros() as usize) as u32);
            e &= e - 1;
        }
    }
}

/// The rows whose number in x is at least their number in c (among the first nr rows), appended to `out`.
pub fn rows_ge(x: &Planes, c: &Planes, nr: usize, out: &mut Vec<u32>) {
    for w in 0..x.nw {
        let (xb, cb) = (&x.d[w * NP..w * NP + NP], &c.d[w * NP..w * NP + NP]);
        let mut gt = 0u64;
        let mut eq = !0u64;
        for j in (0..NP).rev() {
            gt |= eq & xb[j] & !cb[j];
            eq &= !(xb[j] ^ cb[j]);
        }
        let mut e = gt | eq;
        while e != 0 {
            let r = 64 * w + e.trailing_zeros() as usize;
            if r < nr {
                out.push(r as u32);
            }
            e &= e - 1;
        }
    }
}

/// The bitmap of the rows with a + x > c, into `out` (nw words).  The sums stay below 512.
pub fn sum_gt(a: &Planes, x: &Planes, c: &Planes, out: &mut [u64]) {
    for (w, o) in out.iter_mut().enumerate() {
        let (ab, xb, cb) = (&a.d[w * NP..w * NP + NP], &x.d[w * NP..w * NP + NP], &c.d[w * NP..w * NP + NP]);
        // the sum by planes, plane NP is the last carry
        let mut s = [0u64; NP + 1];
        let mut carry = 0u64;
        for j in 0..NP {
            let (p, q) = (ab[j], xb[j]);
            s[j] = p ^ q ^ carry;
            carry = (p & q) | (carry & (p ^ q));
        }
        s[NP] = carry;
        // s > c, from the highest plane down (c has no plane NP)
        let mut gt = s[NP];
        let mut eq = !s[NP];
        for j in (0..NP).rev() {
            gt |= eq & s[j] & !cb[j];
            eq &= !(s[j] ^ cb[j]);
        }
        *o = gt;
    }
}

/// For one word of rows: the rows whose number in x plus the constant t is above their number in c (x and c: the
/// NP planes of the word).
#[inline]
pub fn word_plus_gt(xb: &[u64], cb: &[u64], t: u32) -> u64 {
    if t >= 256 {
        return !0u64;
    }
    let mut s = [0u64; NP + 1];
    let mut carry = 0u64;
    for j in 0..NP {
        let tj = if (t >> j) & 1 == 1 { !0u64 } else { 0u64 };
        let q = xb[j];
        s[j] = q ^ tj ^ carry;
        carry = (q & tj) | (carry & (q ^ tj));
    }
    s[NP] = carry;
    let mut gt = s[NP];
    let mut eq = !s[NP];
    for j in (0..NP).rev() {
        gt |= eq & s[j] & !cb[j];
        eq &= !(s[j] ^ cb[j]);
    }
    gt
}

/// For one word of rows: the rows with a + x > c (a: NP local planes; x and c: the NP planes of the word).
#[inline]
pub fn word_sum_gt(ab: &[u64; NP], xb: &[u64], cb: &[u64]) -> u64 {
    let mut s = [0u64; NP + 1];
    let mut carry = 0u64;
    for j in 0..NP {
        let (p, q) = (ab[j], xb[j]);
        s[j] = p ^ q ^ carry;
        carry = (p & q) | (carry & (p ^ q));
    }
    s[NP] = carry;
    let mut gt = s[NP];
    let mut eq = !s[NP];
    for j in (0..NP).rev() {
        gt |= eq & s[j] & !cb[j];
        eq &= !(s[j] ^ cb[j]);
    }
    gt
}

/// The planes of a sum of weights of labels (below 4,096).
pub const NS: usize = 12;

/// Adds the rows of the bitmap c to the sum s, starting at plane j (that is, adds 2^j for every row of c).
#[inline]
pub fn ripple_add_at(s: &mut [u64; NS], mut c: u64, j0: usize) {
    let mut j = j0;
    while c != 0 && j < NS {
        let x = s[j];
        s[j] = x ^ c;
        c &= x;
        j += 1;
    }
}

/// For one word of rows: the rows with s + 2 x > 2 c (s: NS planes; x and c: the NP planes of the word).
#[inline]
pub fn word_s2_gt(s: &[u64; NS], xb: &[u64], cb: &[u64]) -> u64 {
    // t = s + 2 x, on NS + 1 planes
    let mut t = [0u64; NS + 1];
    let mut carry = 0u64;
    for j in 0..NS {
        let q = if j >= 1 && j - 1 < NP { xb[j - 1] } else { 0 };
        let p = s[j];
        t[j] = p ^ q ^ carry;
        carry = (p & q) | (carry & (p ^ q));
    }
    t[NS] = carry;
    // t > 2 c, from the highest plane down (2 c has its planes at 1 .. NP)
    let mut gt = 0u64;
    let mut eq = !0u64;
    for j in (0..NS + 1).rev() {
        let cj = if j >= 1 && j - 1 < NP { cb[j - 1] } else { 0 };
        gt |= eq & t[j] & !cj;
        eq &= !(t[j] ^ cj);
    }
    gt
}

