//! The target, its decompositions, the contraction by a functional X, and
//! the residuals of a partial assignment (pilot 2).
//!
//! The target is 108 rows: ts[12x + y] is row y of slice x, a vector over z.
//! Term l is a_l (x) b_l (x) c_l.  A decomposition with r terms gives each
//! row as the sum of c_l over the terms with bit x of a_l and bit y of b_l.
//! A functional X sums the slices x with bit x of X: T(X), a 12x12 matrix.
//! Term l reaches T(X) when dot(a_l, X) = 1.  Masks over the terms are u16,
//! so r <= 15 here; the real search (r = 22) needs u32 masks.

use vstd::prelude::*;
use crate::linalg::*;
#[cfg(verus_keep_ghost)]
use crate::dim::lemma_comb_compose;
#[cfg(verus_keep_ghost)]
use crate::tight::lemma_comb_agree;

verus! {

/// The terms l in [lo, hi) with f(l), as the bits of a u16.
pub open spec fn mask_of(f: spec_fn(int) -> bool, lo: int, hi: int) -> u16
    decreases hi - lo,
{
    if hi <= lo {
        0u16
    } else {
        mask_of(f, lo, hi - 1) ^ (if f(hi - 1) { 1u16 << ((hi - 1) as u16) } else { 0u16 })
    }
}

pub proof fn lemma_mask_of_bit(f: spec_fn(int) -> bool, lo: int, hi: int, l: int)
    requires
        0 <= lo,
        hi <= 16,
        0 <= l < 16,
    ensures
        bit(mask_of(f, lo, hi), l) == (lo <= l < hi && f(l)),
    decreases hi - lo,
{
    let tl = l as u16;
    if hi <= lo {
        assert((0u16 >> tl) & 1u16 == 0u16) by (bit_vector);
    } else {
        lemma_mask_of_bit(f, lo, hi - 1, l);
        let m = mask_of(f, lo, hi - 1);
        let th = (hi - 1) as u16;
        let s = if f(hi - 1) { 1u16 << th } else { 0u16 };
        assert(((m ^ s) >> tl) & 1u16 == 1u16 <==> (((m >> tl) & 1u16 == 1u16) != ((s >> tl) & 1u16 == 1u16)))
            by (bit_vector);
        assert(th < 16 && tl < 16 ==> (((1u16 << th) >> tl) & 1u16 == 1u16 <==> th == tl)) by (bit_vector);
        assert((0u16 >> tl) & 1u16 == 0u16) by (bit_vector);
    }
}

/// Two u16 with the same 16 bits are equal.
pub proof fn lemma_u16_ext(p: u16, q: u16)
    requires
        forall|l: int| 0 <= l < 16 ==> #[trigger] bit(p, l) == bit(q, l),
    ensures
        p == q,
{
    assert(bit(p, 0) == bit(q, 0) && bit(p, 1) == bit(q, 1) && bit(p, 2) == bit(q, 2) && bit(p, 3) == bit(q, 3)
        && bit(p, 4) == bit(q, 4) && bit(p, 5) == bit(q, 5) && bit(p, 6) == bit(q, 6) && bit(p, 7) == bit(q, 7));
    assert(bit(p, 8) == bit(q, 8) && bit(p, 9) == bit(q, 9) && bit(p, 10) == bit(q, 10) && bit(p, 11) == bit(q, 11)
        && bit(p, 12) == bit(q, 12) && bit(p, 13) == bit(q, 13) && bit(p, 14) == bit(q, 14) && bit(p, 15) == bit(
        q,
        15,
    ));
    assert(((p >> 0u16) & 1u16 == 1u16) == ((q >> 0u16) & 1u16 == 1u16) && ((p >> 1u16) & 1u16 == 1u16) == ((q
        >> 1u16) & 1u16 == 1u16) && ((p >> 2u16) & 1u16 == 1u16) == ((q >> 2u16) & 1u16 == 1u16) && ((p >> 3u16)
        & 1u16 == 1u16) == ((q >> 3u16) & 1u16 == 1u16) && ((p >> 4u16) & 1u16 == 1u16) == ((q >> 4u16) & 1u16
        == 1u16) && ((p >> 5u16) & 1u16 == 1u16) == ((q >> 5u16) & 1u16 == 1u16) && ((p >> 6u16) & 1u16 == 1u16)
        == ((q >> 6u16) & 1u16 == 1u16) && ((p >> 7u16) & 1u16 == 1u16) == ((q >> 7u16) & 1u16 == 1u16) && ((p
        >> 8u16) & 1u16 == 1u16) == ((q >> 8u16) & 1u16 == 1u16) && ((p >> 9u16) & 1u16 == 1u16) == ((q >> 9u16)
        & 1u16 == 1u16) && ((p >> 10u16) & 1u16 == 1u16) == ((q >> 10u16) & 1u16 == 1u16) && ((p >> 11u16) & 1u16
        == 1u16) == ((q >> 11u16) & 1u16 == 1u16) && ((p >> 12u16) & 1u16 == 1u16) == ((q >> 12u16) & 1u16
        == 1u16) && ((p >> 13u16) & 1u16 == 1u16) == ((q >> 13u16) & 1u16 == 1u16) && ((p >> 14u16) & 1u16
        == 1u16) == ((q >> 14u16) & 1u16 == 1u16) && ((p >> 15u16) & 1u16 == 1u16) == ((q >> 15u16) & 1u16
        == 1u16) ==> p == q) by (bit_vector);
}

/// The xor of the bits l of the entries of v that k selects, over the first n.
pub open spec fn bsum(v: Seq<u16>, k: u16, n: int, l: int) -> bool
    decreases n,
{
    if n <= 0 {
        false
    } else {
        bsum(v, k, n - 1, l) != (bit(k, n - 1) && bit(v[n - 1], l))
    }
}

/// Bit l of a combination is the xor of bits l of the selected entries.
pub proof fn lemma_comb_bitsum(v: Seq<u16>, k: u16, n: int, l: int)
    requires
        0 <= n <= 16,
        n <= v.len(),
        0 <= l < 16,
    ensures
        bit(comb(v, k, n), l) == bsum(v, k, n, l),
    decreases n,
{
    let tl = l as u16;
    if n <= 0 {
        assert((0u16 >> tl) & 1u16 == 0u16) by (bit_vector);
    } else {
        lemma_comb_bitsum(v, k, n - 1, l);
        let c = comb(v, k, n - 1);
        let s = if bit(k, n - 1) { v[n - 1] } else { 0u16 };
        assert(((c ^ s) >> tl) & 1u16 == 1u16 <==> (((c >> tl) & 1u16 == 1u16) != ((s >> tl) & 1u16 == 1u16)))
            by (bit_vector);
        assert((0u16 >> tl) & 1u16 == 0u16) by (bit_vector);
    }
}

/// dot(a, X): the xor of the bits x < n of a that X selects.
pub open spec fn dotn(a: u16, xx: u16, n: int) -> bool
    decreases n,
{
    if n <= 0 {
        false
    } else {
        dotn(a, xx, n - 1) != (bit(a, n - 1) && bit(xx, n - 1))
    }
}

pub open spec fn dot(a: u16, xx: u16) -> bool {
    dotn(a, xx, 9)
}

/// Row y of slice x of the target.
pub open spec fn trow(ts: Seq<u16>, x: int, y: int) -> u16 {
    ts[12 * x + y]
}

/// The rows y of the nine slices.
pub open spec fn tcol(ts: Seq<u16>, y: int) -> Seq<u16> {
    Seq::new(9, |x: int| ts[12 * x + y])
}

/// Term l reaches row y of slice x.
pub open spec fn reach(a: Seq<u16>, b: Seq<u16>, x: int, y: int) -> spec_fn(int) -> bool {
    |l: int| bit(a[l], x) && bit(b[l], y)
}

/// Term l reaches row y of T(X).
pub open spec fn xreach(a: Seq<u16>, b: Seq<u16>, xx: u16, y: int) -> spec_fn(int) -> bool {
    |l: int| dot(a[l], xx) && bit(b[l], y)
}

/// The r terms (a, b, c) are a decomposition of the target ts.
pub open spec fn is_decomp(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    &&& ts.len() == 108
    &&& r <= a.len()
    &&& r <= b.len()
    &&& r <= c.len()
    &&& forall|x: int, y: int|
        0 <= x < 9 && 0 <= y < 12 ==> #[trigger] trow(ts, x, y) == comb(c, mask_of(reach(a, b, x, y), 0, r), r)
}

/// Row y of T(X).
pub open spec fn tx(ts: Seq<u16>, xx: u16, y: int) -> u16 {
    comb(tcol(ts, y), xx, 9)
}

/// Row y of the residual of X after the first d terms: T(X) plus their contributions.
pub open spec fn resid(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, xx: u16, y: int, d: int) -> u16 {
    tx(ts, xx, y) ^ comb(c, mask_of(xreach(a, b, xx, y), 0, d), d)
}

/// The masks of the slices at row y, as a sequence over x.
pub open spec fn mcol(a: Seq<u16>, b: Seq<u16>, y: int, r: int) -> Seq<u16> {
    Seq::new(9, |x: int| mask_of(reach(a, b, x, y), 0, r))
}

/// Selecting the slices of X from the slice masks gives the mask of X.
proof fn lemma_xmask(a: Seq<u16>, b: Seq<u16>, xx: u16, y: int, r: int)
    requires
        0 <= r <= 15,
        r <= a.len(),
        r <= b.len(),
    ensures
        comb(mcol(a, b, y, r), xx, 9) == mask_of(xreach(a, b, xx, y), 0, r),
{
    let m = mcol(a, b, y, r);
    assert forall|l: int| 0 <= l < 16 implies #[trigger] bit(comb(m, xx, 9), l) == bit(
        mask_of(xreach(a, b, xx, y), 0, r),
        l,
    ) by {
        lemma_comb_bitsum(m, xx, 9, l);
        lemma_mask_of_bit(xreach(a, b, xx, y), 0, r, l);
        // bsum over the slices is (l < r and bit y of b_l) and dot(a_l, X), slice by slice
        assert forall|n: int| 0 <= n <= 9 implies #[trigger] bsum(m, xx, n, l) == (0 <= l < r && bit(b[l], y)
            && dotn(a[l], xx, n)) by {
            lemma_bsum_dot(a, b, xx, y, r, l, n);
        }
    }
    lemma_u16_ext(comb(m, xx, 9), mask_of(xreach(a, b, xx, y), 0, r));
}

proof fn lemma_bsum_dot(a: Seq<u16>, b: Seq<u16>, xx: u16, y: int, r: int, l: int, n: int)
    requires
        0 <= r <= 15,
        r <= a.len(),
        r <= b.len(),
        0 <= l < 16,
        0 <= n <= 9,
    ensures
        bsum(mcol(a, b, y, r), xx, n, l) == (0 <= l < r && bit(b[l], y) && dotn(a[l], xx, n)),
    decreases n,
{
    if n > 0 {
        lemma_bsum_dot(a, b, xx, y, r, l, n - 1);
        lemma_mask_of_bit(reach(a, b, n - 1, y), 0, r, l);
    }
}

/// For a decomposition, T(X) is the sum of the terms that reach it.
pub proof fn lemma_contract(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, xx: u16, y: int)
    requires
        0 <= r <= 15,
        is_decomp(ts, a, b, c, r),
        0 <= y < 12,
    ensures
        tx(ts, xx, y) == comb(c, mask_of(xreach(a, b, xx, y), 0, r), r),
{
    let e = tcol(ts, y);
    let g = mcol(a, b, y, r);
    assert forall|x: int| 0 <= x < 9 implies #[trigger] e[x] == comb(c, g[x], r) by {
        assert(trow(ts, x, y) == comb(c, mask_of(reach(a, b, x, y), 0, r), r));
    }
    lemma_comb_compose(e, g, c, xx, 9, r);
    lemma_xmask(a, b, xx, y, r);
}

/// mask_of splits at mid.
pub proof fn lemma_mask_split(f: spec_fn(int) -> bool, lo: int, mid: int, hi: int)
    requires
        0 <= lo <= mid <= hi <= 16,
    ensures
        mask_of(f, lo, hi) == mask_of(f, lo, mid) ^ mask_of(f, mid, hi),
    decreases hi - mid,
{
    if hi == mid {
        let m = mask_of(f, lo, mid);
        assert(m ^ 0u16 == m) by (bit_vector);
    } else {
        lemma_mask_split(f, lo, mid, hi - 1);
        let p = mask_of(f, lo, mid);
        let q = mask_of(f, mid, hi - 1);
        let th = (hi - 1) as u16;
        let s = if f(hi - 1) { 1u16 << th } else { 0u16 };
        assert((p ^ q) ^ s == p ^ (q ^ s)) by (bit_vector);
    }
}

/// mask_of reads f only on [lo, hi).
pub proof fn lemma_mask_agree(f1: spec_fn(int) -> bool, f2: spec_fn(int) -> bool, lo: int, hi: int)
    requires
        forall|l: int| lo <= l < hi ==> #[trigger] f1(l) == f2(l),
    ensures
        mask_of(f1, lo, hi) == mask_of(f2, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_mask_agree(f1, f2, lo, hi - 1);
    }
}

/// comb over n reads only the bits below n of the selection.
pub proof fn lemma_comb_low_bits(v: Seq<u16>, k1: u16, k2: u16, n: int)
    requires
        0 <= n <= 16,
        forall|l: int| 0 <= l < n ==> #[trigger] bit(k1, l) == bit(k2, l),
    ensures
        comb(v, k1, n) == comb(v, k2, n),
    decreases n,
{
    if n > 0 {
        lemma_comb_low_bits(v, k1, k2, n - 1);
        assert(bit(k1, n - 1) == bit(k2, n - 1));
    }
}

/// A selection with no bits in [m, n) gives the same combination over n as over m.
pub proof fn lemma_comb_shorter(v: Seq<u16>, k: u16, m: int, n: int)
    requires
        0 <= m <= n <= 16,
        forall|l: int| m <= l < n ==> !#[trigger] bit(k, l),
    ensures
        comb(v, k, n) == comb(v, k, m),
    decreases n,
{
    if n > m {
        lemma_comb_shorter(v, k, m, n - 1);
        let c = comb(v, k, n - 1);
        assert(!bit(k, n - 1));
        assert(c ^ 0u16 == c) by (bit_vector);
    }
}

/// For a decomposition (b2, c2) that agrees with (b, c) on the first d terms, the residual after d terms is the sum
/// of the terms from d on that reach X.
pub proof fn lemma_resid_rest(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, b2: Seq<u16>, c2: Seq<u16>, r:
    int, d: int, xx: u16, y: int)
    requires
        0 <= d <= r <= 15,
        r <= a.len(),
        d <= b.len(),
        d <= c.len(),
        b2.len() == r,
        c2.len() == r,
        forall|l: int| 0 <= l < d ==> b2[l] == b[l] && c2[l] == c[l],
        is_decomp(ts, a, b2, c2, r),
        0 <= y < 12,
    ensures
        resid(ts, a, b, c, xx, y, d) == comb(c2, mask_of(xreach(a, b2, xx, y), d, r), r),
{
    lemma_contract(ts, a, b2, c2, r, xx, y);
    let f = xreach(a, b2, xx, y);
    let f1 = xreach(a, b, xx, y);
    lemma_mask_split(f, 0, d, r);
    let m0 = mask_of(f, 0, d);
    let m1 = mask_of(f, d, r);
    lemma_comb_xor(c2, m0, m1, r);
    assert forall|l: int| d <= l < r implies !#[trigger] bit(m0, l) by {
        lemma_mask_of_bit(f, 0, d, l);
    }
    lemma_comb_shorter(c2, m0, d, r);
    lemma_mask_agree(f1, f, 0, d);
    lemma_comb_agree(c, c2, m0, d);
    let p = comb(c2, m0, d);
    let q = comb(c2, m1, r);
    assert((p ^ q) ^ p == q) by (bit_vector);
}

/// Assigning term d adds its contribution to the residual.
pub proof fn lemma_resid_step(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, b1: Seq<u16>, c1: Seq<u16>, d:
    int, xx: u16, y: int)
    requires
        0 <= d < 15,
        d < a.len(),
        d <= b.len(),
        d <= c.len(),
        d < b1.len(),
        d < c1.len(),
        forall|l: int| 0 <= l < d ==> b1[l] == b[l] && c1[l] == c[l],
        0 <= y < 12,
    ensures
        resid(ts, a, b1, c1, xx, y, d + 1) == resid(ts, a, b, c, xx, y, d) ^ (if dot(a[d], xx) && bit(b1[d], y) {
            c1[d]
        } else {
            0u16
        }),
{
    let f1 = xreach(a, b1, xx, y);
    let f = xreach(a, b, xx, y);
    let m1 = mask_of(f1, 0, d + 1);
    let m0 = mask_of(f1, 0, d);
    // comb over d + 1 = comb over d of the same mask, plus entry d if selected
    lemma_mask_of_bit(f1, 0, d + 1, d);
    assert forall|l: int| 0 <= l < d implies #[trigger] bit(m1, l) == bit(m0, l) by {
        lemma_mask_of_bit(f1, 0, d + 1, l);
        lemma_mask_of_bit(f1, 0, d, l);
    }
    lemma_comb_low_bits(c1, m1, m0, d);
    lemma_mask_agree(f1, f, 0, d);
    lemma_comb_agree(c1, c, m0, d);
    let t = tx(ts, xx, y);
    let p = comb(c, m0, d);
    let s = if dot(a[d], xx) && bit(b1[d], y) { c1[d] } else { 0u16 };
    assert(comb(c1, m1, d + 1) == comb(c1, m1, d) ^ s);
    assert(t ^ (p ^ s) == (t ^ p) ^ s) by (bit_vector);
}

/// dotn is symmetric.
pub proof fn lemma_dotn_comm(a: u16, xx: u16, n: int)
    requires
        0 <= n,
    ensures
        dotn(a, xx, n) == dotn(xx, a, n),
    decreases n,
{
    if n > 0 {
        lemma_dotn_comm(a, xx, n - 1);
    }
}

} // verus!
