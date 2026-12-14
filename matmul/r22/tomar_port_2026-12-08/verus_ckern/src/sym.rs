//! The symmetry (full ckern, stage 6): the action (b, c) -> (b S, S^-1 c) of a 3 x 3 matrix S, given by the images bs
//! and cs of the nine unit vectors (ckern's mul_b(1 << y, S) and mul_c(1 << z)).  When the target is invariant
//! (inv_ok) and the action keeps nonzero vectors nonzero (nz_ok), it maps a decomposition with nonzero pairs to one
//! with the same first factors (lemma_sym_transform).  The table code checks these facts for every S at run time.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dotn, trow, mask_of, lemma_mask_of_bit};

verus! {

/// Bit y2 of the images, as a function of y.
pub open spec fn colf(bs: Seq<u16>, y2: int) -> spec_fn(int) -> bool {
    |y: int| bit(bs[y], y2)
}

/// Column y2 of the images: bit y is bit y2 of bs[y].
pub open spec fn colm(bs: Seq<u16>, y2: int) -> u16 {
    mask_of(colf(bs, y2), 0, 9)
}

/// A symmetry whose action takes v into the set om (ckern's orbit_min).
pub open spec fn has_wit(ts: Seq<u16>, om: crate::bits::M512, v: int) -> bool {
    exists|bs: Seq<u16>, cs: Seq<u16>| #[trigger] sym_pair(ts, bs, cs) && crate::bits::mbit(om, comb(bs, v as u16, 9) as int)
}

/// Every nonzero b has a symmetry that takes it into om.
pub open spec fn sym_ok(ts: Seq<u16>, om: crate::bits::M512) -> bool {
    forall|v: int| 1 <= v < 512 ==> #[trigger] has_wit(ts, om, v)
}

/// The nine rows of slice x.
pub open spec fn slice(ts: Seq<u16>, x: int) -> Seq<u16> {
    Seq::new(9, |y: int| ts[9 * x + y])
}

/// The target is invariant: row y2 of slice x is the image under c -> comb(cs, c) of the sum of the rows y of slice x
/// with bit y2 in bs[y] (ckern's check of the image of each slice).
pub open spec fn inv_ok(ts: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>) -> bool {
    forall|x: int, y2: int| 0 <= x < 9 && 0 <= y2 < 9 ==> #[trigger] ts[9 * x + y2] == comb(
        cs,
        comb(slice(ts, x), colm(bs, y2), 9),
        9,
    )
}

/// The images keep nonzero 9-bit vectors nonzero and below 512.
pub open spec fn nz_ok(img: Seq<u16>) -> bool {
    &&& img.len() == 9
    &&& forall|w: u16| 1 <= w < 512 ==> 1 <= #[trigger] comb(img, w, 9) < 512
}

/// The images of one symmetry: invariant target, nonzero vectors kept.
pub open spec fn sym_pair(ts: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>) -> bool {
    &&& nz_ok(bs)
    &&& nz_ok(cs)
    &&& inv_ok(ts, bs, cs)
}

/// The images of the vectors of a sequence.
pub open spec fn act(img: Seq<u16>, s: Seq<u16>) -> Seq<u16> {
    Seq::new(s.len(), |t: int| comb(img, s[t], 9))
}

pub proof fn lemma_bit_xor(p: u16, q: u16, i: int)
    requires
        0 <= i < 16,
    ensures
        bit(p ^ q, i) == (bit(p, i) != bit(q, i)),
        !bit(0u16, i),
{
    let ti = i as u16;
    assert(ti < 16 ==> ((((p ^ q) >> ti) & 1u16 == 1u16) == (((p >> ti) & 1u16 == 1u16) != ((q >> ti) & 1u16 == 1u16)))
        && !((0u16 >> ti) & 1u16 == 1u16)) by (bit_vector);
}

/// Bit y2 of the image of k is the dot product of k with column y2 of the images.
pub proof fn lemma_img_bit(bs: Seq<u16>, k: u16, y2: int, n: int)
    requires
        0 <= n <= 9,
        bs.len() == 9,
        0 <= y2 < 16,
    ensures
        bit(comb(bs, k, n), y2) == dotn(k, colm(bs, y2), n),
    decreases n,
{
    if n > 0 {
        lemma_img_bit(bs, k, y2, n - 1);
        let p = comb(bs, k, n - 1);
        let q = if bit(k, n - 1) { bs[n - 1] } else { 0u16 };
        lemma_bit_xor(p, q, y2);
        lemma_mask_of_bit(colf(bs, y2), 0, 9, n - 1);
    } else {
        lemma_bit_xor(0u16, 0u16, y2);
    }
}

/// The image of a sum is the sum of the images.
pub proof fn lemma_img_sum(cs: Seq<u16>, f: spec_fn(int) -> u16, g: spec_fn(int) -> u16, r: int)
    requires
        0 <= r,
        forall|t: int| 0 <= t < r ==> #[trigger] g(t) == comb(cs, f(t), 9),
    ensures
        comb(cs, tsum(f, 0, r), 9) == tsum(g, 0, r),
    decreases r,
{
    if r == 0 {
        lemma_comb_zero(cs, 9);
    } else {
        lemma_img_sum(cs, f, g, r - 1);
        lemma_comb_xor(cs, tsum(f, 0, r - 1), f(r - 1), 9);
    }
}

/// The sum of the rows y of slice x with bit y of m is the sum of the c_t over the terms with a_t . e_x = 1 and
/// b_t . m = 1 (the contraction over y).
pub proof fn lemma_contract_y(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, x: int, m: u16, n: int)
    requires
        is_decomp32(ts, a, b, c, r),
        0 <= r,
        0 <= x < 9,
        0 <= n <= 9,
    ensures
        comb(slice(ts, x), m, n) == tsum(|t: int| if bit(a[t], x) && dotn(b[t], m, n) { c[t] } else { 0u16 }, 0, r),
    decreases n,
{
    let h = |t: int| if bit(a[t], x) && dotn(b[t], m, n) { c[t] } else { 0u16 };
    if n == 0 {
        lemma_tsum_zero(h, 0, r);
    } else {
        lemma_contract_y(ts, a, b, c, r, x, m, n - 1);
        let f = |t: int| if bit(a[t], x) && dotn(b[t], m, n - 1) { c[t] } else { 0u16 };
        let g = sterm(a, b, c, x, n - 1);
        let p = comb(slice(ts, x), m, n - 1);
        if bit(m, n - 1) {
            assert(trow(ts, x, n - 1) == tsum(g, 0, r));
            assert(slice(ts, x)[n - 1] == trow(ts, x, n - 1));
            assert forall|t: int| 0 <= t < r implies #[trigger] h(t) == f(t) ^ g(t) by {
                lemma_sel_xor(bit(a[t], x) && dotn(b[t], m, n - 1), bit(a[t], x) && bit(b[t], n - 1), c[t]);
            }
            lemma_tsum_xor(f, g, h, 0, r);
        } else {
            assert(p ^ 0u16 == p) by (bit_vector);
            assert forall|t: int| 0 <= t < r implies #[trigger] h(t) == f(t) by {
            }
            lemma_tsum_agree(h, f, 0, r);
        }
    }
}

/// The action of a symmetry maps a decomposition to a decomposition with the same first factors.
pub proof fn lemma_sym_transform(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, bs: Seq<u16>, cs: Seq<
    u16>)
    requires
        0 <= r <= 32,
        r <= a.len(),
        b.len() == r,
        c.len() == r,
        is_decomp32(ts, a, b, c, r),
        sym_pair(ts, bs, cs),
    ensures
        is_decomp32(ts, a, act(bs, b), act(cs, c), r),
{
    let b1 = act(bs, b);
    let c1 = act(cs, c);
    assert forall|x: int, y2: int| 0 <= x < 9 && 0 <= y2 < 9 implies #[trigger] trow(ts, x, y2) == tsum(
        sterm(a, b1, c1, x, y2),
        0,
        r,
    ) by {
        let m = colm(bs, y2);
        let g = |t: int| if bit(a[t], x) && dotn(b[t], m, 9) { c[t] } else { 0u16 };
        let s1 = sterm(a, b1, c1, x, y2);
        assert forall|t: int| 0 <= t < r implies #[trigger] s1(t) == comb(cs, g(t), 9) by {
            lemma_img_bit(bs, b[t], y2, 9);
            lemma_comb_zero(cs, 9);
        }
        lemma_img_sum(cs, g, s1, r);
        lemma_contract_y(ts, a, b, c, r, x, m, 9);
        assert(ts[9 * x + y2] == comb(cs, comb(slice(ts, x), m, 9), 9));
    }
}

/// The action keeps the pairs nonzero and below 512.
pub proof fn lemma_act_range(img: Seq<u16>, s: Seq<u16>)
    requires
        nz_ok(img),
        forall|t: int| 0 <= t < s.len() ==> 1 <= #[trigger] s[t] < 512,
    ensures
        act(img, s).len() == s.len(),
        forall|t: int| 0 <= t < s.len() ==> 1 <= #[trigger] act(img, s)[t] < 512,
{
    assert forall|t: int| 0 <= t < s.len() implies 1 <= #[trigger] act(img, s)[t] < 512 by {
        assert(1 <= s[t] < 512);
        assert(1 <= comb(img, s[t], 9) < 512);
    }
}

} // verus!
