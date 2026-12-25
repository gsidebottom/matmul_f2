//! The residuals of the completion search: adding a rank-one matrix b c^T to
//! the residual of every functional through a first factor, as ckern's flip
//! does (`ckern_lib.rs` lines 689-703).
//!
//! The residual of functional x is a 12x12 matrix over F2 stored twice: res[x]
//! as 12 rows (row y, a vector over z) and rest[x] as its transpose.  Adding
//! b c^T adds c to row y of res[x] for each bit y of b, and b to row z of
//! rest[x] for each bit z of c.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::linalg::bit;

verus! {

/// The rows of r after adding the rank-one matrix b c^T: row y gains c when bit y of b is set.
pub open spec fn add_outer(r: Seq<u16>, b: u16, c: u16) -> Seq<u16> {
    Seq::new(12, |y: int| r[y] ^ (if bit(b, y) { c } else { 0u16 }))
}

/// The mask of ckern's flip: c when bit y of b is set, else 0.
pub proof fn lemma_flip_mask(b: u16, c: u16, y: u16)
    requires
        y < 16,
    ensures
        c & 0u16.wrapping_sub((b >> y) & 1u16) == (if (b >> y) & 1u16 == 1u16 {
            c
        } else {
            0u16
        }),
{
    let m = (b >> y) & 1u16;
    assert(m == 0u16 || m == 1u16) by (bit_vector)
        requires
            m == (b >> y) & 1u16,
    ;
    if m == 0u16 {
        assert(0u16.wrapping_sub(0u16) == 0u16);
        assert(c & 0u16 == 0u16) by (bit_vector);
    } else {
        assert(0u16.wrapping_sub(1u16) == 0xffffu16);
        assert(c & 0xffffu16 == c) by (bit_vector);
    }
}

/// r = r + b c^T on one residual (the inner loops of ckern's flip).
#[inline(always)]
pub fn flip_rows(r: &mut [u16; 12], b: u16, c: u16)
    ensures
        final(r)@ == add_outer(old(r)@, b, c),
{
    let ghost r0 = r@;
    for y in 0..12
        invariant
            forall|j: int| 0 <= j < y ==> r[j] == r0[j] ^ (if bit(b, j) { c } else { 0u16 }),
            forall|j: int| y <= j < 12 ==> r[j] == r0[j],
    {
        proof {
            lemma_flip_mask(b, c, y as u16);
        }
        r[y] = r[y] ^ (c & 0u16.wrapping_sub((b >> (y as u16)) & 1));
    }
    assert(r@ =~= add_outer(r0, b, c));
}

/// Is x one of the first n entries of xs?
pub open spec fn among(xs: Seq<u16>, n: int, x: int) -> bool {
    exists|j: int| 0 <= j < n && xs[j] as int == x
}

/// res[x] = res[x] + b c^T and rest[x] = rest[x] + c b^T for every x in xs (ckern's flip; there xs is the list
/// of the functionals through the first factor of the term, in increasing order).
#[inline(always)]
pub fn flip(res: &mut Vec<[u16; 12]>, rest: &mut Vec<[u16; 12]>, xs: &Vec<u16>, b: u16, c: u16)
    requires
        old(res).len() == old(rest).len(),
        forall|i: int| 0 <= i < xs.len() ==> (xs[i] as int) < old(res).len(),
        forall|i: int, j: int| 0 <= i < j < xs.len() ==> xs[i] < xs[j],
    ensures
        final(res).len() == old(res).len(),
        final(rest).len() == old(rest).len(),
        forall|x: int|
            0 <= x < old(res).len() ==> #[trigger] final(res)[x]@ == (if among(xs@, xs.len() as int, x) {
                add_outer(old(res)[x]@, b, c)
            } else {
                old(res)[x]@
            }),
        forall|x: int|
            0 <= x < old(rest).len() ==> #[trigger] final(rest)[x]@ == (if among(xs@, xs.len() as int, x) {
                add_outer(old(rest)[x]@, c, b)
            } else {
                old(rest)[x]@
            }),
{
    let ghost res0 = res@;
    let ghost rest0 = rest@;
    let n = xs.len();
    for i in 0..n
        invariant
            n == xs.len(),
            res.len() == res0.len(),
            rest.len() == rest0.len(),
            res0.len() == rest0.len(),
            forall|k: int| 0 <= k < xs.len() ==> (xs[k] as int) < res0.len(),
            forall|k: int, j: int| 0 <= k < j < xs.len() ==> xs[k] < xs[j],
            forall|x: int|
                0 <= x < res0.len() ==> #[trigger] res[x]@ == (if among(xs@, i as int, x) {
                    add_outer(res0[x]@, b, c)
                } else {
                    res0[x]@
                }),
            forall|x: int|
                0 <= x < rest0.len() ==> #[trigger] rest[x]@ == (if among(xs@, i as int, x) {
                    add_outer(rest0[x]@, c, b)
                } else {
                    rest0[x]@
                }),
    {
        let x = xs[i] as usize;
        proof {
            // x is not among the earlier entries (they are smaller), and is among the first i + 1
            assert(!among(xs@, i as int, x as int));
            assert(among(xs@, i + 1, x as int));
            assert forall|y: int| 0 <= y < res0.len() && y != x as int implies (among(xs@, i + 1, y)
                <==> among(xs@, i as int, y)) by {
                if among(xs@, i + 1, y) {
                    let j = choose|j: int| 0 <= j < i + 1 && xs[j] as int == y;
                    assert(j < i);
                }
            }
        }
        let mut row = res[x];
        flip_rows(&mut row, b, c);
        res.set(x, row);
        let mut rowt = rest[x];
        flip_rows(&mut rowt, c, b);
        rest.set(x, rowt);
    }
}

} // verus!
