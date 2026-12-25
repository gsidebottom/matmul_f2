//! The case of rank one (2026-12-25; the part of Tomar's Lemma 3.1 that the last step needs): a decomposition of
//! <3,3,4> whose first factors all have rank one has at least 36 terms.
//!
//! With the first factors u_t w_t^T, the entry T[(i, j), y, z] is the sum over t of u_t[i] b_t[y] times w_t[j]
//! c_t[z].  Read as a 36 x 36 matrix with the rows (i, y) and the columns (j, z), <3,3,4> is a permutation matrix:
//! the row (i, (j', k)) has its one entry in the column (j', (k, i)).  So the identity matrix of size 36 is a sum
//! of r matrices of rank one, and r is at least 36 (`lemma_identity_rank`).
//!
//! `lemma_identity_rank` needs no dimension theory.  It removes one row and column and one term at a time: the
//! last diagonal entry is 1, so some term t0 has a 1 in the last row; the equation of the last row gives the
//! columns of t0 from those of the other terms, and with a_t replaced by a_t + a_t[last] a_t0 the other terms give
//! the identity of size n - 1.
//!
//! Sums over F2 of booleans are `psum`, the parity of a count.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::trow;
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm334, mm334_row, lemma_bit_unit};
#[cfg(verus_keep_ghost)]
use crate::sym::lemma_bit_xor;

verus! {

// ---------------------------------------------------------------- sums of booleans over F2

/// The parity of the number of t < r with f(t).
pub open spec fn psum(f: spec_fn(int) -> bool, r: int) -> bool
    decreases r,
{
    if r <= 0 {
        false
    } else {
        psum(f, r - 1) != f(r - 1)
    }
}

pub proof fn lemma_psum_agree(f: spec_fn(int) -> bool, g: spec_fn(int) -> bool, r: int)
    requires
        forall|t: int| 0 <= t < r ==> #[trigger] f(t) == g(t),
    ensures
        psum(f, r) == psum(g, r),
    decreases r,
{
    if r > 0 {
        lemma_psum_agree(f, g, r - 1);
        assert(f(r - 1) == g(r - 1));
    }
}

/// The sum of f + g.
pub proof fn lemma_psum_xor(f: spec_fn(int) -> bool, g: spec_fn(int) -> bool, h: spec_fn(int) -> bool, r: int)
    requires
        forall|t: int| 0 <= t < r ==> #[trigger] h(t) == (f(t) != g(t)),
    ensures
        psum(h, r) == (psum(f, r) != psum(g, r)),
    decreases r,
{
    if r > 0 {
        lemma_psum_xor(f, g, h, r - 1);
        assert(h(r - 1) == (f(r - 1) != g(r - 1)));
    }
}

/// The sum of c f.
pub proof fn lemma_psum_and(c: bool, f: spec_fn(int) -> bool, h: spec_fn(int) -> bool, r: int)
    requires
        forall|t: int| 0 <= t < r ==> #[trigger] h(t) == (c && f(t)),
    ensures
        psum(h, r) == (c && psum(f, r)),
    decreases r,
{
    if r > 0 {
        lemma_psum_and(c, f, h, r - 1);
        assert(h(r - 1) == (c && f(r - 1)));
    }
}

/// A sum that is 1 has a term that is 1.
pub proof fn lemma_psum_witness(f: spec_fn(int) -> bool, r: int) -> (t: int)
    requires
        psum(f, r),
    ensures
        0 <= t < r,
        f(t),
    decreases r,
{
    if r <= 0 {
        0
    } else if f(r - 1) {
        r - 1
    } else {
        lemma_psum_witness(f, r - 1)
    }
}

/// The sum without the term t0: g is f with the terms after t0 moved down by one.
pub proof fn lemma_psum_remove(f: spec_fn(int) -> bool, g: spec_fn(int) -> bool, t0: int, r: int)
    requires
        0 <= t0 < r,
        forall|t: int| 0 <= t < r - 1 ==> #[trigger] g(t) == f(if t < t0 { t } else { t + 1 }),
    ensures
        psum(f, r) == (psum(g, r - 1) != f(t0)),
    decreases r,
{
    if t0 == r - 1 {
        assert forall|t: int| 0 <= t < r - 1 implies #[trigger] g(t) == f(t) by {
        }
        lemma_psum_agree(g, f, r - 1);
    } else {
        // the last term of f is the last term of g
        lemma_psum_remove(f, g, t0, r - 1);
        assert(g(r - 2) == f(r - 1));
    }
}

/// Bit z of a sum of vectors is the sum of their bits z.
pub open spec fn bit_of(f: spec_fn(int) -> u16, z: int) -> spec_fn(int) -> bool {
    |t: int| bit(f(t), z)
}

pub proof fn lemma_tsum_bit(f: spec_fn(int) -> u16, r: int, z: int)
    requires
        0 <= z < 16,
    ensures
        bit(tsum(f, 0, r), z) == psum(bit_of(f, z), r),
    decreases r,
{
    if r > 0 {
        lemma_tsum_bit(f, r - 1, z);
        lemma_bit_xor(tsum(f, 0, r - 1), f(r - 1), z);
        assert(bit_of(f, z)(r - 1) == bit(f(r - 1), z));
    } else {
        let tz = z as u16;
        assert((0u16 >> tz) & 1u16 == 0u16) by (bit_vector);
    }
}

// ---------------------------------------------------------------- the identity is not a short sum of rank one

/// Term t of the entry (p, q) of the sum of the matrices a_t b_t^T.
pub open spec fn prod_at(a: spec_fn(int, int) -> bool, b: spec_fn(int, int) -> bool, p: int, q: int) -> spec_fn(int) -> bool {
    |t: int| a(t, p) && b(t, q)
}

/// The entry (p, q) of the sum of the r matrices a_t b_t^T.
pub open spec fn entry(a: spec_fn(int, int) -> bool, b: spec_fn(int, int) -> bool, p: int, q: int, r: int) -> bool {
    psum(prod_at(a, b, p, q), r)
}

/// **The identity matrix of size n is not a sum of fewer than n matrices of rank one.**
pub proof fn lemma_identity_rank(a: spec_fn(int, int) -> bool, b: spec_fn(int, int) -> bool, n: int, r: int)
    requires
        0 <= n,
        0 <= r,
        forall|p: int, q: int| 0 <= p < n && 0 <= q < n ==> #[trigger] entry(a, b, p, q, r) == (p == q),
    ensures
        r >= n,
    decreases n,
{
    if n > 0 {
        let m = n - 1;
        assert(entry(a, b, m, m, r) == (m == m));
        let t0 = lemma_psum_witness(prod_at(a, b, m, m), r);
        assert(a(t0, m) && b(t0, m));
        let s = |t: int| if t < t0 { t } else { t + 1 };
        let a2 = |t: int, p: int| a(s(t), p) != (a(t0, p) && a(s(t), m));
        let b2 = |t: int, q: int| b(s(t), q);
        assert forall|p: int, q: int| 0 <= p < m && 0 <= q < m implies #[trigger] entry(a2, b2, p, q, r - 1) == (p == q) by {
            let f1 = prod_at(a, b, p, q);
            let f2 = prod_at(a, b, m, q);
            assert(entry(a, b, p, q, r) == (p == q));
            assert(entry(a, b, m, q, r) == (m == q));
            let g1 = |t: int| f1(s(t));
            let g2 = |t: int| f2(s(t));
            assert forall|t: int| 0 <= t < r - 1 implies #[trigger] g1(t) == f1(if t < t0 { t } else { t + 1 }) by {
            }
            assert forall|t: int| 0 <= t < r - 1 implies #[trigger] g2(t) == f2(if t < t0 { t } else { t + 1 }) by {
            }
            lemma_psum_remove(f1, g1, t0, r);
            lemma_psum_remove(f2, g2, t0, r);
            let h = prod_at(a2, b2, p, q);
            let c0 = a(t0, p);
            let k2 = |t: int| c0 && g2(t);
            assert forall|t: int| 0 <= t < r - 1 implies #[trigger] k2(t) == (c0 && g2(t)) by {
            }
            lemma_psum_and(c0, g2, k2, r - 1);
            assert forall|t: int| 0 <= t < r - 1 implies #[trigger] h(t) == (g1(t) != k2(t)) by {
                assert(h(t) == (a2(t, p) && b2(t, q)));
                assert(g1(t) == (a(s(t), p) && b(s(t), q)));
                assert(g2(t) == (a(s(t), m) && b(s(t), q)));
            }
            lemma_psum_xor(g1, k2, h, r - 1);
            // the sums: f2 is 0 with the term t0 equal to b(t0, q); f1 is (p == q) with the term t0 equal to
            // a(t0, p) and b(t0, q)
            assert(f2(t0) == b(t0, q));
            assert(f1(t0) == (c0 && b(t0, q)));
            assert(psum(g2, r - 1) == b(t0, q));
            assert(psum(g1, r - 1) == ((p == q) != (c0 && b(t0, q))));
        }
        lemma_identity_rank(a2, b2, m, r - 1);
    }
}

// ---------------------------------------------------------------- first factors of rank one

/// The matrix a is the product of the column u and the row w: its entry (i, j), bit 3 i + j, is u[i] w[j].
pub open spec fn is_outer(a: u16, u: u16, w: u16) -> bool {
    forall|i: int, j: int| 0 <= i < 3 && 0 <= j < 3 ==> #[trigger] bit(a, 3 * i + j) == (bit(u, i) && bit(w, j))
}

/// The matrix a has rank one at most.
pub open spec fn rank_one(a: u16) -> bool {
    exists|u: u16, w: u16| #[trigger] is_outer(a, u, w)
}

/// The column and the row of a matrix of rank one.
pub open spec fn col_row(a: u16) -> (u16, u16) {
    choose|uw: (u16, u16)| #[trigger] is_outer(a, uw.0, uw.1)
}

pub open spec fn col_of(a: u16) -> u16 {
    col_row(a).0
}

pub open spec fn row_of(a: u16) -> u16 {
    col_row(a).1
}

pub proof fn lemma_outer_parts(a: u16)
    requires
        rank_one(a),
    ensures
        is_outer(a, col_of(a), row_of(a)),
{
    let (u, w) = choose|u: u16, w: u16| #[trigger] is_outer(a, u, w);
    let p = (u, w);
    assert(is_outer(a, p.0, p.1));
}

/// **A decomposition of <3,3,4> whose first factors all have rank one has at least 36 terms.**
pub proof fn lemma_rank_one_36(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        is_mm334(ts),
        is_decomp32(ts, a, b, c, r),
        0 <= r,
        forall|t: int| 0 <= t < r ==> rank_one(#[trigger] a[t]),
    ensures
        r >= 36,
{
    // the rows p = 12 i + y, and the columns in the order of the permutation: the column of p2 = 12 i2 + y2 is
    // (j, z) with j = y2 / 4 and z = 3 (y2 % 4) + i2
    let fa = |t: int, p: int| bit(col_of(a[t]), p / 12) && bit(b[t], p % 12);
    let fb = |t: int, p2: int| bit(row_of(a[t]), (p2 % 12) / 4) && bit(c[t], 3 * ((p2 % 12) % 4) + p2 / 12);
    assert forall|p: int, p2: int| 0 <= p < 36 && 0 <= p2 < 36 implies #[trigger] entry(fa, fb, p, p2, r) == (p == p2) by {
        let i = p / 12;
        let y = p % 12;
        let i2 = p2 / 12;
        let y2 = p2 % 12;
        let j = y2 / 4;
        let k2 = y2 % 4;
        let z = 3 * k2 + i2;
        let x = 3 * i + j;
        assert(0 <= i < 3 && 0 <= y < 12 && 0 <= i2 < 3 && 0 <= j < 3 && 0 <= k2 < 4 && 0 <= z < 12 && 0 <= x < 9);
        // the entry of the target
        assert(trow(ts, x, y) == mm334_row(x, y));
        assert(trow(ts, x, y) == tsum(sterm(a, b, c, x, y), 0, r));
        let f = sterm(a, b, c, x, y);
        lemma_tsum_bit(f, r, z);
        let g = prod_at(fa, fb, p, p2);
        assert forall|t: int| 0 <= t < r implies #[trigger] bit_of(f, z)(t) == g(t) by {
            lemma_outer_parts(a[t]);
            assert(bit(a[t], 3 * i + j) == (bit(col_of(a[t]), i) && bit(row_of(a[t]), j)));
            if bit(a[t], x) && bit(b[t], y) {
                assert(f(t) == c[t]);
            } else {
                assert(f(t) == 0u16);
                let tz = z as u16;
                assert((0u16 >> tz) & 1u16 == 0u16) by (bit_vector);
            }
        }
        lemma_psum_agree(bit_of(f, z), g, r);
        // bit z of the row of <3,3,4>
        assert(x % 3 == j && x / 3 == i) by (nonlinear_arith)
            requires
                x == 3 * i + j,
                0 <= j < 3,
                0 <= i,
        ;
        if j == y / 4 {
            lemma_bit_unit(3 * (y % 4) + i, z);
            assert(bit(mm334_row(x, y), z) == (z == 3 * (y % 4) + i));
            assert((z == 3 * (y % 4) + i) == (k2 == y % 4 && i2 == i));
            assert((y2 / 4 == y / 4 && y2 % 4 == y % 4) == (y2 == y));
        } else {
            let tz = z as u16;
            assert((0u16 >> tz) & 1u16 == 0u16) by (bit_vector);
            assert(y2 != y);
        }
        assert((p == p2) == (i == i2 && y == y2));
    }
    lemma_identity_rank(fa, fb, 36, r);
}

} // verus!
