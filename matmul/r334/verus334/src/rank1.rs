//! The rank of M + b c^T from the rank of M (stage S7 of PLAN_334.md; part b of ../ccore.rs commit 30d90e0), over
//! F2, for 12x12 matrices given by their rows m and their columns mt.  Five cases, each with certificates that the
//! search finds and checks at run time:
//!   1. y0 in the left kernel of M with y0 . b = 1, k0 in its right kernel with c . k0 = 1:   rank + 1
//!   2. M v = b, k0 in the right kernel with c . k0 = 1:                                       rank
//!   3. y0 in the left kernel with y0 . b = 1, w^T M = c:                                      rank
//!   4. M v = b, w^T M = c, c . v = 0:                                                         rank
//!   5. M v = b, w^T M = c, c . v = 1:                                                         rank - 1
//! The tools: the rank of a matrix is at most the number of vectors whose combinations give its rows
//! (`lemma_rank_le` of dimgen.rs), and at least the number of nonzero vectors of an independent family in its row
//! space (`lemma_rank_ge`, here); every matrix has a rank witness (rankex.rs), and two have the same rank
//! (`lemma_rank_unique`).

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::linalg::*;
#[cfg(verus_keep_ghost)]
use crate::resid::add_outer;
#[cfg(verus_keep_ghost)]
use crate::info::{transposed, lemma_transpose_dot};
#[cfg(verus_keep_ghost)]
use crate::dim::{indep0, lemma_comb_compose};
#[cfg(verus_keep_ghost)]
use crate::dimgen::{within, nbits, lemma_rank_le, lemma_indep_within, lemma_nbits_add};
#[cfg(verus_keep_ghost)]
use crate::tight::{lemma_echelon_indep, lemma_count_nz_agree, lemma_comb_agree};
#[cfg(verus_keep_ghost)]
use crate::rank2::{lemma_rank_theorem, lemma_nbits_support, nzf};
#[cfg(verus_keep_ghost)]
use crate::rankex::lemma_rank_exists;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dotn, mask_of, lemma_mask_of_bit, lemma_dotn_comm, lemma_u16_ext};
#[cfg(verus_keep_ghost)]
use crate::quo::{lemma_dotn_xor, lemma_dotn_zero};
#[cfg(verus_keep_ghost)]
use crate::lsys::lemma_dotn_comb_zero;
#[cfg(verus_keep_ghost)]
use crate::kterm::{unit16, lemma_dotn_unit};

verus! {

/// **The combinations of the rows of M + b c^T**: those of M, plus c when g . b = 1.
pub proof fn lemma_comb_outer(m: Seq<u16>, b: u16, c: u16, g: u16, n: int)
    requires
        0 <= n <= 12,
        m.len() == 12,
    ensures
        comb(add_outer(m, b, c), g, n) == comb(m, g, n) ^ (if dotn(g, b, n) { c } else { 0u16 }),
    decreases n,
{
    if n > 0 {
        lemma_comb_outer(m, b, c, g, n - 1);
        let p = comb(m, g, n - 1);
        let d = dotn(g, b, n - 1);
        let x = m[n - 1];
        if !bit(g, n - 1) {
            if d {
                assert((p ^ c) ^ 0u16 == (p ^ 0u16) ^ c) by (bit_vector);
            } else {
                assert((p ^ 0u16) ^ 0u16 == (p ^ 0u16) ^ 0u16) by (bit_vector);
            }
        } else if !bit(b, n - 1) {
            if d {
                assert((p ^ c) ^ (x ^ 0u16) == (p ^ x) ^ c) by (bit_vector);
            } else {
                assert((p ^ 0u16) ^ (x ^ 0u16) == (p ^ x) ^ 0u16) by (bit_vector);
            }
        } else {
            if d {
                assert((p ^ c) ^ (x ^ c) == (p ^ x) ^ 0u16) by (bit_vector);
            } else {
                assert((p ^ 0u16) ^ (x ^ c) == (p ^ x) ^ c) by (bit_vector);
            }
        }
    } else {
        assert(0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
}

/// A combination reads the bits of its selection below n only.
pub proof fn lemma_comb_bits(v: Seq<u16>, k1: u16, k2: u16, n: int)
    requires
        0 <= n <= 16,
        forall|j: int| 0 <= j < n ==> #[trigger] bit(k1, j) == bit(k2, j),
    ensures
        comb(v, k1, n) == comb(v, k2, n),
    decreases n,
{
    if n > 0 {
        lemma_comb_bits(v, k1, k2, n - 1);
        assert(bit(k1, n - 1) == bit(k2, n - 1));
    }
}

/// A combination of a family whose entries outside s are 0 does not read the bits of the selection outside s.
pub proof fn lemma_comb_support(u: Seq<u16>, x: u16, s: u16, n: int)
    requires
        0 <= n <= 16,
        forall|h: int| 0 <= h < n && !bit(s, h) ==> #[trigger] u[h] == 0u16,
    ensures
        comb(u, x, n) == comb(u, x & s, n),
    decreases n,
{
    if n > 0 {
        lemma_comb_support(u, x, s, n - 1);
        let p = comb(u, x, n - 1);
        let th = (n - 1) as u16;
        assert(th < 16 ==> (((x & s) >> th) & 1u16 == 1u16) == (((x >> th) & 1u16 == 1u16) && ((s >> th) & 1u16 == 1u16)))
            by (bit_vector);
        if !bit(s, n - 1) {
            assert(u[n - 1] == 0u16);
            assert(p ^ 0u16 == p) by (bit_vector);
        }
    }
}

/// The support of an echelon family: bit h set when entry h is not 0; its number of bits is the rank.
pub open spec fn supp(bas: Seq<u16>) -> u16 {
    mask_of(nzf(bas), 0, 12)
}

pub proof fn lemma_supp(bas: Seq<u16>)
    requires
        bas.len() == 12,
    ensures
        forall|h: int| 0 <= h < 16 ==> #[trigger] bit(supp(bas), h) == (h < 12 && bas[h] != 0u16),
        nbits(supp(bas), 16) == count_nz(bas, 12),
        supp(bas) < 4096,
{
    assert forall|h: int| 0 <= h < 16 implies #[trigger] bit(supp(bas), h) == (h < 12 && bas[h] != 0u16) by {
        lemma_mask_of_bit(nzf(bas), 0, 12, h);
    }
    lemma_nbits_support(bas, 16);
    let s = supp(bas);
    assert(bit(s, 12) == false && bit(s, 13) == false && bit(s, 14) == false && bit(s, 15) == false);
    assert(!((s >> 12u16) & 1u16 == 1u16) && !((s >> 13u16) & 1u16 == 1u16) && !((s >> 14u16) & 1u16 == 1u16) && !((s
        >> 15u16) & 1u16 == 1u16) ==> s < 4096u16) by (bit_vector);
}

/// **The lower bound**: n vectors in the row space of m that form an independent family (entries 0 allowed) have
/// at most rank m nonzero entries.
pub proof fn lemma_rank_ge(m: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, r: nat, v: Seq<u16>, n: int, g: Seq<u16>)
    requires
        rank_witness(m, bas, gk, gr, r),
        0 <= n <= 15,
        n <= v.len(),
        n <= g.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] v[i] == comb(m, g[i], 12),
        indep0(v, n),
    ensures
        count_nz(v, n) <= r,
{
    let s = supp(bas);
    lemma_supp(bas);
    let e = Seq::new(n as nat, |i: int| comb(gr, g[i], 12) & s);
    assert forall|i: int| 0 <= i < n implies #[trigger] v[i] == comb(bas, e[i], 12) by {
        lemma_comb_compose(m, gr, bas, g[i], 12, 12);
        lemma_comb_support(bas, comb(gr, g[i], 12), s, 12);
    }
    assert forall|i: int| 0 <= i < n implies within(#[trigger] e[i], s) by {
        let x = comb(gr, g[i], 12);
        assert((x & s) & !s == 0u16) by (bit_vector);
    }
    // an entry of e is 0 when the entry of v is
    assert forall|i: int| 0 <= i < n implies (v[i] == 0u16 <==> #[trigger] e[i] == 0u16) by {
        if e[i] == 0u16 {
            lemma_comb_zero(bas, 12);
        }
        if v[i] == 0u16 {
            lemma_echelon_indep(bas, e[i], 12);
            assert forall|l: int| 0 <= l < 16 implies #[trigger] bit(e[i], l) == bit(0u16, l) by {
                let tl = l as u16;
                assert((0u16 >> tl) & 1u16 == 0u16) by (bit_vector);
                let x = comb(gr, g[i], 12);
                assert(tl < 16 ==> (((x & s) >> tl) & 1u16 == 1u16) == (((x >> tl) & 1u16 == 1u16) && ((s >> tl) & 1u16 == 1u16)))
                    by (bit_vector);
                if bit(e[i], l) {
                    assert(bit(s, l));
                    assert(l < 12 && bas[l] != 0u16);
                }
            }
            lemma_u16_ext(e[i], 0u16);
        }
    }
    // e is independent
    assert forall|sel: u16| #[trigger] comb(e, sel, n) == 0u16 implies forall|i: int| 0 <= i < n && #[trigger] bit(sel, i) ==> e[i]
        == 0u16 by {
        lemma_comb_compose(v, e, bas, sel, n, 12);
        lemma_comb_zero(bas, 12);
        assert(comb(v, sel, n) == 0u16);
        assert forall|i: int| 0 <= i < n && #[trigger] bit(sel, i) implies e[i] == 0u16 by {
            assert(v[i] == 0u16);
        }
    }
    assert(indep0(e, n));
    lemma_indep_within(e, n, s);
    lemma_count_nz_agree(v, e, n);
}

/// An echelon family is independent (its selected entries are 0 when its combination is).
pub proof fn lemma_echelon_indep0(bas: Seq<u16>)
    requires
        bas.len() == 12,
        forall|h: int| 0 <= h < 12 ==> (bas[h] == 0 || lead(bas[h], h)),
    ensures
        indep0(bas, 12),
{
    assert forall|sel: u16| #[trigger] comb(bas, sel, 12) == 0u16 implies forall|t: int| 0 <= t < 12 && #[trigger] bit(sel, t) ==> bas[t]
        == 0u16 by {
        lemma_echelon_indep(bas, sel, 12);
    }
}

/// **Two rank witnesses of one matrix have one rank.**
pub proof fn lemma_rank_unique(m: Seq<u16>, b1: Seq<u16>, k1: Seq<u16>, g1: Seq<u16>, r1: nat, b2: Seq<u16>, k2: Seq<u16>, g2: Seq<u16>, r2: nat)
    requires
        rank_witness(m, b1, k1, g1, r1),
        rank_witness(m, b2, k2, g2, r2),
    ensures
        r1 == r2,
{
    lemma_echelon_indep0(b1);
    lemma_echelon_indep0(b2);
    lemma_rank_ge(m, b2, k2, g2, r2, b1, 12, k1);
    lemma_rank_ge(m, b1, k1, g1, r1, b2, 12, k2);
}

/// The columns of M + b c^T are those of M plus b where c has a bit.
pub proof fn lemma_transposed_outer(m: Seq<u16>, mt: Seq<u16>, b: u16, c: u16)
    requires
        transposed(m, mt),
    ensures
        transposed(add_outer(m, b, c), add_outer(mt, c, b)),
{
    let m2 = add_outer(m, b, c);
    let mt2 = add_outer(mt, c, b);
    assert forall|y: int, z: int| 0 <= y < 12 && 0 <= z < 12 implies #[trigger] bit(mt2[z], y) == bit(m2[y], z) by {
        let ty = y as u16;
        let tz = z as u16;
        let p = mt[z];
        let q = m[y];
        assert(bit(p, y) == bit(q, z));
        if bit(c, z) && bit(b, y) {
            assert(ty < 16 && tz < 16 && (((p >> ty) & 1u16 == 1u16) == ((q >> tz) & 1u16 == 1u16)) && ((b >> ty) & 1u16
                == 1u16) && ((c >> tz) & 1u16 == 1u16) ==> ((((p ^ b) >> ty) & 1u16 == 1u16) == (((q ^ c) >> tz) & 1u16
                == 1u16))) by (bit_vector);
        } else if bit(c, z) {
            assert(ty < 16 && tz < 16 && (((p >> ty) & 1u16 == 1u16) == ((q >> tz) & 1u16 == 1u16)) && !((b >> ty) & 1u16
                == 1u16) && ((c >> tz) & 1u16 == 1u16) ==> ((((p ^ b) >> ty) & 1u16 == 1u16) == (((q ^ 0u16) >> tz) & 1u16
                == 1u16))) by (bit_vector);
        } else if bit(b, y) {
            assert(ty < 16 && tz < 16 && (((p >> ty) & 1u16 == 1u16) == ((q >> tz) & 1u16 == 1u16)) && ((b >> ty) & 1u16
                == 1u16) && !((c >> tz) & 1u16 == 1u16) ==> ((((p ^ 0u16) >> ty) & 1u16 == 1u16) == (((q ^ c) >> tz) & 1u16
                == 1u16))) by (bit_vector);
        } else {
            assert(ty < 16 && tz < 16 && (((p >> ty) & 1u16 == 1u16) == ((q >> tz) & 1u16 == 1u16)) ==> ((((p ^ 0u16)
                >> ty) & 1u16 == 1u16) == (((q ^ 0u16) >> tz) & 1u16 == 1u16))) by (bit_vector);
        }
    }
}

/// A row of a matrix whose columns give 0 with k is orthogonal to k; so is every combination of the rows.
pub proof fn lemma_rows_orth(m: Seq<u16>, mt: Seq<u16>, k: u16, g: u16)
    requires
        transposed(m, mt),
        comb(mt, k, 12) == 0u16,
    ensures
        !dotn(comb(m, g, 12), k, 12),
{
    lemma_transpose_dot(m, mt, k, g);
    lemma_dotn_zero(g, 12);
}

/// With M v = b, bit y of b is the product of row y with v.
pub proof fn lemma_bit_of_image(m: Seq<u16>, mt: Seq<u16>, v: u16, b: u16, y: int)
    requires
        transposed(m, mt),
        comb(mt, v, 12) == b,
        0 <= y < 12,
    ensures
        bit(b, y) == dotn(m[y], v, 12),
{
    lemma_transpose_dot(m, mt, v, unit16(y));
    lemma_dotn_unit(b, y, 12);
    lemma_comb_single(m, y, 12);
}

/// The transposition goes both ways.
pub proof fn lemma_transposed_sym(m: Seq<u16>, mt: Seq<u16>)
    requires
        transposed(m, mt),
    ensures
        transposed(mt, m),
{
    assert forall|y: int, z: int| 0 <= y < 12 && 0 <= z < 12 implies #[trigger] bit(m[z], y) == bit(mt[y], z) by {
        assert(bit(mt[y], z) == bit(m[z], y));
    }
}

/// The rows of M + b c^T are 12-bit vectors when those of M and c are.
pub proof fn lemma_outer_lt4096(m: Seq<u16>, b: u16, c: u16)
    requires
        m.len() == 12,
        forall|j: int| 0 <= j < 12 ==> #[trigger] m[j] < 4096,
        c < 4096,
    ensures
        forall|j: int| 0 <= j < 12 ==> #[trigger] add_outer(m, b, c)[j] < 4096,
{
    assert forall|j: int| 0 <= j < 12 implies #[trigger] add_outer(m, b, c)[j] < 4096 by {
        let x = m[j];
        assert(x < 4096u16 && c < 4096u16 ==> (x ^ c) < 4096u16 && (x ^ 0u16) < 4096u16) by (bit_vector);
    }
}

/// **Case 1**: y0 in the left kernel of M with y0 . b = 1, k0 in its right kernel with c . k0 = 1: rank + 1.
pub proof fn lemma_rank_case1(m: Seq<u16>, mt: Seq<u16>, b: u16, c: u16, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, r: nat, y0: u16, k0: u16)
    requires
        transposed(m, mt),
        forall|j: int| 0 <= j < 12 ==> #[trigger] m[j] < 4096,
        c < 4096,
        rank_witness(m, bas, gk, gr, r),
        comb(m, y0, 12) == 0u16,
        dotn(y0, b, 12),
        comb(mt, k0, 12) == 0u16,
        dotn(c, k0, 12),
    ensures
        exists|bas2: Seq<u16>, gk2: Seq<u16>, gr2: Seq<u16>| #[trigger] rank_witness(add_outer(m, b, c), bas2, gk2, gr2, r + 1),
{
    let m2 = add_outer(m, b, c);
    lemma_outer_lt4096(m, b, c);
    let (bas2, gk2, gr2, r2) = lemma_rank_exists(m2);
    lemma_supp(bas);
    let s = supp(bas);
    let l = bas.push(c);
    let t12 = 0x1000u16;
    assert(!bit(s, 12));
    let s2 = s ^ t12;
    // the upper bound: the rows of m2 are combinations of the entries of bas and c
    let mk = Seq::new(12, |y: int| (gr[y] & s) ^ (if bit(b, y) { t12 } else { 0u16 }));
    assert forall|j: int| 0 <= j < 12 implies #[trigger] l[j] == bas[j] by {}
    assert forall|y: int| 0 <= y < 12 implies #[trigger] m2[y] == comb(l, mk[y], 13) by {
        let k = mk[y];
        let x = gr[y];
        lemma_comb_agree(l, bas, k, 12);
        assert forall|j: int| 0 <= j < 12 implies #[trigger] bit(k, j) == bit(x & s, j) by {
            let tj = j as u16;
            assert(tj < 12 ==> ((((x & s) ^ 0x1000u16) >> tj) & 1u16 == 1u16) == (((x & s) >> tj) & 1u16 == 1u16)) by (bit_vector);
            assert(tj < 12 ==> ((((x & s) ^ 0u16) >> tj) & 1u16 == 1u16) == (((x & s) >> tj) & 1u16 == 1u16)) by (bit_vector);
        }
        lemma_comb_bits(bas, k, x & s, 12);
        lemma_comb_support(bas, x, s, 12);
        let p = x & s;
        assert(((p ^ 0x1000u16) >> 12u16) & 1u16 == 1u16 <==> ((p >> 12u16) & 1u16 == 0u16)) by (bit_vector);
        assert(((p ^ 0u16) >> 12u16) & 1u16 == 1u16 <==> ((p >> 12u16) & 1u16 == 1u16)) by (bit_vector);
        assert(!bit(p, 12)) by {
            assert(((x & s) >> 12u16) & 1u16 == 1u16 ==> ((s >> 12u16) & 1u16 == 1u16)) by (bit_vector);
        }
        assert(bit(k, 12) == ((k >> 12u16) & 1u16 == 1u16));
        assert(bit(p, 12) == ((p >> 12u16) & 1u16 == 1u16));
        if bit(b, y) {
            assert(k == p ^ 0x1000u16);
            assert(((p >> 12u16) & 1u16 != 1u16) ==> (((p ^ 0x1000u16) >> 12u16) & 1u16 == 1u16)) by (bit_vector);
        } else {
            assert(k == p ^ 0u16);
            assert(((p >> 12u16) & 1u16 != 1u16) ==> !(((p ^ 0u16) >> 12u16) & 1u16 == 1u16)) by (bit_vector);
        }
        assert(bit(k, 12) == bit(b, y));
    }
    assert forall|y: int| 0 <= y < 12 implies within(#[trigger] mk[y], s2) by {
        let x = gr[y];
        assert((((x & s) ^ 0x1000u16) & !(s ^ 0x1000u16)) == 0u16 || ((s >> 12u16) & 1u16 == 1u16)) by (bit_vector);
        assert((((x & s) ^ 0u16) & !(s ^ 0x1000u16)) == 0u16 || ((s >> 12u16) & 1u16 == 1u16)) by (bit_vector);
    }
    lemma_nbits_add(s, 12, 16);
    assert((1u16 << 12u16) == 0x1000u16) by (bit_vector);
    assert(nbits(s2, 16) == nbits(s, 16) + 1);
    lemma_rank_le(m2, l, 13, mk, s2, bas2, gk2, gr2, r2);
    assert(r2 <= r + 1);
    // the lower bound: the entries of bas and c are in the row space of m2, and independent
    let g = Seq::new(13, |i: int| if i < 12 { gk[i] ^ (if dotn(gk[i], b, 12) { y0 } else { 0u16 }) } else { y0 });
    assert forall|i: int| 0 <= i < 13 implies #[trigger] l[i] == comb(m2, g[i], 12) by {
        lemma_comb_outer(m, b, c, g[i], 12);
        if i < 12 {
            let gi = gk[i];
            if dotn(gi, b, 12) {
                lemma_comb_xor(m, gi, y0, 12);
                lemma_dotn_xor(gi, y0, b, 12);
                let q = bas[i];
                assert(q ^ 0u16 == q) by (bit_vector);
                assert((q ^ 0u16) ^ 0u16 == q) by (bit_vector);
            } else {
                lemma_comb_xor(m, gi, 0u16, 12);
                lemma_comb_zero(m, 12);
                lemma_dotn_xor(gi, 0u16, b, 12);
                lemma_dotn_zero(b, 12);
                let q = bas[i];
                assert(gi ^ 0u16 == gi) by (bit_vector);
                assert((q ^ 0u16) ^ 0u16 == q) by (bit_vector);
            }
        } else {
            assert(0u16 ^ c == c) by (bit_vector);
        }
    }
    assert forall|h: int| 0 <= h < 12 implies !dotn(#[trigger] bas[h], k0, 12) by {
        lemma_rows_orth(m, mt, k0, gk[h]);
    }
    assert(indep0(l, 13)) by {
        assert forall|sel: u16| #[trigger] comb(l, sel, 13) == 0u16 implies forall|t: int| 0 <= t < 13 && #[trigger] bit(sel, t) ==> l[t]
            == 0u16 by {
            lemma_comb_agree(l, bas, sel, 12);
            let p = comb(bas, sel, 12);
            if bit(sel, 12) {
                assert(p ^ c == 0u16);
                assert(p ^ c == 0u16 ==> p == c) by (bit_vector);
                lemma_dotn_comb_zero(bas, sel, 12, k0);
                assert(false);
            }
            assert(p ^ 0u16 == 0u16);
            assert(p ^ 0u16 == 0u16 ==> p == 0u16) by (bit_vector);
            lemma_echelon_indep(bas, sel, 12);
        }
    }
    lemma_count_nz_agree(l, bas, 12);
    lemma_dotn_zero(k0, 12);
    assert(c != 0u16);
    assert(l[12] == c);
    assert(count_nz(l, 13) == count_nz(l, 12) + 1);
    assert(count_nz(l, 13) == r + 1);
    lemma_rank_ge(m2, bas2, gk2, gr2, r2, l, 13, g);
    assert(r2 == r + 1);
    assert(rank_witness(m2, bas2, gk2, gr2, r + 1));
}

/// The map x -> x + (x . v) c of cases 2 and 4.
pub open spec fn tmap(x: u16, v: u16, c: u16) -> u16 {
    x ^ (if dotn(x, v, 12) { c } else { 0u16 })
}

/// tmap takes combinations to combinations.
pub proof fn lemma_tmap_comb(u: Seq<u16>, sel: u16, n: int, v: u16, c: u16)
    requires
        0 <= n <= 16,
        n <= u.len(),
    ensures
        tmap(comb(u, sel, n), v, c) == comb(Seq::new(u.len(), |i: int| tmap(u[i], v, c)), sel, n),
    decreases n,
{
    let tu = Seq::new(u.len(), |i: int| tmap(u[i], v, c));
    if n > 0 {
        lemma_tmap_comb(u, sel, n - 1, v, c);
        let p = comb(u, sel, n - 1);
        let t = if bit(sel, n - 1) { u[n - 1] } else { 0u16 };
        lemma_dotn_xor(p, t, v, 12);
        lemma_dotn_zero(v, 12);
        let dp = dotn(p, v, 12);
        let dt = dotn(t, v, 12);
        let cp = if dp { c } else { 0u16 };
        let ct = if dt { c } else { 0u16 };
        let cpt = if dp != dt { c } else { 0u16 };
        assert(cpt == cp ^ ct) by {
            if dp && dt {
                assert(0u16 == c ^ c) by (bit_vector);
            } else if dp {
                assert(c == c ^ 0u16) by (bit_vector);
            } else if dt {
                assert(c == 0u16 ^ c) by (bit_vector);
            } else {
                assert(0u16 == 0u16 ^ 0u16) by (bit_vector);
            }
        }
        assert((p ^ t) ^ (cp ^ ct) == (p ^ cp) ^ (t ^ ct)) by (bit_vector);
        if !bit(sel, n - 1) {
            assert(0u16 ^ 0u16 == 0u16) by (bit_vector);
        }
    } else {
        lemma_dotn_zero(v, 12);
        assert(0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
}

/// **Cases 2 and 4**: M v = b, and either c outside the row space (k0 in the right kernel with c . k0 = 1; case2)
/// or c . v = 0: the rank stays (the rows of M + b c^T are tmap of those of M, and tmap is injective on the row space).
pub proof fn lemma_rank_case24(m: Seq<u16>, mt: Seq<u16>, b: u16, c: u16, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, r: nat, v: u16, k0: u16, case2: bool)
    requires
        transposed(m, mt),
        forall|j: int| 0 <= j < 12 ==> #[trigger] m[j] < 4096,
        c < 4096,
        rank_witness(m, bas, gk, gr, r),
        comb(mt, v, 12) == b,
        case2 ==> comb(mt, k0, 12) == 0u16 && dotn(c, k0, 12),
        !case2 ==> !dotn(c, v, 12),
    ensures
        exists|bas2: Seq<u16>, gk2: Seq<u16>, gr2: Seq<u16>| #[trigger] rank_witness(add_outer(m, b, c), bas2, gk2, gr2, r),
{
    let m2 = add_outer(m, b, c);
    lemma_outer_lt4096(m, b, c);
    let (bas2, gk2, gr2, r2) = lemma_rank_exists(m2);
    lemma_supp(bas);
    let s = supp(bas);
    let tm = Seq::new(12, |i: int| tmap(m[i], v, c));
    let tb = Seq::new(12, |i: int| tmap(bas[i], v, c));
    // the rows of m2 are tmap of those of m
    assert forall|y: int| 0 <= y < 12 implies #[trigger] m2[y] == tm[y] by {
        lemma_bit_of_image(m, mt, v, b, y);
    }
    assert(m2 =~= tm);
    // tmap is injective on the row space of m
    assert forall|h: int| 0 <= h < 12 implies !case2 || !dotn(#[trigger] bas[h], k0, 12) by {
        if case2 {
            lemma_rows_orth(m, mt, k0, gk[h]);
        }
    }
    assert forall|sel: u16| #[trigger] tmap(comb(bas, sel, 12), v, c) == 0u16 implies comb(bas, sel, 12) == 0u16 by {
        let x = comb(bas, sel, 12);
        if dotn(x, v, 12) {
            assert(x ^ c == 0u16 ==> x == c) by (bit_vector);
            if case2 {
                lemma_dotn_comb_zero(bas, sel, 12, k0);
            }
            assert(false);
        }
        assert(x ^ 0u16 == 0u16 ==> x == 0u16) by (bit_vector);
    }
    // the upper bound
    lemma_dotn_zero(v, 12);
    assert(tmap(0u16, v, c) == 0u16) by {
        assert(0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
    assert forall|h: int| 0 <= h < 12 && !bit(s, h) implies #[trigger] tb[h] == 0u16 by {
        assert(bas[h] == 0u16);
    }
    let mk = Seq::new(12, |y: int| gr[y] & s);
    assert forall|y: int| 0 <= y < 12 implies #[trigger] m2[y] == comb(tb, mk[y], 12) by {
        lemma_tmap_comb(bas, gr[y], 12, v, c);
        assert(tb =~= Seq::new(bas.len(), |i: int| tmap(bas[i], v, c)));
        lemma_comb_support(tb, gr[y], s, 12);
    }
    assert forall|y: int| 0 <= y < 12 implies within(#[trigger] mk[y], s) by {
        let x = gr[y];
        assert((x & s) & !s == 0u16) by (bit_vector);
    }
    lemma_rank_le(m2, tb, 12, mk, s, bas2, gk2, gr2, r2);
    // the lower bound
    assert forall|h: int| 0 <= h < 12 implies #[trigger] tb[h] == comb(m2, gk[h], 12) by {
        lemma_tmap_comb(m, gk[h], 12, v, c);
        assert(tm =~= Seq::new(m.len(), |i: int| tmap(m[i], v, c)));
    }
    assert(indep0(tb, 12)) by {
        assert forall|sel: u16| #[trigger] comb(tb, sel, 12) == 0u16 implies forall|t: int| 0 <= t < 12 && #[trigger] bit(sel, t) ==> tb[t]
            == 0u16 by {
            lemma_tmap_comb(bas, sel, 12, v, c);
            assert(tb =~= Seq::new(bas.len(), |i: int| tmap(bas[i], v, c)));
            assert(comb(bas, sel, 12) == 0u16);
            lemma_echelon_indep(bas, sel, 12);
        }
    }
    assert forall|h: int| 0 <= h < 12 implies (tb[h] == 0u16 <==> #[trigger] bas[h] == 0u16) by {
        lemma_comb_single(bas, h, 12);
        assert(bas[h] == comb(bas, unit16(h), 12));
    }
    lemma_count_nz_agree(tb, bas, 12);
    lemma_rank_ge(m2, bas2, gk2, gr2, r2, tb, 12, gk);
    assert(r2 == r);
}

/// **Case 3**: y0 in the left kernel with y0 . b = 1, w^T M = c: the rank stays (case 2 for the transpose).
pub proof fn lemma_rank_case3(m: Seq<u16>, mt: Seq<u16>, b: u16, c: u16, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, r: nat, y0: u16, w: u16)
    requires
        transposed(m, mt),
        forall|j: int| 0 <= j < 12 ==> #[trigger] m[j] < 4096,
        forall|j: int| 0 <= j < 12 ==> #[trigger] mt[j] < 4096,
        b < 4096,
        c < 4096,
        rank_witness(m, bas, gk, gr, r),
        comb(m, y0, 12) == 0u16,
        dotn(y0, b, 12),
        comb(m, w, 12) == c,
    ensures
        exists|bas2: Seq<u16>, gk2: Seq<u16>, gr2: Seq<u16>| #[trigger] rank_witness(add_outer(m, b, c), bas2, gk2, gr2, r),
{
    let (tb, tk, tg, rt) = lemma_rank_exists(mt);
    lemma_rank_theorem(m, mt, bas, gk, gr, r, tb, tk, tg, rt);
    lemma_transposed_sym(m, mt);
    lemma_dotn_comm(y0, b, 12);
    lemma_rank_case24(mt, m, c, b, tb, tk, tg, r, w, y0, true);
    let mt2 = add_outer(mt, c, b);
    let (tb2, tk2, tg2) = choose|tb2: Seq<u16>, tk2: Seq<u16>, tg2: Seq<u16>| #[trigger] rank_witness(mt2, tb2, tk2, tg2, r);
    let m2 = add_outer(m, b, c);
    lemma_transposed_outer(m, mt, b, c);
    lemma_outer_lt4096(m, b, c);
    lemma_outer_lt4096(mt, c, b);
    let (b2, k2, g2, r2) = lemma_rank_exists(m2);
    lemma_rank_theorem(m2, mt2, b2, k2, g2, r2, tb2, tk2, tg2, r);
}

/// **Case 5**: M v = b, w^T M = c, c . v = 1: rank - 1 (case 1 seen from M + b c^T).
pub proof fn lemma_rank_case5(m: Seq<u16>, mt: Seq<u16>, b: u16, c: u16, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, r: nat, v: u16, w: u16)
    requires
        transposed(m, mt),
        forall|j: int| 0 <= j < 12 ==> #[trigger] m[j] < 4096,
        forall|j: int| 0 <= j < 12 ==> #[trigger] mt[j] < 4096,
        b < 4096,
        c < 4096,
        rank_witness(m, bas, gk, gr, r),
        comb(mt, v, 12) == b,
        comb(m, w, 12) == c,
        dotn(c, v, 12),
    ensures
        r >= 1,
        exists|bas2: Seq<u16>, gk2: Seq<u16>, gr2: Seq<u16>| #[trigger] rank_witness(add_outer(m, b, c), bas2, gk2, gr2, (r - 1) as nat),
{
    let m2 = add_outer(m, b, c);
    let mt2 = add_outer(mt, c, b);
    lemma_transposed_outer(m, mt, b, c);
    lemma_outer_lt4096(m, b, c);
    lemma_outer_lt4096(mt, c, b);
    let (b2, k2, g2, r2) = lemma_rank_exists(m2);
    // w is in the left kernel of m2 with w . b = 1, v in its right kernel with c . v = 1
    lemma_transpose_dot(m, mt, v, w);
    lemma_dotn_comm(b, w, 12);
    assert(dotn(w, b, 12));
    lemma_comb_outer(m, b, c, w, 12);
    assert(c ^ c == 0u16) by (bit_vector);
    lemma_comb_outer(mt, c, b, v, 12);
    lemma_dotn_comm(v, c, 12);
    assert(b ^ b == 0u16) by (bit_vector);
    lemma_rank_case1(m2, mt2, b, c, b2, k2, g2, r2, w, v);
    // m2 + b c^T is m
    assert forall|y: int| 0 <= y < 12 implies #[trigger] add_outer(m2, b, c)[y] == m[y] by {
        let x = m[y];
        assert((x ^ c) ^ c == x && (x ^ 0u16) ^ 0u16 == x) by (bit_vector);
    }
    assert(add_outer(m2, b, c) =~= m);
    let (b3, k3, g3) = choose|b3: Seq<u16>, k3: Seq<u16>, g3: Seq<u16>| #[trigger] rank_witness(m, b3, k3, g3, r2 + 1);
    lemma_rank_unique(m, bas, gk, gr, r, b3, k3, g3, r2 + 1);
    assert(r2 == (r - 1) as nat);
    assert(rank_witness(m2, b2, k2, g2, (r - 1) as nat));
}

/// The facts of the certificates of a case, about M (rows m, columns mt).
pub open spec fn case_ok(m: Seq<u16>, mt: Seq<u16>, b: u16, c: u16, case: u8, y0: u16, k0: u16, v: u16, w: u16) -> bool {
    if case == 1 {
        comb(m, y0, 12) == 0u16 && dotn(y0, b, 12) && comb(mt, k0, 12) == 0u16 && dotn(c, k0, 12)
    } else if case == 2 {
        comb(mt, v, 12) == b && comb(mt, k0, 12) == 0u16 && dotn(c, k0, 12)
    } else if case == 3 {
        comb(m, y0, 12) == 0u16 && dotn(y0, b, 12) && comb(m, w, 12) == c
    } else if case == 4 {
        comb(mt, v, 12) == b && !dotn(c, v, 12)
    } else if case == 5 {
        comb(mt, v, 12) == b && comb(m, w, 12) == c && dotn(c, v, 12)
    } else {
        false
    }
}

/// The rank of M + b c^T in a case: rank + 1 in case 1, rank - 1 in case 5, rank otherwise.
pub open spec fn case_rank(case: u8, r: nat) -> nat {
    if case == 1 {
        r + 1
    } else if case == 5 {
        (r - 1) as nat
    } else {
        r
    }
}

/// **The rank-one rule.**
pub proof fn lemma_rank_one(m: Seq<u16>, mt: Seq<u16>, b: u16, c: u16, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, r: nat, case: u8, y0: u16, k0: u16, v: u16, w: u16)
    requires
        transposed(m, mt),
        forall|j: int| 0 <= j < 12 ==> #[trigger] m[j] < 4096,
        forall|j: int| 0 <= j < 12 ==> #[trigger] mt[j] < 4096,
        b < 4096,
        c < 4096,
        rank_witness(m, bas, gk, gr, r),
        case_ok(m, mt, b, c, case, y0, k0, v, w),
    ensures
        exists|bas2: Seq<u16>, gk2: Seq<u16>, gr2: Seq<u16>| #[trigger] rank_witness(add_outer(m, b, c), bas2, gk2, gr2, case_rank(case, r)),
{
    let m2 = add_outer(m, b, c);
    let rr = case_rank(case, r);
    if case == 1 {
        lemma_rank_case1(m, mt, b, c, bas, gk, gr, r, y0, k0);
    } else if case == 2 {
        lemma_rank_case24(m, mt, b, c, bas, gk, gr, r, v, k0, true);
    } else if case == 3 {
        lemma_rank_case3(m, mt, b, c, bas, gk, gr, r, y0, w);
    } else if case == 4 {
        lemma_rank_case24(m, mt, b, c, bas, gk, gr, r, v, k0, false);
    } else {
        lemma_rank_case5(m, mt, b, c, bas, gk, gr, r, v, w);
    }
    let (b2, k2, g2) = choose|b2: Seq<u16>, k2: Seq<u16>, g2: Seq<u16>| #[trigger] rank_witness(m2, b2, k2, g2, rr);
    assert(rank_witness(m2, b2, k2, g2, rr));
}

} // verus!
