//! Every 12x12 matrix over F2 has a rank witness (stage S7 of PLAN_334.md): the elimination of `rank12`
//! (linalg.rs) as a proof, by recursion (Verus has no loops in proof code).  `lemma_rank_exists` gives a witness;
//! with `lemma_rank_theorem` (rank2.rs) a matrix and its transpose then have witnesses of the same rank, so a
//! rank of the rows that is known gives one of the columns without an elimination of the columns.

use vstd::prelude::*;
use crate::linalg::*;
#[cfg(verus_keep_ghost)]
use crate::gauge::{hb, lemma_hb};

verus! {

/// The reduction of row i by the echelon basis bas, as the inner loop of `rank12` does it: v = comb(m, kv) and
/// m[i] = v + comb(bas, gv) stay true, and at the end v is 0 or its leading bit is a free place of bas.
pub proof fn lemma_reduce_row(m: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, i: int, v: u16, kv: u16, gv: u16) -> (out: (u16, u16, u16))
    requires
        m.len() == 12,
        bas.len() == 12,
        gk.len() == 12,
        0 <= i < 12,
        forall|h: int| 0 <= h < 12 ==> (bas[h] == 0 || lead(bas[h], h)),
        forall|h: int| 0 <= h < 12 ==> bas[h] == comb(m, gk[h], 12),
        v < 4096,
        v == comb(m, kv, 12),
        m[i] == v ^ comb(bas, gv, 12),
        forall|h: int| 0 <= h < 12 && #[trigger] bit(gv, h) ==> bas[h] != 0,
    ensures
        out.0 < 4096,
        out.0 == comb(m, out.1, 12),
        m[i] == out.0 ^ comb(bas, out.2, 12),
        forall|h: int| 0 <= h < 12 && #[trigger] bit(out.2, h) ==> bas[h] != 0,
        out.0 != 0 ==> 0 <= hb(out.0) < 12 && bas[hb(out.0)] == 0 && lead(out.0, hb(out.0)),
    decreases v,
{
    if v == 0 {
        (v, kv, gv)
    } else {
        lemma_hb(v);
        let h = hb(v);
        if bas[h] == 0 {
            (v, kv, gv)
        } else {
            let th = h as u16;
            let b = bas[h];
            let bit_h = 1u16 << th;
            assert(lead(b, h));
            lemma_comb_xor(m, kv, gk[h], 12);
            lemma_comb_single(bas, h, 12);
            lemma_comb_xor(bas, gv, bit_h, 12);
            assert(th < 16 && (v >> th) == 1u16 && (b >> th) == 1u16 ==> (v ^ b) < v && (v ^ b) < 4096u16 || v >= 4096u16)
                by (bit_vector);
            let c = comb(bas, gv, 12);
            assert(v ^ c == (v ^ b) ^ (c ^ b)) by (bit_vector);
            assert forall|g: int| 0 <= g < 12 && #[trigger] bit(gv ^ bit_h, g) implies bas[g] != 0 by {
                if g != h {
                    let a = gv;
                    let tg = g as u16;
                    assert(((a ^ (1u16 << th)) >> tg) & 1u16 == 1u16 && tg != th && th < 16 && tg < 16 ==> (a >> tg) & 1u16
                        == 1u16) by (bit_vector);
                    assert(bit(gv, g));
                }
            }
            lemma_reduce_row(m, bas, gk, i, v ^ b, kv ^ gk[h], gv ^ bit_h)
        }
    }
}

/// The rows i to 11 of m into the echelon basis, as the outer loop of `rank12` does it.
pub proof fn lemma_rank_rows(m: Seq<u16>, i: int, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, rk: nat) -> (out: (
    Seq<u16>,
    Seq<u16>,
    Seq<u16>,
    nat,
))
    requires
        m.len() == 12,
        forall|j: int| 0 <= j < 12 ==> m[j] < 4096,
        0 <= i <= 12,
        bas.len() == 12,
        gk.len() == 12,
        gr.len() == 12,
        forall|h: int| 0 <= h < 12 ==> (bas[h] == 0 || lead(bas[h], h)),
        forall|h: int| 0 <= h < 12 ==> bas[h] == comb(m, gk[h], 12),
        forall|j: int| 0 <= j < i ==> m[j] == comb(bas, gr[j], 12),
        forall|j: int, h: int| 0 <= j < i && 0 <= h < 12 && #[trigger] bit(gr[j], h) ==> bas[h] != 0,
        rk == count_nz(bas, 12),
    ensures
        rank_witness(m, out.0, out.1, out.2, out.3),
    decreases 12 - i,
{
    if i >= 12 {
        (bas, gk, gr, rk)
    } else {
        let v0 = m[i];
        let kv0 = 1u16 << (i as u16);
        lemma_comb_single(m, i, 12);
        lemma_comb_zero(bas, 12);
        assert(v0 ^ 0u16 == v0) by (bit_vector);
        assert forall|h: int| 0 <= h < 12 && #[trigger] bit(0u16, h) implies bas[h] != 0 by {
            let t = h as u16;
            assert((0u16 >> t) & 1u16 == 0u16) by (bit_vector);
        }
        let (v, kv, gv) = lemma_reduce_row(m, bas, gk, i, v0, kv0, 0u16);
        if v == 0 {
            let gr2 = gr.update(i, gv);
            let c = comb(bas, gv, 12);
            assert(0u16 ^ c == c) by (bit_vector);
            assert forall|j: int, h: int| 0 <= j < i + 1 && 0 <= h < 12 && #[trigger] bit(gr2[j], h) implies bas[h] != 0 by {
                if j < i {
                    assert(gr2[j] == gr[j]);
                }
            }
            lemma_rank_rows(m, i + 1, bas, gk, gr2, rk)
        } else {
            let h = hb(v);
            let th = h as u16;
            let bit_h = 1u16 << th;
            let old_bas = bas;
            assert(!bit(gv, h));
            lemma_comb_update_unselected(old_bas, h, v, gv, 12);
            assert forall|j: int| 0 <= j < i implies #[trigger] comb(old_bas.update(h, v), gr[j], 12) == comb(old_bas, gr[j], 12) by {
                assert(!bit(gr[j], h));
                lemma_comb_update_unselected(old_bas, h, v, gr[j], 12);
            }
            lemma_count_nz_insert(old_bas, h, v, 12);
            let bas2 = old_bas.update(h, v);
            lemma_comb_single(bas2, h, 12);
            lemma_comb_xor(bas2, gv, bit_h, 12);
            let gk2 = gk.update(h, kv);
            let gr2 = gr.update(i, gv ^ bit_h);
            let c = comb(old_bas, gv, 12);
            assert((v ^ c) == (c ^ v)) by (bit_vector);
            assert forall|j: int, g: int| 0 <= j < i + 1 && 0 <= g < 12 && #[trigger] bit(gr2[j], g) implies bas2[g] != 0 by {
                if j == i && g != h {
                    let a = gv;
                    let tg = g as u16;
                    assert(((a ^ (1u16 << th)) >> tg) & 1u16 == 1u16 && tg != th && th < 16 && tg < 16 ==> (a >> tg) & 1u16
                        == 1u16) by (bit_vector);
                    assert(bit(gv, g));
                }
                if j < i {
                    assert(gr2[j] == gr[j]);
                }
            }
            assert forall|j: int| 0 <= j < i + 1 implies m[j] == comb(bas2, #[trigger] gr2[j], 12) by {
                if j < i {
                    assert(gr2[j] == gr[j]);
                }
            }
            assert forall|g: int| 0 <= g < 12 implies (bas2[g] == 0 || lead(bas2[g], g)) by {}
            assert forall|g: int| 0 <= g < 12 implies bas2[g] == comb(m, #[trigger] gk2[g], 12) by {}
            lemma_rank_rows(m, i + 1, bas2, gk2, gr2, rk + 1)
        }
    }
}

/// **Every 12x12 matrix (of 12-bit rows) has a rank witness.**
pub proof fn lemma_rank_exists(m: Seq<u16>) -> (out: (Seq<u16>, Seq<u16>, Seq<u16>, nat))
    requires
        m.len() == 12,
        forall|j: int| 0 <= j < 12 ==> m[j] < 4096,
    ensures
        rank_witness(m, out.0, out.1, out.2, out.3),
{
    let z = Seq::new(12, |h: int| 0u16);
    lemma_comb_zero(m, 12);
    lemma_count_nz_zeros(z, 12);
    assert forall|h: int| 0 <= h < 12 implies z[h] == comb(m, #[trigger] z[h], 12) by {}
    lemma_rank_rows(m, 0, z, z, z, 0)
}

} // verus!
