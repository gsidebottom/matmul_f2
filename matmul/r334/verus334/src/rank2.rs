//! Row rank = column rank (full ckern, stage 3): ckern classifies a
//! functional as tight or slack by rank9 of the rows of its residual, while
//! the masks and pre_x use the column space.
//!
//! From a row witness (rows = combinations of an echelon family bas), each
//! column is a combination of the nine vectors G[h] (bit y of G[h] is bit h
//! of the row selection gr[y]), using only the h with bas[h] nonzero.  The
//! dimension lemma then bounds the column rank by the row rank; with the
//! roles exchanged, the two are equal.

use vstd::prelude::*;
use crate::linalg::*;
use crate::dimgen::*;
#[cfg(verus_keep_ghost)]
use crate::info::transposed;
#[cfg(verus_keep_ghost)]
use crate::tensor::{mask_of, lemma_mask_of_bit, lemma_u16_ext, bsum, lemma_comb_bitsum};
#[cfg(verus_keep_ghost)]
use crate::info::lemma_comb_lt4096;

verus! {

pub open spec fn nzf(bas: Seq<u16>) -> spec_fn(int) -> bool {
    |h: int| bas[h] != 0u16
}

pub open spec fn gcolf(gr: Seq<u16>, h: int) -> spec_fn(int) -> bool {
    |y: int| bit(gr[y], h)
}

pub open spec fn bself(bas: Seq<u16>, z: int) -> spec_fn(int) -> bool {
    |h: int| bit(bas[h], z)
}

pub proof fn lemma_nbits_support(bas: Seq<u16>, m: int)
    requires
        bas.len() == 12,
        0 <= m <= 16,
    ensures
        nbits(mask_of(nzf(bas), 0, 12), m) == count_nz(bas, if m <= 12 { m } else { 12 }),
    decreases m,
{
    if m > 0 {
        lemma_nbits_support(bas, m - 1);
        lemma_mask_of_bit(nzf(bas), 0, 12, m - 1);
    }
}

proof fn lemma_bsum_swap_and(bas: Seq<u16>, g: Seq<u16>, grow: u16, sel: u16, z: int, y: int, n: int)
    requires
        0 <= n <= 12,
        bas.len() == 12,
        g.len() == 12,
        forall|h: int| 0 <= h < 12 ==> #[trigger] bit(g[h], y) == bit(grow, h),
        forall|h: int| 0 <= h < 12 ==> #[trigger] bit(sel, h) == bit(bas[h], z),
    ensures
        bsum(g, sel, n, y) == bsum(bas, grow, n, z),
    decreases n,
{
    if n > 0 {
        lemma_bsum_swap_and(bas, g, grow, sel, z, y, n - 1);
    }
}

/// The column rank is at most the row rank.
pub proof fn lemma_colrank_le(res: Seq<u16>, rest: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, r: nat, cbas:
    Seq<u16>, cgk: Seq<u16>, cgr: Seq<u16>, s: nat)
    requires
        transposed(res, rest),
        forall|j: int| 0 <= j < 12 ==> #[trigger] res[j] < 4096,
        forall|j: int| 0 <= j < 12 ==> #[trigger] rest[j] < 4096,
        rank_witness(res, bas, gk, gr, r),
        rank_witness(rest, cbas, cgk, cgr, s),
    ensures
        s <= r,
{
    let g = Seq::new(12, |h: int| mask_of(gcolf(gr, h), 0, 12));
    let sels = Seq::new(12, |z: int| mask_of(bself(bas, z), 0, 12));
    let supp = mask_of(nzf(bas), 0, 12);
    // bas entries are below 4096 (they lead at h < 12, or are 0)
    assert forall|h: int| 0 <= h < 12 implies #[trigger] bas[h] < 4096 by {
        if bas[h] != 0 {
            let x = bas[h];
            let th = h as u16;
            assert(lead(x, h));
            assert(th < 12 && (x >> th) == 1u16 ==> x < 4096u16) by (bit_vector);
        }
    }
    assert forall|h: int| 0 <= h < 12 implies #[trigger] g[h] < 4096 by {
        assert forall|l: int| 0 <= l < 16 implies #[trigger] bit(g[h], l) == bit(g[h] & 4095u16, l) by {
            lemma_mask_of_bit(gcolf(gr, h), 0, 12, l);
            let v = g[h];
            let tl = l as u16;
            if l >= 12 {
                assert(tl >= 12 && tl < 16 ==> ((v & 4095u16) >> tl) & 1u16 == 0u16) by (bit_vector);
            } else {
                assert(tl < 12 ==> (((v & 4095u16) >> tl) & 1u16) == ((v >> tl) & 1u16)) by (bit_vector);
            }
        }
        lemma_u16_ext(g[h], g[h] & 4095u16);
        let v = g[h];
        assert((v & 4095u16) < 4096u16) by (bit_vector);
    }
    // each column is a combination of g with the selection sels[z]
    assert forall|z: int| 0 <= z < 12 implies #[trigger] rest[z] == comb(g, sels[z], 12) by {
        lemma_comb_lt4096(g, sels[z], 12);
        assert forall|y: int| 0 <= y < 16 implies #[trigger] bit(rest[z], y) == bit(comb(g, sels[z], 12), y) by {
            lemma_comb_bitsum(g, sels[z], 12, y);
            if y < 12 {
                assert(bit(rest[z], y) == bit(res[y], z));
                assert(res[y] == comb(bas, gr[y], 12));
                lemma_comb_bitsum(bas, gr[y], 12, z);
                assert forall|h: int| 0 <= h < 12 implies #[trigger] bit(g[h], y) == bit(gr[y], h) by {
                    lemma_mask_of_bit(gcolf(gr, h), 0, 12, y);
                }
                assert forall|h: int| 0 <= h < 12 implies #[trigger] bit(sels[z], h) == bit(bas[h], z) by {
                    lemma_mask_of_bit(bself(bas, z), 0, 12, h);
                }
                lemma_bsum_swap_and(bas, g, gr[y], sels[z], z, y, 12);
                assert(bit(rest[z], y) == bit(res[y], z));
                assert(bit(res[y], z) == bsum(bas, gr[y], 12, z));
                assert(bit(comb(g, sels[z], 12), y) == bsum(g, sels[z], 12, y));
                assert(bsum(g, sels[z], 12, y) == bsum(bas, gr[y], 12, z));
            } else {
                let a = rest[z];
                let c = comb(g, sels[z], 12);
                let ty = y as u16;
                assert(a < 4096u16 && ty >= 12 && ty < 16 ==> (a >> ty) & 1u16 == 0u16) by (bit_vector);
                assert(c < 4096u16 && ty >= 12 && ty < 16 ==> (c >> ty) & 1u16 == 0u16) by (bit_vector);
                assert(a < 4096u16);
                assert(c < 4096u16);
                assert(!bit(a, y));
                assert(!bit(c, y));
            }
        }
        lemma_u16_ext(rest[z], comb(g, sels[z], 12));
    }
    // the selections use only the h with bas[h] nonzero
    assert forall|z: int| 0 <= z < 12 implies within(#[trigger] sels[z], supp) by {
        assert forall|l: int| 0 <= l < 16 && #[trigger] bit(sels[z], l) implies bit(supp, l) by {
            lemma_mask_of_bit(bself(bas, z), 0, 12, l);
            lemma_mask_of_bit(nzf(bas), 0, 12, l);
            let tz = z as u16;
            if bas[l] == 0 {
                assert((0u16 >> tz) & 1u16 == 0u16) by (bit_vector);
            }
        }
        crate::dimgen::lemma_within_bits(sels[z], supp);
    }
    lemma_rank_le(rest, g, 12, sels, supp, cbas, cgk, cgr, s);
    lemma_nbits_support(bas, 16);
}

proof fn lemma_bsum_and_comm(bas: Seq<u16>, grow: u16, z: int, n: int)
    requires
        0 <= n <= 12,
        bas.len() == 12,
    ensures
        bsum(bas, grow, n, z) == bsum(bas, grow, n, z),
{
}

/// Row rank = column rank.
pub proof fn lemma_rank_theorem(res: Seq<u16>, rest: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, r: nat,
    cbas: Seq<u16>, cgk: Seq<u16>, cgr: Seq<u16>, s: nat)
    requires
        transposed(res, rest),
        forall|j: int| 0 <= j < 12 ==> #[trigger] res[j] < 4096,
        forall|j: int| 0 <= j < 12 ==> #[trigger] rest[j] < 4096,
        rank_witness(res, bas, gk, gr, r),
        rank_witness(rest, cbas, cgk, cgr, s),
    ensures
        s == r,
{
    lemma_colrank_le(res, rest, bas, gk, gr, r, cbas, cgk, cgr, s);
    assert(transposed(rest, res)) by {
        assert forall|y: int, z: int| 0 <= y < 12 && 0 <= z < 12 implies #[trigger] bit(res[z], y) == bit(rest[y], z) by {
            assert(bit(rest[y], z) == bit(res[z], y));
        }
    }
    lemma_colrank_le(rest, res, cbas, cgk, cgr, s, bas, gk, gr, r);
}

} // verus!
