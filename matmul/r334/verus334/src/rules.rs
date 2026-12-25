//! The rules of ckern's candidate filters (full ckern, stage 3), on the
//! compressed lists of the unassigned terms that reach a functional X.
//!
//! For a decomposition that completes the assigned terms, the residual of X
//! is R = sum of b_t c_t^T over those terms.  With the u terms compressed
//! into lists lb (the b's) and lc (the c's): row y of R is comb(lc, mr[y])
//! and column z is comb(lb, mc[z]), where bit p of mr[y] is bit y of lb[p]
//! and bit p of mc[z] is bit z of lc[p].

use vstd::prelude::*;
use crate::linalg::*;
use crate::dim::*;
use crate::dimgen::*;
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use crate::info::{in_span, transposed};
#[cfg(verus_keep_ghost)]
use crate::tensor::{lemma_u16_ext, bsum, lemma_comb_bitsum, lemma_comb_low_bits, mask_of, lemma_mask_of_bit};
#[cfg(verus_keep_ghost)]
use crate::tight::{lemma_comb_agree, lemma_echelon_indep, lemma_count_nz_agree};
#[cfg(verus_keep_ghost)]
use crate::info::lemma_comb_lt4096;

verus! {

/// The bits of the compressed mask are the bits of the compressed entries.
pub proof fn lemma_cmask_bits(p: spec_fn(int) -> bool, v: spec_fn(int) -> u16, bb: spec_fn(int) -> bool, y: int, n: int,
    q: int)
    requires
        0 <= n,
        ccount(p, n) <= 15,
        0 <= q < ccount(p, n),
        0 <= y < 16,
        forall|t: int| 0 <= t < n ==> #[trigger] bb(t) == bit(v(t), y),
    ensures
        bit(cmask(p, bb, n), q) == bit(clist(p, v, n)[q], y),
    decreases n,
{
    lemma_clist_len(p, v, n);
    if n > 0 {
        let k = ccount(p, n - 1) as int;
        lemma_clist_len(p, v, n - 1);
        if p(n - 1) {
            let m0 = cmask(p, bb, n - 1);
            let tk = k as u16;
            let tq = q as u16;
            lemma_cmask_below(p, bb, n - 1);
            if q < k {
                lemma_cmask_bits(p, v, bb, y, n - 1, q);
                assert(tq < tk && tk < 16 ==> ((((m0 ^ (1u16 << tk)) >> tq) & 1u16 == 1u16) == ((m0 >> tq) & 1u16
                    == 1u16)) && ((((m0 ^ 0u16) >> tq) & 1u16 == 1u16) == ((m0 >> tq) & 1u16 == 1u16))) by (bit_vector);
            } else {
                assert(q == k);
                assert(tk < 16 && (m0 >> tk) == 0u16 ==> (((m0 ^ (1u16 << tk)) >> tk) & 1u16 == 1u16) && !(((m0
                    ^ 0u16) >> tk) & 1u16 == 1u16)) by (bit_vector);
            }
        } else {
            lemma_cmask_bits(p, v, bb, y, n - 1, q);
        }
    }
}

/// Entries of the compressed lists are below 4096 when the values are.
pub proof fn lemma_clist_lt4096(p: spec_fn(int) -> bool, v: spec_fn(int) -> u16, n: int)
    requires
        0 <= n,
        forall|t: int| 0 <= t < n ==> #[trigger] v(t) < 4096,
    ensures
        forall|q: int| 0 <= q < clist(p, v, n).len() ==> #[trigger] clist(p, v, n)[q] < 4096,
    decreases n,
{
    if n > 0 {
        lemma_clist_lt4096(p, v, n - 1);
        let l0 = clist(p, v, n - 1);
        if p(n - 1) {
            let l1 = l0.push(v(n - 1));
            assert forall|q: int| 0 <= q < l1.len() implies #[trigger] l1[q] < 4096 by {
                if q < l0.len() {
                    assert(l1[q] == l0[q]);
                }
            }
        }
    }
}

/// The position of a selected term in the compressed list: ccount(p, l), where the list holds v(l).
pub proof fn lemma_clist_pos(p: spec_fn(int) -> bool, v: spec_fn(int) -> u16, n: int, l: int)
    requires
        0 <= l < n,
        p(l),
    ensures
        ccount(p, l) < ccount(p, n),
        clist(p, v, n)[ccount(p, l) as int] == v(l),
    decreases n,
{
    lemma_clist_len(p, v, n);
    lemma_clist_len(p, v, n - 1);
    if n - 1 == l {
    } else {
        lemma_clist_pos(p, v, n - 1, l);
    }
}

/// Two families of masks with bits that match entry bits give equal bit sums.
proof fn lemma_bsum_pair(mr: u16, lc: Seq<u16>, mc: u16, lb: Seq<u16>, y: int, z: int, n: int)
    requires
        0 <= n <= 15,
        n <= lb.len(),
        n <= lc.len(),
        forall|q: int| 0 <= q < n ==> #[trigger] bit(mr, q) == bit(lb[q], y),
        forall|q: int| 0 <= q < n ==> #[trigger] bit(mc, q) == bit(lc[q], z),
    ensures
        bsum(lc, mr, n, z) == bsum(lb, mc, n, y),
    decreases n,
{
    if n > 0 {
        lemma_bsum_pair(mr, lc, mc, lb, y, z, n - 1);
    }
}

/// If the rows of R are comb(lc, mr[y]) with the mask bits equal to the bits of lb, the columns are comb(lb, mc[z])
/// with the mask bits equal to the bits of lc.
pub proof fn lemma_cols_from_rows(rows: Seq<u16>, cols: Seq<u16>, lb: Seq<u16>, lc: Seq<u16>, mr: Seq<u16>, mc: Seq<u16>,
    n: int)
    requires
        transposed(rows, cols),
        forall|j: int| 0 <= j < 12 ==> #[trigger] cols[j] < 4096,
        0 <= n <= 15,
        n <= lb.len(),
        n <= lc.len(),
        forall|q: int| 0 <= q < n ==> #[trigger] lb[q] < 4096,
        mr.len() == 12,
        mc.len() == 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] rows[y] == comb(lc, mr[y], n),
        forall|y: int, q: int| 0 <= y < 12 && 0 <= q < n ==> #[trigger] bit(mr[y], q) == bit(lb[q], y),
        forall|z: int, q: int| 0 <= z < 12 && 0 <= q < n ==> #[trigger] bit(mc[z], q) == bit(lc[q], z),
    ensures
        forall|z: int| 0 <= z < 12 ==> #[trigger] cols[z] == comb(lb, mc[z], n),
{
    assert forall|z: int| 0 <= z < 12 implies #[trigger] cols[z] == comb(lb, mc[z], n) by {
        lemma_comb_lt4096(lb, mc[z], n);
        assert forall|y: int| 0 <= y < 16 implies #[trigger] bit(cols[z], y) == bit(comb(lb, mc[z], n), y) by {
            lemma_comb_bitsum(lb, mc[z], n, y);
            if y < 12 {
                assert(bit(cols[z], y) == bit(rows[y], z));
                lemma_comb_bitsum(lc, mr[y], n, z);
                assert forall|q: int| 0 <= q < n implies #[trigger] bit(mr[y], q) == bit(lb[q], y) by {
                    assert(bit(mr[y], q) == bit(lb[q], y));
                }
                assert forall|q: int| 0 <= q < n implies #[trigger] bit(mc[z], q) == bit(lc[q], z) by {
                    assert(bit(mc[z], q) == bit(lc[q], z));
                }
                lemma_bsum_pair(mr[y], lc, mc[z], lb, y, z, n);
            } else {
                let a = cols[z];
                let c = comb(lb, mc[z], n);
                let ty = y as u16;
                assert(a < 4096u16 && ty >= 12 && ty < 16 ==> (a >> ty) & 1u16 == 0u16) by (bit_vector);
                assert(c < 4096u16 && ty >= 12 && ty < 16 ==> (c >> ty) & 1u16 == 0u16) by (bit_vector);
            }
        }
        lemma_u16_ext(cols[z], comb(lb, mc[z], n));
    }
}

/// The tight rule with any support: if the rows of R are combinations of c with masks inside s and R has rank
/// nbits(s), every c[t] with t in s is in the span of the echelon family of R.
pub proof fn lemma_tight_within(rr: Seq<u16>, c: Seq<u16>, n: int, mk: Seq<u16>, s: u16, bas: Seq<u16>, gk: Seq<u16>,
    gr: Seq<u16>, t: int)
    requires
        0 <= n <= 15,
        n <= c.len(),
        mk.len() == 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] rr[y] == comb(c, mk[y], n),
        forall|y: int| 0 <= y < 12 ==> within(#[trigger] mk[y], s),
        rank_witness(rr, bas, gk, gr, nbits(s, 16)),
        0 <= t < n,
        bit(s, t),
    ensures
        in_span(bas, 12, c[t]),
{
    if !in_span(bas, 12, c[t]) {
        let ct = c[t];
        let tt = t as u16;
        let bt = 1u16 << tt;
        lemma_comb_zero(bas, 12);
        lemma_comb_zero(c, n);
        assert(ct != 0u16) by {
            assert(c[t] != comb(bas, 0u16, 12));
        }
        let km = Seq::new(13, |h: int| if h < 12 { if bas[h] == 0 { 0u16 } else { comb(mk, gk[h], 12) } } else { bt });
        let vv = Seq::new(13, |h: int| if h < 12 { bas[h] } else { ct });
        crate::linalg::lemma_comb_single(c, t, n);
        assert forall|h: int| 0 <= h < 13 implies #[trigger] vv[h] == comb(c, km[h], n) by {
            if h < 12 && bas[h] != 0 {
                lemma_comb_compose(rr, mk, c, gk[h], 12, n);
            }
        }
        assert forall|h: int| 0 <= h < 13 implies within(#[trigger] km[h], s) by {
            if h < 12 && bas[h] != 0 {
                lemma_comb_within(mk, gk[h], 12, s);
            } else if h < 12 {
                assert((0u16 & !s) == 0u16) by (bit_vector);
            } else {
                assert(tt < 16 && (s >> tt) & 1u16 == 1u16 ==> ((1u16 << tt) & !s) == 0u16) by (bit_vector);
            }
        }
        assert forall|h: int| 0 <= h < 13 implies (km[h] == 0u16 <==> vv[h] == 0u16) by {
            if h == 12 {
                assert(tt < 16 ==> (1u16 << tt) != 0u16) by (bit_vector);
            }
        }
        assert forall|sel: u16| #[trigger] comb(vv, sel, 13) == 0u16 implies forall|h: int|
            0 <= h < 13 && #[trigger] bit(sel, h) ==> vv[h] == 0u16 by {
            lemma_comb_agree(vv, bas, sel, 12);
            let cb = comb(bas, sel, 12);
            if bit(sel, 12) {
                assert(cb ^ ct == 0u16 ==> ct == cb) by (bit_vector);
                assert(in_span(bas, 12, c[t]));
                assert(false);
            } else {
                assert(cb ^ 0u16 == cb) by (bit_vector);
                lemma_echelon_indep(bas, sel, 12);
            }
        }
        assert forall|sel: u16| #[trigger] comb(km, sel, 13) == 0u16 implies forall|h: int|
            0 <= h < 13 && #[trigger] bit(sel, h) ==> km[h] == 0u16 by {
            lemma_comb_compose(vv, km, c, sel, 13, n);
            assert(comb(vv, sel, 13) == 0u16);
        }
        assert(indep0(km, 13));
        lemma_indep_within(km, 13, s);
        lemma_count_nz_agree(km, bas, 12);
        assert(count_nz(km, 13) == count_nz(km, 12) + 1);
        assert(false);
    }
}

/// The low n bits.
pub open spec fn lowmask(n: int) -> u16 {
    sub(1u16 << (n as u16), 1u16)
}

proof fn lemma_lowmask(n: int)
    requires
        0 <= n <= 15,
    ensures
        forall|l: int| 0 <= l < 16 ==> #[trigger] bit(lowmask(n), l) == (l < n),
        nbits(lowmask(n), 16) == n,
{
    let tn = n as u16;
    assert forall|l: int| 0 <= l < 16 implies #[trigger] bit(lowmask(n), l) == (l < n) by {
        let tl = l as u16;
        assert(tn <= 15 && tl < 16 ==> (((sub(1u16 << tn, 1u16) >> tl) & 1u16 == 1u16) == (tl < tn))) by (bit_vector);
    }
    lemma_nbits_low(n, 16);
}

proof fn lemma_nbits_low(n: int, m: int)
    requires
        0 <= n <= 15,
        0 <= m <= 16,
        forall|l: int| 0 <= l < 16 ==> #[trigger] bit(lowmask(n), l) == (l < n),
    ensures
        nbits(lowmask(n), m) == if m <= n { m } else { n },
    decreases m,
{
    if m > 0 {
        lemma_nbits_low(n, m - 1);
    }
}

/// A selection that has no bits outside s sees only the entries inside s.
proof fn lemma_comb_selected(v1: Seq<u16>, v2: Seq<u16>, sel: u16, n: int)
    requires
        0 <= n,
        n <= v1.len(),
        n <= v2.len(),
        forall|t: int| 0 <= t < n && #[trigger] bit(sel, t) ==> v1[t] == v2[t],
    ensures
        comb(v1, sel, n) == comb(v2, sel, n),
    decreases n,
{
    if n > 0 {
        lemma_comb_selected(v1, v2, sel, n - 1);
    }
}

/// Removing one bit q from the masks of the rows, using a selection s0 with comb(lc, s0) = 0 and bit q: the rows
/// stay the same and the new masks lie inside the low n bits without q.
proof fn lemma_drop_bit(rows: Seq<u16>, lc: Seq<u16>, n: int, mr: Seq<u16>, s0: u16, q: int) -> (mr2: Seq<u16>)
    requires
        0 <= n <= 15,
        n <= lc.len(),
        mr.len() == 12,
        0 <= q < n,
        forall|y: int| 0 <= y < 12 ==> #[trigger] rows[y] == comb(lc, mr[y], n),
        forall|y: int| 0 <= y < 12 ==> below(#[trigger] mr[y], n),
        comb(lc, s0, n) == 0u16,
        below(s0, n),
        bit(s0, q),
    ensures
        mr2.len() == 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] rows[y] == comb(lc, mr2[y], n),
        forall|y: int| 0 <= y < 12 ==> within(#[trigger] mr2[y], lowmask(n) ^ (1u16 << (q as u16))),
{
    let tq = q as u16;
    let tn = n as u16;
    let mr2 = Seq::new(12, |y: int| if bit(mr[y], q) { mr[y] ^ s0 } else { mr[y] });
    lemma_lowmask(n);
    assert forall|y: int| 0 <= y < 12 implies #[trigger] rows[y] == comb(lc, mr2[y], n) by {
        if bit(mr[y], q) {
            lemma_comb_xor(lc, mr[y], s0, n);
            let c = comb(lc, mr[y], n);
            assert(c ^ 0u16 == c) by (bit_vector);
        }
    }
    assert forall|y: int| 0 <= y < 12 implies within(#[trigger] mr2[y], lowmask(n) ^ (1u16 << tq)) by {
        let m = mr[y];
        assert(tq < tn && tn <= 15 && (m >> tn) == 0u16 && (s0 >> tn) == 0u16 && (s0 >> tq) & 1u16 == 1u16 ==> (((m
            >> tq) & 1u16 == 1u16) ==> ((m ^ s0) & !(sub(1u16 << tn, 1u16) ^ (1u16 << tq))) == 0u16) && (!((m >> tq)
            & 1u16 == 1u16) ==> (m & !(sub(1u16 << tn, 1u16) ^ (1u16 << tq))) == 0u16)) by (bit_vector);
    }
    mr2
}

proof fn lemma_nbits_drop(n: int, q: int)
    requires
        0 <= q < n <= 15,
    ensures
        nbits(lowmask(n) ^ (1u16 << (q as u16)), 16) == n - 1,
{
    lemma_lowmask(n);
    let m = lowmask(n) ^ (1u16 << (q as u16));
    let tq = q as u16;
    let tn = n as u16;
    assert(!bit(m, q)) by {
        assert(tq < tn && tn <= 15 ==> ((sub(1u16 << tn, 1u16) ^ (1u16 << tq)) >> tq) & 1u16 == 0u16) by (bit_vector);
    }
    crate::dimgen::lemma_nbits_add(m, q, 16);
    assert(m ^ (1u16 << tq) == lowmask(n)) by {
        let lm = lowmask(n);
        assert((lm ^ (1u16 << tq)) ^ (1u16 << tq) == lm) by (bit_vector);
    }
}

/// When tight (rank n), the list lc is independent below n.
pub proof fn lemma_indep_tight(rows: Seq<u16>, lc: Seq<u16>, n: int, mr: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, gr:
    Seq<u16>, sel: u16)
    requires
        0 <= n <= 15,
        n <= lc.len(),
        mr.len() == 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] rows[y] == comb(lc, mr[y], n),
        forall|y: int| 0 <= y < 12 ==> below(#[trigger] mr[y], n),
        rank_witness(rows, bas, gk, gr, n as nat),
        comb(lc, sel, n) == 0u16,
    ensures
        forall|t: int| 0 <= t < n ==> !#[trigger] bit(sel, t),
{
    if exists|t: int| 0 <= t < n && #[trigger] bit(sel, t) {
        let q = choose|t: int| 0 <= t < n && #[trigger] bit(sel, t);
        let s0 = sel & lowmask(n);
        lemma_lowmask(n);
        let tn = n as u16;
        assert forall|l: int| 0 <= l < n implies #[trigger] bit(s0, l) == bit(sel, l) by {
            let tl = l as u16;
            assert(tl < tn && tn <= 15 ==> (((sel & sub(1u16 << tn, 1u16)) >> tl) & 1u16 == 1u16) == ((sel >> tl) & 1u16
                == 1u16)) by (bit_vector);
        }
        lemma_comb_low_bits(lc, s0, sel, n);
        assert(below(s0, n)) by {
            assert(tn <= 15 ==> ((sel & sub(1u16 << tn, 1u16)) >> tn) == 0u16) by (bit_vector);
        }
        let mr2 = lemma_drop_bit(rows, lc, n, mr, s0, q);
        lemma_rank_le(rows, lc, n, mr2, lowmask(n) ^ (1u16 << (q as u16)), bas, gk, gr, n as nat);
        lemma_nbits_drop(n, q);
        assert(false);
    }
}

/// The xor over z of bit z of x and bit q of mc[z], when bit q of mc[z] is bit z of v, is v . x.
proof fn lemma_bsum_dot(mc: Seq<u16>, x: u16, v: u16, q: int, m: int)
    requires
        0 <= m <= 12,
        mc.len() == 12,
        forall|z: int| 0 <= z < 12 ==> #[trigger] bit(mc[z], q) == bit(v, z),
    ensures
        bsum(mc, x, m, q) == crate::tensor::dotn(v, x, m),
    decreases m,
{
    if m > 0 {
        lemma_bsum_dot(mc, x, v, q, m - 1);
    }
}

/// The dot rule: if the columns are comb(lb, mc[z]) with lb independent below n, and comb(cols, x) = lb[q], then
/// lc[q] . x = 1, where bit q of mc[z] is bit z of lc[q].
pub proof fn lemma_dot_rule(cols: Seq<u16>, lb: Seq<u16>, lc: Seq<u16>, n: int, mc: Seq<u16>, x: u16, q: int)
    requires
        cols.len() == 12,
        0 <= n <= 15,
        n <= lb.len(),
        n <= lc.len(),
        mc.len() == 12,
        forall|z: int| 0 <= z < 12 ==> #[trigger] cols[z] == comb(lb, mc[z], n),
        forall|z: int, p: int| 0 <= z < 12 && 0 <= p < n ==> #[trigger] bit(mc[z], p) == bit(lc[p], z),
        forall|sel: u16| #[trigger] comb(lb, sel, n) == 0u16 ==> forall|t: int| 0 <= t < n ==> !#[trigger] bit(sel, t),
        0 <= q < n,
        comb(cols, x, 12) == lb[q],
    ensures
        crate::tensor::dotn(lc[q], x, 12),
{
    lemma_comb_compose(cols, mc, lb, x, 12, n);
    let m = comb(mc, x, 12);
    let tq = q as u16;
    let bq = 1u16 << tq;
    lemma_comb_single(lb, q, n);
    lemma_comb_xor(lb, m, bq, n);
    let a = comb(lb, m, n);
    assert(a ^ a == 0u16) by (bit_vector);
    assert(comb(lb, m ^ bq, n) == 0u16);
    assert(!bit(m ^ bq, q));
    assert(tq < 16 && !(((m ^ (1u16 << tq)) >> tq) & 1u16 == 1u16) ==> (m >> tq) & 1u16 == 1u16) by (bit_vector);
    lemma_comb_bitsum(mc, x, 12, q);
    assert forall|z: int| 0 <= z < 12 implies #[trigger] bit(mc[z], q) == bit(lc[q], z) by {
        assert(bit(mc[z], q) == bit(lc[q], z));
    }
    lemma_bsum_dot(mc, x, lc[q], q, 12);
    crate::tensor::lemma_dotn_comm(lc[q], x, 12);
}

/// The slack-1 rule: if the rows are comb(lc, mr[y]) with rank n - 1, and a vector k with comb(rows, k) = 0 has
/// lb[q] . k = 1 (bit q of mr[y] is bit y of lb[q]), then lc[q] is in the span of the echelon family of the rows.
pub proof fn lemma_slack_rule(rows: Seq<u16>, lb: Seq<u16>, lc: Seq<u16>, n: int, mr: Seq<u16>, bas: Seq<u16>, gk:
    Seq<u16>, gr: Seq<u16>, k: u16, q: int)
    requires
        1 <= n <= 15,
        n <= lb.len(),
        n <= lc.len(),
        mr.len() == 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] rows[y] == comb(lc, mr[y], n),
        forall|y: int| 0 <= y < 12 ==> below(#[trigger] mr[y], n),
        forall|y: int, p: int| 0 <= y < 12 && 0 <= p < n ==> #[trigger] bit(mr[y], p) == bit(lb[p], y),
        rank_witness(rows, bas, gk, gr, (n - 1) as nat),
        comb(rows, k, 12) == 0u16,
        crate::tensor::dotn(lb[q], k, 12),
        0 <= q < n,
    ensures
        in_span(bas, 12, lc[q]),
{
    lemma_comb_compose(rows, mr, lc, k, 12, n);
    let m = comb(mr, k, 12);
    assert(comb(lc, m, n) == 0u16);
    // bit q of m is lb[q] . k
    lemma_comb_bitsum(mr, k, 12, q);
    assert forall|y: int| 0 <= y < 12 implies #[trigger] bit(mr[y], q) == bit(lb[q], y) by {
        assert(bit(mr[y], q) == bit(lb[q], y));
    }
    lemma_bsum_dot(mr, k, lb[q], q, 12);
    crate::tensor::lemma_dotn_comm(lb[q], k, 12);
    assert(bit(m, q));
    // s0: m below n
    let s0 = m & lowmask(n);
    lemma_lowmask(n);
    let tn = n as u16;
    let tq = q as u16;
    assert forall|l: int| 0 <= l < n implies #[trigger] bit(s0, l) == bit(m, l) by {
        let tl = l as u16;
        assert(tl < tn && tn <= 15 ==> (((m & sub(1u16 << tn, 1u16)) >> tl) & 1u16 == 1u16) == ((m >> tl) & 1u16
            == 1u16)) by (bit_vector);
    }
    lemma_comb_low_bits(lc, s0, m, n);
    assert(below(s0, n)) by {
        assert(tn <= 15 ==> ((m & sub(1u16 << tn, 1u16)) >> tn) == 0u16) by (bit_vector);
    }
    assert(bit(s0, q));
    let sp = lowmask(n) ^ (1u16 << tq);
    let mr2 = lemma_drop_bit(rows, lc, n, mr, s0, q);
    lemma_nbits_drop(n, q);
    // every lc[t] with t in sp is in the span of bas
    assert forall|t: int| 0 <= t < n && #[trigger] bit(sp, t) implies in_span(bas, 12, lc[t]) by {
        lemma_tight_within(rows, lc, n, mr2, sp, bas, gk, gr, t);
    }
    // lc[q] = comb(lc, s0 ^ bit q), a selection inside sp
    let s1 = s0 ^ (1u16 << tq);
    lemma_comb_single(lc, q, n);
    lemma_comb_xor(lc, s0, 1u16 << tq, n);
    let cq = lc[q];
    assert(0u16 ^ cq == cq) by (bit_vector);
    assert(comb(lc, s1, n) == lc[q]);
    assert forall|t: int| 0 <= t < 16 && #[trigger] bit(s1, t) implies bit(sp, t) && t < n by {
        let tt = t as u16;
        assert(tq < tn && tn <= 15 && (s0 >> tn) == 0u16 && (s0 >> tq) & 1u16 == 1u16 && tt < 16 && ((s0 ^ (1u16
            << tq)) >> tt) & 1u16 == 1u16 ==> ((sub(1u16 << tn, 1u16) ^ (1u16 << tq)) >> tt) & 1u16 == 1u16 && tt < tn)
            by (bit_vector);
    }
    // the entries of lc that s1 selects, as combinations of bas
    let lc2 = Seq::new(n as nat, |t: int| if bit(sp, t) { lc[t] } else { 0u16 });
    let w = Seq::new(n as nat, |t: int| if bit(sp, t) { choose|w: u16| lc[t] == comb(bas, w, 12) } else { 0u16 });
    lemma_comb_selected(lc, lc2, s1, n);
    lemma_comb_zero(bas, 12);
    assert forall|t: int| 0 <= t < n implies #[trigger] lc2[t] == comb(bas, w[t], 12) by {
        if bit(sp, t) {
            assert(in_span(bas, 12, lc[t]));
        }
    }
    lemma_comb_compose(lc2, w, bas, s1, n, 12);
    assert(lc[q] == comb(bas, comb(w, s1, n), 12));
}

} // verus!
