//! The soundness of ckern's candidate filters (full ckern, stage 3): for a
//! decomposition that completes the assigned terms, the pair (b_l, c_l) of
//! an unassigned term l passes every filter of every functional X that a_l
//! reaches.

use vstd::prelude::*;
use crate::bits::*;
use crate::linalg::*;
use crate::dim::*;
use crate::kterm::*;
use crate::rules::*;
use crate::info::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn};
#[cfg(verus_keep_ghost)]
use crate::tight::lemma_tight_row;
#[cfg(verus_keep_ghost)]
use crate::rank2::lemma_rank_theorem;

verus! {

/// The values of a sequence, and bit y of its entries, as functions of the term.
pub open spec fn vals(s: Seq<u16>) -> spec_fn(int) -> u16 {
    |t: int| s[t]
}

pub open spec fn bbit(s: Seq<u16>, y: int) -> spec_fn(int) -> bool {
    |t: int| bit(s[t], y)
}

/// The residual store of X: rows res, columns rest, equal to the residual of the assigned terms.
pub open spec fn resid_ok(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, asg: u32, xx: u16, r: int, res: Seq<u16>,
    rest: Seq<u16>) -> bool {
    &&& transposed(res, rest)
    &&& forall|y: int| 0 <= y < 9 ==> #[trigger] res[y] == resid32(ts, a, b, c, asg, xx, y, r)
    &&& forall|j: int| 0 <= j < 9 ==> #[trigger] res[j] < 512
    &&& forall|j: int| 0 <= j < 9 ==> #[trigger] rest[j] < 512
}

/// The hyperplane table: hyp0[k] holds the v with v . k = 0.
pub open spec fn hyp0_ok(hyp0: Seq<M512>) -> bool {
    &&& hyp0.len() == 512
    &&& forall|k: int, v: int| 0 <= k < 512 && 0 <= v < 512 ==> #[trigger] mbit(hyp0[k], v) == !dotn(v as u16, k as u16, 9)
}

/// The masks of X as masks_of gives them.
pub open spec fn masks_ok(inf: Info, colm: M512, rowm: M512) -> bool {
    &&& forall|v: int| 0 <= v < 512 ==> (mbit(colm, v) <==> forall|i: int| 0 <= i < inf.nlk ==> !dotn(
        v as u16,
        #[trigger] inf.lker[i],
        9,
    ))
    &&& forall|v: int| 0 <= v < 512 ==> (mbit(rowm, v) <==> forall|i: int| 0 <= i < inf.nrk ==> !dotn(
        v as u16,
        #[trigger] inf.rker[i],
        9,
    ))
}

/// A combination of the rows lies in the row mask; a combination of the columns in the column mask.
proof fn lemma_in_masks(inf: Info, res: Seq<u16>, rest: Seq<u16>, colm: M512, rowm: M512, w: u16)
    requires
        info_ok(inf, res, rest),
        transposed(res, rest),
        masks_ok(inf, colm, rowm),
        forall|j: int| 0 <= j < 9 ==> #[trigger] res[j] < 512,
        forall|j: int| 0 <= j < 9 ==> #[trigger] rest[j] < 512,
    ensures
        mbit(colm, comb(rest, w, 9) as int),
        mbit(rowm, comb(res, w, 9) as int),
{
    lemma_masks_sound(inf, res, rest, w);
    lemma_comb_lt512(rest, w, 9);
    lemma_comb_lt512(res, w, 9);
}

/// A vector in the span of the echelon family of the rows (a witness) is a combination of the rows.
proof fn lemma_span_to_comb(rows: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, rk: nat, v: u16) -> (w: u16)
    requires
        rank_witness(rows, bas, gk, gr, rk),
        in_span(bas, 9, v),
    ensures
        v == comb(rows, w, 9),
{
    let s = choose|s: u16| v == comb(bas, s, 9);
    lemma_comb_compose(bas, gk, rows, s, 9, 9);
    comb(gk, s, 9)
}

/// The compressed setting of X for a decomposition (b2, c2): lists, masks, and the rows and columns as their
/// combinations.
pub proof fn lemma_setting(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, asg: u32, b2: Seq<u16>, c2: Seq<u16>,
    r: int, xx: u16, res: Seq<u16>, rest: Seq<u16>)
    requires
        0 <= r <= 32,
        r <= a.len(),
        r <= b.len(),
        r <= c.len(),
        completes32(b, c, asg, b2, c2, r),
        is_decomp32(ts, a, b2, c2, r),
        resid_ok(ts, a, b, c, asg, xx, r, res, rest),
        ccount(reaches(a, asg, xx), r) <= 15,
    ensures
        ({
            let p = reaches(a, asg, xx);
            let u = ccount(p, r) as int;
            let lc = clist(p, vals(c2), r);
            let lb = clist(p, vals(b2), r);
            let mr = Seq::new(9, |y: int| cmask(p, bbit(b2, y), r));
            let mc = Seq::new(9, |z: int| cmask(p, bbit(c2, z), r));
            &&& lc.len() == u
            &&& lb.len() == u
            &&& forall|q: int| 0 <= q < u ==> #[trigger] lb[q] < 512
            &&& forall|y: int| 0 <= y < 9 ==> #[trigger] res[y] == comb(lc, mr[y], u)
            &&& forall|z: int| 0 <= z < 9 ==> #[trigger] rest[z] == comb(lb, mc[z], u)
            &&& forall|y: int| 0 <= y < 9 ==> below(#[trigger] mr[y], u)
            &&& forall|z: int| 0 <= z < 9 ==> below(#[trigger] mc[z], u)
            &&& forall|y: int, q: int| 0 <= y < 9 && 0 <= q < u ==> #[trigger] bit(mr[y], q) == bit(lb[q], y)
            &&& forall|z: int, q: int| 0 <= z < 9 && 0 <= q < u ==> #[trigger] bit(mc[z], q) == bit(lc[q], z)
        }),
{
    let p = reaches(a, asg, xx);
    let u = ccount(p, r) as int;
    let cv = vals(c2);
    let bv = vals(b2);
    let lc = clist(p, cv, r);
    let lb = clist(p, bv, r);
    let mr = Seq::new(9, |y: int| cmask(p, bbit(b2, y), r));
    let mc = Seq::new(9, |z: int| cmask(p, bbit(c2, z), r));
    lemma_clist_len(p, cv, r);
    lemma_clist_len(p, bv, r);
    lemma_clist_lt512(p, bv, r);
    assert forall|y: int| 0 <= y < 9 implies #[trigger] res[y] == comb(lc, mr[y], u) by {
        lemma_resid32_rest(ts, a, b, c, asg, b2, c2, r, xx, y);
        let bb = bbit(b2, y);
        lemma_compress(p, bb, cv, r);
        let f1 = aterm(a, b2, c2, asg, false, xx, y);
        let f2 = |t: int| if p(t) && bb(t) { cv(t) } else { 0u16 };
        assert forall|t: int| 0 <= t < r implies #[trigger] f1(t) == f2(t) by {
        }
        lemma_tsum_agree(f1, f2, 0, r);
    }
    assert forall|y: int| 0 <= y < 9 implies below(#[trigger] mr[y], u) by {
        lemma_cmask_below(p, bbit(b2, y), r);
    }
    assert forall|z: int| 0 <= z < 9 implies below(#[trigger] mc[z], u) by {
        lemma_cmask_below(p, bbit(c2, z), r);
    }
    assert forall|y: int, q: int| 0 <= y < 9 && 0 <= q < u implies #[trigger] bit(mr[y], q) == bit(lb[q], y) by {
        lemma_cmask_bits(p, bv, bbit(b2, y), y, r, q);
    }
    assert forall|z: int, q: int| 0 <= z < 9 && 0 <= q < u implies #[trigger] bit(mc[z], q) == bit(lc[q], z) by {
        lemma_cmask_bits(p, cv, bbit(c2, z), z, r, q);
    }
    lemma_cols_from_rows(res, rest, lb, lc, mr, mc, u);
}

/// The filters of a tight functional: rank of the rows = u.
pub proof fn lemma_filter_tight(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, asg: u32, b2: Seq<u16>, c2:
    Seq<u16>, r: int, xx: u16, res: Seq<u16>, rest: Seq<u16>, inf: Info, colm: M512, rowm: M512, bas: Seq<u16>, gk:
    Seq<u16>, gr: Seq<u16>, l: int)
    requires
        0 <= r <= 32,
        r <= a.len(),
        r <= b.len(),
        r <= c.len(),
        completes32(b, c, asg, b2, c2, r),
        is_decomp32(ts, a, b2, c2, r),
        resid_ok(ts, a, b, c, asg, xx, r, res, rest),
        info_ok(inf, res, rest),
        masks_ok(inf, colm, rowm),
        rank_witness(res, bas, gk, gr, ccount(reaches(a, asg, xx), r)),
        0 <= l < r,
        reaches(a, asg, xx)(l),
    ensures
        mbit(colm, b2[l] as int),
        mbit(rowm, c2[l] as int),
        in_span(inf.cb@, inf.ncb as int, b2[l]),
        in_span(inf.rb@, inf.nrb as int, c2[l]),
        forall|x: u16| comb(rest, x, 9) == b2[l] ==> #[trigger] dotn(c2[l], x, 9),
        forall|y: u16| comb(res, y, 9) == c2[l] ==> #[trigger] dotn(b2[l], y, 9),
{
    let p = reaches(a, asg, xx);
    let u = ccount(p, r) as int;
    lemma_count_nz_bound(bas, 9);
    lemma_setting(ts, a, b, c, asg, b2, c2, r, xx, res, rest);
    let cv = vals(c2);
    let bv = vals(b2);
    let lc = clist(p, cv, r);
    let lb = clist(p, bv, r);
    let mr = Seq::new(9, |y: int| cmask(p, bbit(b2, y), r));
    let mc = Seq::new(9, |z: int| cmask(p, bbit(c2, z), r));
    lemma_clist_pos(p, cv, r, l);
    lemma_clist_pos(p, bv, r, l);
    let pos = ccount(p, l) as int;
    // the column rank is u too
    let (cbas, cgk, cgr) = choose|cbas: Seq<u16>, cgk: Seq<u16>, cgr: Seq<u16>| #[trigger] rank_witness(rest, cbas, cgk,
        cgr, inf.rk as nat);
    lemma_rank_theorem(res, rest, bas, gk, gr, u as nat, cbas, cgk, cgr, inf.rk as nat);
    // c_l in the row space, b_l in the column space
    lemma_tight_row(res, lc, u, mr, bas, gk, gr, pos);
    let wc = lemma_span_to_comb(res, bas, gk, gr, u as nat, c2[l]);
    lemma_tight_row(rest, lb, u, mc, cbas, cgk, cgr, pos);
    let wb = lemma_span_to_comb(rest, cbas, cgk, cgr, u as nat, b2[l]);
    lemma_in_masks(inf, res, rest, colm, rowm, wb);
    lemma_in_masks(inf, res, rest, colm, rowm, wc);
    assert(in_span(inf.cb@, inf.ncb as int, comb(rest, wb, 9)));
    assert(in_span(inf.rb@, inf.nrb as int, comb(res, wc, 9)));
    // the dot rules, from the independence of both lists
    assert forall|sel: u16| #[trigger] comb(lb, sel, u) == 0u16 implies forall|t: int| 0 <= t < u ==> !#[trigger] bit(
        sel,
        t,
    ) by {
        lemma_indep_tight(rest, lb, u, mc, cbas, cgk, cgr, sel);
    }
    assert forall|sel: u16| #[trigger] comb(lc, sel, u) == 0u16 implies forall|t: int| 0 <= t < u ==> !#[trigger] bit(
        sel,
        t,
    ) by {
        lemma_indep_tight(res, lc, u, mr, bas, gk, gr, sel);
    }
    assert forall|x: u16| comb(rest, x, 9) == b2[l] implies #[trigger] dotn(c2[l], x, 9) by {
        lemma_dot_rule(rest, lb, lc, u, mc, x, pos);
    }
    assert forall|y: u16| comb(res, y, 9) == c2[l] implies #[trigger] dotn(b2[l], y, 9) by {
        lemma_dot_rule(res, lc, lb, u, mr, y, pos);
    }
}

/// The filters of a slack-1 functional: rank of the rows = u - 1.
pub proof fn lemma_filter_slack(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, asg: u32, b2: Seq<u16>, c2:
    Seq<u16>, r: int, xx: u16, res: Seq<u16>, rest: Seq<u16>, inf: Info, colm: M512, rowm: M512, bas: Seq<u16>, gk:
    Seq<u16>, gr: Seq<u16>, l: int)
    requires
        0 <= r <= 32,
        r <= a.len(),
        r <= b.len(),
        r <= c.len(),
        completes32(b, c, asg, b2, c2, r),
        is_decomp32(ts, a, b2, c2, r),
        resid_ok(ts, a, b, c, asg, xx, r, res, rest),
        info_ok(inf, res, rest),
        masks_ok(inf, colm, rowm),
        rank_witness(res, bas, gk, gr, (ccount(reaches(a, asg, xx), r) - 1) as nat),
        ccount(reaches(a, asg, xx), r) >= 1,
        0 <= l < r,
        reaches(a, asg, xx)(l),
    ensures
        !mbit(colm, b2[l] as int) ==> mbit(rowm, c2[l] as int),
        !mbit(rowm, c2[l] as int) ==> mbit(colm, b2[l] as int),
{
    let p = reaches(a, asg, xx);
    let u = ccount(p, r) as int;
    lemma_count_nz_bound(bas, 9);
    lemma_setting(ts, a, b, c, asg, b2, c2, r, xx, res, rest);
    let cv = vals(c2);
    let bv = vals(b2);
    let lc = clist(p, cv, r);
    let lb = clist(p, bv, r);
    let mr = Seq::new(9, |y: int| cmask(p, bbit(b2, y), r));
    let mc = Seq::new(9, |z: int| cmask(p, bbit(c2, z), r));
    lemma_clist_pos(p, cv, r, l);
    lemma_clist_pos(p, bv, r, l);
    let pos = ccount(p, l) as int;
    let (cbas, cgk, cgr) = choose|cbas: Seq<u16>, cgk: Seq<u16>, cgr: Seq<u16>| #[trigger] rank_witness(rest, cbas, cgk,
        cgr, inf.rk as nat);
    lemma_rank_theorem(res, rest, bas, gk, gr, (u - 1) as nat, cbas, cgk, cgr, inf.rk as nat);
    assert(b2[l] < 512 && c2[l] < 512);
    if !mbit(colm, b2[l] as int) {
        let i = choose|i: int| 0 <= i < inf.nlk && #[trigger] dotn(b2[l], inf.lker[i], 9);
        let k = inf.lker[i];
        lemma_slack_rule(res, lb, lc, u, mr, bas, gk, gr, k, pos);
        let wc = lemma_span_to_comb(res, bas, gk, gr, (u - 1) as nat, c2[l]);
        lemma_in_masks(inf, res, rest, colm, rowm, wc);
    }
    if !mbit(rowm, c2[l] as int) {
        let i = choose|i: int| 0 <= i < inf.nrk && #[trigger] dotn(c2[l], inf.rker[i], 9);
        let k = inf.rker[i];
        lemma_slack_rule(rest, lc, lb, u, mc, cbas, cgk, cgr, k, pos);
        let wb = lemma_span_to_comb(rest, cbas, cgk, cgr, (u - 1) as nat, b2[l]);
        lemma_in_masks(inf, res, rest, colm, rowm, wb);
    }
}

} // verus!
