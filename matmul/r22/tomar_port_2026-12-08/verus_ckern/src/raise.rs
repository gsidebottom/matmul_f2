//! The class raise (stage R2 of PLAN_reduction.md): the bound of a subspace E from the theorem of its IP.
//!
//! An IP for E at R (Tomar's Section 3.1): labels with vectors, one for each nonzero coset of E; rows, each a set
//! of labels with a capacity.  `ip_proved` (ip_entry.rs) says that no solution over the labels has an instance
//! with a completion on the quotient of <3,3,3> by E.  `theorem_raise` turns that into `lb_ok(ts, E, R + 1)`:
//! every decomposition of <3,3,3> modulo E with first factors outside E has more than R terms, when
//! - E is given by its nonzero elements elist, the combinations of the vectors e (`span_list`);
//! - every nonzero vector outside E differs from the vector of a label by an element of E (`labels_cover`);
//! - some slice T(X) with X killing E is nonzero (`slice_nonzero`; so a decomposition has at least one term);
//! - every row i has the bound R - cap_i for the subspace `row_space(ip, e, vecs, elist, i)`: E with the cosets
//!   of the labels of the row (a premise here; stage R3 proves it from RR's table and the other raises).
//!
//! The proof: a decomposition modulo E with r <= R terms is padded to R terms (`lemma_pad`); each first factor
//! gets the label of its coset (`labof`); the counts of the labels form a solution of the IP (lemma cap on every
//! row, through `lemma_lsum_count`); the quotient of the decomposition completes the instance of that solution,
//! once its terms are put in the order of the elements (`lemma_inst_perm`); `ip_proved` says there is no such
//! completion.  `check_raise` tests `span_list`, `labels_cover` and `slice_nonzero` at run time and gives elist;
//! `raise_prove` runs `ip_prove` and `check_raise`.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::quot::*;
use crate::ip_build::*;
use crate::ip_leaf::*;
use crate::ip_entry::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, tx, trow, tcol, lemma_comb_low_bits};
#[cfg(verus_keep_ghost)]
use crate::info::lemma_comb_lt512;
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm3, mm3_row, completion_of, has_completion};
#[cfg(verus_keep_ghost)]
use crate::ip_sym::lemma_completion_perm;

verus! {

// ---------------------------------------------------------------- the structure of the inputs

/// v is a combination of the vectors of e.
pub open spec fn is_comb(e: Seq<u16>, v: u16) -> bool {
    exists|m: u16| v == #[trigger] comb(e, m, e.len() as int)
}

/// elist holds the nonzero elements of the span of e: every entry is a combination of e, and every nonzero
/// combination of e is an entry.
pub open spec fn span_list(e: Seq<u16>, elist: Seq<u16>) -> bool {
    let n = e.len() as int;
    &&& e.len() <= 9
    &&& forall|j: int| 0 <= j < e.len() ==> #[trigger] e[j] < 512
    &&& forall|j: int| 0 <= j < elist.len() ==> 1 <= #[trigger] elist[j] < 512 && is_comb(e, elist[j])
    &&& forall|m: u16| #[trigger] comb(e, m, n) != 0u16 ==> elist.contains(comb(e, m, n))
}

/// The vector of label l.
pub open spec fn lvec(vecs: Seq<u32>, l: int) -> u16 {
    vecs[l] as u16
}

/// Vector m of the coset of label l: its vector plus the combination m of e.
pub open spec fn cosv(e: Seq<u16>, vecs: Seq<u32>, l: int, m: u16) -> u16 {
    lvec(vecs, l) ^ comb(e, m, e.len() as int)
}

/// Every nonzero vector outside E lies in the coset of some label.
pub open spec fn labels_cover(e: Seq<u16>, elist: Seq<u16>, vecs: Seq<u32>, nl: int) -> bool {
    &&& nl <= vecs.len()
    &&& forall|l: int| 0 <= l < nl ==> #[trigger] vecs[l] < 512
    &&& forall|v: u16|
        v < 512 && v != 0 && !elist.contains(v) ==> exists|l: int, m: u16| 0 <= l < nl && v == #[trigger] cosv(e, vecs, l, m)
}

/// Some slice T(X) with X killing E is nonzero.
pub open spec fn slice_nonzero(ts: Seq<u16>, elist: Seq<u16>) -> bool {
    exists|xx: u16, y: int| kills_all(elist, xx) && 0 <= y < 9 && #[trigger] tx(ts, xx, y) != 0u16
}

/// The subspace of row i, as a list: E, then every vector of the coset of every label of the row (the
/// combinations m of e for m below 512; a combination reads only the bits below the length of e).
pub open spec fn row_space(ip: &IpFile, e: Seq<u16>, vecs: Seq<u32>, elist: Seq<u16>, i: int) -> Seq<u16> {
    elist + Seq::new((512 * ip.rows[i].len()) as nat, |j: int| cosv(e, vecs, ip.rows[i][j / 512] as int, (j % 512) as u16))
}

/// v lies in the coset of label l.
pub open spec fn in_coset(e: Seq<u16>, vecs: Seq<u32>, l: int, v: u16) -> bool {
    exists|m: u16| v == #[trigger] cosv(e, vecs, l, m)
}

/// The label of the coset of v: some label whose coset holds v.
pub open spec fn labof(e: Seq<u16>, vecs: Seq<u32>, nl: int, v: u16) -> int {
    choose|l: int| 0 <= l < nl && #[trigger] in_coset(e, vecs, l, v)
}

// ---------------------------------------------------------------- the row spaces

/// A combination of e reads only the nine low bits of the selection.
pub proof fn lemma_comb_low9(e: Seq<u16>, m: u16, n: int)
    requires
        0 <= n <= 9,
    ensures
        comb(e, m, n) == comb(e, m & 511u16, n),
{
    assert forall|l: int| 0 <= l < n implies #[trigger] bit(m, l) == bit(m & 511u16, l) by {
        let tl = l as u16;
        assert(tl < 9 ==> (((m & 511u16) >> tl) & 1u16) == ((m >> tl) & 1u16)) by (bit_vector);
    }
    lemma_comb_low_bits(e, m, m & 511u16, n);
}

pub proof fn lemma_row_space_holds(ip: &IpFile, e: Seq<u16>, vecs: Seq<u32>, elist: Seq<u16>, i: int)
    ensures
        holds_all(row_space(ip, e, vecs, elist, i), elist),
{
    let u = row_space(ip, e, vecs, elist, i);
    assert forall|j: int| 0 <= j < elist.len() implies u.contains(#[trigger] elist[j]) by {
        assert(u[j] == elist[j]);
    }
}

/// The space of row i holds every vector of the coset of each of its labels.
pub proof fn lemma_row_space_has(ip: &IpFile, e: Seq<u16>, vecs: Seq<u32>, elist: Seq<u16>, i: int, t: int, m: u16)
    requires
        e.len() <= 9,
        0 <= t < ip.rows[i].len(),
    ensures
        row_space(ip, e, vecs, elist, i).contains(cosv(e, vecs, ip.rows[i][t] as int, m)),
{
    let u = row_space(ip, e, vecs, elist, i);
    assert((m & 511u16) < 512) by (bit_vector);
    let m2 = m & 511u16;
    let j = elist.len() as int + 512 * t + m2 as int;
    assert((512 * t + m2 as int) / 512 == t && (512 * t + m2 as int) % 512 == m2 as int);
    assert(u[j] == cosv(e, vecs, ip.rows[i][t] as int, m2));
    lemma_comb_low9(e, m, e.len() as int);
}

// ---------------------------------------------------------------- counts

pub proof fn lemma_ccount_or(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
        forall|t: int| 0 <= t < n ==> !(#[trigger] p(t) && q(t)),
    ensures
        ccount(|t: int| p(t) || q(t), n) == ccount(p, n) + ccount(q, n),
    decreases n,
{
    if n > 0 {
        lemma_ccount_or(p, q, n - 1);
    }
}

pub proof fn lemma_ccount_le(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
        forall|t: int| 0 <= t < n && #[trigger] p(t) ==> q(t),
    ensures
        ccount(p, n) <= ccount(q, n),
    decreases n,
{
    if n > 0 {
        lemma_ccount_le(p, q, n - 1);
    }
}

pub proof fn lemma_ccount_true(p: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
        forall|t: int| 0 <= t < n ==> #[trigger] p(t),
    ensures
        ccount(p, n) == n,
    decreases n,
{
    if n > 0 {
        lemma_ccount_true(p, n - 1);
    }
}

pub proof fn lemma_ccount_false(p: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
        forall|t: int| 0 <= t < n ==> !#[trigger] p(t),
    ensures
        ccount(p, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_ccount_false(p, n - 1);
    }
}

/// The number of terms t < rr with the label l.
pub open spec fn lcount(lab: spec_fn(int) -> int, rr: int, l: int) -> nat
    decreases rr,
{
    if rr <= 0 {
        0
    } else {
        lcount(lab, rr - 1, l) + if lab(rr - 1) == l {
            1nat
        } else {
            0nat
        }
    }
}

/// The number of terms t < rr whose label is in ls.
pub open spec fn lincount(lab: spec_fn(int) -> int, rr: int, ls: Seq<int>) -> nat
    decreases rr,
{
    if rr <= 0 {
        0
    } else {
        lincount(lab, rr - 1, ls) + if lin(ls, lab(rr - 1)) {
            1nat
        } else {
            0nat
        }
    }
}

/// A predicate that holds exactly on the terms with the label l counts them.
pub proof fn lemma_lcount_is(lab: spec_fn(int) -> int, rr: int, l: int, p: spec_fn(int) -> bool)
    requires
        0 <= rr,
        forall|t: int| 0 <= t < rr ==> #[trigger] p(t) == (lab(t) == l),
    ensures
        ccount(p, rr) == lcount(lab, rr, l),
    decreases rr,
{
    if rr > 0 {
        lemma_lcount_is(lab, rr - 1, l, p);
    }
}

/// A predicate that holds exactly on the terms whose label is in ls counts them.
pub proof fn lemma_lincount_is(lab: spec_fn(int) -> int, rr: int, ls: Seq<int>, p: spec_fn(int) -> bool)
    requires
        0 <= rr,
        forall|t: int| 0 <= t < rr ==> #[trigger] p(t) == lin(ls, lab(t)),
    ensures
        ccount(p, rr) == lincount(lab, rr, ls),
    decreases rr,
{
    if rr > 0 {
        lemma_lincount_is(lab, rr - 1, ls, p);
    }
}

/// The sum over a list of labels without repeats of the counts of the terms with each label is the number of
/// terms whose label is in the list.
pub proof fn lemma_lsum_count(cnt: Seq<int>, lab: spec_fn(int) -> int, rr: int, ls: Seq<int>, nl: int)
    requires
        0 <= rr,
        forall|l: int| 0 <= l < nl ==> #[trigger] cnt[l] == lcount(lab, rr, l) as int,
        nodup(ls),
        forall|t2: int| 0 <= t2 < ls.len() ==> 0 <= #[trigger] ls[t2] < nl,
    ensures
        lsum(cnt, ls) == lincount(lab, rr, ls),
    decreases ls.len(),
{
    let f = |t: int| lin(ls, lab(t));
    if ls.len() == 0 {
        assert forall|t: int| 0 <= t < rr implies !#[trigger] f(t) by {
        }
        lemma_ccount_false(f, rr);
        lemma_lincount_is(lab, rr, ls, f);
    } else {
        let ls0 = ls.drop_last();
        let l = ls.last();
        assert(nodup(ls0));
        assert(!lin(ls0, l)) by {
            if lin(ls0, l) {
                let t2 = choose|t2: int| 0 <= t2 < ls0.len() && ls0[t2] == l;
                assert(ls[t2] == ls[ls.len() - 1]);
            }
        }
        lemma_lsum_count(cnt, lab, rr, ls0, nl);
        let p = |t: int| lin(ls0, lab(t));
        let q = |t: int| lab(t) == l;
        assert forall|t: int| 0 <= t < rr implies !(#[trigger] p(t) && q(t)) by {
        }
        lemma_ccount_or(p, q, rr);
        let pq = |t: int| p(t) || q(t);
        assert forall|t: int| 0 <= t < rr implies #[trigger] f(t) == pq(t) by {
            if f(t) {
                let t2 = choose|t2: int| 0 <= t2 < ls.len() && ls[t2] == lab(t);
                if t2 < ls.len() - 1 {
                    assert(ls0[t2] == lab(t));
                }
            }
            if pq(t) {
                if p(t) {
                    let t2 = choose|t2: int| 0 <= t2 < ls0.len() && ls0[t2] == lab(t);
                    assert(ls[t2] == lab(t));
                } else {
                    assert(ls[ls.len() - 1] == lab(t));
                }
            }
        }
        lemma_ccount_agree(f, pq, rr);
        assert(0 <= l < nl);
        lemma_lincount_is(lab, rr, ls0, p);
        lemma_lcount_is(lab, rr, l, q);
        lemma_lincount_is(lab, rr, ls, f);
        assert(lsum(cnt, ls) == lsum(cnt, ls0) + cnt[l]);
    }
}

// ---------------------------------------------------------------- the terms in the order of the elements

/// Some u below rr has s(u) = t.
pub open spec fn hit(s: spec_fn(int) -> int, rr: int, t: int) -> bool {
    exists|u: int| 0 <= u < rr && #[trigger] s(u) == t
}

/// kidx is selq.
pub proof fn lemma_kidx_selq(p: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
    ensures
        kidx(p, n) == selq(p, n),
    decreases n,
{
    if n > 0 {
        lemma_kidx_selq(p, n - 1);
    }
}

/// Every x < n with q(x) is in selq(q, n).
pub proof fn lemma_selq_mem(q: spec_fn(int) -> bool, n: int, x: int)
    requires
        0 <= x < n,
        q(x),
    ensures
        exists|u: int| 0 <= u < selq(q, n).len() && #[trigger] selq(q, n)[u] == x,
    decreases n,
{
    let s = selq(q, n);
    if x == n - 1 {
        let s0 = selq(q, n - 1);
        assert(s == s0.push(n - 1));
        assert(s[s0.len() as int] == x);
    } else {
        lemma_selq_mem(q, n - 1, x);
        let s0 = selq(q, n - 1);
        let u = choose|u: int| 0 <= u < s0.len() && #[trigger] s0[u] == x;
        if q(n - 1) {
            assert(s == s0.push(n - 1));
        }
        assert(s[u] == x);
    }
}

/// **The instance of the solution of the counts is a rearrangement of the images of the first factors**: when the
/// terms t < rr have labels lab(t), their images qa[t] are the images of the vectors of their labels, and cnt
/// counts the labels, the instance of the elements of cnt has a completion when qa has one.
pub proof fn lemma_inst_perm(
    ip: &IpFile,
    b: &IpBuilt,
    ival: Seq<u16>,
    fx: Seq<u16>,
    k: int,
    vecs: Seq<u32>,
    lab: spec_fn(int) -> int,
    qa: Seq<u16>,
    rr: int,
    cnt: Seq<int>,
    tq: Seq<u16>,
)
    requires
        build_ok(ip, b),
        rr == ip.r,
        ip.lfeasible(cnt),
        forall|t: int| 0 <= t < rr ==> 0 <= #[trigger] lab(t) < ip.nl,
        forall|l: int| 0 <= l < ip.nl ==> #[trigger] cnt[l] == lcount(lab, rr, l) as int,
        ival.len() == b.md.nx,
        forall|x: int|
            0 <= x < b.md.nx ==> (#[trigger] b.lay.elab[x] as int) < vecs.len() && ival[x] == qval(
                fx,
                k,
                vecs[b.lay.elab[x] as int] as u16,
            ),
        qa.len() == rr,
        forall|t: int| 0 <= t < rr ==> #[trigger] qa[t] == qval(fx, k, vecs[lab(t)] as u16),
        has_completion(tq, qa),
    ensures
        has_completion(tq, inst_of(ival, eseq(&b.md, &b.lay, cnt))),
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx as int;
    let nl = ip.nl as int;
    theorem_lfeasible(ip, b, cnt);
    let es = eseq(md, lay, cnt);
    let q = lay.esel(cnt);
    assert(es == selq(q, nx));
    lemma_selq(q, nx);
    assert(es.len() == rr);
    let inst = inst_of(ival, es);
    // the term of element es[u]: copy off(es[u]) of its label, the term of that rank with that label
    let s = |u: int| selq(|t: int| lab(t) == lay.lab(es[u]), rr)[lay.off(es[u])];
    assert forall|u: int| 0 <= u < rr implies 0 <= #[trigger] s(u) < rr && lab(s(u)) == lay.lab(es[u]) && 0 <= lay.off(
        es[u],
    ) < cnt[lay.lab(es[u])] by {
        let x = es[u];
        assert(0 <= x < nx && q(x));
        let l = lay.lab(x);
        assert(lay.blk(l, x));
        assert(0 <= l < nl);
        let p = |t: int| lab(t) == l;
        lemma_selq(p, rr);
        lemma_lcount_is(lab, rr, l, p);
        assert(selq(p, rr).len() == cnt[l]);
        assert(lay.off(x) < cnt[l]);
    }
    assert forall|u: int| 0 <= u < rr implies #[trigger] inst[u] == qa[s(u)] by {
        let x = es[u];
        assert(inst[u] == ival[x]);
        assert(lab(s(u)) == lay.lab(x));
        assert(qa[s(u)] == qval(fx, k, vecs[lab(s(u))] as u16));
    }
    // one to one
    assert forall|u1: int, u2: int| 0 <= u1 < rr && 0 <= u2 < rr && #[trigger] s(u1) == #[trigger] s(u2) implies u1
        == u2 by {
        let x1 = es[u1];
        let x2 = es[u2];
        let l = lay.lab(x1);
        assert(lay.lab(x2) == l);
        let p = |t: int| lab(t) == l;
        lemma_selq(p, rr);
        lemma_lcount_is(lab, rr, l, p);
        assert(selq(p, rr).len() == cnt[l]);
        assert(lay.off(x1) < cnt[l] && lay.off(x2) < cnt[l]);
        let p1 = |t: int| lab(t) == lay.lab(es[u1]);
        let p2 = |t: int| lab(t) == lay.lab(es[u2]);
        assert forall|t: int| 0 <= t < rr implies #[trigger] p1(t) == p(t) by {
        }
        assert forall|t: int| 0 <= t < rr implies #[trigger] p2(t) == p(t) by {
        }
        lemma_selq_agree(p1, p, rr);
        lemma_selq_agree(p2, p, rr);
        let j1 = lay.off(x1);
        let j2 = lay.off(x2);
        assert(selq(p, rr)[j1] == selq(p, rr)[j2]);
        if j1 < j2 {
            assert(selq(p, rr)[j1] < selq(p, rr)[j2]);
        }
        if j2 < j1 {
            assert(selq(p, rr)[j2] < selq(p, rr)[j1]);
        }
        assert(j1 == j2);
        assert(x1 == x2);
        if u1 < u2 {
            assert(es[u1] < es[u2]);
        }
        if u2 < u1 {
            assert(es[u2] < es[u1]);
        }
    }
    // onto
    assert forall|t: int| 0 <= t < rr implies #[trigger] hit(s, rr, t) by {
        let l = lab(t);
        let p = |t2: int| lab(t2) == l;
        lemma_selq(p, rr);
        lemma_selq_mem(p, rr, t);
        let j = choose|j: int| 0 <= j < selq(p, rr).len() && #[trigger] selq(p, rr)[j] == t;
        lemma_lcount_is(lab, rr, l, p);
        assert(selq(p, rr).len() == cnt[l]);
        lemma_ub(ip, cnt, l, ip.rows.len() as int);
        assert(cnt[l] <= lay.ub[l] as int);
        let x = lay.fst[l] as int + j;
        assert(lay.blk(l, x));
        assert(0 <= x < nx && lay.lab(x) == l);
        assert(lay.off(x) == j);
        assert(q(x));
        lemma_selq_mem(q, nx, x);
        let u = choose|u: int| 0 <= u < es.len() && #[trigger] es[u] == x;
        let p1 = |t2: int| lab(t2) == lay.lab(es[u]);
        assert forall|t2: int| 0 <= t2 < rr implies #[trigger] p1(t2) == p(t2) by {
        }
        lemma_selq_agree(p1, p, rr);
        assert(s(u) == selq(p, rr)[j]);
    }
    let si = |t: int| choose|u: int| 0 <= u < rr && #[trigger] s(u) == t;
    assert forall|t: int| 0 <= t < rr implies 0 <= #[trigger] s(t) < rr && si(s(t)) == t by {
        assert(hit(s, rr, s(t)));
        let u0 = si(s(t));
        assert(0 <= u0 < rr && s(u0) == s(t));
    }
    assert forall|u: int| 0 <= u < rr implies 0 <= #[trigger] si(u) < rr && s(si(u)) == u by {
        assert(hit(s, rr, u));
    }
    lemma_completion_perm(tq, qa, inst, s, si);
}

// ---------------------------------------------------------------- the raise

/// **The raise**: with the theorem of the IP of E, the structure of its inputs, a nonzero slice modulo E and the
/// bounds of its rows, the subspace E has the bound R + 1.
pub proof fn theorem_raise(ts: Seq<u16>, ip: &IpFile, vecs: Seq<u32>, e: Seq<u16>, elist: Seq<u16>)
    requires
        is_mm3(ts),
        ip_proved(ip, vecs, e),
        span_list(e, elist),
        labels_cover(e, elist, vecs, ip.nl as int),
        slice_nonzero(ts, elist),
        forall|i: int|
            0 <= i < ip.rows.len() ==> lb_ok(ts, #[trigger] row_space(ip, e, vecs, elist, i), ip.r as int - ip.caps[i] as int),
    ensures
        lb_ok(ts, elist, ip.r as int + 1),
{
    let n = e.len() as int;
    let nl = ip.nl as int;
    let rr = ip.r as int;
    let (b, fx, k, tq, ival) = choose|b: IpBuilt, fx: Seq<u16>, k: int, tq: Seq<u16>, ival: Seq<u16>| #[trigger]
        ip_proved_with(ip, vecs, e, b, fx, k, tq, ival);
    assert(ip_proved_with(ip, vecs, e, b, fx, k, tq, ival));
    assert(is_quot(ts, fx, k, tq));
    assert forall|i: int| 0 <= i < k implies kills_all(elist, #[trigger] fx[i]) by {
        assert forall|j: int| 0 <= j < elist.len() implies !dot(#[trigger] elist[j], fx[i]) by {
            assert(is_comb(e, elist[j]));
            let m = choose|m: u16| elist[j] == #[trigger] comb(e, m, n);
            assert forall|j2: int| 0 <= j2 < n implies !dot(#[trigger] e[j2], fx[i]) by {
                assert(kills(fx, k, e[j2]));
            }
            lemma_dot_span(e, m, n, fx[i]);
        }
    }
    assert forall|a: Seq<u16>, bb: Seq<u16>, cc: Seq<u16>, r: int|
        #[trigger] decomp_mod(ts, elist, a, bb, cc, r) && avoid(elist, a, r) && nz_pairs(bb, cc, r) implies r >= rr + 1 by {
        if r <= rr {
            if r == 0 {
                let (xx, y) = choose|xx: u16, y: int| kills_all(elist, xx) && 0 <= y < 9 && #[trigger] tx(ts, xx, y) != 0u16;
                assert(tx(ts, xx, y) == tsum(fterm(a, bb, cc, xx, y), 0, 0));
                assert(false);
            } else {
                let out = lemma_pad(ts, elist, a, bb, cc, r, rr);
                let a2 = out.0;
                let b2 = out.1;
                let c2 = out.2;
                lemma_quotient_mod(ts, elist, a2, b2, c2, rr, fx, k, tq);
                let qa = qseq(fx, k, a2);
                assert(completion_of(tq, qa, b2, c2));
                assert(has_completion(tq, qa));
                // the labels of the terms
                let lab = |t: int| labof(e, vecs, nl, a2[t]);
                assert forall|t: int| 0 <= t < rr implies 0 <= #[trigger] lab(t) < nl && in_coset(e, vecs, lab(t), a2[t]) by {
                    assert(1 <= a2[t] < 512 && !elist.contains(a2[t]));
                    assert(exists|l: int, m: u16| 0 <= l < nl && a2[t] == #[trigger] cosv(e, vecs, l, m));
                    let (l1, m1) = choose|l: int, m: u16| 0 <= l < nl && a2[t] == #[trigger] cosv(e, vecs, l, m);
                    assert(in_coset(e, vecs, l1, a2[t]));
                    assert(exists|l: int| 0 <= l < nl && #[trigger] in_coset(e, vecs, l, a2[t]));
                    let l0 = labof(e, vecs, nl, a2[t]);
                    assert(0 <= l0 < nl && in_coset(e, vecs, l0, a2[t]));
                }
                // the images of the first factors are those of the vectors of their labels
                assert forall|t: int| 0 <= t < rr implies #[trigger] qa[t] == qval(fx, k, vecs[lab(t)] as u16) by {
                    let m = choose|m: u16| a2[t] == #[trigger] cosv(e, vecs, lab(t), m);
                    assert forall|j2: int| 0 <= j2 < n implies kills(fx, k, #[trigger] e[j2]) by {
                    }
                    lemma_coset(fx, k, e, m, n, vecs[lab(t)] as u16);
                }
                // the counts of the labels form a solution
                let cnt = Seq::new(nl as nat, |l: int| lcount(lab, rr, l) as int);
                assert forall|l: int| 0 <= l < nl implies #[trigger] cnt[l] == lcount(lab, rr, l) as int by {
                }
                assert forall|i: int| 0 <= i < ip.rows.len() implies lsum(cnt, #[trigger] ip.rlab(i)) <= ip.caps[i] by {
                    let u = row_space(ip, e, vecs, elist, i);
                    let ls = ip.rlab(i);
                    assert(ip.row_ok(i));
                    assert forall|t2: int| 0 <= t2 < ls.len() implies 0 <= #[trigger] ls[t2] < nl by {
                        assert(ls[t2] == ip.rows[i][t2] as int);
                    }
                    lemma_lsum_count(cnt, lab, rr, ls, nl);
                    let f = |t: int| lin(ls, lab(t));
                    lemma_lincount_is(lab, rr, ls, f);
                    let g = |t: int| u.contains(a2[t]);
                    assert forall|t: int| 0 <= t < rr && #[trigger] f(t) implies g(t) by {
                        let m = choose|m: u16| a2[t] == #[trigger] cosv(e, vecs, lab(t), m);
                        let t2 = choose|t2: int| 0 <= t2 < ls.len() && #[trigger] ls[t2] == lab(t);
                        assert(ip.rows[i][t2] as int == lab(t));
                        lemma_row_space_has(ip, e, vecs, elist, i, t2, m);
                    }
                    lemma_ccount_le(f, g, rr);
                    lemma_row_space_holds(ip, e, vecs, elist, i);
                    assert forall|t: int| 0 <= t < rr implies 1 <= #[trigger] a2[t] < 512 by {
                    }
                    lemma_cap(ts, elist, u, a2, b2, c2, rr, rr - ip.caps[i] as int);
                }
                // the sum of the counts is rr
                let all = upto(nl);
                assert(nodup(all));
                assert forall|t2: int| 0 <= t2 < all.len() implies 0 <= #[trigger] all[t2] < nl by {
                }
                lemma_lsum_count(cnt, lab, rr, all, nl);
                let f = |t: int| lin(all, lab(t));
                lemma_lincount_is(lab, rr, all, f);
                assert forall|t: int| 0 <= t < rr implies #[trigger] f(t) by {
                    assert(all[lab(t)] == lab(t));
                }
                lemma_ccount_true(f, rr);
                assert(ip.lfeasible(cnt));
                // the instance of that solution has no completion, but the quotient of the decomposition is one
                let inst = inst_of(ival, eseq(&b.md, &b.lay, cnt));
                assert(!has_completion(tq, inst));
                lemma_inst_perm(ip, &b, ival, fx, k, vecs, lab, qa, rr, cnt, tq);
                assert(false);
            }
        }
    }
}

// ---------------------------------------------------------------- the checks at run time

/// comb(e, m, n) for the n vectors of e, bit by bit.
pub fn comb_exec(e: &Vec<u16>, m: u16) -> (r: u16)
    requires
        e.len() <= 16,
    ensures
        r == comb(e@, m, e.len() as int),
{
    let mut acc: u16 = 0;
    let n = e.len();
    for j in 0..n
        invariant
            n == e.len() <= 16,
            acc == comb(e@, m, j as int),
    {
        let ghost a0 = acc;
        if (m >> (j as u16)) & 1 == 1 {
            acc = acc ^ e[j];
        } else {
            proof {
                assert(a0 ^ 0u16 == a0) by (bit_vector);
            }
        }
    }
    acc
}

/// v is in the list.
pub fn has_elem(list: &Vec<u16>, v: u16) -> (r: bool)
    ensures
        r == list@.contains(v),
{
    for j in 0..list.len()
        invariant
            forall|j2: int| 0 <= j2 < j ==> list@[j2] != v,
    {
        if list[j] == v {
            assert(list@[j as int] == v);
            return true;
        }
    }
    false
}

/// The nonzero combinations of e, each once: `span_list`.  None when e has more than nine vectors or a vector
/// that is not a 9-bit vector.
pub fn span_exec(e: &Vec<u16>) -> (res: Option<Vec<u16>>)
    ensures
        res matches Some(elist) ==> span_list(e@, elist@),
{
    if e.len() > 9 {
        return None;
    }
    for j in 0..e.len()
        invariant
            forall|j2: int| 0 <= j2 < j ==> #[trigger] e@[j2] < 512,
    {
        if e[j] >= 512 {
            return None;
        }
    }
    let n = e.len();
    let mut elist: Vec<u16> = Vec::new();
    let mut m: u16 = 0;
    while m < 512
        invariant
            n == e.len() <= 9,
            forall|j2: int| 0 <= j2 < n ==> #[trigger] e@[j2] < 512,
            forall|j: int| 0 <= j < elist.len() ==> 1 <= #[trigger] elist@[j] < 512 && is_comb(e@, elist@[j]),
            forall|m2: u16| m2 < m && #[trigger] comb(e@, m2, n as int) != 0u16 ==> elist@.contains(comb(e@, m2, n as int)),
        decreases 512 - m,
    {
        let v = comb_exec(e, m);
        if v != 0 && !has_elem(&elist, v) {
            proof {
                lemma_comb_lt512(e@, m, n as int);
            }
            let ghost old_list = elist@;
            elist.push(v);
            proof {
                assert(elist@[old_list.len() as int] == comb(e@, m, n as int));
                assert(is_comb(e@, elist@[old_list.len() as int]));
                assert forall|m2: u16| m2 < m + 1 && #[trigger] comb(e@, m2, n as int) != 0u16 implies elist@.contains(
                    comb(e@, m2, n as int),
                ) by {
                    if m2 < m {
                        let j = choose|j: int| 0 <= j < old_list.len() && old_list[j] == comb(e@, m2, n as int);
                        assert(elist@[j] == comb(e@, m2, n as int));
                    }
                }
            }
        }
        m = m + 1;
    }
    proof {
        assert forall|m2: u16| #[trigger] comb(e@, m2, n as int) != 0u16 implies elist@.contains(comb(e@, m2, n as int)) by {
            lemma_comb_low9(e@, m2, n as int);
            assert((m2 & 511u16) < 512) by (bit_vector);
            assert(comb(e@, m2 & 511u16, n as int) != 0u16);
            assert(elist@.contains(comb(e@, m2 & 511u16, n as int)));
        }
    }
    Some(elist)
}

/// Every nonzero 9-bit vector outside E lies in the coset of a label: `labels_cover`.
pub fn cover_exec(e: &Vec<u16>, elist: &Vec<u16>, vecs: &Vec<u32>, nl: usize) -> (ok: bool)
    requires
        e.len() <= 9,
    ensures
        ok ==> labels_cover(e@, elist@, vecs@, nl as int),
{
    if nl > vecs.len() {
        return false;
    }
    for l in 0..nl
        invariant
            nl <= vecs.len(),
            forall|l2: int| 0 <= l2 < l ==> #[trigger] vecs@[l2] < 512,
    {
        if vecs[l] >= 512 {
            return false;
        }
    }
    let n = e.len();
    let mut cm: Vec<u16> = Vec::new();
    let mut m: u16 = 0;
    while m < 512
        invariant
            n == e.len() <= 9,
            m <= 512,
            cm.len() == m,
            forall|m2: int| 0 <= m2 < m ==> #[trigger] cm@[m2] == comb(e@, m2 as u16, n as int),
        decreases 512 - m,
    {
        cm.push(comb_exec(e, m));
        m = m + 1;
    }
    let mut v: u16 = 1;
    while v < 512
        invariant
            n == e.len() <= 9,
            nl <= vecs.len(),
            cm.len() == 512,
            forall|m2: int| 0 <= m2 < 512 ==> #[trigger] cm@[m2] == comb(e@, m2 as u16, n as int),
            forall|v2: u16|
                1 <= v2 < v && !elist@.contains(v2) ==> exists|l: int, m2: u16| 0 <= l < nl && v2 == #[trigger] cosv(
                    e@,
                    vecs@,
                    l,
                    m2,
                ),
        decreases 512 - v,
    {
        if !has_elem(elist, v) {
            let mut found = false;
            let mut l: usize = 0;
            while l < nl && !found
                invariant
                    n == e.len() <= 9,
                    nl <= vecs.len(),
                    cm.len() == 512,
                    forall|m2: int| 0 <= m2 < 512 ==> #[trigger] cm@[m2] == comb(e@, m2 as u16, n as int),
                    found ==> exists|l2: int, m2: u16| 0 <= l2 < nl && v == #[trigger] cosv(e@, vecs@, l2, m2),
                decreases nl - l,
            {
                let lv = vecs[l] as u16;
                let mut m2: usize = 0;
                while m2 < 512 && !found
                    invariant
                        n == e.len() <= 9,
                        l < nl <= vecs.len(),
                        cm.len() == 512,
                        lv == vecs@[l as int] as u16,
                        forall|m3: int| 0 <= m3 < 512 ==> #[trigger] cm@[m3] == comb(e@, m3 as u16, n as int),
                        found ==> exists|l2: int, m3: u16| 0 <= l2 < nl && v == #[trigger] cosv(e@, vecs@, l2, m3),
                    decreases 512 - m2,
                {
                    if (lv ^ cm[m2]) == v {
                        found = true;
                        proof {
                            assert(v == cosv(e@, vecs@, l as int, m2 as u16));
                        }
                    }
                    m2 = m2 + 1;
                }
                l = l + 1;
            }
            if !found {
                return false;
            }
        }
        v = v + 1;
    }
    true
}

/// The rows of <3,3,3>.
pub fn mm3_rows() -> (ts: Vec<u16>)
    ensures
        is_mm3(ts@),
{
    let mut ts: Vec<u16> = Vec::new();
    for i in 0..81usize
        invariant
            ts.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] ts@[j] == mm3_row(j / 9, j % 9),
    {
        let x = i / 9;
        let y = i % 9;
        let v: u16 = if x % 3 == y / 3 {
            1u16 << ((3 * (y % 3) + x / 3) as u16)
        } else {
            0u16
        };
        ts.push(v);
    }
    proof {
        assert forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 9 implies #[trigger] trow(ts@, x, y) == mm3_row(x, y) by {
            assert((9 * x + y) / 9 == x && (9 * x + y) % 9 == y);
        }
    }
    ts
}

/// Two targets that are both <3,3,3> are equal.
pub proof fn lemma_mm3_unique(ts1: Seq<u16>, ts2: Seq<u16>)
    requires
        is_mm3(ts1),
        is_mm3(ts2),
    ensures
        ts1 == ts2,
{
    assert forall|j: int| 0 <= j < 81 implies ts1[j] == ts2[j] by {
        let x = j / 9;
        let y = j % 9;
        assert(trow(ts1, x, y) == mm3_row(x, y));
        assert(trow(ts2, x, y) == mm3_row(x, y));
    }
    assert(ts1 =~= ts2);
}

/// Row y of T(X), computed.
pub fn tx_exec(ts: &Vec<u16>, xx: u16, y: usize) -> (r: u16)
    requires
        ts.len() == 81,
        y < 9,
    ensures
        r == tx(ts@, xx, y as int),
{
    let mut acc: u16 = 0;
    for x in 0..9usize
        invariant
            ts.len() == 81,
            y < 9,
            acc == comb(tcol(ts@, y as int), xx, x as int),
    {
        let ghost a0 = acc;
        if (xx >> (x as u16)) & 1 == 1 {
            acc = acc ^ ts[9 * x + y];
            proof {
                assert(tcol(ts@, y as int)[x as int] == ts@[9 * x + y]);
            }
        } else {
            proof {
                assert(a0 ^ 0u16 == a0) by (bit_vector);
            }
        }
    }
    acc
}

/// A functional that kills e and has a nonzero slice of <3,3,3>: `slice_nonzero` for E, on every target that is
/// <3,3,3>.
#[verifier::loop_isolation(false)]
pub fn nonzero_exec(e: &Vec<u16>, elist: &Vec<u16>) -> (ok: bool)
    requires
        span_list(e@, elist@),
    ensures
        ok ==> forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> slice_nonzero(ts, elist@),
{
    let ts = mm3_rows();
    let n = e.len();
    let mut xx: u16 = 1;
    while xx < 512
        invariant
            ts.len() == 81,
            is_mm3(ts@),
            n == e.len() <= 9,
        decreases 512 - xx,
    {
        let mut kl = true;
        for j in 0..n
            invariant
                n == e.len(),
                kl ==> forall|j2: int| 0 <= j2 < j ==> !dot(#[trigger] e@[j2], xx),
        {
            if crate::search::dot_exec(e[j], xx) {
                kl = false;
            }
        }
        if kl {
            for y in 0..9usize
                invariant
                    ts.len() == 81,
                    is_mm3(ts@),
                    n == e.len() <= 9,
                    forall|j2: int| 0 <= j2 < n ==> !dot(#[trigger] e@[j2], xx),
            {
                if tx_exec(&ts, xx, y) != 0 {
                    proof {
                        assert forall|j: int| 0 <= j < elist.len() implies !dot(#[trigger] elist@[j], xx) by {
                            assert(is_comb(e@, elist@[j]));
                            let m = choose|m: u16| elist@[j] == #[trigger] comb(e@, m, n as int);
                            lemma_dot_span(e@, m, n as int, xx);
                        }
                        assert(kills_all(elist@, xx));
                        assert(slice_nonzero(ts@, elist@));
                        assert forall|ts2: Seq<u16>| #[trigger] is_mm3(ts2) implies slice_nonzero(ts2, elist@) by {
                            lemma_mm3_unique(ts@, ts2);
                        }
                    }
                    return true;
                }
            }
        }
        xx = xx + 1;
    }
    false
}

/// The three checks of the inputs of a raise; the elements of E when all pass.
pub fn check_raise(vecs: &Vec<u32>, e: &Vec<u16>, nl: usize) -> (res: Option<Vec<u16>>)
    ensures
        res matches Some(elist) ==> {
            &&& span_list(e@, elist@)
            &&& labels_cover(e@, elist@, vecs@, nl as int)
            &&& forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> slice_nonzero(ts, elist@)
        },
{
    let elist = match span_exec(e) {
        Some(l) => l,
        None => {
            return None;
        },
    };
    if !cover_exec(e, &elist, vecs, nl) {
        return None;
    }
    if !nonzero_exec(e, &elist) {
        return None;
    }
    Some(elist)
}

/// **The raise through the entry point.**  Runs `ip_prove` and the checks.  Returns the elements of E when the
/// theorem of the IP holds and the checks pass; then, on the target <3,3,3>, the bounds R - cap of the rows' spaces
/// give the bound R + 1 of E.
pub fn raise_prove(
    ip: &IpFile,
    order: &Vec<usize>,
    vecs: &Vec<u32>,
    e: &Vec<u16>,
    maxnodes: u64,
    wits: &Vec<Option<GroupWit>>,
    split: usize,
    heavy: &Vec<bool>,
    split2: usize,
    nt: usize,
    round_robin: bool,
    hardmax: u64,
) -> (res: (Option<Vec<u16>>, IpReport))
    ensures
        res.0 matches Some(elist) ==> forall|ts: Seq<u16>|
            #[trigger] is_mm3(ts) && (forall|i: int|
                0 <= i < ip.rows.len() ==> lb_ok(ts, #[trigger] row_space(ip, e@, vecs@, elist@, i), ip.r as int - ip.caps[i] as int))
                ==> lb_ok(ts, elist@, ip.r as int + 1),
{
    let (ok, rep) = ip_prove(ip, order, vecs, e, maxnodes, wits, split, heavy, split2, nt, round_robin, hardmax);
    if !ok {
        return (None, rep);
    }
    match check_raise(vecs, e, ip.nl) {
        Some(elist) => {
            proof {
                assert forall|ts: Seq<u16>|
                    #[trigger] is_mm3(ts) && (forall|i: int|
                        0 <= i < ip.rows.len() ==> lb_ok(ts, #[trigger] row_space(ip, e@, vecs@, elist@, i), ip.r as int - ip.caps[i] as int))
                        implies lb_ok(ts, elist@, ip.r as int + 1) by {
                    theorem_raise(ts, ip, vecs@, e@, elist@);
                }
            }
            (Some(elist), rep)
        },
        None => (None, rep),
    }
}

} // verus!
