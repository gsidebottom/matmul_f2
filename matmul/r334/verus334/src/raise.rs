//! The raise of a subspace by its IP (2026-12-25; from raise.rs of the <3,3,3> crate, with the rows of the IP as
//! semantic rows and with the premise of the rule for equal first factors).
//!
//! E is a subspace of the first factors with the basis e, and the IP of E at the size R has a label for every
//! coset of E outside E (a vector `vecs[l]` of the coset), a row for every subspace W above E that it knows a
//! bound of (the labels of the cosets in W, with a capacity of at least R minus that bound), and a group of
//! permutations of the labels.  `ip_prove` (ip_entry.rs) proves `ip_proved`: every group element is a symmetry of
//! the quotient of <3,3,4> by E that acts on the values of the elements as on the elements, and the instance of
//! every canonical solution has no completion on that quotient, under the premise of the rule for equal first
//! factors when the rule is on.
//!
//! **`theorem_raise`**: with `ip_proved`, the bound R of E itself and the bound R - cap of the space of every row,
//! the subspace E has the bound R + 1.  The steps:
//!
//! 1. the bound R of E gives the premise of the rule (`lemma_short_free`, qmap.rs), so every canonical solution
//!    is refuted without a premise;
//! 2. the rows are semantic (`lemma_sem_rows`): the instance of a count vector is a decomposition of the quotient,
//!    which is a decomposition modulo E with the vectors of the labels as first factors (`lemma_unquotient`), and
//!    the bound of the space of a row limits the first factors in that space (`lemma_cap`, quot.rs);
//! 3. so no solution of the IP has an instance with a completion (`theorem_ip_sel`, ip_sem.rs);
//! 4. a decomposition modulo E with at most R terms has R terms by the bound of E; the counts of the labels of
//!    its first factors are a solution of the IP, whose instance is a rearrangement of the images of the first
//!    factors (`lemma_inst_perm`), and the quotient of the decomposition completes it: a contradiction.
//!
//! The run checks the structure of the inputs: the elements of E (`span_exec`, qmap.rs) and that the cosets of the
//! labels cover everything outside E (`cover_exec`).  The <3,3,3> crate also needed a nonzero slice modulo E, to
//! pad a decomposition with fewer terms; here the bound R of E takes that place.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::quot::*;
use crate::quo::*;
use crate::qmap::*;
use crate::ip_bits::*;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_build::*;
use crate::ip_inst::*;
use crate::ip_orbit::*;
use crate::ip_sem::*;
use crate::ip_entry::*;
#[cfg(verus_keep_ghost)]
use crate::kleaf::leaf_claim;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, tx, trow, tcol, lemma_comb_low_bits};
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm334, completion_of, has_completion};
#[cfg(verus_keep_ghost)]
use crate::ip_sym::lemma_completion_perm;
#[cfg(verus_keep_ghost)]
use crate::gauge::short_free;

verus! {

// ---------------------------------------------------------------- the structure of the inputs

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
        crate::quot::lemma_ccount_agree(f, pq, rr);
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

/// **The terms in the order of the elements of the solution of their labels**: when the terms t < rr have the labels
/// lab(t) and cnt counts the labels, a permutation s of [0, rr) with the inverse si gives each element u of the
/// solution of cnt the term s(u), which has the label of the element.
pub proof fn lemma_inst_sigma(ip: &IpFile, b: &IpBuilt, lab: spec_fn(int) -> int, rr: int, cnt: Seq<int>) -> (out: (
    spec_fn(int) -> int,
    spec_fn(int) -> int,
))
    requires
        build_ok(ip, b),
        rr == ip.r,
        ip.lfeasible(cnt),
        forall|t: int| 0 <= t < rr ==> 0 <= #[trigger] lab(t) < ip.nl,
        forall|l: int| 0 <= l < ip.nl ==> #[trigger] cnt[l] == lcount(lab, rr, l) as int,
    ensures
        eseq(&b.md, &b.lay, cnt).len() == rr,
        b.md.feasible(eseq(&b.md, &b.lay, cnt)),
        forall|u: int|
            0 <= u < rr ==> 0 <= #[trigger] (out.0)(u) < rr && lab((out.0)(u)) == b.lay.lab(eseq(&b.md, &b.lay, cnt)[u]) && (out.1)(
                (out.0)(u),
            ) == u,
        forall|t: int| 0 <= t < rr ==> 0 <= #[trigger] (out.1)(t) < rr && (out.0)((out.1)(t)) == t,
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
    (s, si)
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
    let (s, si) = lemma_inst_sigma(ip, b, lab, rr, cnt);
    let es = eseq(&b.md, &b.lay, cnt);
    let inst = inst_of(ival, es);
    assert forall|u: int| 0 <= u < rr implies #[trigger] inst[u] == qa[s(u)] by {
        let x = es[u];
        assert(b.md.elems_ok(es));
        assert(0 <= x < b.md.nx);
        assert(inst[u] == ival[x]);
        assert(lab(s(u)) == b.lay.lab(x));
        assert(qa[s(u)] == qval(fx, k, vecs[lab(s(u))] as u16));
    }
    lemma_completion_perm(tq, qa, inst, s, si);
}

// ---------------------------------------------------------------- lists with the same entries

/// A list holds its own entries.
pub proof fn lemma_holds_refl(s: Seq<u16>)
    ensures
        holds_all(s, s),
{
    assert forall|j: int| 0 <= j < s.len() implies s.contains(#[trigger] s[j]) by {
    }
}

/// Two lists with the same entries have the same bounds.
pub proof fn lemma_lb_same(ts: Seq<u16>, s1: Seq<u16>, s2: Seq<u16>, l: int)
    requires
        lb_ok(ts, s1, l),
        holds_all(s1, s2),
        holds_all(s2, s1),
    ensures
        lb_ok(ts, s2, l),
{
    assert forall|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int|
        #[trigger] decomp_mod(ts, s2, a, b, c, r) && avoid(s2, a, r) && nz_pairs(b, c, r) implies r >= l by {
        lemma_mod_holds(ts, s2, s1, a, b, c, r);
        lemma_avoid_holds(s2, s1, a, r);
        assert(decomp_mod(ts, s1, a, b, c, r) && avoid(s1, a, r) && nz_pairs(b, c, r));
    }
}

/// Two lists of the nonzero elements of one span hold each other.
pub proof fn lemma_span_same(e: Seq<u16>, l1: Seq<u16>, l2: Seq<u16>)
    requires
        span_list(e, l1),
        span_list(e, l2),
    ensures
        holds_all(l1, l2),
        holds_all(l2, l1),
{
    let n = e.len() as int;
    assert forall|j: int| 0 <= j < l2.len() implies l1.contains(#[trigger] l2[j]) by {
        assert(is_comb(e, l2[j]));
        let m = choose|m: u16| l2[j] == #[trigger] comb(e, m, n);
        assert(comb(e, m, n) != 0u16);
    }
    assert forall|j: int| 0 <= j < l1.len() implies l2.contains(#[trigger] l1[j]) by {
        assert(is_comb(e, l1[j]));
        let m = choose|m: u16| l1[j] == #[trigger] comb(e, m, n);
        assert(comb(e, m, n) != 0u16);
    }
}

/// A map that sends the nonzero elements of the span of e to zero sends the vectors of e to zero.
pub proof fn lemma_basis_killed(e: Seq<u16>, s: Seq<u16>, fx: Seq<u16>, k: int)
    requires
        span_list(e, s),
        0 <= k <= 9,
        fx.len() == 9,
        forall|j: int| 0 <= j < s.len() ==> kills(fx, k, #[trigger] s[j]),
    ensures
        forall|j: int| 0 <= j < e.len() ==> kills(fx, k, #[trigger] e[j]),
{
    let n = e.len() as int;
    assert forall|j: int| 0 <= j < e.len() implies kills(fx, k, #[trigger] e[j]) by {
        if e[j] == 0u16 {
            assert forall|i: int| 0 <= i < k implies !#[trigger] dot(e[j], fx[i]) by {
                lemma_dotn_zero(fx[i], 9);
            }
        } else {
            lemma_comb_single(e, j, n);
            let m = 1u16 << (j as u16);
            assert(comb(e, m, n) != 0u16);
            assert(s.contains(comb(e, m, n)));
            let j2 = choose|j2: int| 0 <= j2 < s.len() && s[j2] == comb(e, m, n);
            assert(kills(fx, k, s[j2]));
        }
    }
}

/// The zero vector has the image 0.
pub proof fn lemma_qval_of_zero(fx: Seq<u16>, k: int)
    requires
        0 <= k <= 9,
    ensures
        qval(fx, k, 0u16) == 0u16,
{
    assert forall|i: int| 0 <= i < k implies !#[trigger] dot(0u16, fx[i]) by {
        lemma_dotn_zero(fx[i], 9);
    }
    lemma_kills_qval0(fx, k, 0u16);
}

/// The first factors cut to the r terms keep a decomposition modulo s.
pub proof fn lemma_mod_cut_a(ts: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        decomp_mod(ts, s, a, b, c, r),
    ensures
        decomp_mod(ts, s, a.subrange(0, r), b, c, r),
{
    let a2 = a.subrange(0, r);
    assert forall|xx: u16, y: int| kills_all(s, xx) && 0 <= y < 12 implies #[trigger] tx(ts, xx, y) == tsum(
        fterm(a2, b, c, xx, y),
        0,
        r,
    ) by {
        let f = fterm(a, b, c, xx, y);
        let f2 = fterm(a2, b, c, xx, y);
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == f2(t) by {
        }
        lemma_tsum_agree(f, f2, 0, r);
    }
}

// ---------------------------------------------------------------- the rows are semantic

/// p on the terms of s, by their places.
pub open spec fn idxp(s: Seq<int>, p: spec_fn(int) -> bool) -> spec_fn(int) -> bool {
    |t: int| p(s[t])
}

/// The terms of s with p, counted by their places.
pub proof fn lemma_scount_idx(s: Seq<int>, p: spec_fn(int) -> bool)
    ensures
        scount(s, p) == ccount(idxp(s, p), s.len() as int),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        lemma_scount_idx(d, p);
        let f = idxp(s, p);
        let fd = idxp(d, p);
        assert forall|t: int| 0 <= t < d.len() implies #[trigger] f(t) == fd(t) by {
            assert(d[t] == s[t]);
        }
        crate::quot::lemma_ccount_agree(f, fd, d.len() as int);
        assert(f(s.len() - 1) == p(s.last()));
    }
}

/// **The rows of the IP of E are semantic** (`sem_ok` of ip_sem.rs, with no selected row): a count vector with the
/// shape of a solution whose instance has a completion on the quotient target keeps every row, when the space of
/// every row has the bound R minus its capacity.
pub proof fn lemma_sem_rows(ts: Seq<u16>, ip: &IpFile, b: &IpBuilt, vecs: Seq<u32>, e: Seq<u16>, elist: Seq<u16>, qm: &QMap, tq: Seq<u16>, ival: Seq<u16>)
    requires
        ts.len() == 108,
        build_ok(ip, b),
        qm.ok(e),
        is_quot(ts, qm.fx@, qm.k as int, tq),
        ival.len() == b.md.nx,
        forall|x: int|
            0 <= x < b.md.nx ==> (#[trigger] b.lay.elab[x] as int) < vecs.len() && vecs[b.lay.elab[x] as int] < 512,
        forall|x: int|
            0 <= x < b.md.nx ==> #[trigger] ival[x] == qval(qm.fx@, qm.k as int, vecs[b.lay.elab[x] as int] as u16) && ival[x] != 0,
        span_list(e, elist),
        forall|i: int|
            0 <= i < ip.rows.len() ==> lb_ok(ts, #[trigger] row_space(ip, e, vecs, elist, i), ip.r as int - ip.caps[i] as int),
    ensures
        sem_ok(ip, b, tq, ival, Seq::<usize>::empty()),
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx as int;
    let nl = ip.nl as int;
    let rr = ip.r as int;
    let fx = qm.fx@;
    let k = qm.k as int;
    let s = qm.elist@;
    let sel = Seq::<usize>::empty();
    lemma_span_same(e, elist, s);
    assert forall|c: Seq<int>| #[trigger] lpre(ip, &b.lay, sel, c) && has_completion(tq, inst_of(ival, eseq(&b.md, &b.lay, c))) implies ip.lfeasible(
        c,
    ) by {
        let es = eseq(md, lay, c);
        let q = lay.esel(c);
        lemma_eseq_shape(ip, b, c);
        assert(es == selq(q, nx));
        lemma_selq(q, nx);
        assert(es.len() == rr);
        let inst = inst_of(ival, es);
        let (bb, cc) = choose|bb: Seq<u16>, cc: Seq<u16>| completion_of(tq, inst, bb, cc);
        // the first factors: the vectors of the labels of the elements
        let a = Seq::new(rr as nat, |t: int| vecs[lay.elab[es[t]] as int] as u16);
        assert forall|t: int| 0 <= t < rr implies 0 <= #[trigger] es[t] < nx by {
        }
        assert(qseq(fx, k, a) =~= inst) by {
            assert forall|t: int| 0 <= t < rr implies #[trigger] qseq(fx, k, a)[t] == inst[t] by {
                let x = es[t];
                assert(0 <= x < nx);
                assert(inst[t] == ival[x]);
                assert(ival[x] == qval(fx, k, vecs[lay.elab[x] as int] as u16));
            }
        }
        lemma_unquotient(ts, s, a, bb, cc, rr, fx, k, tq);
        assert forall|t: int| 0 <= t < rr implies 1 <= #[trigger] a[t] < 512 by {
            let x = es[t];
            assert(0 <= x < nx);
            assert(vecs[lay.elab[x] as int] < 512);
            if a[t] == 0u16 {
                lemma_qval_of_zero(fx, k);
                assert(ival[x] == qval(fx, k, vecs[lay.elab[x] as int] as u16));
            }
        }
        assert(nz_pairs(bb, cc, rr)) by {
            assert forall|t: int| 0 <= t < rr implies 1 <= #[trigger] bb[t] < 4096 && 1 <= cc[t] < 4096 by {
            }
        }
        assert forall|i: int| 0 <= i < ip.rows.len() implies lsum(c, #[trigger] ip.rlab(i)) <= ip.caps[i] by {
            let u = row_space(ip, e, vecs, elist, i);
            let ls = ip.rlab(i);
            assert(ip.row_ok(i));
            assert forall|t2: int| 0 <= t2 < ls.len() implies 0 <= #[trigger] ls[t2] < nl by {
                assert(ls[t2] == ip.rows[i][t2] as int);
            }
            // the number of elements of c in the labels of the row
            lemma_rowsum(lay, c, ls, nl, nx);
            let p = |x: int| lin(ls, lay.lab(x));
            lemma_selq_scount(q, p, nx);
            assert forall|x: int| 0 <= x < nx implies #[trigger] andp(q, p)(x) == rowq(lay, c, ls, nx)(x) by {
            }
            crate::quot::lemma_ccount_agree(andp(q, p), rowq(lay, c, ls, nx), nx);
            lemma_scount_idx(es, p);
            // each of them is a first factor in the space of the row
            let g = |t: int| u.contains(a[t]);
            assert forall|t: int| 0 <= t < rr && #[trigger] idxp(es, p)(t) implies g(t) by {
                let x = es[t];
                let l = lay.lab(x);
                assert(lin(ls, l));
                let t2 = choose|t2: int| 0 <= t2 < ls.len() && #[trigger] ls[t2] == l;
                assert(ip.rows[i][t2] as int == l);
                lemma_row_space_has(ip, e, vecs, elist, i, t2, 0u16);
                lemma_comb_zero(e, e.len() as int);
                let v = a[t];
                assert(v ^ 0u16 == v) by (bit_vector);
                assert(cosv(e, vecs, l, 0u16) == a[t]);
            }
            lemma_ccount_le(idxp(es, p), g, rr);
            // the space of the row holds E
            lemma_row_space_holds(ip, e, vecs, elist, i);
            assert forall|j: int| 0 <= j < s.len() implies u.contains(#[trigger] s[j]) by {
                assert(elist.contains(s[j]));
                let j2 = choose|j2: int| 0 <= j2 < elist.len() && elist[j2] == s[j];
                assert(u.contains(elist[j2]));
            }
            lemma_cap(ts, s, u, a, bb, cc, rr, rr - ip.caps[i] as int);
        }
    }
}

// ---------------------------------------------------------------- the raise

/// **The raise**: with the theorem of the search of the IP of E, the structure of its inputs, the bound R of E and
/// the bounds of the spaces of its rows, the subspace E has the bound R + 1.
pub proof fn theorem_raise(ts: Seq<u16>, ip: &IpFile, vecs: Seq<u32>, e: Seq<u16>, gauge: bool, elist: Seq<u16>)
    requires
        is_mm334(ts),
        ip_proved(ip, vecs, e, gauge),
        span_list(e, elist),
        labels_cover(e, elist, vecs, ip.nl as int),
        lb_ok(ts, elist, ip.r as int),
        forall|i: int|
            0 <= i < ip.rows.len() ==> lb_ok(ts, #[trigger] row_space(ip, e, vecs, elist, i), ip.r as int - ip.caps[i] as int),
    ensures
        lb_ok(ts, elist, ip.r as int + 1),
{
    let n = e.len() as int;
    let nl = ip.nl as int;
    let rr = ip.r as int;
    let (b, qm, tq, ival) = choose|b: IpBuilt, qm: QMap, tq: Seq<u16>, ival: Seq<u16>| #[trigger]
        ip_proved_with(ip, vecs, e, gauge, b, qm, tq, ival);
    assert(ip_proved_with(ip, vecs, e, gauge, b, qm, tq, ival));
    let fx = qm.fx@;
    let k = qm.k as int;
    let s = qm.elist@;
    let sel = Seq::<usize>::empty();
    assert(is_quot(ts, fx, k, tq));
    lemma_span_same(e, elist, s);
    // 1. the premise of the rule for equal first factors, so every canonical solution is refuted
    lemma_lb_same(ts, elist, s, rr);
    lemma_short_free(ts, s, fx, k, tq, qm.lift@, rr);
    assert forall|f: Seq<int>| #[trigger] b.md.feasible(f) && canonical(&b.md, f) implies !has_completion(tq, inst_of(ival, f)) by {
        assert(leaf_claim(tq, qm.lift.len() as int, gauge, rr, ival, f));
    }
    // 2. the rows are semantic
    lemma_sem_rows(ts, ip, &b, vecs, e, elist, &qm, tq, ival);
    // the functionals kill E, and the map sends the vectors of e to zero
    assert forall|i: int| 0 <= i < k implies kills_all(elist, #[trigger] fx[i]) by {
        assert forall|j: int| 0 <= j < elist.len() implies !dot(#[trigger] elist[j], fx[i]) by {
            assert(s.contains(elist[j]));
            let j2 = choose|j2: int| 0 <= j2 < s.len() && s[j2] == elist[j];
            assert(kills(fx, k, s[j2]));
        }
    }
    lemma_basis_killed(e, s, fx, k);
    assert forall|a: Seq<u16>, bb: Seq<u16>, cc: Seq<u16>, r: int|
        #[trigger] decomp_mod(ts, elist, a, bb, cc, r) && avoid(elist, a, r) && nz_pairs(bb, cc, r) implies r >= rr + 1 by {
        if r <= rr {
            // 4. the bound of E: r is R
            assert(r >= rr);
            lemma_mod_cut(ts, elist, a, bb, cc, rr);
            let b2 = bb.subrange(0, rr);
            let c2 = cc.subrange(0, rr);
            lemma_mod_cut_a(ts, elist, a, b2, c2, rr);
            let a2 = a.subrange(0, rr);
            assert forall|t: int| 0 <= t < rr implies 1 <= #[trigger] a2[t] < 512 && !elist.contains(a2[t]) by {
                assert(a2[t] == a[t]);
            }
            lemma_quotient_mod(ts, elist, a2, b2, c2, rr, fx, k, tq);
            let qa = qseq(fx, k, a2);
            assert forall|t: int| 0 <= t < qa.len() implies 1 <= #[trigger] b2[t] < 4096 && 1 <= c2[t] < 4096 by {
                assert(b2[t] == bb[t] && c2[t] == cc[t]);
            }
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
            // 3. the instance of that solution has no completion, but the quotient of the decomposition is one
            theorem_ip_sel(ip, &b, tq, ival, sel, cnt);
            let inst = inst_of(ival, eseq(&b.md, &b.lay, cnt));
            assert(!has_completion(tq, inst));
            lemma_inst_perm(ip, &b, ival, fx, k, vecs, lab, qa, rr, cnt, tq);
            assert(false);
        }
    }
}

// ---------------------------------------------------------------- the checks at run time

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

/// The checks of the inputs of a raise; the elements of E when they pass.
pub fn check_raise(vecs: &Vec<u32>, e: &Vec<u16>, nl: usize) -> (res: Option<Vec<u16>>)
    ensures
        res matches Some(elist) ==> span_list(e@, elist@) && labels_cover(e@, elist@, vecs@, nl as int),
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
    Some(elist)
}

} // verus!
