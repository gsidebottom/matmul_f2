//! The certificates of the profile search (stage S3 of PLAN_334.md): what a dual of the occupation IP proves at a
//! node, and the exact evaluation of a dual.
//!
//! A node is a prefix p of a solution, and a set q of open elements that holds the later elements of every
//! solution that extends p.  The search has no bound of its own.  Every exclusion comes from the LP oracle, which
//! is not verified, as a dual, and the lemmas here say what a dual proves:
//!
//! - **One row** (`lemma_row_bound`): a solution takes at most cap - count(p) further elements of row i and at most
//!   |q \ row i| elements outside it.  This is the lookahead of `lp/lineenum9vrf.cc`.  A row that is full takes no
//!   further element (`lemma_row_full`).
//! - **A dual** (`lemma_weak`, weak duality): rows with weights Y >= 0, in units of 1 / SC.  With T(e) the sum of the
//!   weights of the rows that hold e, every solution that extends p with its later elements N in q has
//!
//!       SC |N|  +  sum over N of max(0, T(e) - SC)  <=  sum_i Y_i (cap_i - count_i(p))  +  sum over q of max(0, SC - T(e)).
//!
//!   The right side is B(q) (`base` + `esum` of `posf`).  From it: B(q) < SC |N| leaves no solution; a solution
//!   with the element e0 has SC |N| + max(0, T(e0) - SC) <= B(q) (`lemma_cert_has`, his fixing step); a solution
//!   without e0 has SC |N| + max(0, SC - T(e0)) <= B(q) (`lemma_cert_lacks`, his required label).
//!
//! `row_count` and `dual_eval` compute the counts, B(q) and T in 64-bit integers; a dual with weights or sizes
//! beyond their bounds is not used.

use vstd::prelude::*;
use crate::ip_bits::*;
use crate::ip_seq::*;
use crate::ip_spec::*;
#[cfg(verus_keep_ghost)]
use crate::ip_canon::mem;
#[cfg(verus_keep_ghost)]
use crate::kterm::ccount;
#[cfg(verus_keep_ghost)]
use crate::wbits::{lemma_lowest, lemma_split64, wbit};

verus! {

/// The scale of the weights of a dual: the weight Y stands for Y / SC.
pub const SC: u64 = 0x4000_0000;

// ---------------------------------------------------------------- sums

/// The sum of g over the terms of s.
pub open spec fn ssum(s: Seq<int>, g: spec_fn(int) -> int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        ssum(s.drop_last(), g) + g(s.last())
    }
}

/// The sum of w over the elements below n that satisfy q.
pub open spec fn esum(q: spec_fn(int) -> bool, w: spec_fn(int) -> int, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        esum(q, w, n - 1) + (if q(n - 1) {
            w(n - 1)
        } else {
            0
        })
    }
}

/// When g0 + g3 = g1 + g2 on the terms of s, the sums obey the same equation.
pub proof fn lemma_ssum_lin(s: Seq<int>, g0: spec_fn(int) -> int, g1: spec_fn(int) -> int, g2: spec_fn(int) -> int, g3: spec_fn(int) -> int)
    requires
        forall|t: int| 0 <= t < s.len() ==> g0(#[trigger] s[t]) + g3(s[t]) == g1(s[t]) + g2(s[t]),
    ensures
        ssum(s, g0) + ssum(s, g3) == ssum(s, g1) + ssum(s, g2),
    decreases s.len(),
{
    if s.len() > 0 {
        let s2 = s.drop_last();
        assert forall|t: int| 0 <= t < s2.len() implies g0(#[trigger] s2[t]) + g3(s2[t]) == g1(s2[t]) + g2(s2[t]) by {
            assert(s2[t] == s[t]);
        }
        lemma_ssum_lin(s2, g0, g1, g2, g3);
        assert(s.last() == s[s.len() - 1]);
    }
}

/// The sum of a function that is c on every term.
pub proof fn lemma_ssum_const(s: Seq<int>, c: int, g: spec_fn(int) -> int)
    requires
        forall|t: int| 0 <= t < s.len() ==> g(#[trigger] s[t]) == c,
    ensures
        ssum(s, g) == c * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let s2 = s.drop_last();
        assert forall|t: int| 0 <= t < s2.len() implies g(#[trigger] s2[t]) == c by {
            assert(s2[t] == s[t]);
        }
        lemma_ssum_const(s2, c, g);
        assert(s.last() == s[s.len() - 1]);
        let n = s.len() as int;
        assert(c * (n - 1) + c == c * n) by (nonlinear_arith);
    } else {
        assert(c * 0 == 0);
    }
}

/// The sum of a function that is c on the terms with p and 0 on the others.
pub proof fn lemma_ssum_ind(s: Seq<int>, c: int, p: spec_fn(int) -> bool, g: spec_fn(int) -> int)
    requires
        forall|t: int| 0 <= t < s.len() ==> g(#[trigger] s[t]) == (if p(s[t]) {
            c
        } else {
            0
        }),
    ensures
        ssum(s, g) == c * scount(s, p),
    decreases s.len(),
{
    if s.len() > 0 {
        let s2 = s.drop_last();
        assert forall|t: int| 0 <= t < s2.len() implies g(#[trigger] s2[t]) == (if p(s2[t]) {
            c
        } else {
            0
        }) by {
            assert(s2[t] == s[t]);
        }
        lemma_ssum_ind(s2, c, p, g);
        assert(s.last() == s[s.len() - 1]);
        let k = scount(s2, p) as int;
        assert(c * k + c == c * (k + 1)) by (nonlinear_arith);
    } else {
        assert(c * 0 == 0);
    }
}

/// A sum of nonnegative terms is nonnegative and at least each term.
pub proof fn lemma_ssum_ge_term(s: Seq<int>, g: spec_fn(int) -> int, i: int)
    requires
        forall|t: int| 0 <= t < s.len() ==> g(#[trigger] s[t]) >= 0,
    ensures
        ssum(s, g) >= 0,
        0 <= i < s.len() ==> ssum(s, g) >= g(s[i]),
    decreases s.len(),
{
    if s.len() > 0 {
        let s2 = s.drop_last();
        assert forall|t: int| 0 <= t < s2.len() implies g(#[trigger] s2[t]) >= 0 by {
            assert(s2[t] == s[t]);
        }
        lemma_ssum_ge_term(s2, g, i);
        assert(s.last() == s[s.len() - 1]);
        assert(g(s[s.len() - 1]) >= 0);
        if 0 <= i < s.len() - 1 {
            assert(s2[i] == s[i]);
        }
    }
}

pub proof fn lemma_esum_mono(q: spec_fn(int) -> bool, w: spec_fn(int) -> int, n1: int, n2: int)
    requires
        0 <= n1 <= n2,
        forall|e: int| 0 <= e < n2 ==> #[trigger] w(e) >= 0,
    ensures
        0 <= esum(q, w, n1) <= esum(q, w, n2),
    decreases n2,
{
    if n1 < n2 {
        lemma_esum_mono(q, w, n1, n2 - 1);
        assert(w(n2 - 1) >= 0);
    } else if n1 > 0 {
        lemma_esum_mono(q, w, n1 - 1, n1 - 1);
        assert(w(n1 - 1) >= 0);
    }
}

/// Two sets that agree below n have the same sum.
pub proof fn lemma_esum_agree(q1: spec_fn(int) -> bool, q2: spec_fn(int) -> bool, w: spec_fn(int) -> int, n: int)
    requires
        forall|e: int| 0 <= e < n ==> #[trigger] q1(e) == q2(e),
    ensures
        esum(q1, w, n) == esum(q2, w, n),
    decreases n,
{
    if n > 0 {
        lemma_esum_agree(q1, q2, w, n - 1);
        assert(q1(n - 1) == q2(n - 1));
    }
}

/// The sum over a set without the element e0.
pub proof fn lemma_esum_remove(q: spec_fn(int) -> bool, q2: spec_fn(int) -> bool, w: spec_fn(int) -> int, n: int, e0: int)
    requires
        forall|e: int| 0 <= e < n ==> #[trigger] q2(e) == (q(e) && e != e0),
    ensures
        esum(q2, w, n) == esum(q, w, n) - (if 0 <= e0 < n && q(e0) {
            w(e0)
        } else {
            0
        }),
    decreases n,
{
    if n > 0 {
        lemma_esum_remove(q, q2, w, n - 1, e0);
        assert(q2(n - 1) == (q(n - 1) && n - 1 != e0));
    }
}

/// A set with no element from n1 on has its whole sum below n1.
pub proof fn lemma_esum_gap(q: spec_fn(int) -> bool, w: spec_fn(int) -> int, n1: int, n2: int)
    requires
        0 <= n1 <= n2,
        forall|e: int| n1 <= e < n2 ==> !#[trigger] q(e),
    ensures
        esum(q, w, n2) == esum(q, w, n1),
    decreases n2 - n1,
{
    if n1 < n2 {
        lemma_esum_gap(q, w, n1, n2 - 1);
        assert(!q(n2 - 1));
    }
}

/// A strictly increasing sequence inside a set: its sum of nonnegative weights is at most the sum over the set.
pub proof fn lemma_ssum_le_esum(s: Seq<int>, q: spec_fn(int) -> bool, w: spec_fn(int) -> int, b: int)
    requires
        incr(s),
        0 <= b,
        forall|t: int| 0 <= t < s.len() ==> 0 <= #[trigger] s[t] < b,
        forall|t: int| 0 <= t < s.len() ==> q(#[trigger] s[t]),
        forall|e: int| 0 <= e < b ==> #[trigger] w(e) >= 0,
    ensures
        ssum(s, w) <= esum(q, w, b),
    decreases s.len(),
{
    if s.len() > 0 {
        let x = s.last();
        let s2 = s.drop_last();
        assert(x == s[s.len() - 1]);
        assert forall|t: int| 0 <= t < s2.len() implies 0 <= #[trigger] s2[t] < x by {
            assert(s2[t] == s[t]);
            assert(s[t] < s[s.len() - 1]);
        }
        assert forall|t: int| 0 <= t < s2.len() implies q(#[trigger] s2[t]) by {
            assert(s2[t] == s[t]);
        }
        assert forall|i: int, j: int| 0 <= i < j < s2.len() implies s2[i] < s2[j] by {
            assert(s2[i] == s[i] && s2[j] == s[j]);
        }
        lemma_ssum_le_esum(s2, q, w, x);
        assert(q(x));
        assert(esum(q, w, x + 1) == esum(q, w, x) + w(x));
        lemma_esum_mono(q, w, x + 1, b);
    } else {
        lemma_esum_mono(q, w, 0, b);
    }
}

/// The number of terms with pr of a strictly increasing sequence is the number of elements with pr of its set.
pub proof fn lemma_scount_set(s: Seq<int>, q: spec_fn(int) -> bool, pr: spec_fn(int) -> bool, b: int)
    requires
        incr(s),
        0 <= b,
        forall|t: int| 0 <= t < s.len() ==> 0 <= #[trigger] s[t] < b,
        forall|x: int| 0 <= x < b ==> (#[trigger] q(x) <==> mem(s, x)),
    ensures
        scount(s, pr) == ccount(andp(q, pr), b),
    decreases s.len(),
{
    let ap = andp(q, pr);
    if s.len() == 0 {
        assert forall|x: int| 0 <= x < b implies !#[trigger] ap(x) by {
            assert(q(x) <==> mem(s, x));
        }
        lemma_ccount_none(ap, b);
    } else {
        let x = s.last();
        let s2 = s.drop_last();
        assert(x == s[s.len() - 1]);
        assert forall|t: int| 0 <= t < s2.len() implies 0 <= #[trigger] s2[t] < x by {
            assert(s2[t] == s[t]);
            assert(s[t] < s[s.len() - 1]);
        }
        assert forall|i: int, j: int| 0 <= i < j < s2.len() implies s2[i] < s2[j] by {
            assert(s2[i] == s[i] && s2[j] == s[j]);
        }
        assert forall|y: int| 0 <= y < x implies (#[trigger] q(y) <==> mem(s2, y)) by {
            assert(q(y) <==> mem(s, y));
            if mem(s, y) {
                let t = choose|t: int| 0 <= t < s.len() && s[t] == y;
                assert(t < s.len() - 1);
                assert(s2[t] == y);
            }
            if mem(s2, y) {
                let t = choose|t: int| 0 <= t < s2.len() && s2[t] == y;
                assert(s[t] == y);
            }
        }
        lemma_scount_set(s2, q, pr, x);
        assert(mem(s, x));
        assert(q(x));
        assert(ccount(ap, x + 1) == ccount(ap, x) + (if ap(x) {
            1nat
        } else {
            0nat
        }));
        assert(ap(x) == pr(x));
        assert forall|y: int| x + 1 <= y < b implies !#[trigger] ap(y) by {
            assert(q(y) <==> mem(s, y));
            if mem(s, y) {
                let t = choose|t: int| 0 <= t < s.len() && s[t] == y;
                if t < s.len() - 1 {
                    assert(s[t] < s[s.len() - 1]);
                }
            }
        }
        lemma_ccount_gap(ap, x + 1, b);
    }
}

// ---------------------------------------------------------------- one row

/// **The bound of one row**: a solution that extends p with its later elements in q has at most
/// cap - count(p) + |q \ row| later elements.
pub proof fn lemma_row_bound(md: &IpModel, i: int, p: Seq<int>, f: Seq<int>, q: spec_fn(int) -> bool)
    requires
        md.model_ok(),
        0 <= i < md.rows.len(),
        md.feasible(f),
        extends(f, p),
        forall|t: int| p.len() <= t < f.len() ==> q(#[trigger] f[t]),
    ensures
        f.len() - p.len() <= (md.cap[i] as int - md.rcount(p, i)) + ccount(andnp(q, md.rowp(i)), INB as int),
        md.rcount(p, i) <= md.cap[i] as int,
{
    let d = p.len() as int;
    let tail = f.subrange(d, f.len() as int);
    let rp = md.rowp(i);
    lemma_scount_split_at(f, d, rp);
    assert(f.subrange(0, d) =~= p);
    assert(md.rcount(f, i) <= md.cap[i] as nat);
    lemma_scount_compl(tail, rp);
    lemma_incr_sub(f, d, f.len() as int);
    assert forall|t: int| 0 <= t < tail.len() implies 0 <= #[trigger] tail[t] < INB by {
        assert(tail[t] == f[d + t]);
        assert(0 <= f[d + t] < md.nx);
    }
    assert forall|t: int| 0 <= t < tail.len() && #[trigger] notp(rp)(tail[t]) implies andnp(q, rp)(tail[t]) by {
        assert(tail[t] == f[d + t]);
        assert(q(f[d + t]));
    }
    lemma_scount_le(tail, notp(rp), andnp(q, rp), INB as int);
}

/// A row that the prefix fills takes no further element.
pub proof fn lemma_row_full(md: &IpModel, i: int, p: Seq<int>, f: Seq<int>, t: int)
    requires
        md.model_ok(),
        0 <= i < md.rows.len(),
        md.feasible(f),
        extends(f, p),
        md.rcount(p, i) >= md.cap[i] as int,
        p.len() <= t < f.len(),
    ensures
        !ibit(md.rows[i], f[t]),
{
    let d = p.len() as int;
    let tail = f.subrange(d, f.len() as int);
    let rp = md.rowp(i);
    lemma_scount_split_at(f, d, rp);
    assert(f.subrange(0, d) =~= p);
    assert(md.rcount(f, i) <= md.cap[i] as nat);
    if ibit(md.rows[i], f[t]) {
        assert(tail[t - d] == f[t]);
        assert(rp(tail[t - d]));
        lemma_scount_ge1(tail, rp, t - d);
    }
}

// ---------------------------------------------------------------- a dual

/// The rows of a dual are rows of the model.
pub open spec fn dual_ok(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>) -> bool {
    &&& dr.len() == dy.len()
    &&& forall|j: int| 0 <= j < dr.len() ==> (#[trigger] dr[j] as int) < md.rows.len()
}

/// T(e) over the first m entries of the dual: the sum of the weights of the rows that hold e.
pub open spec fn tval(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, m: int, e: int) -> int
    decreases m,
{
    if m <= 0 {
        0
    } else {
        tval(md, dr, dy, m - 1, e) + (if ibit(md.rows[dr[m - 1] as int], e) {
            dy[m - 1] as int
        } else {
            0
        })
    }
}

/// The weighted room of the first m entries after the prefix p: the sum of Y (cap - count(p)).
pub open spec fn base(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, m: int, p: Seq<int>) -> int
    decreases m,
{
    if m <= 0 {
        0
    } else {
        base(md, dr, dy, m - 1, p) + (dy[m - 1] as int) * (md.cap[dr[m - 1] as int] as int - md.rcount(p, dr[m - 1] as int))
    }
}

/// The weighted counts of a sequence in the first m entries: the sum of Y times the number of its terms in the row.
pub open spec fn wsum(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, m: int, s: Seq<int>) -> int
    decreases m,
{
    if m <= 0 {
        0
    } else {
        wsum(md, dr, dy, m - 1, s) + (dy[m - 1] as int) * md.rcount(s, dr[m - 1] as int)
    }
}

pub open spec fn posv(t: int) -> int {
    if t < SC as int {
        SC as int - t
    } else {
        0
    }
}

pub open spec fn negv(t: int) -> int {
    if t > SC as int {
        t - SC as int
    } else {
        0
    }
}

/// T, max(0, SC - T) and max(0, T - SC) of the whole dual, as functions of the element.
pub open spec fn tfn(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, m: int) -> spec_fn(int) -> int {
    |e: int| tval(md, dr, dy, m, e)
}

pub open spec fn posf(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>) -> spec_fn(int) -> int {
    |e: int| posv(tval(md, dr, dy, dr.len() as int, e))
}

pub open spec fn negf(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>) -> spec_fn(int) -> int {
    |e: int| negv(tval(md, dr, dy, dr.len() as int, e))
}

/// The sum of T over the terms of s is the weighted count of s.
pub proof fn lemma_sum_t(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, m: int, s: Seq<int>)
    requires
        0 <= m <= dr.len(),
        dr.len() == dy.len(),
    ensures
        ssum(s, tfn(md, dr, dy, m)) == wsum(md, dr, dy, m, s),
    decreases m,
{
    if m <= 0 {
        lemma_ssum_const(s, 0, tfn(md, dr, dy, m));
        assert(0 * s.len() == 0);
    } else {
        lemma_sum_t(md, dr, dy, m - 1, s);
        let i = dr[m - 1] as int;
        let y = dy[m - 1] as int;
        let rp = md.rowp(i);
        let g0 = tfn(md, dr, dy, m);
        let g1 = tfn(md, dr, dy, m - 1);
        let g2 = |e: int| if rp(e) { y } else { 0 };
        let g3 = |e: int| 0int;
        assert forall|t: int| 0 <= t < s.len() implies g0(#[trigger] s[t]) + g3(s[t]) == g1(s[t]) + g2(s[t]) by {
            assert(rp(s[t]) == ibit(md.rows[i], s[t]));
        }
        lemma_ssum_lin(s, g0, g1, g2, g3);
        lemma_ssum_const(s, 0, g3);
        assert(0 * s.len() == 0);
        lemma_ssum_ind(s, y, rp, g2);
    }
}

/// The weighted count of the later elements of a solution is at most the weighted room after the prefix.
pub proof fn lemma_wsum_le_base(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, m: int, p: Seq<int>, f: Seq<int>)
    requires
        0 <= m <= dr.len(),
        dual_ok(md, dr, dy),
        md.feasible(f),
        extends(f, p),
    ensures
        wsum(md, dr, dy, m, f.subrange(p.len() as int, f.len() as int)) <= base(md, dr, dy, m, p),
    decreases m,
{
    if m > 0 {
        lemma_wsum_le_base(md, dr, dy, m - 1, p, f);
        let d = p.len() as int;
        let tail = f.subrange(d, f.len() as int);
        let i = dr[m - 1] as int;
        let y = dy[m - 1] as int;
        let rp = md.rowp(i);
        lemma_scount_split_at(f, d, rp);
        assert(f.subrange(0, d) =~= p);
        assert(md.rcount(f, i) <= md.cap[i] as nat);
        let a = md.rcount(tail, i) as int;
        let b = md.cap[i] as int - md.rcount(p, i);
        assert(a <= b);
        assert(y * a <= y * b) by (nonlinear_arith)
            requires
                0 <= y,
                a <= b,
        ;
    }
}

/// **Weak duality.**  For a solution f that extends p with its later elements in q:
/// SC |N| + the sum over N of max(0, T - SC) <= the weighted room + the sum over q of max(0, SC - T).
pub proof fn lemma_weak(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, p: Seq<int>, f: Seq<int>, q: spec_fn(int) -> bool)
    requires
        md.model_ok(),
        dual_ok(md, dr, dy),
        md.feasible(f),
        extends(f, p),
        forall|t: int| p.len() <= t < f.len() ==> q(#[trigger] f[t]),
    ensures
        (SC as int) * (f.len() - p.len()) + ssum(f.subrange(p.len() as int, f.len() as int), negf(md, dr, dy)) <= base(
            md,
            dr,
            dy,
            dr.len() as int,
            p,
        ) + esum(q, posf(md, dr, dy), INB as int),
        ssum(f.subrange(p.len() as int, f.len() as int), negf(md, dr, dy)) >= 0,
{
    let m = dr.len() as int;
    let d = p.len() as int;
    let tail = f.subrange(d, f.len() as int);
    let sc = SC as int;
    let gt = tfn(md, dr, dy, m);
    let gp = posf(md, dr, dy);
    let gn = negf(md, dr, dy);
    let gc = |e: int| sc;
    // the sum of T over the later elements is at most the weighted room
    lemma_sum_t(md, dr, dy, m, tail);
    lemma_wsum_le_base(md, dr, dy, m, p, f);
    // SC + max(0, T - SC) = T + max(0, SC - T), term by term
    assert forall|t: int| 0 <= t < tail.len() implies gc(#[trigger] tail[t]) + gn(tail[t]) == gt(tail[t]) + gp(tail[t]) by {
    }
    lemma_ssum_lin(tail, gc, gt, gp, gn);
    lemma_ssum_const(tail, sc, gc);
    // the later elements are distinct elements of q
    lemma_incr_sub(f, d, f.len() as int);
    assert forall|t: int| 0 <= t < tail.len() implies 0 <= #[trigger] tail[t] < INB && q(tail[t]) by {
        assert(tail[t] == f[d + t]);
        assert(0 <= f[d + t] < md.nx);
        assert(q(f[d + t]));
    }
    assert forall|e: int| 0 <= e < INB implies #[trigger] gp(e) >= 0 by {
    }
    lemma_ssum_le_esum(tail, q, gp, INB as int);
    assert forall|t: int| 0 <= t < tail.len() implies gn(#[trigger] tail[t]) >= 0 by {
    }
    lemma_ssum_ge_term(tail, gn, 0);
    assert(tail.len() == f.len() - p.len());
}

/// A solution that has the element e0 among its later elements: SC |N| + max(0, T(e0) - SC) <= B(q).
pub proof fn lemma_cert_has(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, p: Seq<int>, f: Seq<int>, q: spec_fn(int) -> bool, t0: int)
    requires
        md.model_ok(),
        dual_ok(md, dr, dy),
        md.feasible(f),
        extends(f, p),
        forall|t: int| p.len() <= t < f.len() ==> q(#[trigger] f[t]),
        p.len() <= t0 < f.len(),
    ensures
        (SC as int) * (f.len() - p.len()) + negv(tval(md, dr, dy, dr.len() as int, f[t0])) <= base(md, dr, dy, dr.len() as int, p)
            + esum(q, posf(md, dr, dy), INB as int),
{
    lemma_weak(md, dr, dy, p, f, q);
    let d = p.len() as int;
    let tail = f.subrange(d, f.len() as int);
    let gn = negf(md, dr, dy);
    assert forall|t: int| 0 <= t < tail.len() implies gn(#[trigger] tail[t]) >= 0 by {
    }
    lemma_ssum_ge_term(tail, gn, t0 - d);
    assert(tail[t0 - d] == f[t0]);
}

/// A solution that does not have the element e0 among its later elements:
/// SC |N| + max(0, SC - T(e0)) <= B(q), when e0 is in q.
pub proof fn lemma_cert_lacks(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, p: Seq<int>, f: Seq<int>, q: spec_fn(int) -> bool, e0: int)
    requires
        md.model_ok(),
        dual_ok(md, dr, dy),
        md.feasible(f),
        extends(f, p),
        forall|t: int| p.len() <= t < f.len() ==> q(#[trigger] f[t]),
        forall|t: int| p.len() <= t < f.len() ==> #[trigger] f[t] != e0,
        0 <= e0 < INB,
        q(e0),
    ensures
        (SC as int) * (f.len() - p.len()) + posv(tval(md, dr, dy, dr.len() as int, e0)) <= base(md, dr, dy, dr.len() as int, p)
            + esum(q, posf(md, dr, dy), INB as int),
{
    let q2 = |e: int| q(e) && e != e0;
    assert forall|t: int| p.len() <= t < f.len() implies q2(#[trigger] f[t]) by {
        assert(q(f[t]));
        assert(f[t] != e0);
    }
    lemma_weak(md, dr, dy, p, f, q2);
    let gp = posf(md, dr, dy);
    lemma_esum_remove(q, q2, gp, INB as int, e0);
}

// ---------------------------------------------------------------- copies of one label

/// The sum of g over the terms of s ++ u.
pub proof fn lemma_ssum_concat(s: Seq<int>, u: Seq<int>, g: spec_fn(int) -> int)
    ensures
        ssum(s + u, g) == ssum(s, g) + ssum(u, g),
    decreases u.len(),
{
    if u.len() > 0 {
        lemma_ssum_concat(s, u.drop_last(), g);
        assert((s + u).drop_last() =~= s + u.drop_last());
        assert((s + u).last() == u.last());
    } else {
        assert(s + u =~= s);
    }
}

/// A part of a sum of nonnegative terms is at most the sum.
pub proof fn lemma_ssum_block(s: Seq<int>, g: spec_fn(int) -> int, a: int, b: int)
    requires
        0 <= a <= b <= s.len(),
        forall|t: int| 0 <= t < s.len() ==> g(#[trigger] s[t]) >= 0,
    ensures
        ssum(s.subrange(a, b), g) <= ssum(s, g),
{
    let s1 = s.subrange(0, a);
    let s2 = s.subrange(a, b);
    let s3 = s.subrange(b, s.len() as int);
    assert(s =~= (s1 + s2) + s3);
    lemma_ssum_concat(s1 + s2, s3, g);
    lemma_ssum_concat(s1, s2, g);
    assert forall|t: int| 0 <= t < s1.len() implies g(#[trigger] s1[t]) >= 0 by {
        assert(s1[t] == s[t]);
    }
    assert forall|t: int| 0 <= t < s3.len() implies g(#[trigger] s3[t]) >= 0 by {
        assert(s3[t] == s[b + t]);
    }
    lemma_ssum_ge_term(s1, g, 0);
    lemma_ssum_ge_term(s3, g, 0);
}

/// The sum of g over e - k, .., e.
pub open spec fn rsum(g: spec_fn(int) -> int, e: int, k: int) -> int
    decreases k + 1,
{
    if k < 0 {
        0
    } else {
        rsum(g, e, k - 1) + g(e - k)
    }
}

/// The sum of g over a sequence that is the run e - k, .., e.
pub proof fn lemma_ssum_run(s: Seq<int>, g: spec_fn(int) -> int, e: int, k: int)
    requires
        k >= -1,
        s.len() == k + 1,
        forall|j: int| 0 <= j <= k ==> #[trigger] s[j] == e - k + j,
    ensures
        ssum(s, g) == rsum(g, e, k),
    decreases k + 1,
{
    if k >= 0 {
        let s2 = s.subrange(1, k + 1);
        assert forall|j: int| 0 <= j <= k - 1 implies #[trigger] s2[j] == e - (k - 1) + j by {
            assert(s2[j] == s[j + 1]);
        }
        lemma_ssum_run(s2, g, e, k - 1);
        assert(s =~= seq![s[0]] + s2);
        lemma_ssum_concat(seq![s[0]], s2, g);
        let one = seq![s[0]];
        assert(one.len() == 1);
        assert(one.drop_last() =~= Seq::<int>::empty());
        assert(one.last() == s[0]);
        assert(ssum(Seq::<int>::empty(), g) == 0);
        assert(ssum(one, g) == ssum(one.drop_last(), g) + g(one.last()));
        assert(ssum(one, g) == g(s[0]));
    }
}

/// The elements e - k + 1, .., e are not first copies, and e - k, .., e - 1 lie after the prefix: a solution with e
/// among its later elements has all of e - k, .., e there (the first-copy rule).
pub open spec fn run_ok(md: &IpModel, p: Seq<int>, e: int, k: int) -> bool {
    forall|i: int| 0 <= i < k ==> !#[trigger] ibit(md.first, e - i) && (p.len() == 0 || p[p.len() - 1] < e - i - 1)
}

/// The places of the run in a solution: f[t0 - i] = e - i for i up to k, all after the prefix.
pub proof fn lemma_run_pos(md: &IpModel, p: Seq<int>, f: Seq<int>, t0: int, k: int)
    requires
        md.feasible(f),
        extends(f, p),
        p.len() <= t0 < f.len(),
        k >= 0,
        run_ok(md, p, f[t0], k),
    ensures
        t0 - k >= p.len(),
        forall|i: int| 0 <= i <= k ==> #[trigger] f[t0 - i] == f[t0] - i,
    decreases k,
{
    if k > 0 {
        let e = f[t0];
        assert forall|i: int| 0 <= i < k - 1 implies !#[trigger] ibit(md.first, e - i) && (p.len() == 0 || p[p.len() - 1] < e - i - 1) by {
        }
        lemma_run_pos(md, p, f, t0, k - 1);
        let t = t0 - (k - 1);
        assert(f[t] == e - (k - 1));
        assert(!ibit(md.first, e - (k - 1)));
        // the first-copy rule at t
        assert(ibit(md.first, f[t]) || (t >= 1 && f[t - 1] == f[t] - 1));
        if t - 1 < p.len() {
            // then f[t - 1] is a term of the prefix, at most its last term
            let d = p.len() as int;
            assert(f.subrange(0, d)[t - 1] == f[t - 1]);
            assert(p[t - 1] == f[t - 1]);
            if t - 1 < d - 1 {
                assert(f[t - 1] < f[d - 1]);
                assert(f.subrange(0, d)[d - 1] == f[d - 1]);
            }
            assert(p[d - 1] < e - (k - 1) - 1);
        }
        assert forall|i: int| 0 <= i <= k implies #[trigger] f[t0 - i] == f[t0] - i by {
            if i == k {
                assert(f[t0 - k] == f[t - 1]);
            }
        }
    }
}

/// A solution with e among its later elements, where e - k, .., e is a run of copies:
/// SC |N| + the sum of max(0, T - SC) over the run <= B(q).
pub proof fn lemma_cert_run(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, p: Seq<int>, f: Seq<int>, q: spec_fn(int) -> bool, t0: int, k: int)
    requires
        md.model_ok(),
        dual_ok(md, dr, dy),
        md.feasible(f),
        extends(f, p),
        forall|t: int| p.len() <= t < f.len() ==> q(#[trigger] f[t]),
        p.len() <= t0 < f.len(),
        k >= 0,
        run_ok(md, p, f[t0], k),
    ensures
        (SC as int) * (f.len() - p.len()) + rsum(negf(md, dr, dy), f[t0], k) <= base(md, dr, dy, dr.len() as int, p) + esum(
            q,
            posf(md, dr, dy),
            INB as int,
        ),
{
    lemma_weak(md, dr, dy, p, f, q);
    lemma_run_pos(md, p, f, t0, k);
    let d = p.len() as int;
    let tail = f.subrange(d, f.len() as int);
    let gn = negf(md, dr, dy);
    let e = f[t0];
    let a = t0 - k - d;
    let block = tail.subrange(a, a + k + 1);
    assert forall|t: int| 0 <= t < tail.len() implies gn(#[trigger] tail[t]) >= 0 by {
    }
    lemma_ssum_block(tail, gn, a, a + k + 1);
    assert forall|j: int| 0 <= j <= k implies #[trigger] block[j] == e - k + j by {
        assert(block[j] == tail[a + j]);
        assert(tail[a + j] == f[t0 - (k - j)]);
    }
    lemma_ssum_run(block, gn, e, k);
}

/// The sum of w over the elements e0, .., e0 + k that satisfy q.
pub open spec fn rqsum(q: spec_fn(int) -> bool, w: spec_fn(int) -> int, e0: int, k: int) -> int
    decreases k + 1,
{
    if k < 0 {
        0
    } else {
        rqsum(q, w, e0, k - 1) + (if q(e0 + k) {
            w(e0 + k)
        } else {
            0
        })
    }
}

/// q without the elements e0, .., e0 + k.
pub open spec fn minus_run(q: spec_fn(int) -> bool, e0: int, k: int) -> spec_fn(int) -> bool {
    |x: int| q(x) && !(e0 <= x <= e0 + k)
}

/// The sum over a set without a run of elements.
pub proof fn lemma_esum_remove_run(q: spec_fn(int) -> bool, w: spec_fn(int) -> int, n: int, e0: int, k: int)
    requires
        k >= -1,
        0 <= e0,
        e0 + k < n,
    ensures
        esum(minus_run(q, e0, k), w, n) == esum(q, w, n) - rqsum(q, w, e0, k),
    decreases k + 1,
{
    if k < 0 {
        lemma_esum_agree(minus_run(q, e0, k), q, w, n);
    } else {
        lemma_esum_remove_run(q, w, n, e0, k - 1);
        let q1 = minus_run(q, e0, k - 1);
        let q2 = minus_run(q, e0, k);
        assert forall|e: int| 0 <= e < n implies #[trigger] q2(e) == (q1(e) && e != e0 + k) by {
        }
        lemma_esum_remove(q1, q2, w, n, e0 + k);
        assert(q1(e0 + k) == q(e0 + k));
    }
}

/// A solution without e0 among its later elements has none of e0 + 1, .., e0 + k there, when these are not first
/// copies and e0 lies after the prefix (the first-copy rule).
pub proof fn lemma_lacks_run(md: &IpModel, p: Seq<int>, f: Seq<int>, e0: int, k: int, t: int)
    requires
        md.feasible(f),
        extends(f, p),
        forall|t2: int| p.len() <= t2 < f.len() ==> #[trigger] f[t2] != e0,
        p.len() == 0 || p[p.len() - 1] < e0,
        k >= 0,
        forall|i: int| 1 <= i <= k ==> !#[trigger] ibit(md.first, e0 + i),
        p.len() <= t < f.len(),
    ensures
        !(e0 <= f[t] <= e0 + k),
    decreases k,
{
    if k > 0 {
        lemma_lacks_run(md, p, f, e0, k - 1, t);
        if f[t] == e0 + k {
            assert(!ibit(md.first, e0 + k));
            assert(ibit(md.first, f[t]) || (t >= 1 && f[t - 1] == f[t] - 1));
            let d = p.len() as int;
            if t - 1 >= d {
                lemma_lacks_run(md, p, f, e0, k - 1, t - 1);
            } else {
                assert(f.subrange(0, d)[t - 1] == f[t - 1]);
                assert(p[t - 1] == f[t - 1]);
                if t - 1 < d - 1 {
                    assert(f[t - 1] < f[d - 1]);
                    assert(f.subrange(0, d)[d - 1] == f[d - 1]);
                }
            }
        }
    }
}

/// A solution without e0 among its later elements, where e0 + 1, .., e0 + k are further copies of its label:
/// SC |N| + the sum of max(0, SC - T) over the elements of the run that are in q <= B(q).
pub proof fn lemma_cert_lacks_run(md: &IpModel, dr: Seq<u32>, dy: Seq<u64>, p: Seq<int>, f: Seq<int>, q: spec_fn(int) -> bool, e0: int, k: int)
    requires
        md.model_ok(),
        dual_ok(md, dr, dy),
        md.feasible(f),
        extends(f, p),
        forall|t: int| p.len() <= t < f.len() ==> q(#[trigger] f[t]),
        forall|t: int| p.len() <= t < f.len() ==> #[trigger] f[t] != e0,
        p.len() == 0 || p[p.len() - 1] < e0,
        0 <= e0,
        k >= 0,
        e0 + k < INB,
        forall|i: int| 1 <= i <= k ==> !#[trigger] ibit(md.first, e0 + i),
    ensures
        (SC as int) * (f.len() - p.len()) + rqsum(q, posf(md, dr, dy), e0, k) <= base(md, dr, dy, dr.len() as int, p) + esum(
            q,
            posf(md, dr, dy),
            INB as int,
        ),
{
    let q2 = minus_run(q, e0, k);
    assert forall|t: int| p.len() <= t < f.len() implies q2(#[trigger] f[t]) by {
        assert(q(f[t]));
        lemma_lacks_run(md, p, f, e0, k, t);
    }
    lemma_weak(md, dr, dy, p, f, q2);
    lemma_esum_remove_run(q, posf(md, dr, dy), INB as int, e0, k);
}

// ---------------------------------------------------------------- the evaluation

/// m holds exactly the elements of the sequence p.
pub open spec fn pset_of(m: MSet, p: Seq<int>) -> bool {
    forall|x: int| #[trigger] ibit(m, x) <==> mem(p, x)
}

/// The number of elements of the prefix in row i.
pub fn row_count(md: &IpModel, pset: &MSet, i: usize, Ghost(p): Ghost<Seq<int>>) -> (c: u32)
    requires
        md.model_ok(),
        i < md.rows.len(),
        pset_of(*pset, p),
        md.elems_ok(p),
    ensures
        c as int == md.rcount(p, i as int),
        c <= INB,
{
    let a = i_and(&md.rows[i], pset);
    proof {
        let rp = md.rowp(i as int);
        let qp = mpred(*pset);
        assert forall|t: int| 0 <= t < p.len() implies 0 <= #[trigger] p[t] < INB by {
            assert(0 <= p[t] < md.nx);
        }
        assert forall|x: int| 0 <= x < INB implies (#[trigger] qp(x) <==> mem(p, x)) by {
            assert(ibit(*pset, x) <==> mem(p, x));
        }
        lemma_scount_set(p, qp, rp, INB as int);
        assert forall|x: int| 0 <= x < INB implies #[trigger] mpred(a)(x) == andp(qp, rp)(x) by {
            assert(ibit(a, x) == (ibit(md.rows[i as int], x) && ibit(*pset, x)));
        }
        lemma_ccount_agree(mpred(a), andp(qp, rp), INB as int);
    }
    i_pop(&a)
}

/// The number of elements of q outside row i.
pub fn out_count(md: &IpModel, q: &MSet, i: usize) -> (c: u32)
    requires
        i < md.rows.len(),
    ensures
        c as nat == ccount(andnp(mpred(*q), md.rowp(i as int)), INB as int),
        c <= INB,
{
    let a = i_and_andn(q, q, &md.rows[i]);
    proof {
        assert forall|x: int| 0 <= x < INB implies #[trigger] mpred(a)(x) == andnp(mpred(*q), md.rowp(i as int))(x) by {
            assert(ibit(a, x) == (ibit(*q, x) && ibit(*q, x) && !ibit(md.rows[i as int], x)));
        }
        lemma_ccount_agree(mpred(a), andnp(mpred(*q), md.rowp(i as int)), INB as int);
    }
    i_pop(&a)
}

/// t[e] += y for every element e of the row: the elements are taken from the set bits of the words of the row.
pub fn add_row(t: &mut Vec<u64>, row: &MSet, y: u64, Ghost(lim): Ghost<int>)
    requires
        old(t).len() == INB,
        forall|e: int| 0 <= e < INB ==> #[trigger] old(t)[e] <= lim,
        lim + y <= u64::MAX,
    ensures
        final(t).len() == INB,
        forall|e: int| 0 <= e < INB ==> #[trigger] final(t)[e] == old(t)[e] + (if ibit(*row, e) {
            y as int
        } else {
            0
        }),
{
    let ghost t0 = t@;
    let mut w: usize = 0;
    while w < IW
        invariant
            w <= IW,
            t.len() == INB,
            t0.len() == INB,
            forall|e: int| 0 <= e < INB ==> #[trigger] t0[e] <= lim,
            lim + y <= u64::MAX,
            forall|e: int| 0 <= e < 64 * w ==> #[trigger] t[e] == t0[e] + (if ibit(*row, e) {
                y as int
            } else {
                0
            }),
            forall|e: int| 64 * w <= e < INB ==> #[trigger] t[e] == t0[e],
        decreases IW - w,
    {
        let ghost rw = row[w as int];
        let mut bits = row[w];
        while bits != 0
            invariant
                w < IW,
                t.len() == INB,
                t0.len() == INB,
                rw == row[w as int],
                forall|e: int| 0 <= e < INB ==> #[trigger] t0[e] <= lim,
                lim + y <= u64::MAX,
                forall|e: int| 0 <= e < 64 * w ==> #[trigger] t[e] == t0[e] + (if ibit(*row, e) {
                    y as int
                } else {
                    0
                }),
                forall|e: int| 64 * (w + 1) <= e < INB ==> #[trigger] t[e] == t0[e],
                forall|e: int|
                    64 * w <= e < 64 * (w + 1) ==> #[trigger] t[e] == t0[e] + (if wbit(rw, e - 64 * w) && !wbit(bits, e - 64 * w) {
                        y as int
                    } else {
                        0
                    }),
                forall|j: int| #[trigger] wbit(bits, j) ==> wbit(rw, j),
            decreases bits,
        {
            proof {
                lemma_lowest(bits);
            }
            let k = bits.trailing_zeros() as usize;
            let e = 64 * w + k;
            let ghost b0 = bits;
            let ghost t1 = t@;
            let v = t[e];
            proof {
                assert(wbit(b0, k as int));
                assert(t1[e as int] == t0[e as int] + (if wbit(rw, e - 64 * w) && !wbit(b0, e - 64 * w) {
                    y as int
                } else {
                    0
                }));
                assert(t0[e as int] <= lim);
            }
            t.set(e, v + y);
            bits = bits & (bits - 1);
            proof {
                assert forall|e2: int| 64 * w <= e2 < 64 * (w + 1) implies #[trigger] t[e2] == t0[e2] + (if wbit(rw, e2 - 64 * w) && !wbit(
                    bits,
                    e2 - 64 * w,
                ) {
                    y as int
                } else {
                    0
                }) by {
                    assert(t1[e2] == t0[e2] + (if wbit(rw, e2 - 64 * w) && !wbit(b0, e2 - 64 * w) {
                        y as int
                    } else {
                        0
                    }));
                    assert(wbit(bits, e2 - 64 * w) == (wbit(b0, e2 - 64 * w) && e2 - 64 * w != k as int));
                    if e2 == e as int {
                        assert(wbit(rw, k as int));
                    }
                }
                assert forall|j: int| #[trigger] wbit(bits, j) implies wbit(rw, j) by {
                    assert(wbit(bits, j) == (wbit(b0, j) && j != k as int));
                }
            }
        }
        proof {
            assert forall|e2: int| 0 <= e2 < 64 * (w + 1) implies #[trigger] t[e2] == t0[e2] + (if ibit(*row, e2) {
                y as int
            } else {
                0
            }) by {
                if e2 >= 64 * w {
                    let j = e2 - 64 * w;
                    lemma_split64(w as int, j);
                    assert(!wbit(0u64, j)) by {
                        let s = j as u64;
                        assert((0u64 >> s) & 1u64 == 0u64) by (bit_vector);
                    }
                    assert(ibit(*row, e2) == wbit(rw, j));
                }
            }
        }
        w = w + 1;
    }
}

/// The greatest weight and the greatest number of rows of a dual that is used.
pub const YMAX: u64 = 0x100_0000_0000;

pub const DMAX: usize = 4096;

/// The values of a dual at a node.  The first value: 0, the values hold: the weighted room (second value), the
/// sum over q of max(0, SC - T) (third value), and T of every element in t.  1: a row of the dual holds more
/// elements of the prefix than its capacity.  2: the dual is not used (sizes or weights beyond their bounds).
#[verifier::loop_isolation(false)]
pub fn dual_eval(
    md: &IpModel,
    pset: &MSet,
    q: &MSet,
    dr: &Vec<u32>,
    dy: &Vec<u64>,
    t: &mut Vec<u64>,
    Ghost(p): Ghost<Seq<int>>,
) -> (res: (u8, u64, u64))
    requires
        md.model_ok(),
        old(t).len() == INB,
        pset_of(*pset, p),
        md.elems_ok(p),
        forall|x: int| #[trigger] ibit(*q, x) ==> x < md.nx,
    ensures
        final(t).len() == INB,
        res.0 == 0 ==> {
            &&& dual_ok(md, dr@, dy@)
            &&& res.1 as int == base(md, dr@, dy@, dr.len() as int, p)
            &&& res.2 as int == esum(mpred(*q), posf(md, dr@, dy@), INB as int)
            &&& forall|e: int| 0 <= e < INB ==> #[trigger] final(t)[e] as int == tval(md, dr@, dy@, dr.len() as int, e)
        },
        res.0 == 1 ==> exists|i: int| 0 <= i < md.rows.len() && #[trigger] md.rcount(p, i) > md.cap[i] as int,
{
    let m = dr.len();
    if dy.len() != m || m > DMAX {
        return (2, 0, 0);
    }
    let nrows = md.rows.len();
    let mut e: usize = 0;
    while e < INB
        invariant
            e <= INB,
            t.len() == INB,
            forall|e2: int| 0 <= e2 < e ==> #[trigger] t[e2] == 0,
        decreases INB - e,
    {
        t.set(e, 0);
        e = e + 1;
    }
    let mut bv: u64 = 0;
    let mut j: usize = 0;
    while j < m
        invariant
            j <= m,
            m == dr.len(),
            m == dy.len(),
            m <= DMAX,
            t.len() == INB,
            forall|j2: int| 0 <= j2 < j ==> (#[trigger] dr[j2] as int) < md.rows.len(),
            bv as int == base(md, dr@, dy@, j as int, p),
            bv <= j * 0x10000_0000_0000,
            forall|e2: int| 0 <= e2 < INB ==> #[trigger] t[e2] as int == tval(md, dr@, dy@, j as int, e2),
            forall|e2: int| 0 <= e2 < INB ==> #[trigger] t[e2] <= j * YMAX,
        decreases m - j,
    {
        let i = dr[j] as usize;
        let y = dy[j];
        if i >= nrows || y > YMAX {
            return (2, 0, 0);
        }
        let c = row_count(md, pset, i, Ghost(p));
        let cap = md.cap[i] as u32;
        if c > cap {
            proof {
                assert(md.rcount(p, i as int) > md.cap[i as int] as int);
            }
            return (1, 0, 0);
        }
        let room = (cap - c) as u64;
        proof {
            assert(y * room <= YMAX * 255) by (nonlinear_arith)
                requires
                    y <= YMAX,
                    room <= 255,
            ;
            assert(j * 0x10000_0000_0000 + 0x10000_0000_0000 == (j + 1) * 0x10000_0000_0000) by (nonlinear_arith);
            assert(j * 0x10000_0000_0000 <= 4096 * 0x10000_0000_0000) by (nonlinear_arith)
                requires
                    j <= 4096,
            ;
        }
        bv = bv + y * room;
        proof {
            assert(j * YMAX + YMAX == (j + 1) * YMAX) by (nonlinear_arith);
            assert(j * YMAX <= 4096 * YMAX) by (nonlinear_arith)
                requires
                    j <= 4096,
            ;
        }
        let ghost tj = t@;
        add_row(t, &md.rows[i], y, Ghost(j * YMAX));
        proof {
            assert forall|e2: int| 0 <= e2 < INB implies #[trigger] t[e2] as int == tval(md, dr@, dy@, j + 1, e2) && t[e2] <= (j + 1) * YMAX by {
                assert(t[e2] == tj[e2] + (if ibit(md.rows[i as int], e2) {
                    y as int
                } else {
                    0
                }));
                assert(tj[e2] as int == tval(md, dr@, dy@, j as int, e2));
                assert(tj[e2] <= j * YMAX);
            }
        }
        j = j + 1;
    }
    // the sum over q of max(0, SC - T): q has no element from nx on
    let mut qv: u64 = 0;
    let ghost gp = posf(md, dr@, dy@);
    let ghost qp = mpred(*q);
    let nx = md.nx;
    let mut e: usize = 0;
    while e < nx
        invariant
            e <= nx,
            nx <= INB,
            t.len() == INB,
            qv as int == esum(qp, gp, e as int),
            qv <= e * SC,
            forall|e2: int| 0 <= e2 < INB ==> #[trigger] t[e2] as int == tval(md, dr@, dy@, m as int, e2),
        decreases nx - e,
    {
        proof {
            assert(e * SC + SC == (e + 1) * SC) by (nonlinear_arith);
            assert(e * SC <= 576 * SC) by (nonlinear_arith)
                requires
                    e <= 576,
            ;
            assert(gp(e as int) == posv(tval(md, dr@, dy@, m as int, e as int)));
            assert(qp(e as int) == ibit(*q, e as int));
        }
        if i_get(q, e) {
            let v = t[e];
            if v < SC {
                qv = qv + (SC - v);
            }
        }
        e = e + 1;
    }
    proof {
        assert forall|e2: int| nx <= e2 < INB implies !#[trigger] qp(e2) by {
            assert(qp(e2) == ibit(*q, e2));
        }
        lemma_esum_gap(qp, gp, nx as int, INB as int);
    }
    (0, bv, qv)
}

} // verus!
