//! The reduction (stage R4 of PLAN_reduction.md): premise 1 of top.rs from the capacities of the rows and the
//! premises on the search for the admissible sets.
//!
//! A capacity is a statement about the decompositions of <3,3,3> into r terms with nonzero factors and pairwise
//! distinct first factors (`dec_distinct`): `cap_ok(ts, s, r, k)` says that at most k of the first factors lie in
//! the list s.
//! - A bound gives a capacity: `lb_ok(ts, s, l)` gives `cap_ok(ts, s, r, r - l)` (`lemma_cap_of_lb`; Tomar's
//!   Lemma 2.1).
//! - The first factors of a decomposition into 22 terms with nonzero factors are distinct, when every point has
//!   the bound 21 (`lemma_distinct`; his Corollary 3.2).
//! - A symmetry with a one-to-one map P carries a capacity from a list to every list that P maps onto it
//!   (`lemma_cap_transport`).
//! - The closure classes (his Section 6.1): when every set of more than k entries of s has more than kk[j]
//!   entries in some sub-list j with the capacity kk[j], s has the capacity k (`theorem_closure`; the count of the
//!   first factors against the sets of entries by `lemma_inj_count`, a pigeonhole lemma).
//!
//! `theorem_reduction`: the rank bound from the points, the capacities of the rows of the kept table, a table of
//! symmetries, and two premises on the search: every admissible sequence (22 distinct nonzero matrices within the
//! capacity of every row) has a symmetry in the table whose image is a listed sequence up to order
//! (`admis_complete`), and no listed sequence has a completion (`listed_refuted`).  A decomposition with 22 terms
//! or fewer is padded to 22 terms; its first factors are distinct and admissible; the symmetry sends it to a
//! decomposition whose first factors are a listed sequence in another order; so the listed sequence has a
//! completion.
//!
//! The type condition.  The route's search of case II (14 or more first factors of rank one) drops the sets whose
//! type Tomar's Corollary 4.6 excludes (`type_excluded`; admis --typecut).  With the flag tc, `admissible` has
//! that condition, so the premise on the search asks less, and the theorem needs one more premise, `types_ok`: no
//! decomposition into 22 terms has an excluded type.  That is Tomar's Corollary 4.6, from his Lean proof; this
//! crate does not prove it.  Without the flag the theorem is for a search with no type condition.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::quot::*;
use crate::raise::*;
use crate::ladder::*;
use crate::ip_leaf::*;
use crate::ip_sym::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{trow, mask_of, lemma_mask_of_bit};
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm3, mm3_row, decomp_of, rank_le, rank_ge_23, nonzero_terms, completion_of, has_completion,
    lemma_drop_zero_terms};

verus! {

// ---------------------------------------------------------------- counts

/// The number of the first r entries of a that are in the list s.
pub open spec fn cnt_in(s: Seq<u16>, a: Seq<u16>, r: int) -> nat
    decreases r,
{
    if r <= 0 {
        0
    } else {
        cnt_in(s, a, r - 1) + if s.contains(a[r - 1]) {
            1nat
        } else {
            0nat
        }
    }
}

/// A predicate that holds exactly on the terms whose first factor is in s counts them.
pub proof fn lemma_cnt_in_is(s: Seq<u16>, a: Seq<u16>, r: int, p: spec_fn(int) -> bool)
    requires
        0 <= r,
        forall|t: int| 0 <= t < r ==> #[trigger] p(t) == s.contains(a[t]),
    ensures
        ccount(p, r) == cnt_in(s, a, r),
    decreases r,
{
    if r > 0 {
        lemma_cnt_in_is(s, a, r - 1, p);
    }
}

pub proof fn lemma_ccount_mono(p: spec_fn(int) -> bool, m: int, n: int)
    requires
        0 <= m <= n,
    ensures
        ccount(p, m) <= ccount(p, n),
    decreases n - m,
{
    if m < n {
        lemma_ccount_mono(p, m, n - 1);
    }
}

/// Without one of its members, a predicate counts one less.
pub proof fn lemma_ccount_remove(p: spec_fn(int) -> bool, r: int, t0: int)
    requires
        0 <= t0 < r,
        p(t0),
    ensures
        ccount(p, r) == ccount(|t: int| p(t) && t != t0, r) + 1,
    decreases r,
{
    let p2 = |t: int| p(t) && t != t0;
    if t0 == r - 1 {
        assert forall|t: int| 0 <= t < r - 1 implies #[trigger] p(t) == p2(t) by {
        }
        lemma_ccount_agree(p, p2, r - 1);
    } else {
        lemma_ccount_remove(p, r - 1, t0);
    }
}

/// **Pigeonhole**: a one-to-one map from the members of p below r into the members of q below n shows that p has
/// no more members than q.
pub proof fn lemma_inj_count(p: spec_fn(int) -> bool, r: int, q: spec_fn(int) -> bool, n: int, f: spec_fn(int) -> int)
    requires
        0 <= r,
        0 <= n,
        forall|t: int| 0 <= t < r && #[trigger] p(t) ==> 0 <= f(t) < n && q(f(t)),
        forall|t1: int, t2: int| 0 <= t1 < r && 0 <= t2 < r && #[trigger] p(t1) && #[trigger] p(t2) && f(t1) == f(t2) ==> t1 == t2,
    ensures
        ccount(p, r) <= ccount(q, n),
    decreases n,
{
    if n == 0 {
        assert forall|t: int| 0 <= t < r implies !#[trigger] p(t) by {
        }
        lemma_ccount_false(p, r);
    } else {
        if exists|t: int| 0 <= t < r && #[trigger] p(t) && f(t) == n - 1 {
            let t0 = choose|t: int| 0 <= t < r && #[trigger] p(t) && f(t) == n - 1;
            let p2 = |t: int| p(t) && t != t0;
            assert forall|t: int| 0 <= t < r && #[trigger] p2(t) implies 0 <= f(t) < n - 1 && q(f(t)) by {
                assert(p(t));
                if f(t) == n - 1 {
                    assert(p(t0));
                    assert(t == t0);
                }
            }
            assert forall|t1: int, t2: int| 0 <= t1 < r && 0 <= t2 < r && #[trigger] p2(t1) && #[trigger] p2(t2) && f(t1) == f(
                t2,
            ) implies t1 == t2 by {
                assert(p(t1) && p(t2));
            }
            lemma_inj_count(p2, r, q, n - 1, f);
            lemma_ccount_remove(p, r, t0);
            assert(q(n - 1));
        } else {
            assert forall|t: int| 0 <= t < r && #[trigger] p(t) implies 0 <= f(t) < n - 1 && q(f(t)) by {
            }
            lemma_inj_count(p, r, q, n - 1, f);
        }
    }
}

// ---------------------------------------------------------------- capacities

/// The first r entries of a are pairwise distinct.
pub open spec fn distinct(a: Seq<u16>, r: int) -> bool {
    forall|t1: int, t2: int| 0 <= t1 < t2 < r ==> #[trigger] a[t1] != #[trigger] a[t2]
}

/// (a, b, c) is a decomposition of ts into r terms with nonzero 9-bit factors and pairwise distinct first factors.
pub open spec fn dec_distinct(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    &&& decomp_mod(ts, Seq::<u16>::empty(), a, b, c, r)
    &&& forall|t: int| 0 <= t < r ==> 1 <= #[trigger] a[t] < 512
    &&& nz_pairs(b, c, r)
    &&& distinct(a, r)
}

/// **The capacity k of the list s at r terms**: every decomposition of ts into r terms with nonzero factors and
/// distinct first factors has at most k first factors in s.
pub open spec fn cap_ok(ts: Seq<u16>, s: Seq<u16>, r: int, k: int) -> bool {
    forall|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| #[trigger] dec_distinct(ts, a, b, c, r) ==> cnt_in(s, a, r) <= k
}

/// With the bound l of s, at most r - l first factors of a decomposition into r terms with nonzero factors lie in
/// s (lemma cap, with the named count).
pub proof fn lemma_cnt_of_lb(ts: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, l: int)
    requires
        lb_ok(ts, s, l),
        decomp_mod(ts, Seq::<u16>::empty(), a, b, c, r),
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] a[t] < 512,
        nz_pairs(b, c, r),
    ensures
        cnt_in(s, a, r) <= r - l,
{
    assert(holds_all(s, Seq::<u16>::empty()));
    lemma_cap(ts, Seq::<u16>::empty(), s, a, b, c, r, l);
    let p = |t: int| s.contains(a[t]);
    lemma_cnt_in_is(s, a, r, p);
}

/// **A bound gives a capacity** (Tomar's Lemma 2.1 at r terms).
pub proof fn lemma_cap_of_lb(ts: Seq<u16>, s: Seq<u16>, r: int, l: int)
    requires
        lb_ok(ts, s, l),
        0 <= r,
    ensures
        cap_ok(ts, s, r, r - l),
{
    assert forall|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| #[trigger] dec_distinct(ts, a, b, c, r) implies cnt_in(s, a, r)
        <= r - l by {
        lemma_cnt_of_lb(ts, s, a, b, c, r, l);
    }
}

pub proof fn lemma_cnt_in_mono(s: Seq<u16>, a: Seq<u16>, m: int, n: int)
    requires
        0 <= m <= n,
    ensures
        cnt_in(s, a, m) <= cnt_in(s, a, n),
    decreases n - m,
{
    if m < n {
        lemma_cnt_in_mono(s, a, m, n - 1);
    }
}

/// Two terms with first factors in s make the count at least 2.
pub proof fn lemma_cnt_two(s: Seq<u16>, a: Seq<u16>, r: int, t1: int, t2: int)
    requires
        0 <= t1 < t2 < r,
        s.contains(a[t1]),
        s.contains(a[t2]),
    ensures
        cnt_in(s, a, r) >= 2,
{
    lemma_cnt_in_mono(s, a, t2 + 1, r);
    lemma_cnt_in_mono(s, a, t1 + 1, t2);
    assert(cnt_in(s, a, t2 + 1) == cnt_in(s, a, t2) + 1);
    assert(cnt_in(s, a, t1 + 1) == cnt_in(s, a, t1) + 1);
}

/// Every point has the bound 21: the subspace {0, v} of each nonzero matrix v.
pub open spec fn points_ok(ts: Seq<u16>) -> bool {
    forall|v: u16| 1 <= v < 512 ==> lb_ok(ts, #[trigger] seq![v], 21)
}

/// **The first factors are distinct** (Tomar's Corollary 3.2): two equal first factors of a decomposition into 22
/// terms would leave 20 terms modulo their point.
pub proof fn lemma_distinct(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>)
    requires
        points_ok(ts),
        decomp_mod(ts, Seq::<u16>::empty(), a, b, c, 22),
        forall|t: int| 0 <= t < 22 ==> 1 <= #[trigger] a[t] < 512,
        nz_pairs(b, c, 22),
    ensures
        distinct(a, 22),
{
    assert forall|t1: int, t2: int| 0 <= t1 < t2 < 22 implies #[trigger] a[t1] != #[trigger] a[t2] by {
        if a[t1] == a[t2] {
            let v = a[t1];
            let u = seq![v];
            assert(u[0] == v);
            assert(1 <= v < 512);
            assert(lb_ok(ts, u, 21));
            lemma_cnt_of_lb(ts, u, a, b, c, 22, 21);
            assert(u.contains(a[t1]) && u.contains(a[t2]));
            lemma_cnt_two(u, a, 22, t1, t2);
        }
    }
}

// ---------------------------------------------------------------- a capacity along a symmetry

/// **A capacity moves along the group**: a symmetry with a one-to-one P that maps the list u onto the list k (as
/// sets) gives u every capacity of k.
pub proof fn lemma_cap_transport(
    ts: Seq<u16>,
    u: Seq<u16>,
    k: Seq<u16>,
    r: int,
    n: int,
    prow: Seq<u16>,
    bs: Seq<u16>,
    cs: Seq<u16>,
    sw: bool,
)
    requires
        sym_wit(ts, 9, prow, bs, cs, sw),
        injective9(prow),
        cap_ok(ts, k, r, n),
        holds_all(k, qseq(prow, 9, u)),
        holds_all(qseq(prow, 9, u), k),
        forall|j: int| 0 <= j < u.len() ==> #[trigger] u[j] < 512,
    ensures
        cap_ok(ts, u, r, n),
{
    let pu = qseq(prow, 9, u);
    let em = Seq::<u16>::empty();
    assert forall|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| #[trigger] dec_distinct(ts, a, b, c, r) implies cnt_in(u, a, r)
        <= n by {
        let out = lemma_transport(ts, em, a, b, c, r, prow, bs, cs, sw);
        let pa = qseq(prow, 9, a);
        assert(qseq(prow, 9, em) =~= em);
        lemma_qval_zero(prow);
        assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] pa[t] < 512 by {
            lemma_qval_lt512(prow, a[t]);
            assert(pa[t] == qval(prow, 9, a[t]));
            assert(1 <= a[t] < 512);
            if pa[t] == 0u16 {
                assert(qval(prow, 9, a[t]) == qval(prow, 9, 0u16));
            }
        }
        assert forall|t1: int, t2: int| 0 <= t1 < t2 < r implies #[trigger] pa[t1] != #[trigger] pa[t2] by {
            assert(pa[t1] == qval(prow, 9, a[t1]) && pa[t2] == qval(prow, 9, a[t2]));
            assert(1 <= a[t1] < 512 && 1 <= a[t2] < 512);
            assert(a[t1] != a[t2]);
        }
        assert(dec_distinct(ts, pa, out.0, out.1, r));
        assert(cnt_in(k, pa, r) <= n);
        // the terms of a in u are the terms of pa in k
        let p = |t: int| u.contains(a[t]);
        let q = |t: int| k.contains(pa[t]);
        assert forall|t: int| 0 <= t < r implies #[trigger] p(t) == q(t) by {
            assert(pa[t] == qval(prow, 9, a[t]));
            assert(1 <= a[t] < 512);
            if u.contains(a[t]) {
                let j = choose|j: int| 0 <= j < u.len() && u[j] == a[t];
                assert(pu[j] == pa[t]);
                assert(k.contains(pu[j]));
            }
            if k.contains(pa[t]) {
                let j = choose|j: int| 0 <= j < k.len() && k[j] == pa[t];
                assert(pu.contains(k[j]));
                let i = choose|i: int| 0 <= i < pu.len() && pu[i] == k[j];
                assert(pu[i] == qval(prow, 9, u[i]));
                assert(u[i] < 512);
                assert(u[i] == a[t]);
            }
        }
        lemma_ccount_agree(p, q, r);
        lemma_cnt_in_is(u, a, r, p);
        lemma_cnt_in_is(k, pa, r, q);
    }
}

// ---------------------------------------------------------------- the closure classes

/// The number of the bits below n of w.
pub open spec fn cbits(w: u16, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        cbits(w, n - 1) + if bit(w, n - 1) {
            1nat
        } else {
            0nat
        }
    }
}

pub proof fn lemma_cbits_is(w: u16, n: int, q: spec_fn(int) -> bool)
    requires
        0 <= n,
        forall|i: int| 0 <= i < n ==> #[trigger] q(i) == bit(w, i),
    ensures
        ccount(q, n) == cbits(w, n),
    decreases n,
{
    if n > 0 {
        lemma_cbits_is(w, n - 1, q);
    }
}

/// Some term below r has the first factor v.
pub open spec fn a_has(a: Seq<u16>, r: int, v: u16) -> bool {
    exists|t: int| 0 <= t < r && #[trigger] a[t] == v
}

/// sm[j] marks the entries of s that are in the sub-list j.
pub open spec fn marks_ok(s: Seq<u16>, subs: Seq<Seq<u16>>, sm: Seq<u16>) -> bool {
    &&& sm.len() == subs.len()
    &&& forall|j: int, i: int| 0 <= j < subs.len() && 0 <= i < s.len() ==> #[trigger] bit(sm[j], i) == subs[j].contains(#[trigger] s[i])
}

/// **The closure test**: every set w of entries of s with more than k members has more than kk[j] members in some
/// sub-list j.
pub open spec fn closure_ok(n: int, k: int, sm: Seq<u16>, kk: Seq<int>) -> bool {
    forall|w: u16| #[trigger] cbits(w, n) > k ==> exists|j: int| 0 <= j < sm.len() && cbits(w & #[trigger] sm[j], n) > kk[j]
}

/// **The capacity of a closure class** (Tomar's Section 6.1): with distinct first factors, a list whose every set
/// of more than k entries breaks the capacity of a sub-list has the capacity k.
pub proof fn theorem_closure(ts: Seq<u16>, s: Seq<u16>, r: int, k: int, subs: Seq<Seq<u16>>, sm: Seq<u16>, kk: Seq<int>)
    requires
        0 <= r,
        s.len() <= 15,
        distinct(s, s.len() as int),
        marks_ok(s, subs, sm),
        kk.len() == subs.len(),
        forall|j: int| 0 <= j < subs.len() ==> cap_ok(ts, #[trigger] subs[j], r, kk[j]),
        closure_ok(s.len() as int, k, sm, kk),
    ensures
        cap_ok(ts, s, r, k),
{
    let n = s.len() as int;
    assert forall|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| #[trigger] dec_distinct(ts, a, b, c, r) implies cnt_in(s, a, r)
        <= k by {
        if cnt_in(s, a, r) > k {
            let hf = |i: int| a_has(a, r, s[i]);
            let w = mask_of(hf, 0, n);
            assert forall|i: int| 0 <= i < n implies #[trigger] bit(w, i) == a_has(a, r, s[i]) by {
                lemma_mask_of_bit(hf, 0, n, i);
            }
            // the first factors in s against the marked entries of s
            let p = |t: int| s.contains(a[t]);
            let q = |i: int| bit(w, i);
            let f = |t: int| choose|i: int| 0 <= i < n && s[i] == a[t];
            assert forall|t: int| 0 <= t < r && #[trigger] p(t) implies 0 <= f(t) < n && q(f(t)) by {
                let i = f(t);
                assert(0 <= i < n && s[i] == a[t]);
                assert(a_has(a, r, s[i]));
            }
            assert forall|t1: int, t2: int| 0 <= t1 < r && 0 <= t2 < r && #[trigger] p(t1) && #[trigger] p(t2) && f(t1) == f(t2) implies t1
                == t2 by {
                let i1 = f(t1);
                let i2 = f(t2);
                assert(0 <= i1 < n && s[i1] == a[t1]);
                assert(0 <= i2 < n && s[i2] == a[t2]);
                if t1 < t2 {
                    assert(a[t1] != a[t2]);
                }
                if t2 < t1 {
                    assert(a[t2] != a[t1]);
                }
            }
            lemma_inj_count(p, r, q, n, f);
            lemma_cnt_in_is(s, a, r, p);
            lemma_cbits_is(w, n, q);
            assert(cbits(w, n) > k);
            let j = choose|j: int| 0 <= j < sm.len() && cbits(w & #[trigger] sm[j], n) > kk[j];
            // the marked entries in the sub-list against the first factors in the sub-list
            let w2 = w & sm[j];
            let p2 = |i: int| bit(w2, i);
            let q2 = |t: int| subs[j].contains(a[t]);
            let f2 = |i: int| choose|t: int| 0 <= t < r && #[trigger] a[t] == s[i];
            assert forall|i: int| 0 <= i < n implies #[trigger] bit(w2, i) == (bit(w, i) && bit(sm[j], i)) by {
                let x = w;
                let y = sm[j];
                let ti = i as u16;
                assert((((x & y) >> ti) & 1u16 == 1u16) == (((x >> ti) & 1u16 == 1u16) && ((y >> ti) & 1u16 == 1u16)))
                    by (bit_vector);
            }
            assert forall|i: int| 0 <= i < n && #[trigger] p2(i) implies 0 <= f2(i) < r && q2(f2(i)) by {
                assert(bit(w, i) && bit(sm[j], i));
                assert(a_has(a, r, s[i]));
                let t = f2(i);
                assert(0 <= t < r && a[t] == s[i]);
                assert(subs[j].contains(s[i]));
            }
            assert forall|i1: int, i2: int| 0 <= i1 < n && 0 <= i2 < n && #[trigger] p2(i1) && #[trigger] p2(i2) && f2(i1) == f2(i2) implies i1
                == i2 by {
                assert(bit(w, i1) && bit(w, i2));
                assert(a_has(a, r, s[i1]) && a_has(a, r, s[i2]));
                let t1 = f2(i1);
                let t2 = f2(i2);
                assert(a[t1] == s[i1] && a[t2] == s[i2]);
                if i1 < i2 {
                    assert(s[i1] != s[i2]);
                }
                if i2 < i1 {
                    assert(s[i2] != s[i1]);
                }
            }
            lemma_inj_count(p2, n, q2, r, f2);
            lemma_cbits_is(w2, n, p2);
            lemma_cnt_in_is(subs[j], a, r, q2);
            assert(cap_ok(ts, subs[j], r, kk[j]));
            assert(cnt_in(subs[j], a, r) <= kk[j]);
            assert(false);
        }
    }
}

// ---------------------------------------------------------------- the types of the first factors

/// Row i of the 3x3 matrix v (bit 3 i + j is the entry (i, j)).
pub open spec fn mrow(v: u16, i: int) -> u16 {
    (v >> ((3 * i) as u16)) & 7u16
}

/// The rank over F2 of the 3x3 matrix v, by its rows.
pub open spec fn rank3(v: u16) -> int {
    let r0 = mrow(v, 0);
    let r1 = mrow(v, 1);
    let r2 = mrow(v, 2);
    if r0 == 0 && r1 == 0 && r2 == 0 {
        0
    } else if r0 != 0 && r1 != 0 && r0 != r1 && r2 != 0 && r2 != r0 && r2 != r1 && r2 != (r0 ^ r1) {
        3
    } else if (r0 == 0 || r1 == 0 || r0 == r1) && (r0 == 0 || r2 == 0 || r0 == r2) && (r1 == 0 || r2 == 0 || r1 == r2) {
        1
    } else {
        2
    }
}

/// The number of the first r entries of a that have the rank k.
pub open spec fn cnt_rank(a: Seq<u16>, r: int, k: int) -> nat
    decreases r,
{
    if r <= 0 {
        0
    } else {
        cnt_rank(a, r - 1, k) + if rank3(a[r - 1]) == k {
            1nat
        } else {
            0nat
        }
    }
}

/// **The types that Tomar's Corollary 4.6 excludes** at 22 terms, by the numbers n2 and n3 of first factors of
/// rank two and three (admis's type_excluded, his --typecut): the ranks sum to less than 28, or the type is
/// (19,0,3), (18,2,2), (17,4,1), (17,3,2) or (18,1,3).
pub open spec fn type_excluded(n2: int, n3: int) -> bool {
    let dl = n2 + 2 * n3 - 5;
    dl < 1 || (dl == 1 && (n3 >= 3 || (n3 >= 2 && n2 >= 2) || (n3 >= 1 && n2 >= 4))) || (n2 == 3 && n3 == 2) || (n2 == 1
        && n3 == 3)
}

/// The type of the first 22 entries of a is excluded.
pub open spec fn bad_type(a: Seq<u16>) -> bool {
    type_excluded(cnt_rank(a, 22, 2) as int, cnt_rank(a, 22, 3) as int)
}

/// **The premise on the types** (Tomar's Corollary 4.6, from his Lean proof): no decomposition of ts into 22 terms
/// with nonzero factors and distinct first factors has an excluded type.
pub open spec fn types_ok(ts: Seq<u16>) -> bool {
    forall|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| #[trigger] dec_distinct(ts, a, b, c, 22) ==> !bad_type(a)
}

// ---------------------------------------------------------------- the main theorem

/// The rows of the kept table have their capacities at 22 terms.
pub open spec fn kept_ok(ts: Seq<u16>, rows: Seq<Seq<u16>>, caps: Seq<int>) -> bool {
    &&& caps.len() == rows.len()
    &&& forall|i: int| 0 <= i < rows.len() ==> cap_ok(ts, #[trigger] rows[i], 22, caps[i])
}

/// **An admissible sequence** (Tomar's Definition 6.1, without the condition on the lines of class 479): 22
/// distinct nonzero matrices with at most caps[i] of them in row i, for every row of the table; and with the flag
/// tc, as in the route's search of case II: when 14 or more of them have rank one, their type is not excluded.
pub open spec fn admissible(rows: Seq<Seq<u16>>, caps: Seq<int>, tc: bool, a: Seq<u16>) -> bool {
    &&& a.len() == 22
    &&& forall|t: int| 0 <= t < 22 ==> 1 <= #[trigger] a[t] < 512
    &&& distinct(a, 22)
    &&& forall|i: int| 0 <= i < rows.len() ==> cnt_in(#[trigger] rows[i], a, 22) <= caps[i]
    &&& tc && cnt_rank(a, 22, 1) >= 14 ==> !bad_type(a)
}

/// Every symmetry of the table is a symmetry of the target with a one-to-one map on the first factors.
pub open spec fn gtab_ok(ts: Seq<u16>, gtab: Seq<SymW>) -> bool {
    forall|g: int|
        0 <= g < gtab.len() ==> sym_wit(ts, 9, (#[trigger] gtab[g]).prow@, gtab[g].bs@, gtab[g].cs@, gtab[g].sw)
            && injective9(gtab[g].prow@)
}

/// Some listed sequence has the entries of pa, in some order.
pub open spec fn img_listed(listed: spec_fn(Seq<u16>) -> bool, pa: Seq<u16>) -> bool {
    exists|l: Seq<u16>|
        #[trigger] listed(l) && l.len() == pa.len() && distinct(l, l.len() as int) && holds_all(l, pa) && holds_all(pa, l)
}

/// **The premise on the search for the admissible sets**: every admissible sequence has a symmetry in the table
/// whose image is a listed sequence, up to the order of its entries.
pub open spec fn admis_complete(
    rows: Seq<Seq<u16>>,
    caps: Seq<int>,
    tc: bool,
    gtab: Seq<SymW>,
    listed: spec_fn(Seq<u16>) -> bool,
) -> bool {
    forall|a: Seq<u16>|
        #[trigger] admissible(rows, caps, tc, a) ==> exists|g: int|
            0 <= g < gtab.len() && #[trigger] img_listed(listed, qseq(gtab[g].prow@, 9, a))
}

/// **Premise 2 for the listed sequences**: none has a completion.
pub open spec fn listed_refuted(ts: Seq<u16>, listed: spec_fn(Seq<u16>) -> bool) -> bool {
    forall|l: Seq<u16>| #[trigger] listed(l) ==> !has_completion(ts, l)
}

/// Two sequences of distinct entries with the same entries: a completion of one gives a completion of the other.
pub proof fn lemma_completion_same(ts: Seq<u16>, a: Seq<u16>, l: Seq<u16>)
    requires
        has_completion(ts, a),
        l.len() == a.len(),
        distinct(a, a.len() as int),
        distinct(l, l.len() as int),
        holds_all(a, l),
        holds_all(l, a),
    ensures
        has_completion(ts, l),
{
    let n = a.len() as int;
    let s = |u: int| choose|t: int| 0 <= t < n && a[t] == l[u];
    let si = |t: int| choose|u: int| 0 <= u < n && l[u] == a[t];
    assert forall|u: int| 0 <= u < n implies 0 <= #[trigger] s(u) < n && a[s(u)] == l[u] by {
        assert(a.contains(l[u]));
    }
    assert forall|t: int| 0 <= t < n implies 0 <= #[trigger] si(t) < n && l[si(t)] == a[t] by {
        assert(l.contains(a[t]));
    }
    assert forall|t: int| 0 <= t < n implies 0 <= #[trigger] s(t) < n && si(s(t)) == t by {
        let t2 = s(t);
        assert(0 <= t2 < n && a[t2] == l[t]);
        let u2 = si(t2);
        assert(0 <= u2 < n && l[u2] == a[t2]);
        if u2 < t {
            assert(l[u2] != l[t]);
        }
        if t < u2 {
            assert(l[t] != l[u2]);
        }
    }
    assert forall|u: int| 0 <= u < n implies 0 <= #[trigger] si(u) < n && s(si(u)) == u by {
        let u2 = si(u);
        assert(0 <= u2 < n && l[u2] == a[u]);
        let t2 = s(u2);
        assert(0 <= t2 < n && a[t2] == l[u2]);
        if t2 < u {
            assert(a[t2] != a[u]);
        }
        if u < t2 {
            assert(a[u] != a[t2]);
        }
    }
    lemma_completion_perm(ts, a, l, s, si);
}

/// **The reduction**: <3,3,3> has no decomposition with 22 terms or fewer, from the bound 21 of the points, the
/// capacities of the rows of the kept table, the table of symmetries, the two premises on the search for the
/// admissible sets, and, when the search has the type condition (tc), the premise on the types.
pub proof fn theorem_reduction(
    ts0: Seq<u16>,
    rows: Seq<Seq<u16>>,
    caps: Seq<int>,
    tc: bool,
    gtab: Seq<SymW>,
    listed: spec_fn(Seq<u16>) -> bool,
)
    requires
        is_mm3(ts0),
        points_ok(ts0),
        kept_ok(ts0, rows, caps),
        gtab_ok(ts0, gtab),
        tc ==> types_ok(ts0),
        admis_complete(rows, caps, tc, gtab, listed),
        listed_refuted(ts0, listed),
    ensures
        rank_ge_23(),
{
    let em = Seq::<u16>::empty();
    assert forall|ts: Seq<u16>, r: int| is_mm3(ts) && 0 <= r <= 22 implies !#[trigger] rank_le(ts, r) by {
        if rank_le(ts, r) {
            lemma_mm3_unique(ts, ts0);
            let (a, b, c) = choose|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| decomp_of(ts, a, b, c, r);
            let out = lemma_drop_zero_terms(ts, a, b, c, r);
            let a2 = out.0;
            let b2 = out.1;
            let c2 = out.2;
            let r2 = out.3;
            assert(decomp_of(ts, a2, b2, c2, r2));
            assert(nonzero_terms(a2, b2, c2, r2));
            if r2 == 0 {
                // <3,3,3> is not zero
                assert(trow(ts, 0, 0) == mm3_row(0, 0));
                assert(trow(ts, 0, 0) == tsum(sterm(a2, b2, c2, 0, 0), 0, 0));
                assert((1u16 << 0u16) == 1u16) by (bit_vector);
                assert(false);
            }
            lemma_mod_of_decomp(ts, a2, b2, c2, r2);
            assert forall|t: int| 0 <= t < r2 implies 1 <= #[trigger] a2[t] < 512 && !em.contains(a2[t]) by {
                assert(a2[t] != 0 && b2[t] != 0 && c2[t] != 0);
                assert(a2[t] < 512 && b2[t] < 512 && c2[t] < 512);
            }
            assert forall|t: int| 0 <= t < r2 implies 1 <= #[trigger] b2[t] < 512 && 1 <= c2[t] < 512 by {
                assert(a2[t] != 0 && b2[t] != 0 && c2[t] != 0);
                assert(a2[t] < 512 && b2[t] < 512 && c2[t] < 512);
            }
            let p3 = lemma_pad(ts, em, a2, b2, c2, r2, 22);
            let a3 = p3.0;
            let b3 = p3.1;
            let c3 = p3.2;
            assert forall|t: int| 0 <= t < 22 implies 1 <= #[trigger] a3[t] < 512 by {
            }
            lemma_distinct(ts, a3, b3, c3);
            assert(dec_distinct(ts, a3, b3, c3, 22));
            assert forall|i: int| 0 <= i < rows.len() implies cnt_in(#[trigger] rows[i], a3, 22) <= caps[i] by {
                assert(cap_ok(ts, rows[i], 22, caps[i]));
            }
            assert(admissible(rows, caps, tc, a3));
            let g = choose|g: int| 0 <= g < gtab.len() && #[trigger] img_listed(listed, qseq(gtab[g].prow@, 9, a3));
            let prow = gtab[g].prow@;
            let pa = qseq(prow, 9, a3);
            let l = choose|l: Seq<u16>|
                #[trigger] listed(l) && l.len() == pa.len() && distinct(l, l.len() as int) && holds_all(l, pa) && holds_all(pa, l);
            // the symmetry sends the decomposition to one with the first factors pa
            let t4 = lemma_transport(ts, em, a3, b3, c3, 22, prow, gtab[g].bs@, gtab[g].cs@, gtab[g].sw);
            assert(qseq(prow, 9, em) =~= em);
            assert forall|t: int| 0 <= t < 22 implies #[trigger] pa[t] < 512 by {
                lemma_qval_lt512(prow, a3[t]);
            }
            lemma_decomp_of_mod(ts, pa, t4.0, t4.1, 22);
            assert(completion_of(ts, pa, t4.0, t4.1));
            assert(has_completion(ts, pa));
            assert forall|t1: int, t2: int| 0 <= t1 < t2 < 22 implies #[trigger] pa[t1] != #[trigger] pa[t2] by {
                assert(pa[t1] == qval(prow, 9, a3[t1]) && pa[t2] == qval(prow, 9, a3[t2]));
                assert(1 <= a3[t1] < 512 && 1 <= a3[t2] < 512);
                assert(a3[t1] != a3[t2]);
            }
            lemma_completion_same(ts, pa, l);
            assert(false);
        }
    }
}

} // verus!
