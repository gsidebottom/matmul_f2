//! Counts of the terms of a sequence that satisfy a predicate, over parts of the sequence (stage 2 of
//! PLAN_ipenum.md): the count splits at an index, it is at least 1 or 2 when one or two terms satisfy the
//! predicate, and the terms with p and with not p make up the length.

use vstd::prelude::*;
use crate::ip_bits::*;

verus! {

/// The count splits at index k.
pub proof fn lemma_scount_split_at(s: Seq<int>, k: int, p: spec_fn(int) -> bool)
    requires
        0 <= k <= s.len(),
    ensures
        scount(s, p) == scount(s.subrange(0, k), p) + scount(s.subrange(k, s.len() as int), p),
{
    assert(s =~= s.subrange(0, k) + s.subrange(k, s.len() as int));
    lemma_scount_concat(s.subrange(0, k), s.subrange(k, s.len() as int), p);
}

/// One term with p gives a count of at least 1.
pub proof fn lemma_scount_ge1(s: Seq<int>, p: spec_fn(int) -> bool, i: int)
    requires
        0 <= i < s.len(),
        p(s[i]),
    ensures
        scount(s, p) >= 1,
    decreases s.len(),
{
    if i < s.len() - 1 {
        assert(s.drop_last()[i] == s[i]);
        lemma_scount_ge1(s.drop_last(), p, i);
    }
}

/// Two terms with p give a count of at least 2.
pub proof fn lemma_scount_ge2(s: Seq<int>, p: spec_fn(int) -> bool, i: int, j: int)
    requires
        0 <= i < j < s.len(),
        p(s[i]),
        p(s[j]),
    ensures
        scount(s, p) >= 2,
    decreases s.len(),
{
    assert(s.drop_last()[i] == s[i]);
    if j == s.len() - 1 {
        lemma_scount_ge1(s.drop_last(), p, i);
    } else {
        assert(s.drop_last()[j] == s[j]);
        lemma_scount_ge2(s.drop_last(), p, i, j);
    }
}

/// The predicate that always holds.
pub open spec fn truep() -> spec_fn(int) -> bool {
    |x: int| true
}

/// The predicate not p.
pub open spec fn notp(p: spec_fn(int) -> bool) -> spec_fn(int) -> bool {
    |x: int| !p(x)
}

/// The terms with p and the terms without p make up the length.
pub proof fn lemma_scount_compl(s: Seq<int>, p: spec_fn(int) -> bool)
    ensures
        scount(s, p) + scount(s, notp(p)) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_scount_compl(s.drop_last(), p);
        assert(notp(p)(s.last()) == !p(s.last()));
    }
}

/// The terms with p are those with p and q, and those with p and not q.
pub proof fn lemma_scount_split(s: Seq<int>, p: spec_fn(int) -> bool, q: spec_fn(int) -> bool)
    ensures
        scount(s, p) == scount(s, andp(p, q)) + scount(s, andnp(p, q)),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_scount_split(s.drop_last(), p, q);
        assert(andp(p, q)(s.last()) == (p(s.last()) && q(s.last())));
        assert(andnp(p, q)(s.last()) == (p(s.last()) && !q(s.last())));
    }
}

/// A predicate that implies another on the terms of s holds for at most as many terms.
pub proof fn lemma_scount_mono(s: Seq<int>, p: spec_fn(int) -> bool, q: spec_fn(int) -> bool)
    requires
        forall|t: int| 0 <= t < s.len() && #[trigger] p(s[t]) ==> q(s[t]),
    ensures
        scount(s, p) <= scount(s, q),
    decreases s.len(),
{
    if s.len() > 0 {
        let s2 = s.drop_last();
        assert forall|t: int| 0 <= t < s2.len() && #[trigger] p(s2[t]) implies q(s2[t]) by {
            assert(s2[t] == s[t]);
        }
        lemma_scount_mono(s2, p, q);
        assert(s.last() == s[s.len() - 1]);
    }
}

/// The count of a one-term sequence.
pub proof fn lemma_scount_one(x: int, p: spec_fn(int) -> bool)
    ensures
        scount(seq![x], p) == if p(x) {
            1nat
        } else {
            0nat
        },
{
    let e = seq![x].drop_last();
    assert(e.len() == 0);
    assert(scount(e, p) == 0);
    assert(seq![x].last() == x);
}

/// f extends a prefix of length d, and the term at d starts its rest: the count over f is the count over the
/// prefix, the term at d, and the terms after it.
pub proof fn lemma_scount_parts(f: Seq<int>, d: int, p: spec_fn(int) -> bool)
    requires
        0 <= d < f.len(),
    ensures
        scount(f, p) == scount(f.subrange(0, d), p) + (if p(f[d]) {
            1nat
        } else {
            0nat
        }) + scount(f.subrange(d + 1, f.len() as int), p),
{
    lemma_scount_split_at(f, d, p);
    let rest = f.subrange(d, f.len() as int);
    assert(rest =~= seq![f[d]] + f.subrange(d + 1, f.len() as int));
    lemma_scount_concat(seq![f[d]], f.subrange(d + 1, f.len() as int), p);
    lemma_scount_one(f[d], p);
}

/// The prefix of a strictly increasing sequence with one more term.
pub proof fn lemma_incr_push(s: Seq<int>, x: int)
    requires
        incr(s),
        s.len() == 0 || s.last() < x,
    ensures
        incr(s.push(x)),
{
    assert forall|i: int, j: int| 0 <= i < j < s.push(x).len() implies s.push(x)[i] < s.push(x)[j] by {
        if j == s.len() {
            if i < s.len() - 1 {
                assert(s[i] < s[s.len() - 1]);
            }
        }
    }
}

/// The terms of a part of a strictly increasing sequence.
pub proof fn lemma_incr_sub(s: Seq<int>, a: int, b: int)
    requires
        incr(s),
        0 <= a <= b <= s.len(),
    ensures
        incr(s.subrange(a, b)),
{
    assert forall|i: int, j: int| 0 <= i < j < s.subrange(a, b).len() implies s.subrange(a, b)[i] < s.subrange(a, b)[j] by {
        assert(s.subrange(a, b)[i] == s[a + i] && s.subrange(a, b)[j] == s[a + j]);
    }
}

/// Index arithmetic of the tables by depth.
pub proof fn lemma_flat(d: int, n: int, k: int, m: int)
    requires
        0 <= d < m,
        0 <= k < n,
    ensures
        0 <= d * n + k < m * n,
        d * n <= d * n + k < (d + 1) * n,
        (d + 1) * n <= m * n,
        0 <= d * n,
{
    assert(0 <= d * n + k < m * n && d * n <= d * n + k < (d + 1) * n && (d + 1) * n <= m * n && 0 <= d * n)
        by (nonlinear_arith)
        requires
            0 <= d < m,
            0 <= k < n,
    ;
}

/// d n <= m n for d <= m.
pub proof fn lemma_mul_le(d: int, m: int, n: int)
    requires
        0 <= d <= m,
        0 <= n,
    ensures
        d * n <= m * n,
        0 <= d * n,
{
    assert(d * n <= m * n && 0 <= d * n) by (nonlinear_arith)
        requires
            0 <= d <= m,
            0 <= n,
    ;
}



/// The smaller of two numbers.
pub open spec fn imin(a: int, b: int) -> int {
    if a <= b {
        a
    } else {
        b
    }
}

} // verus!
