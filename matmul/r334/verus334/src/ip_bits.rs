//! ipenum's sets of elements, the number of their elements, and the number of terms of a strictly increasing
//! sequence inside a set (stage 1 of PLAN_ipenum.md).
//!
//! A set has `IW` = 9 words of 64 bits and holds the elements 0 to `INB` - 1 = 575 (the <3,3,3> crate had two
//! builds, of 4 and 8 words).
//!
//! - `ibit(m, i)`: element i is in m; `mcount(m, n)`: the number of elements of m below n.
//! - `i_pop` returns `mcount(m, INB)`: vstd's `count_ones` of a word is the number of its set bits
//!   (`lemma_count_ones`).
//! - `lemma_scount_le`: a strictly increasing sequence below b has at most `ccount(q, b)` terms with p, when p
//!   implies q on its terms.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::wbits::{wbit, lemma_split64, lemma_wbit_and};
#[cfg(verus_keep_ghost)]
use crate::kterm::ccount;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::nat_count_ones;

verus! {

/// The number of 64-bit words of a set: 576 elements, enough for the copies of the labels of every IP of the
/// <3,3,4> route (the point IPs have 255 labels).
pub const IW: usize = 9;

/// The number of elements that a set can hold.
pub const INB: usize = 64 * IW;

/// A set of the elements 0 to INB - 1: element i is bit i % 64 of word i / 64.
pub type MSet = [u64; IW];

/// Is i in the set m?
pub open spec fn ibit(m: MSet, i: int) -> bool {
    0 <= i < INB && wbit(m[i / 64], i % 64)
}

/// The elements of m, as a predicate.
pub open spec fn mpred(m: MSet) -> spec_fn(int) -> bool {
    |x: int| ibit(m, x)
}

/// The number of elements of m below n.
pub open spec fn mcount(m: MSet, n: int) -> nat {
    ccount(mpred(m), n)
}

/// p and q.
pub open spec fn andp(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool) -> spec_fn(int) -> bool {
    |x: int| p(x) && q(x)
}

/// p and not q.
pub open spec fn andnp(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool) -> spec_fn(int) -> bool {
    |x: int| p(x) && !q(x)
}

// ---------------------------------------------------------------- the bits of a word

/// The number of bits s < k of x that are set.
pub open spec fn bcount(x: u64, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        bcount(x, k - 1) + if wbit(x, k - 1) {
            1nat
        } else {
            0nat
        }
    }
}

proof fn lemma_bcount_zero(k: int)
    requires
        0 <= k <= 64,
    ensures
        bcount(0u64, k) == 0,
    decreases k,
{
    if k > 0 {
        lemma_bcount_zero(k - 1);
        let j = (k - 1) as u64;
        assert(j < 64 ==> (0u64 >> j) & 1u64 == 0u64) by (bit_vector);
    }
}

proof fn lemma_bcount_le(x: u64, k: int)
    requires
        0 <= k,
    ensures
        bcount(x, k) <= k,
    decreases k,
{
    if k > 0 {
        lemma_bcount_le(x, k - 1);
    }
}

/// The bits of x are bit 0 and the bits of x >> 1.
proof fn lemma_bcount_shift(x: u64, k: int)
    requires
        1 <= k <= 64,
    ensures
        bcount(x, k) == (if wbit(x, 0) {
            1nat
        } else {
            0nat
        }) + bcount(x >> 1u64, k - 1),
    decreases k,
{
    if k == 1 {
        assert(bcount(x, 0) == 0);
        assert(bcount(x >> 1u64, 0) == 0);
    } else {
        lemma_bcount_shift(x, k - 1);
        let j = (k - 2) as u64;
        let j1 = (k - 1) as u64;
        assert(j < 63 && j1 == j + 1 ==> (((x >> 1u64) >> j) & 1u64) == ((x >> j1) & 1u64)) by (bit_vector);
    }
}

/// vstd's specification of count_ones counts the binary digits of x.
proof fn lemma_nat_count_ones_bcount(x: u64)
    ensures
        nat_count_ones(x as nat) == bcount(x, 64),
    decreases x,
{
    lemma_bcount_shift(x, 64);
    let y = x >> 1u64;
    assert(x >> 1u64 == x / 2u64) by (bit_vector);
    assert(((x >> 0u64) & 1u64 == 1u64) <==> (x % 2u64 == 1u64)) by (bit_vector);
    if x < 2 {
        assert(x < 2u64 ==> x >> 1u64 == 0u64) by (bit_vector);
        lemma_bcount_zero(63);
    } else {
        assert(x >= 2u64 ==> (x >> 1u64) < x) by (bit_vector);
        lemma_nat_count_ones_bcount(y);
        assert(((x >> 1u64) >> 63u64) & 1u64 == 0u64) by (bit_vector);
        assert(bcount(y, 64) == bcount(y, 63));
    }
}

/// count_ones of a word is the number of its set bits.
pub proof fn lemma_count_ones(x: u64)
    ensures
        x.count_ones() as nat == bcount(x, 64),
        bcount(x, 64) <= 64,
{
    lemma_nat_count_ones_bcount(x);
    lemma_bcount_le(x, 64);
}

// ---------------------------------------------------------------- counts of a set

/// The popcount of the first k words of m.
pub open spec fn wpop(m: MSet, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        wpop(m, k - 1) + m[k - 1].count_ones() as nat
    }
}

/// The elements below 64 w + j: those of the words before w, and the bits below j of word w.
proof fn lemma_mcount_word(m: MSet, w: int, j: int)
    requires
        0 <= w < IW,
        0 <= j <= 64,
    ensures
        mcount(m, 64 * w + j) == mcount(m, 64 * w) + bcount(m[w], j),
    decreases j,
{
    if j > 0 {
        lemma_mcount_word(m, w, j - 1);
        lemma_split64(w, j - 1);
        assert(mpred(m)(64 * w + j - 1) == wbit(m[w], j - 1));
    }
}

/// The elements of m below 64 w are the popcount of its first w words.
pub proof fn lemma_mcount_wpop(m: MSet, w: int)
    requires
        0 <= w <= IW,
    ensures
        mcount(m, 64 * w) == wpop(m, w),
    decreases w,
{
    if w > 0 {
        lemma_mcount_wpop(m, w - 1);
        lemma_mcount_word(m, w - 1, 64);
        lemma_count_ones(m[w - 1]);
    }
}

/// ccount is monotone in n.
pub proof fn lemma_ccount_mono(q: spec_fn(int) -> bool, n1: int, n2: int)
    requires
        0 <= n1 <= n2,
    ensures
        ccount(q, n1) <= ccount(q, n2),
    decreases n2 - n1,
{
    if n1 < n2 {
        lemma_ccount_mono(q, n1, n2 - 1);
    }
}

/// Two predicates that agree below n count the same.
pub proof fn lemma_ccount_agree(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool, n: int)
    requires
        forall|x: int| 0 <= x < n ==> #[trigger] p(x) == q(x),
    ensures
        ccount(p, n) == ccount(q, n),
    decreases n,
{
    if n > 0 {
        lemma_ccount_agree(p, q, n - 1);
    }
}

/// The elements with p are those with p and q, and those with p and not q.
pub proof fn lemma_ccount_split(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool, n: int)
    ensures
        ccount(p, n) == ccount(andp(p, q), n) + ccount(andnp(p, q), n),
    decreases n,
{
    if n > 0 {
        lemma_ccount_split(p, q, n - 1);
        assert(andp(p, q)(n - 1) == (p(n - 1) && q(n - 1)));
        assert(andnp(p, q)(n - 1) == (p(n - 1) && !q(n - 1)));
    }
}

/// A predicate with no element below n counts 0.
pub proof fn lemma_ccount_none(p: spec_fn(int) -> bool, n: int)
    requires
        forall|x: int| 0 <= x < n ==> !#[trigger] p(x),
    ensures
        ccount(p, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_ccount_none(p, n - 1);
    }
}

/// A predicate that implies another counts at most as much.
pub proof fn lemma_ccount_sub(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool, n: int)
    requires
        forall|x: int| 0 <= x < n && #[trigger] p(x) ==> q(x),
    ensures
        ccount(p, n) <= ccount(q, n),
    decreases n,
{
    if n > 0 {
        lemma_ccount_sub(p, q, n - 1);
    }
}

/// ... and at least one less when q has an element below n that p does not have.
pub proof fn lemma_ccount_sub_strict(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool, n: int, x0: int)
    requires
        forall|x: int| 0 <= x < n && #[trigger] p(x) ==> q(x),
        0 <= x0 < n,
        q(x0),
        !p(x0),
    ensures
        ccount(p, n) + 1 <= ccount(q, n),
    decreases n,
{
    if x0 == n - 1 {
        lemma_ccount_sub(p, q, n - 1);
    } else {
        lemma_ccount_sub_strict(p, q, n - 1, x0);
    }
}

// ---------------------------------------------------------------- the window: two words of a set

/// The common elements of a and b below 64 w + j: those below 64 w, and the common bits below j of word w.
pub proof fn lemma_ccount_and_word(a: MSet, b: MSet, w: int, j: int)
    requires
        0 <= w < IW,
        0 <= j <= 64,
    ensures
        ccount(andp(mpred(a), mpred(b)), 64 * w + j) == ccount(andp(mpred(a), mpred(b)), 64 * w) + bcount(a[w] & b[w], j),
    decreases j,
{
    if j > 0 {
        lemma_ccount_and_word(a, b, w, j - 1);
        lemma_split64(w, j - 1);
        lemma_wbit_and(a[w], b[w]);
        assert(andp(mpred(a), mpred(b))(64 * w + j - 1) == wbit(a[w] & b[w], j - 1));
    }
}

/// A predicate with no element from n1 up to n2 counts the same below n1 and below n2.
pub proof fn lemma_ccount_gap(q: spec_fn(int) -> bool, n1: int, n2: int)
    requires
        0 <= n1 <= n2,
        forall|x: int| n1 <= x < n2 ==> !#[trigger] q(x),
    ensures
        ccount(q, n2) == ccount(q, n1),
    decreases n2 - n1,
{
    if n1 < n2 {
        lemma_ccount_gap(q, n1, n2 - 1);
    }
}

/// When b has no element outside the words wlo and wlo + 1, the common elements of b and a are the common bits of
/// those two words.
pub proof fn lemma_window_and(a: MSet, b: MSet, wlo: int)
    requires
        0 <= wlo,
        wlo + 2 <= IW,
        forall|x: int| #[trigger] ibit(b, x) ==> 64 * wlo <= x < 64 * wlo + 128,
    ensures
        ccount(andp(mpred(b), mpred(a)), INB as int) == (b[wlo] & a[wlo]).count_ones() + (b[wlo + 1] & a[wlo + 1]).count_ones(),
{
    let q = andp(mpred(b), mpred(a));
    assert forall|x: int| 0 <= x < 64 * wlo implies !#[trigger] q(x) by {
        if ibit(b, x) {
        }
    }
    lemma_ccount_none(q, 64 * wlo);
    lemma_ccount_and_word(b, a, wlo, 64);
    lemma_ccount_and_word(b, a, wlo + 1, 64);
    assert(64 * (wlo + 1) == 64 * wlo + 64);
    assert forall|x: int| 64 * wlo + 128 <= x < INB as int implies !#[trigger] q(x) by {
        if ibit(b, x) {
        }
    }
    lemma_ccount_gap(q, 64 * wlo + 128, INB as int);
    lemma_count_ones(b[wlo] & a[wlo]);
    lemma_count_ones(b[wlo + 1] & a[wlo + 1]);
}

// ---------------------------------------------------------------- strictly increasing sequences

/// s is strictly increasing.
pub open spec fn incr(s: Seq<int>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

/// The number of terms of s whose value satisfies p.
pub open spec fn scount(s: Seq<int>, p: spec_fn(int) -> bool) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        scount(s.drop_last(), p) + if p(s.last()) {
            1nat
        } else {
            0nat
        }
    }
}

/// Appending one term.
pub proof fn lemma_scount_push(s: Seq<int>, x: int, p: spec_fn(int) -> bool)
    ensures
        scount(s.push(x), p) == scount(s, p) + if p(x) {
            1nat
        } else {
            0nat
        },
{
    assert(s.push(x).drop_last() =~= s);
}

/// The terms of s ++ u are those of s and those of u.
pub proof fn lemma_scount_concat(s: Seq<int>, u: Seq<int>, p: spec_fn(int) -> bool)
    ensures
        scount(s + u, p) == scount(s, p) + scount(u, p),
    decreases u.len(),
{
    if u.len() > 0 {
        lemma_scount_concat(s, u.drop_last(), p);
        assert((s + u).drop_last() =~= s + u.drop_last());
    } else {
        assert(s + u =~= s);
    }
}

/// With p always true, the count is the length.
pub proof fn lemma_scount_all(s: Seq<int>, p: spec_fn(int) -> bool)
    requires
        forall|t: int| 0 <= t < s.len() ==> #[trigger] p(s[t]),
    ensures
        scount(s, p) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|t: int| 0 <= t < s.drop_last().len() implies #[trigger] p(s.drop_last()[t]) by {
            assert(s.drop_last()[t] == s[t]);
        }
        lemma_scount_all(s.drop_last(), p);
    }
}

/// The count is at most the length.
pub proof fn lemma_scount_le_len(s: Seq<int>, p: spec_fn(int) -> bool)
    ensures
        scount(s, p) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_scount_le_len(s.drop_last(), p);
    }
}

/// A strictly increasing sequence below b, whose terms with p all have q, has at most ccount(q, b) terms with p.
pub proof fn lemma_scount_le(s: Seq<int>, p: spec_fn(int) -> bool, q: spec_fn(int) -> bool, b: int)
    requires
        incr(s),
        0 <= b,
        forall|t: int| 0 <= t < s.len() ==> 0 <= #[trigger] s[t] < b,
        forall|t: int| 0 <= t < s.len() && #[trigger] p(s[t]) ==> q(s[t]),
    ensures
        scount(s, p) <= ccount(q, b),
    decreases s.len(),
{
    if s.len() > 0 {
        let x = s.last();
        let s2 = s.drop_last();
        assert forall|t: int| 0 <= t < s2.len() implies 0 <= #[trigger] s2[t] < x by {
            assert(s2[t] == s[t]);
            assert(s[t] < s[s.len() - 1]);
        }
        assert forall|t: int| 0 <= t < s2.len() && #[trigger] p(s2[t]) implies q(s2[t]) by {
            assert(s2[t] == s[t]);
        }
        assert forall|i: int, j: int| 0 <= i < j < s2.len() implies s2[i] < s2[j] by {
            assert(s2[i] == s[i] && s2[j] == s[j]);
        }
        lemma_scount_le(s2, p, q, x);
        lemma_ccount_mono(q, x + 1, b);
    }
}

// ---------------------------------------------------------------- the operations of the search

/// The empty set.
pub fn i_zero() -> (m: MSet)
    ensures
        forall|i: int| !#[trigger] ibit(m, i),
{
    let m: MSet = [0u64; IW];
    proof {
        assert forall|i: int| !#[trigger] ibit(m, i) by {
            if 0 <= i < INB {
                let s = (i % 64) as u64;
                assert(m[i / 64] == 0u64);
                assert((0u64 >> s) & 1u64 == 0u64) by (bit_vector);
            }
        }
    }
    m
}

/// Is v in the set? (ipenum's m_get)
#[inline(always)]
pub fn i_get(m: &MSet, v: usize) -> (r: bool)
    requires
        v < INB,
    ensures
        r == ibit(*m, v as int),
{
    let w = v >> 6;
    let s = (v & 63) as u64;
    proof {
        assert(v >> 6usize == v / 64) by (bit_vector);
        assert(v & 63usize == v % 64) by (bit_vector);
    }
    (m[w] >> s) & 1 == 1
}

/// Add v to the set (ipenum's m_set).
#[inline(always)]
pub fn i_set(m: &mut MSet, v: usize)
    requires
        v < INB,
    ensures
        forall|i: int| #[trigger] ibit(*final(m), i) <==> ibit(*old(m), i) || i == v,
{
    let ghost m0 = *m;
    let w = v >> 6;
    let s = (v & 63) as u64;
    proof {
        assert(v >> 6usize == v / 64) by (bit_vector);
        assert(v & 63usize == v % 64) by (bit_vector);
    }
    m[w] = m[w] | (1u64 << s);
    proof {
        assert forall|i: int| #[trigger] ibit(*m, i) <==> ibit(m0, i) || i == v by {
            if 0 <= i < INB {
                let k = i / 64;
                let t = (i % 64) as u64;
                let x = m0[k];
                if k == w as int {
                    assert(s < 64 && t < 64 ==> ((((x | (1u64 << s)) >> t) & 1u64 == 1u64) <==> (((x >> t) & 1u64
                        == 1u64) || t == s))) by (bit_vector);
                    assert(i == v <==> t == s) by {
                        assert(i == 64 * k + (i % 64));
                        assert(v == 64 * (v / 64) + (v % 64));
                    }
                } else {
                    assert(m[k] == m0[k]);
                    assert(i != v);
                }
            }
        }
    }
}

/// Remove v from the set (ipenum's fm[uw] &= !ubit).
#[inline(always)]
pub fn i_unset(m: &mut MSet, v: usize)
    requires
        v < INB,
    ensures
        forall|i: int| #[trigger] ibit(*final(m), i) <==> ibit(*old(m), i) && i != v,
{
    let ghost m0 = *m;
    let w = v >> 6;
    let s = (v & 63) as u64;
    proof {
        assert(v >> 6usize == v / 64) by (bit_vector);
        assert(v & 63usize == v % 64) by (bit_vector);
    }
    m[w] = m[w] & !(1u64 << s);
    proof {
        assert forall|i: int| #[trigger] ibit(*m, i) <==> ibit(m0, i) && i != v by {
            if 0 <= i < INB {
                let k = i / 64;
                let t = (i % 64) as u64;
                let x = m0[k];
                if k == w as int {
                    assert(s < 64 && t < 64 ==> ((((x & !(1u64 << s)) >> t) & 1u64 == 1u64) <==> (((x >> t) & 1u64
                        == 1u64) && t != s))) by (bit_vector);
                    assert(i == v <==> t == s) by {
                        assert(i == 64 * k + (i % 64));
                        assert(v == 64 * (v / 64) + (v % 64));
                    }
                } else {
                    assert(m[k] == m0[k]);
                    assert(i != v);
                }
            }
        }
    }
}

/// The number of elements of the set (ipenum's m_pop).
#[inline(always)]
pub fn i_pop(a: &MSet) -> (r: u32)
    ensures
        r as nat == mcount(*a, INB as int),
        r <= INB,
{
    let mut s: u32 = 0;
    for k in 0..IW
        invariant
            s as nat == wpop(*a, k as int),
            s <= 64 * k,
    {
        proof {
            lemma_count_ones(a[k as int]);
        }
        s = s + a[k].count_ones();
    }
    proof {
        lemma_mcount_wpop(*a, IW as int);
    }
    s
}

/// a and b.
#[inline(always)]
pub fn i_and(a: &MSet, b: &MSet) -> (c: MSet)
    ensures
        forall|i: int| #[trigger] ibit(c, i) == (ibit(*a, i) && ibit(*b, i)),
{
    let mut c: MSet = [0u64; IW];
    for k in 0..IW
        invariant
            forall|j: int| 0 <= j < k ==> #[trigger] c[j] == a[j] & b[j],
    {
        c[k] = a[k] & b[k];
    }
    proof {
        assert forall|i: int| #[trigger] ibit(c, i) == (ibit(*a, i) && ibit(*b, i)) by {
            if 0 <= i < INB {
                let k = i / 64;
                let t = (i % 64) as u64;
                let x = a[k];
                let y = b[k];
                assert(c[k] == x & y);
                assert(t < 64 ==> ((((x & y) >> t) & 1u64 == 1u64) <==> (((x >> t) & 1u64 == 1u64) && ((y >> t) & 1u64
                    == 1u64)))) by (bit_vector);
            }
        }
    }
    c
}

/// a and b and not f (ipenum's cu = pool & above[u] & !forb[u]).
#[inline(always)]
pub fn i_and_andn(a: &MSet, b: &MSet, f: &MSet) -> (c: MSet)
    ensures
        forall|i: int| #[trigger] ibit(c, i) == (ibit(*a, i) && ibit(*b, i) && !ibit(*f, i)),
{
    let mut c: MSet = [0u64; IW];
    for k in 0..IW
        invariant
            forall|j: int| 0 <= j < k ==> #[trigger] c[j] == a[j] & b[j] & !f[j],
    {
        c[k] = a[k] & b[k] & !f[k];
    }
    proof {
        assert forall|i: int| #[trigger] ibit(c, i) == (ibit(*a, i) && ibit(*b, i) && !ibit(*f, i)) by {
            if 0 <= i < INB {
                let k = i / 64;
                let t = (i % 64) as u64;
                let x = a[k];
                let y = b[k];
                let z = f[k];
                assert(c[k] == x & y & !z);
                assert(t < 64 ==> ((((x & y & !z) >> t) & 1u64 == 1u64) <==> (((x >> t) & 1u64 == 1u64) && ((y >> t)
                    & 1u64 == 1u64) && !((z >> t) & 1u64 == 1u64)))) by (bit_vector);
            }
        }
    }
    c
}

/// f gains the elements of r (ipenum's f[k] |= row[k]).
#[inline(always)]
pub fn i_or_into(f: &mut MSet, r: &MSet)
    ensures
        forall|i: int| #[trigger] ibit(*final(f), i) == (ibit(*old(f), i) || ibit(*r, i)),
{
    let ghost f0 = *f;
    for k in 0..IW
        invariant
            forall|j: int| 0 <= j < k ==> #[trigger] f[j] == f0[j] | r[j],
            forall|j: int| k <= j < IW ==> #[trigger] f[j] == f0[j],
    {
        f[k] = f[k] | r[k];
    }
    proof {
        assert forall|i: int| #[trigger] ibit(*f, i) == (ibit(f0, i) || ibit(*r, i)) by {
            if 0 <= i < INB {
                let k = i / 64;
                let t = (i % 64) as u64;
                let x = f0[k];
                let y = r[k];
                assert(f[k] == x | y);
                assert(t < 64 ==> ((((x | y) >> t) & 1u64 == 1u64) <==> (((x >> t) & 1u64 == 1u64) || ((y >> t) & 1u64
                    == 1u64)))) by (bit_vector);
            }
        }
    }
}

/// The least element of m at or above `from`, or INB when there is none.
pub fn i_next(m: &MSet, from: usize) -> (r: usize)
    requires
        from <= INB,
    ensures
        from <= r <= INB,
        r < INB ==> ibit(*m, r as int),
        forall|x: int| from <= x < r ==> !ibit(*m, x),
{
    if from >= INB {
        return INB;
    }
    let w0 = from / 64;
    let b = (from % 64) as u64;
    let mut w = w0;
    let mut bits: u64 = (m[w] >> b) << b;
    while w < IW
        invariant
            w0 <= w <= IW,
            w0 == from / 64,
            b == from % 64,
            from < INB,
            w < IW ==> bits == (if w == w0 {
                (m[w as int] >> b) << b
            } else {
                m[w as int]
            }),
            forall|x: int| from <= x < 64 * w ==> !ibit(*m, x),
        decreases IW - w,
    {
        let ghost mw = m[w as int];
        if bits != 0 {
            let k = bits.trailing_zeros() as usize;
            proof {
                vstd::std_specs::bits::axiom_u64_trailing_zeros(bits);
                let kk = k as u64;
                assert(kk < 64);
                lemma_split64(w as int, k as int);
                // the bit k of the word, and the bits of the word below k from `from` on
                if w == w0 {
                    assert(b < 64 && kk < 64 && (((mw >> b) << b) >> kk) & 1u64 == 1u64 ==> kk >= b && (mw >> kk) & 1u64 == 1u64)
                        by (bit_vector);
                    assert(from as int == 64 * (from as int / 64) + (from as int % 64));
                } else {
                    assert(from as int == 64 * (from as int / 64) + (from as int % 64));
                }
                assert(wbit(mw, k as int));
                assert forall|x: int| from <= x < 64 * w + k implies !ibit(*m, x) by {
                    if x >= 64 * w {
                        assert(x == 64 * (x / 64) + (x % 64));
                        assert(x / 64 == w);
                        let j = (x % 64) as u64;
                        assert(j < kk);
                        assert((bits >> j) & 1u64 == 0u64);
                        if w == w0 {
                            assert(j >= b);
                            assert(b < 64 && j < 64 && j >= b ==> ((((mw >> b) << b) >> j) & 1u64) == ((mw >> j) & 1u64)) by (bit_vector);
                        }
                    }
                }
            }
            return 64 * w + k;
        }
        proof {
            assert forall|x: int| from <= x < 64 * (w + 1) implies !ibit(*m, x) by {
                if x >= 64 * w {
                    assert(x == 64 * (x / 64) + (x % 64));
                    assert(x / 64 == w);
                    let j = (x % 64) as u64;
                    if w == w0 {
                        assert(from as int == 64 * (from as int / 64) + (from as int % 64));
                        assert(j >= b);
                        assert(b < 64 && j < 64 && j >= b && ((mw >> b) << b) == 0u64 ==> ((mw >> j) & 1u64) == 0u64) by (bit_vector);
                    } else {
                        assert(j < 64 ==> ((0u64 >> j) & 1u64) == 0u64) by (bit_vector);
                    }
                }
            }
        }
        w = w + 1;
        if w < IW {
            bits = m[w];
        }
    }
    INB
}

} // verus!
