//! The normal form of the terms with one first factor (stage S2 of PLAN_334.md): the mathematics of the rule
//! `--gauge` of ../ccore.rs.
//!
//! The k terms with one first factor a enter a decomposition only through the matrix sum of b_i c_i^T.  Two steps
//! keep that sum, so they keep a decomposition:
//! - the step b_j += b_i, c_i += c_j for two terms i != j of the group (`lemma_group_add`);
//! - the exchange of the pairs of two terms of the group (`lemma_decomp_swap`).
//! The normal form (`gpair_ok` for every two terms t1 < t2 with one first factor): the leading bit of b[t1] is below
//! the leading bit of b[t2], and b[t2] has no bit at the leading bit of b[t1].  This is the reduced echelon form of
//! the second factors of the group, in the order of the terms.
//!
//! `lemma_normalize`: a completion has a normal form on its free terms (those that `fr` selects; the search takes the
//! unassigned terms), with the other terms kept, **when no shorter instance has a completion** (`short_free`).  The
//! proof walks down the measure `wsum`, the sum of (32 - t) b[t]: where the normal form fails for t1 < t2, either
//! b[t2] has the leading bit of b[t1], and the first step lowers b[t2]; or b[t1] > b[t2], and the exchange lowers the
//! measure.  A first step that makes a factor zero would give a completion of a shorter instance (`lemma_shorter`).

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u16_leading_zeros, u16_leading_zeros};
#[cfg(verus_keep_ghost)]
use crate::tensor::trow;
#[cfg(verus_keep_ghost)]
use crate::top::{completion_of, has_completion};
#[cfg(verus_keep_ghost)]
use crate::kstate::lemma_tsum_point;
#[cfg(verus_keep_ghost)]
use crate::sym::lemma_bit_xor;

verus! {

// ---------------------------------------------------------------- the leading bit

/// The place of the leading bit of v (-1 for 0).
pub open spec fn hb(v: u16) -> int {
    if v == 0 {
        -1
    } else {
        15 - u16_leading_zeros(v) as int
    }
}

pub proof fn lemma_hb(v: u16)
    requires
        v != 0,
    ensures
        0 <= hb(v) < 16,
        lead(v, hb(v)),
        v < 4096 ==> hb(v) < 12,
{
    axiom_u16_leading_zeros(v);
    let lz = u16_leading_zeros(v);
    let t = sub(15u16, lz as u16);
    assert(lz < 16);
    assert(v < 4096u16 && (v >> t) & 1u16 != 0u16 ==> t < 12u16) by (bit_vector);
    assert((v >> t) & 1u16 != 0u16 && v >> sub(16, lz as u16) == 0 && lz < 16 ==> (v >> t) == 1u16) by (bit_vector)
        requires
            t == sub(15u16, lz as u16),
    ;
}

/// The leading bit is at one place only.
pub proof fn lemma_hb_unique(v: u16, h: int)
    requires
        lead(v, h),
    ensures
        hb(v) == h,
        v != 0,
{
    let th = h as u16;
    assert(th < 16 && (v >> th) == 1u16 ==> v != 0u16) by (bit_vector);
    lemma_hb(v);
    let t2 = hb(v) as u16;
    assert(th < 16 && t2 < 16 && (v >> th) == 1u16 && (v >> t2) == 1u16 ==> th == t2) by (bit_vector);
}

/// Adding to b2 a vector whose leading bit b2 has lowers b2.
pub proof fn lemma_xor_lower(b1: u16, b2: u16)
    requires
        b1 != 0,
        bit(b2, hb(b1)),
    ensures
        (b2 ^ b1) < b2,
{
    lemma_hb(b1);
    let th = hb(b1) as u16;
    assert(th < 16 && (b1 >> th) == 1u16 && (b2 >> th) & 1u16 == 1u16 ==> (b2 ^ b1) < b2) by (bit_vector);
}

/// A higher leading bit is a larger vector, and a vector has its own leading bit.
pub proof fn lemma_hb_order(b1: u16, b2: u16)
    requires
        b1 != 0,
        b2 != 0,
    ensures
        hb(b1) > hb(b2) ==> b1 > b2,
        bit(b1, hb(b1)),
        forall|l: int| hb(b1) < l < 16 ==> !#[trigger] bit(b1, l),
{
    lemma_hb(b1);
    lemma_hb(b2);
    let t1 = hb(b1) as u16;
    let t2 = hb(b2) as u16;
    assert(t1 < 16 && t2 < 16 && (b1 >> t1) == 1u16 && (b2 >> t2) == 1u16 && t1 > t2 ==> b1 > b2) by (bit_vector);
    assert(t1 < 16 && (b1 >> t1) == 1u16 ==> (b1 >> t1) & 1u16 == 1u16) by (bit_vector);
    assert forall|l: int| hb(b1) < l < 16 implies !#[trigger] bit(b1, l) by {
        let tl = l as u16;
        assert(t1 < 16 && tl < 16 && (b1 >> t1) == 1u16 && tl > t1 ==> (b1 >> tl) & 1u16 == 0u16) by (bit_vector);
    }
}

// ---------------------------------------------------------------- the two steps

/// The xor of a function that is zero except at two points with one value is zero.
pub proof fn lemma_tsum_pair(d: spec_fn(int) -> u16, i: int, j: int, s: u16, n: int)
    requires
        0 <= i < j < n,
        d(i) == s,
        d(j) == s,
        forall|t: int| t != i && t != j ==> #[trigger] d(t) == 0u16,
    ensures
        tsum(d, 0, n) == 0u16,
{
    let d1 = |t: int| if t == i { s } else { 0u16 };
    let d2 = |t: int| if t == j { s } else { 0u16 };
    assert forall|t: int| 0 <= t < n implies #[trigger] d(t) == d1(t) ^ d2(t) by {
        assert(s ^ 0u16 == s && 0u16 ^ s == s && 0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
    lemma_tsum_xor(d1, d2, d, 0, n);
    lemma_tsum_point(d1, i, s, n);
    lemma_tsum_point(d2, j, s, n);
    assert(s ^ s == 0u16) by (bit_vector);
}

/// The pairs of terms i and j exchanged.
pub open spec fn swapped(s: Seq<u16>, i: int, j: int) -> Seq<u16> {
    s.update(i, s[j]).update(j, s[i])
}

/// Exchanging the pairs of two terms with equal first factors keeps a decomposition.
pub proof fn lemma_decomp_swap(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, i: int, j: int, r: int)
    requires
        0 <= i < j < r,
        r <= a.len(),
        r <= b.len(),
        r <= c.len(),
        a[i] == a[j],
        is_decomp32(ts, a, b, c, r),
    ensures
        is_decomp32(ts, a, swapped(b, i, j), swapped(c, i, j), r),
{
    let b1 = swapped(b, i, j);
    let c1 = swapped(c, i, j);
    assert forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 12 implies #[trigger] trow(ts, x, y) == tsum(
        sterm(a, b1, c1, x, y),
        0,
        r,
    ) by {
        let f = sterm(a, b, c, x, y);
        let g = sterm(a, b1, c1, x, y);
        let s = f(i) ^ f(j);
        let d = |t: int| if t == i || t == j { s } else { 0u16 };
        assert forall|t: int| 0 <= t < r implies #[trigger] g(t) == f(t) ^ d(t) by {
            let fi = f(i);
            let fj = f(j);
            let ft = f(t);
            assert(fi ^ (fi ^ fj) == fj && fj ^ (fi ^ fj) == fi && ft ^ 0u16 == ft) by (bit_vector);
            if t == i {
                assert(g(t) == f(j));
            } else if t == j {
                assert(g(t) == f(i));
            } else {
                assert(g(t) == f(t));
            }
        }
        lemma_tsum_xor(f, d, g, 0, r);
        lemma_tsum_pair(d, i, j, s, r);
        let p = tsum(f, 0, r);
        assert(p ^ 0u16 == p) by (bit_vector);
    }
}

/// For two terms i != j with one first factor, b_j += b_i with c_i += c_j keeps a decomposition:
/// b_i c_i^T + b_j c_j^T = b_i (c_i + c_j)^T + (b_j + b_i) c_j^T.
pub proof fn lemma_group_add(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, i: int, j: int, r: int)
    requires
        0 <= i < r,
        0 <= j < r,
        i != j,
        r <= a.len(),
        r <= b.len(),
        r <= c.len(),
        a[i] == a[j],
        is_decomp32(ts, a, b, c, r),
    ensures
        is_decomp32(ts, a, b.update(j, b[j] ^ b[i]), c.update(i, c[i] ^ c[j]), r),
{
    let b1 = b.update(j, b[j] ^ b[i]);
    let c1 = c.update(i, c[i] ^ c[j]);
    assert forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 12 implies #[trigger] trow(ts, x, y) == tsum(
        sterm(a, b1, c1, x, y),
        0,
        r,
    ) by {
        let f = sterm(a, b, c, x, y);
        let g = sterm(a, b1, c1, x, y);
        let ci = c[i];
        let cj = c[j];
        let al = bit(a[i], x);
        let bi = bit(b[i], y);
        let bj = bit(b[j], y);
        lemma_bit_xor(b[j], b[i], y);
        // the change at i and at j is one vector s
        let s = if al && bi { cj } else { 0u16 };
        assert(f(i) == (if al && bi { ci } else { 0u16 }));
        assert(g(i) == (if al && bi { ci ^ cj } else { 0u16 }));
        assert(f(j) == (if al && bj { cj } else { 0u16 }));
        assert(g(j) == (if al && (bj != bi) { cj } else { 0u16 }));
        assert(ci ^ (ci ^ cj) == cj && 0u16 ^ 0u16 == 0u16 && cj ^ 0u16 == cj && 0u16 ^ cj == cj && cj ^ cj == 0u16) by (bit_vector);
        assert(f(i) ^ g(i) == s);
        assert(f(j) ^ g(j) == s);
        let d = |t: int| if t == i || t == j { s } else { 0u16 };
        assert forall|t: int| 0 <= t < r implies #[trigger] g(t) == f(t) ^ d(t) by {
            let ft = f(t);
            let gt = g(t);
            assert(ft ^ 0u16 == ft) by (bit_vector);
            assert(ft ^ gt == s ==> gt == ft ^ s) by (bit_vector);
            if t != i && t != j {
                assert(g(t) == f(t));
            }
        }
        lemma_tsum_xor(f, d, g, 0, r);
        if i < j {
            lemma_tsum_pair(d, i, j, s, r);
        } else {
            lemma_tsum_pair(d, j, i, s, r);
        }
        let p = tsum(f, 0, r);
        assert(p ^ 0u16 == p) by (bit_vector);
    }
}

// ---------------------------------------------------------------- the measure

/// The sum over t < n of (32 - t) b[t].
pub open spec fn wsum(b: Seq<u16>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        wsum(b, n - 1) + (32 - (n - 1)) * b[n - 1]
    }
}

pub proof fn lemma_wsum_nonneg(b: Seq<u16>, n: int)
    requires
        0 <= n <= 32,
    ensures
        wsum(b, n) >= 0,
    decreases n,
{
    if n > 0 {
        lemma_wsum_nonneg(b, n - 1);
        assert((32 - (n - 1)) * b[n - 1] >= 0) by (nonlinear_arith)
            requires
                32 - (n - 1) >= 0,
                b[n - 1] >= 0,
        ;
    }
}

pub proof fn lemma_wsum_update(b: Seq<u16>, t: int, v: u16, n: int)
    requires
        0 <= t < b.len(),
        0 <= n <= b.len(),
    ensures
        wsum(b.update(t, v), n) == wsum(b, n) + (if t < n { (32 - t) * (v - b[t]) } else { 0 }),
    decreases n,
{
    if n > 0 {
        lemma_wsum_update(b, t, v, n - 1);
        if t == n - 1 {
            assert((32 - t) * v == (32 - t) * b[t] + (32 - t) * (v - b[t])) by (nonlinear_arith);
        }
    }
}

/// The exchange of two terms t1 < t2 with b[t1] > b[t2] lowers the measure.
pub proof fn lemma_wsum_swap(b: Seq<u16>, t1: int, t2: int, n: int)
    requires
        0 <= t1 < t2 < n,
        n <= b.len(),
        b[t1] > b[t2],
    ensures
        wsum(swapped(b, t1, t2), n) < wsum(b, n),
{
    let b1 = b.update(t1, b[t2]);
    lemma_wsum_update(b, t1, b[t2], n);
    lemma_wsum_update(b1, t2, b[t1], n);
    assert(b1[t2] == b[t2]);
    assert((32 - t1) * (b[t2] - b[t1]) + (32 - t2) * (b[t1] - b[t2]) == (t1 - t2) * (b[t1] - b[t2])) by (nonlinear_arith);
    assert((t1 - t2) * (b[t1] - b[t2]) < 0) by (nonlinear_arith)
        requires
            t1 < t2,
            b[t1] > b[t2],
    ;
}

// ---------------------------------------------------------------- shorter instances

/// **The premise of the normal form**: no instance of fewer than r first factors in [1, xl) has a completion on ts.
pub open spec fn short_free(ts: Seq<u16>, xl: int, r: int) -> bool {
    forall|inst: Seq<u16>|
        inst.len() < r && (forall|t: int| 0 <= t < inst.len() ==> 1 <= #[trigger] inst[t] < xl) ==> !#[trigger] has_completion(
            ts,
            inst,
        )
}

/// A decomposition whose second and third factors may be zero gives one without the terms that have a zero factor.
pub proof fn lemma_drop_zeros(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, xl: int) -> (out: (
    Seq<u16>,
    Seq<u16>,
    Seq<u16>,
))
    requires
        0 <= r,
        a.len() == r,
        b.len() == r,
        c.len() == r,
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] a[t] < xl,
        forall|t: int| 0 <= t < r ==> #[trigger] b[t] < 4096,
        forall|t: int| 0 <= t < r ==> #[trigger] c[t] < 4096,
        is_decomp32(ts, a, b, c, r),
    ensures
        out.0.len() <= r,
        (exists|t: int| 0 <= t < r && (b[t] == 0 || c[t] == 0)) ==> out.0.len() < r,
        forall|t: int| 0 <= t < out.0.len() ==> 1 <= #[trigger] out.0[t] < xl,
        completion_of(ts, out.0, out.1, out.2),
    decreases r,
{
    if exists|t: int| 0 <= t < r && (b[t] == 0 || c[t] == 0) {
        let t = choose|t: int| 0 <= t < r && (b[t] == 0 || c[t] == 0);
        let a2 = a.remove(t);
        let b2 = b.remove(t);
        let c2 = c.remove(t);
        assert forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 12 implies #[trigger] trow(ts, x, y) == tsum(
            sterm(a2, b2, c2, x, y),
            0,
            r - 1,
        ) by {
            let f = sterm(a, b, c, x, y);
            let g = sterm(a2, b2, c2, x, y);
            let yu = y as u16;
            assert((0u16 >> yu) & 1u16 != 1u16) by (bit_vector);
            assert(f(t) == 0u16);
            assert forall|s: int| 0 <= s < r - 1 implies #[trigger] g(s) == (if s < t {
                f(s)
            } else {
                f(s + 1)
            }) by {
            }
            crate::top::lemma_tsum_remove(f, g, t, r);
        }
        assert forall|s: int| 0 <= s < r - 1 implies 1 <= #[trigger] a2[s] < xl by {
            if s < t {
                assert(a2[s] == a[s]);
            } else {
                assert(a2[s] == a[s + 1]);
            }
        }
        assert forall|s: int| 0 <= s < r - 1 implies #[trigger] b2[s] < 4096 by {
            if s < t {
                assert(b2[s] == b[s]);
            } else {
                assert(b2[s] == b[s + 1]);
            }
        }
        assert forall|s: int| 0 <= s < r - 1 implies #[trigger] c2[s] < 4096 by {
            if s < t {
                assert(c2[s] == c[s]);
            } else {
                assert(c2[s] == c[s + 1]);
            }
        }
        lemma_drop_zeros(ts, a2, b2, c2, r - 1, xl)
    } else {
        assert forall|t: int| 0 <= t < a.len() implies 1 <= #[trigger] b[t] < 4096 && 1 <= c[t] < 4096 by {
            assert(b[t] < 4096 && c[t] < 4096);
        }
        (a, b, c)
    }
}

/// A decomposition with a zero second or third factor contradicts the premise.
pub proof fn lemma_shorter(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, xl: int)
    requires
        0 <= r,
        a.len() == r,
        b.len() == r,
        c.len() == r,
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] a[t] < xl,
        forall|t: int| 0 <= t < r ==> #[trigger] b[t] < 4096,
        forall|t: int| 0 <= t < r ==> #[trigger] c[t] < 4096,
        is_decomp32(ts, a, b, c, r),
        exists|t: int| 0 <= t < r && (b[t] == 0 || c[t] == 0),
        short_free(ts, xl, r),
    ensures
        false,
{
    let out = lemma_drop_zeros(ts, a, b, c, r, xl);
    assert(has_completion(ts, out.0));
}

// ---------------------------------------------------------------- the normal form

/// Two terms t1 < t2 of one group are in normal form: the leading bit of b[t1] is below that of b[t2], and b[t2] has
/// no bit there.
pub open spec fn gpair_ok(b: Seq<u16>, t1: int, t2: int) -> bool {
    hb(b[t1]) < hb(b[t2]) && !bit(b[t2], hb(b[t1]))
}

/// The normal form on the terms that fr selects.
pub open spec fn normal_on(a: Seq<u16>, b: Seq<u16>, r: int, fr: spec_fn(int) -> bool) -> bool {
    forall|t1: int, t2: int| 0 <= t1 < t2 < r && a[t1] == a[t2] && fr(t1) && fr(t2) ==> #[trigger] gpair_ok(b, t1, t2)
}

/// One term of "the pair of every term outside fr is kept" (a step of its own: inside `lemma_normalize` the solver
/// did not always find this instance, 2026-12-25).
proof fn lemma_kept_at(o: (Seq<u16>, Seq<u16>), b1: Seq<u16>, c1: Seq<u16>, r: int, fr: spec_fn(int) -> bool, t: int)
    requires
        forall|t2: int| 0 <= t2 < r && !fr(t2) ==> #[trigger] o.0[t2] == b1[t2] && o.1[t2] == c1[t2],
        0 <= t < r,
        !fr(t),
    ensures
        o.0[t] == b1[t],
        o.1[t] == c1[t],
{
    // the trigger of the premise is o.0[t2]: the first equation alone brings the instance in
    assert(o.0[t] == b1[t]);
}

/// **Normalizing**: a completion (b, c) of the instance a has a completion in normal form on the terms of fr that
/// keeps the pair of every other term, when no shorter instance has a completion.
pub proof fn lemma_normalize(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, xl: int, fr: spec_fn(int) -> bool) -> (out: (
    Seq<u16>,
    Seq<u16>,
))
    requires
        0 <= r <= 32,
        a.len() == r,
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] a[t] < xl,
        completion_of(ts, a, b, c),
        short_free(ts, xl, r),
    ensures
        completion_of(ts, a, out.0, out.1),
        normal_on(a, out.0, r, fr),
        forall|t: int| 0 <= t < r && !fr(t) ==> #[trigger] out.0[t] == b[t] && out.1[t] == c[t],
        forall|t: int| 0 <= t < r && (forall|t2: int| 0 <= t2 < r && t2 != t ==> a[t2] != a[t]) ==> #[trigger] out.0[t] == b[t]
            && out.1[t] == c[t],
    decreases wsum(b, r),
{
    lemma_wsum_nonneg(b, r);
    if normal_on(a, b, r, fr) {
        (b, c)
    } else {
        let (t1, t2) = choose|t1: int, t2: int| 0 <= t1 < t2 < r && a[t1] == a[t2] && fr(t1) && fr(t2) && !#[trigger] gpair_ok(b, t1, t2);
        assert(1 <= b[t1] < 4096 && 1 <= c[t1] < 4096);
        assert(1 <= b[t2] < 4096 && 1 <= c[t2] < 4096);
        lemma_hb(b[t1]);
        lemma_hb(b[t2]);
        if bit(b[t2], hb(b[t1])) {
            // b[t2] += b[t1], c[t1] += c[t2]
            let bn = b[t2] ^ b[t1];
            let cn = c[t1] ^ c[t2];
            let b1 = b.update(t2, bn);
            let c1 = c.update(t1, cn);
            lemma_group_add(ts, a, b, c, t1, t2, r);
            lemma_xor_lower(b[t1], b[t2]);
            let v1 = b[t1];
            let v2 = b[t2];
            let w1 = c[t1];
            let w2 = c[t2];
            assert(v1 < 4096u16 && v2 < 4096u16 ==> (v2 ^ v1) < 4096u16) by (bit_vector);
            assert(w1 < 4096u16 && w2 < 4096u16 ==> (w1 ^ w2) < 4096u16) by (bit_vector);
            assert forall|t: int| 0 <= t < r implies #[trigger] b1[t] < 4096 by {
                assert(1 <= b[t] < 4096);
            }
            assert forall|t: int| 0 <= t < r implies #[trigger] c1[t] < 4096 by {
                assert(1 <= b[t] < 4096 && 1 <= c[t] < 4096);
            }
            if bn == 0 || cn == 0 {
                assert(b1[t2] == 0 || c1[t1] == 0);
                lemma_shorter(ts, a, b1, c1, r, xl);
            }
            assert forall|t: int| 0 <= t < a.len() implies 1 <= #[trigger] b1[t] < 4096 && 1 <= c1[t] < 4096 by {
                assert(1 <= b[t] < 4096 && 1 <= c[t] < 4096);
            }
            assert(completion_of(ts, a, b1, c1));
            lemma_wsum_update(b, t2, bn, r);
            assert((32 - t2) * (bn - b[t2]) < 0) by (nonlinear_arith)
                requires
                    t2 < 32,
                    bn < b[t2],
            ;
            lemma_wsum_nonneg(b1, r);
            let out = lemma_normalize(ts, a, b1, c1, r, xl, fr);
            assert forall|t: int| 0 <= t < r && !fr(t) implies #[trigger] out.0[t] == b[t] && out.1[t] == c[t] by {
                assert(t != t1 && t != t2);
                assert(b1[t] == b[t] && c1[t] == c[t]);
                lemma_kept_at(out, b1, c1, r, fr, t);
            }
            assert forall|t: int| 0 <= t < r && (forall|t3: int| 0 <= t3 < r && t3 != t ==> a[t3] != a[t]) implies #[trigger] out.0[t]
                == b[t] && out.1[t] == c[t] by {
                if t == t1 {
                    assert(a[t2] != a[t1]);
                }
                if t == t2 {
                    assert(a[t1] != a[t2]);
                }
                assert(t != t1 && t != t2);
                assert(forall|t4: int| 0 <= t4 < r && t4 != t ==> a[t4] != a[t]);
                assert(out.0[t] == b1[t]);
                assert(out.1[t] == c1[t]);
            }
            out
        } else {
            // the leading bit of b[t1] is above that of b[t2]: exchange the two terms
            lemma_hb_order(b[t1], b[t2]);
            lemma_hb_order(b[t2], b[t1]);
            assert(hb(b[t1]) != hb(b[t2]));
            assert(b[t1] > b[t2]);
            let b1 = swapped(b, t1, t2);
            let c1 = swapped(c, t1, t2);
            lemma_decomp_swap(ts, a, b, c, t1, t2, r);
            assert forall|t: int| 0 <= t < a.len() implies 1 <= #[trigger] b1[t] < 4096 && 1 <= c1[t] < 4096 by {
                assert(1 <= b[t] < 4096 && 1 <= c[t] < 4096);
            }
            assert(completion_of(ts, a, b1, c1));
            lemma_wsum_swap(b, t1, t2, r);
            lemma_wsum_nonneg(b1, r);
            let out = lemma_normalize(ts, a, b1, c1, r, xl, fr);
            assert forall|t: int| 0 <= t < r && !fr(t) implies #[trigger] out.0[t] == b[t] && out.1[t] == c[t] by {
                assert(t != t1 && t != t2);
                assert(b1[t] == b[t] && c1[t] == c[t]);
                lemma_kept_at(out, b1, c1, r, fr, t);
            }
            assert forall|t: int| 0 <= t < r && (forall|t3: int| 0 <= t3 < r && t3 != t ==> a[t3] != a[t]) implies #[trigger] out.0[t]
                == b[t] && out.1[t] == c[t] by {
                if t == t1 {
                    assert(a[t2] != a[t1]);
                }
                if t == t2 {
                    assert(a[t1] != a[t2]);
                }
                assert(t != t1 && t != t2);
                assert(forall|t4: int| 0 <= t4 < r && t4 != t ==> a[t4] != a[t]);
                assert(out.0[t] == b1[t]);
                assert(out.1[t] == c1[t]);
            }
            out
        }
    }
}

/// A nonempty set has an element with the least value of a measure in the natural numbers.
pub proof fn lemma_argmin<T>(p: spec_fn(T) -> bool, m: spec_fn(T) -> nat, x0: T) -> (x: T)
    requires
        p(x0),
    ensures
        p(x),
        forall|y: T| #[trigger] p(y) ==> m(y) >= m(x),
    decreases m(x0),
{
    if exists|y: T| #[trigger] p(y) && m(y) < m(x0) {
        let y = choose|y: T| #[trigger] p(y) && m(y) < m(x0);
        lemma_argmin(p, m, y)
    } else {
        x0
    }
}

} // verus!
