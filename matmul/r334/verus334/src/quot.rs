//! Decompositions modulo a subspace (stage R1 of PLAN_reduction.md): the mathematics of premise 1 of top.rs in the
//! kernel's words.
//!
//! A subspace S of the first factors is given by a list s of its nonzero elements.  The functionals that kill S are
//! those with dot(x, X) = 0 for every x of s (`kills_all`).  (a, b, c) with r terms is a decomposition of the target
//! modulo S (`decomp_mod`) when T(X) is the sum of the terms with dot(a_t, X) = 1 for every functional X that kills
//! S: Tomar's decomposition of the quotient tensor T_S (arXiv:2610.11823, Section 2.3).  The bound `lb_ok(ts, s, l)`
//! says that every decomposition modulo S whose first factors avoid S (nonzero 9-bit vectors not in s), with nonzero
//! second and third factors, has at least l terms: Tomar's R(S) >= l.
//!
//! Proved here:
//! - a decomposition of the target is a decomposition modulo the empty list, and back (`lemma_mod_of_decomp`,
//!   `lemma_decomp_of_mod`);
//! - lemma cap (his Lemma 2.1): dropping the terms whose first factor is zero or lies in a list u that holds s gives
//!   a decomposition modulo u whose first factors avoid u (`lemma_drop_in`); so when `lb_ok(ts, u, l)`, at most
//!   r - l first factors of a decomposition modulo s lie in u (`lemma_cap`);
//! - padding: a decomposition modulo s with 1 <= r <= n terms and nonzero factors gives one with n terms
//!   (`lemma_pad`): a term a (x) b (x) c becomes a (x) b (x) c' + a (x) b (x) (c + c') with c' not 0 or c;
//! - the quotient target: a decomposition modulo e gives a decomposition of the quotient of the target by functionals
//!   that kill e, with the images of the first factors (`lemma_quotient_mod`; `lemma_quotient` of ip_leaf.rs is the
//!   case of the empty list);
//! - transport (his Section 2.2): a symmetry of the target (`sym_wit` of ip_sym.rs with k = 9: P on the first factors
//!   by its nine functionals prow, Q and R by the images bs and cs of the unit vectors, and the swap) sends a
//!   decomposition modulo s to a decomposition modulo P(s) with the first factors P(a) (`lemma_transport`, in three
//!   steps: `lemma_mod_first`, `lemma_mod_swap`, `lemma_mod_second`); when P is a bijection of the 9-bit vectors it
//!   keeps the first factors nonzero and outside the subspace (`lemma_avoid_map`); so a bound proved for one subspace
//!   holds for every image of it under the group (`lemma_lb_transport`).

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::sym::*;
use crate::ip_sym::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, tx, trow, tcol, mask_of, bsum, lemma_comb_bitsum, lemma_mask_of_bit, lemma_u16_ext, lemma_dotn_comm};
#[cfg(verus_keep_ghost)]
use crate::quo::{qval, qseq, qrow, is_quot, lemma_qval_bit, lemma_dotn_zero, lemma_dotn_xor};

verus! {

// ---------------------------------------------------------------- decompositions modulo a subspace

/// The functional X kills every vector of s (so every vector of their span).
pub open spec fn kills_all(s: Seq<u16>, xx: u16) -> bool {
    forall|j: int| 0 <= j < s.len() ==> !dot(#[trigger] s[j], xx)
}

/// (a, b, c) with r terms is a decomposition of the target ts modulo the subspace with the nonzero elements s: T(X)
/// is the sum of the terms with dot(a_t, X) = 1, for every functional X that kills s.
pub open spec fn decomp_mod(ts: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    &&& ts.len() == 108
    &&& 0 <= r
    &&& r <= a.len()
    &&& r <= b.len()
    &&& r <= c.len()
    &&& forall|xx: u16, y: int|
        kills_all(s, xx) && 0 <= y < 12 ==> #[trigger] tx(ts, xx, y) == tsum(fterm(a, b, c, xx, y), 0, r)
}

/// The first factors a[0..r) avoid the list s: nonzero 9-bit vectors that are not in s.
pub open spec fn avoid(s: Seq<u16>, a: Seq<u16>, r: int) -> bool {
    forall|t: int| 0 <= t < r ==> 1 <= #[trigger] a[t] < 512 && !s.contains(a[t])
}

/// The second and third factors of the r terms are nonzero 9-bit vectors.
pub open spec fn nz_pairs(b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    forall|t: int| 0 <= t < r ==> 1 <= #[trigger] b[t] < 4096 && 1 <= c[t] < 4096
}

/// **The bound l of the subspace with the nonzero elements s** (Tomar's R(S) >= l): every decomposition of ts modulo
/// s whose first factors avoid s, with nonzero second and third factors, has at least l terms.
pub open spec fn lb_ok(ts: Seq<u16>, s: Seq<u16>, l: int) -> bool {
    forall|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int|
        #[trigger] decomp_mod(ts, s, a, b, c, r) && avoid(s, a, r) && nz_pairs(b, c, r) ==> r >= l
}

/// A list that holds every element of s.
pub open spec fn holds_all(u: Seq<u16>, s: Seq<u16>) -> bool {
    forall|j: int| 0 <= j < s.len() ==> u.contains(#[trigger] s[j])
}

/// A functional that kills a list kills every list it holds.
pub proof fn lemma_kills_holds(u: Seq<u16>, s: Seq<u16>, xx: u16)
    requires
        holds_all(u, s),
        kills_all(u, xx),
    ensures
        kills_all(s, xx),
{
    assert forall|j: int| 0 <= j < s.len() implies !dot(#[trigger] s[j], xx) by {
        assert(u.contains(s[j]));
        let i = choose|i: int| 0 <= i < u.len() && u[i] == s[j];
        assert(!dot(u[i], xx));
    }
}

/// A decomposition modulo s is one modulo every list that holds s, with the same terms.
pub proof fn lemma_mod_holds(ts: Seq<u16>, s: Seq<u16>, u: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        decomp_mod(ts, s, a, b, c, r),
        holds_all(u, s),
    ensures
        decomp_mod(ts, u, a, b, c, r),
{
    assert forall|xx: u16, y: int| kills_all(u, xx) && 0 <= y < 12 implies #[trigger] tx(ts, xx, y) == tsum(
        fterm(a, b, c, xx, y),
        0,
        r,
    ) by {
        lemma_kills_holds(u, s, xx);
    }
}

// ---------------------------------------------------------------- the empty list: decompositions of the target

/// A decomposition of the target is a decomposition modulo the empty list.
pub proof fn lemma_mod_of_decomp(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        is_decomp32(ts, a, b, c, r),
        0 <= r,
    ensures
        decomp_mod(ts, Seq::<u16>::empty(), a, b, c, r),
{
    assert forall|xx: u16, y: int| kills_all(Seq::<u16>::empty(), xx) && 0 <= y < 12 implies #[trigger] tx(
        ts,
        xx,
        y,
    ) == tsum(fterm(a, b, c, xx, y), 0, r) by {
        lemma_contract32(ts, a, b, c, r, xx, y);
        let f = xterm(a, b, c, xx, y, 9);
        let g = fterm(a, b, c, xx, y);
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == g(t) by {
        }
        lemma_tsum_agree(f, g, 0, r);
    }
}

/// A decomposition modulo the empty list, with 9-bit first factors and nonzero second and third factors, is a
/// decomposition of the target.
pub proof fn lemma_decomp_of_mod(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        decomp_mod(ts, Seq::<u16>::empty(), a, b, c, r),
        forall|t: int| 0 <= t < r ==> #[trigger] a[t] < 512,
        nz_pairs(b, c, r),
        b.len() == r,
        c.len() == r,
    ensures
        is_decomp32(ts, a, b, c, r),
{
    assert forall|xx: u16, y: int| 1 <= xx < 512 && 0 <= y < 12 implies #[trigger] tx(ts, xx, y) == tsum(
        fterm(a, b, c, xx, y),
        0,
        r,
    ) by {
        assert(kills_all(Seq::<u16>::empty(), xx));
    }
    assert(decomp_on(ts, a, b, c, r, 512));
    lemma_outer_slices_zero_512(ts);
    lemma_decomp_on_full(ts, a, b, c, r, 512);
}

// ---------------------------------------------------------------- the terms that a predicate keeps

/// The t < n with p(t), in order.
pub open spec fn kidx(p: spec_fn(int) -> bool, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 {
        Seq::<int>::empty()
    } else if p(n - 1) {
        kidx(p, n - 1).push(n - 1)
    } else {
        kidx(p, n - 1)
    }
}

/// The entries of v at the positions ix.
pub open spec fn pick(v: Seq<u16>, ix: Seq<int>) -> Seq<u16> {
    Seq::new(ix.len(), |j: int| v[ix[j]])
}

/// The kept positions: as many as ccount, each below n and kept by p.
pub proof fn lemma_kidx(p: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
    ensures
        kidx(p, n).len() == ccount(p, n),
        forall|j: int| 0 <= j < kidx(p, n).len() ==> 0 <= #[trigger] kidx(p, n)[j] < n && p(kidx(p, n)[j]),
    decreases n,
{
    if n > 0 {
        lemma_kidx(p, n - 1);
    }
}

/// The sum of f over the t < n with p(t) is the sum of f over the kept positions.
pub proof fn lemma_tsum_kidx(p: spec_fn(int) -> bool, f: spec_fn(int) -> u16, n: int)
    requires
        0 <= n,
    ensures
        tsum(|t: int| if p(t) { f(t) } else { 0u16 }, 0, n) == tsum(
            |j: int| f(kidx(p, n)[j]),
            0,
            kidx(p, n).len() as int,
        ),
    decreases n,
{
    let h = |t: int| if p(t) { f(t) } else { 0u16 };
    if n > 0 {
        lemma_tsum_kidx(p, f, n - 1);
        let k0 = kidx(p, n - 1);
        let g0 = |j: int| f(k0[j]);
        let m = k0.len() as int;
        if p(n - 1) {
            let k1 = kidx(p, n);
            let g1 = |j: int| f(k1[j]);
            assert(k1 == k0.push(n - 1));
            assert forall|j: int| 0 <= j < m implies #[trigger] g1(j) == g0(j) by {
                assert(k1[j] == k0[j]);
            }
            lemma_tsum_agree(g1, g0, 0, m);
            assert(k1[m] == n - 1);
            assert(g1(m) == f(n - 1));
            assert(h(n - 1) == f(n - 1));
        } else {
            let v = tsum(h, 0, n - 1);
            assert(v ^ 0u16 == v) by (bit_vector);
        }
    }
}

/// The t < n with p(t) and those without make n.
pub proof fn lemma_ccount_split(p: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
    ensures
        ccount(p, n) + ccount(|t: int| !p(t), n) == n,
    decreases n,
{
    if n > 0 {
        lemma_ccount_split(p, n - 1);
    }
}

/// Predicates that agree below n have the same count.
pub proof fn lemma_ccount_agree(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
        forall|t: int| 0 <= t < n ==> #[trigger] p(t) == q(t),
    ensures
        ccount(p, n) == ccount(q, n),
    decreases n,
{
    if n > 0 {
        lemma_ccount_agree(p, q, n - 1);
    }
}

// ---------------------------------------------------------------- lemma cap

/// The terms whose first factor is nonzero and not in u.
pub open spec fn outside(u: Seq<u16>, a: Seq<u16>) -> spec_fn(int) -> bool {
    |t: int| a[t] != 0 && !u.contains(a[t])
}

/// **Dropping the terms in u** (Tomar's Lemma 2.1): a decomposition modulo s gives, by the terms whose first factor
/// is nonzero and outside a list u that holds s, a decomposition modulo u.  Returns the kept positions.
pub proof fn lemma_drop_in(ts: Seq<u16>, s: Seq<u16>, u: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> (ix:
    Seq<int>)
    requires
        decomp_mod(ts, s, a, b, c, r),
        holds_all(u, s),
    ensures
        ix == kidx(outside(u, a), r),
        ix.len() == ccount(outside(u, a), r),
        forall|j: int| 0 <= j < ix.len() ==> 0 <= #[trigger] ix[j] < r && a[ix[j]] != 0 && !u.contains(a[ix[j]]),
        decomp_mod(ts, u, pick(a, ix), pick(b, ix), pick(c, ix), ix.len() as int),
{
    let p = outside(u, a);
    let ix = kidx(p, r);
    lemma_kidx(p, r);
    let a2 = pick(a, ix);
    let b2 = pick(b, ix);
    let c2 = pick(c, ix);
    let r2 = ix.len() as int;
    assert forall|xx: u16, y: int| kills_all(u, xx) && 0 <= y < 12 implies #[trigger] tx(ts, xx, y) == tsum(
        fterm(a2, b2, c2, xx, y),
        0,
        r2,
    ) by {
        lemma_kills_holds(u, s, xx);
        assert(tx(ts, xx, y) == tsum(fterm(a, b, c, xx, y), 0, r));
        let f = fterm(a, b, c, xx, y);
        let h = |t: int| if p(t) { f(t) } else { 0u16 };
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == h(t) by {
            if !p(t) {
                if a[t] == 0 {
                    lemma_dotn_zero(xx, 9);
                } else {
                    assert(u.contains(a[t]));
                    let i = choose|i: int| 0 <= i < u.len() && u[i] == a[t];
                    assert(!dot(u[i], xx));
                }
                assert(f(t) == 0u16);
            }
        }
        lemma_tsum_agree(f, h, 0, r);
        lemma_tsum_kidx(p, f, r);
        let g = |j: int| f(ix[j]);
        let f2 = fterm(a2, b2, c2, xx, y);
        assert forall|j: int| 0 <= j < r2 implies #[trigger] g(j) == f2(j) by {
            assert(a2[j] == a[ix[j]] && b2[j] == b[ix[j]] && c2[j] == c[ix[j]]);
        }
        lemma_tsum_agree(g, f2, 0, r2);
    }
    ix
}

/// **Lemma cap**: when the subspace with the nonzero elements u has the bound l, at most r - l first factors of a
/// decomposition modulo s with nonzero factors lie in u (s inside u).
pub proof fn lemma_cap(ts: Seq<u16>, s: Seq<u16>, u: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, l: int)
    requires
        decomp_mod(ts, s, a, b, c, r),
        holds_all(u, s),
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] a[t] < 512,
        nz_pairs(b, c, r),
        lb_ok(ts, u, l),
    ensures
        ccount(|t: int| u.contains(a[t]), r) <= r - l,
{
    let ix = lemma_drop_in(ts, s, u, a, b, c, r);
    let p = outside(u, a);
    let a2 = pick(a, ix);
    let b2 = pick(b, ix);
    let c2 = pick(c, ix);
    let r2 = ix.len() as int;
    assert forall|j: int| 0 <= j < r2 implies 1 <= #[trigger] a2[j] < 512 && !u.contains(a2[j]) by {
        assert(a2[j] == a[ix[j]]);
    }
    assert forall|j: int| 0 <= j < r2 implies 1 <= #[trigger] b2[j] < 4096 && 1 <= c2[j] < 4096 by {
        assert(b2[j] == b[ix[j]] && c2[j] == c[ix[j]]);
    }
    assert(avoid(u, a2, r2));
    assert(nz_pairs(b2, c2, r2));
    assert(decomp_mod(ts, u, a2, b2, c2, r2));
    assert(r2 >= l);
    lemma_ccount_split(p, r);
    let q1 = |t: int| !p(t);
    let q2 = |t: int| u.contains(a[t]);
    assert forall|t: int| 0 <= t < r implies #[trigger] q1(t) == q2(t) by {
        assert(a[t] != 0);
    }
    lemma_ccount_agree(q1, q2, r);
}

// ---------------------------------------------------------------- padding

/// **Padding**: a decomposition modulo s with 1 <= r <= n terms, first factors avoiding s and nonzero second and
/// third factors, gives one with exactly n terms (sequences of length n).
pub proof fn lemma_pad(ts: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, n: int) -> (out: (
    Seq<u16>,
    Seq<u16>,
    Seq<u16>,
))
    requires
        decomp_mod(ts, s, a, b, c, r),
        avoid(s, a, r),
        nz_pairs(b, c, r),
        1 <= r <= n,
    ensures
        out.0.len() == n,
        out.1.len() == n,
        out.2.len() == n,
        decomp_mod(ts, s, out.0, out.1, out.2, n),
        avoid(s, out.0, n),
        nz_pairs(out.1, out.2, n),
    decreases n - r,
{
    if r == n {
        let a2 = a.subrange(0, r);
        let b2 = b.subrange(0, r);
        let c2 = c.subrange(0, r);
        assert forall|xx: u16, y: int| kills_all(s, xx) && 0 <= y < 12 implies #[trigger] tx(ts, xx, y) == tsum(
            fterm(a2, b2, c2, xx, y),
            0,
            r,
        ) by {
            let f = fterm(a, b, c, xx, y);
            let f2 = fterm(a2, b2, c2, xx, y);
            assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == f2(t) by {
            }
            lemma_tsum_agree(f, f2, 0, r);
        }
        (a2, b2, c2)
    } else {
        let cv = c[r - 1];
        let cp: u16 = if cv == 1u16 {
            2u16
        } else {
            1u16
        };
        let a2 = a.subrange(0, r).push(a[r - 1]);
        let b2 = b.subrange(0, r).push(b[r - 1]);
        let c2 = c.subrange(0, r).update(r - 1, cp).push(cv ^ cp);
        assert(cv < 4096 && cp < 4 ==> (cv ^ cp) < 4096) by (bit_vector);
        assert(cv != cp ==> (cv ^ cp) != 0u16) by (bit_vector);
        assert forall|xx: u16, y: int| kills_all(s, xx) && 0 <= y < 12 implies #[trigger] tx(ts, xx, y) == tsum(
            fterm(a2, b2, c2, xx, y),
            0,
            r + 1,
        ) by {
            let f = fterm(a, b, c, xx, y);
            let f2 = fterm(a2, b2, c2, xx, y);
            assert forall|t: int| 0 <= t < r - 1 implies #[trigger] f(t) == f2(t) by {
            }
            lemma_tsum_agree(f, f2, 0, r - 1);
            let p = tsum(f, 0, r - 1);
            assert(tsum(f2, 0, r - 1) == p);
            assert(tsum(f2, 0, r) == tsum(f2, 0, r - 1) ^ f2(r - 1));
            assert(tsum(f2, 0, r + 1) == tsum(f2, 0, r) ^ f2(r));
            assert(tsum(f, 0, r) == p ^ f(r - 1));
            assert(a2[r - 1] == a[r - 1] && b2[r - 1] == b[r - 1] && c2[r - 1] == cp);
            assert(a2[r] == a[r - 1] && b2[r] == b[r - 1] && c2[r] == cv ^ cp);
            let q = dot(a[r - 1], xx) && bit(b[r - 1], y);
            if q {
                assert(f(r - 1) == cv);
                assert(f2(r - 1) == cp);
                assert(f2(r) == cv ^ cp);
                assert((p ^ cp) ^ (cv ^ cp) == p ^ cv) by (bit_vector);
            } else {
                assert(f(r - 1) == 0u16);
                assert(f2(r - 1) == 0u16);
                assert(f2(r) == 0u16);
                assert((p ^ 0u16) ^ 0u16 == p ^ 0u16) by (bit_vector);
            }
        }
        assert(decomp_mod(ts, s, a2, b2, c2, r + 1));
        assert(avoid(s, a2, r + 1));
        assert(nz_pairs(b2, c2, r + 1));
        lemma_pad(ts, s, a2, b2, c2, r + 1, n)
    }
}

// ---------------------------------------------------------------- the quotient target

/// **The quotient of a decomposition modulo e**: a decomposition modulo e gives a decomposition of the quotient of
/// the target by functionals fx[0..k) that kill e, with the images of the first factors.
pub proof fn lemma_quotient_mod(
    ts: Seq<u16>,
    e: Seq<u16>,
    a: Seq<u16>,
    b: Seq<u16>,
    c: Seq<u16>,
    r: int,
    fx: Seq<u16>,
    k: int,
    ts2: Seq<u16>,
)
    requires
        decomp_mod(ts, e, a, b, c, r),
        0 <= k <= 9,
        fx.len() == 9,
        forall|i: int| 0 <= i < k ==> kills_all(e, #[trigger] fx[i]),
        is_quot(ts, fx, k, ts2),
    ensures
        is_decomp32(ts2, qseq(fx, k, a), b, c, r),
{
    let qa = qseq(fx, k, a);
    assert forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 12 implies #[trigger] trow(ts2, i, y) == tsum(
        sterm(qa, b, c, i, y),
        0,
        r,
    ) by {
        if i < k {
            assert(tx(ts, fx[i], y) == tsum(fterm(a, b, c, fx[i], y), 0, r));
            assert forall|t: int| 0 <= t < r implies #[trigger] sterm(qa, b, c, i, y)(t) == fterm(a, b, c, fx[i], y)(
                t,
            ) by {
                lemma_qval_bit(fx, k, a[t], i);
            }
            lemma_tsum_agree(sterm(qa, b, c, i, y), fterm(a, b, c, fx[i], y), 0, r);
        } else {
            assert forall|t: int| 0 <= t < r implies #[trigger] sterm(qa, b, c, i, y)(t) == 0u16 by {
                lemma_qval_bit(fx, k, a[t], i);
            }
            lemma_tsum_zero(sterm(qa, b, c, i, y), 0, r);
        }
    }
}

// ---------------------------------------------------------------- sums of bits and combinations

/// Sequences whose entries have the same bits l1 and l2 give the same bit sums.
pub proof fn lemma_bsum_agree2(v1: Seq<u16>, v2: Seq<u16>, k: u16, n: int, l1: int, l2: int)
    requires
        0 <= n,
        forall|x: int| 0 <= x < n ==> #[trigger] bit(v1[x], l1) == bit(v2[x], l2),
    ensures
        bsum(v1, k, n, l1) == bsum(v2, k, n, l2),
    decreases n,
{
    if n > 0 {
        lemma_bsum_agree2(v1, v2, k, n - 1, l1, l2);
    }
}

/// A bit sum over entries without the bit is false.
pub proof fn lemma_bsum_false(v: Seq<u16>, k: u16, n: int, l: int)
    requires
        0 <= n,
        forall|x: int| 0 <= x < n ==> !#[trigger] bit(v[x], l),
    ensures
        !bsum(v, k, n, l),
    decreases n,
{
    if n > 0 {
        lemma_bsum_false(v, k, n - 1, l);
    }
}

/// A combination of zero entries is zero.
pub proof fn lemma_comb_of_zeros(v: Seq<u16>, k: u16, n: int)
    requires
        0 <= n,
        forall|j: int| 0 <= j < n ==> #[trigger] v[j] == 0u16,
    ensures
        comb(v, k, n) == 0u16,
    decreases n,
{
    if n > 0 {
        lemma_comb_of_zeros(v, k, n - 1);
        assert(0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
}

/// comb is linear in the entries: the combination of the sums is the sum of the combinations.
pub proof fn lemma_comb_vec_xor(v1: Seq<u16>, v2: Seq<u16>, v3: Seq<u16>, k: u16, n: int)
    requires
        0 <= n,
        forall|j: int| 0 <= j < n ==> #[trigger] v3[j] == v1[j] ^ v2[j],
    ensures
        comb(v3, k, n) == comb(v1, k, n) ^ comb(v2, k, n),
    decreases n,
{
    if n > 0 {
        lemma_comb_vec_xor(v1, v2, v3, k, n - 1);
        let p = comb(v1, k, n - 1);
        let q = comb(v2, k, n - 1);
        let x = v1[n - 1];
        let y = v2[n - 1];
        if bit(k, n - 1) {
            assert((p ^ q) ^ (x ^ y) == (p ^ x) ^ (q ^ y)) by (bit_vector);
        } else {
            assert((p ^ q) ^ 0u16 == (p ^ 0u16) ^ (q ^ 0u16)) by (bit_vector);
        }
    } else {
        assert(0u16 == 0u16 ^ 0u16) by (bit_vector);
    }
}

/// The image under cs of a combination is the combination of the images.
pub proof fn lemma_comb_img(cs: Seq<u16>, w: Seq<u16>, wi: Seq<u16>, k: u16, n: int)
    requires
        0 <= n <= 9,
        forall|j: int| 0 <= j < n ==> #[trigger] wi[j] == comb(cs, w[j], 12),
    ensures
        comb(wi, k, n) == comb(cs, comb(w, k, n), 12),
    decreases n,
{
    if n > 0 {
        lemma_comb_img(cs, w, wi, k, n - 1);
        let p = comb(w, k, n - 1);
        if bit(k, n - 1) {
            lemma_comb_xor(cs, p, w[n - 1], 12);
        } else {
            lemma_comb_xor(cs, p, 0u16, 12);
            lemma_comb_zero(cs, 12);
            assert(p ^ 0u16 == p) by (bit_vector);
        }
    } else {
        lemma_comb_zero(cs, 12);
    }
}

// ---------------------------------------------------------------- T(X) as a function of the functional

/// T(X) is linear in X.
pub proof fn lemma_tx_xor(ts: Seq<u16>, p: u16, q: u16, y: int)
    ensures
        tx(ts, p ^ q, y) == tx(ts, p, y) ^ tx(ts, q, y),
{
    lemma_comb_xor(tcol(ts, y), p, q, 9);
}

pub proof fn lemma_tx_zero(ts: Seq<u16>, y: int)
    ensures
        tx(ts, 0u16, y) == 0u16,
{
    lemma_comb_zero(tcol(ts, y), 9);
}

/// The combination with X of the slices T(prow[i]) is the slice of the combination of the functionals.
pub proof fn lemma_tx_comb(ts: Seq<u16>, prow: Seq<u16>, q: Seq<u16>, xx: u16, y: int, n: int)
    requires
        0 <= n <= 9,
        prow.len() == 9,
        forall|i: int| 0 <= i < n ==> #[trigger] q[i] == tx(ts, prow[i], y),
    ensures
        comb(q, xx, n) == tx(ts, comb(prow, xx, n), y),
    decreases n,
{
    if n > 0 {
        lemma_tx_comb(ts, prow, q, xx, y, n - 1);
        let c1 = comb(prow, xx, n - 1);
        if bit(xx, n - 1) {
            lemma_tx_xor(ts, c1, prow[n - 1], y);
        } else {
            lemma_tx_xor(ts, c1, 0u16, y);
            lemma_tx_zero(ts, y);
        }
    } else {
        lemma_tx_zero(ts, y);
    }
}

/// **The adjoint**: dot(v, comb(prow, X)) is dot(P(v), X), for P with the functionals prow.
pub proof fn lemma_adjoint(prow: Seq<u16>, v: u16, xx: u16, n: int)
    requires
        0 <= n <= 9,
        prow.len() == 9,
    ensures
        dotn(v, comb(prow, xx, n), 9) == dotn(qval(prow, 9, v), xx, n),
    decreases n,
{
    if n > 0 {
        lemma_adjoint(prow, v, xx, n - 1);
        let c1 = comb(prow, xx, n - 1);
        let sel = if bit(xx, n - 1) {
            prow[n - 1]
        } else {
            0u16
        };
        lemma_dotn_comm(v, c1 ^ sel, 9);
        lemma_dotn_xor(c1, sel, v, 9);
        lemma_dotn_comm(c1, v, 9);
        lemma_dotn_comm(sel, v, 9);
        lemma_dotn_zero(v, 9);
        lemma_qval_bit(prow, 9, v, n - 1);
    } else {
        lemma_dotn_comm(v, 0u16, 9);
        lemma_dotn_zero(v, 9);
    }
}

// ---------------------------------------------------------------- transport along a symmetry

/// **P on the first factors**: a decomposition modulo s is, with the first factors P(a), a decomposition of the
/// target P(T) (the quotient by the nine functionals prow) modulo P(s).
pub proof fn lemma_mod_first(ts: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, prow: Seq<u16>)
    requires
        decomp_mod(ts, s, a, b, c, r),
        prow.len() == 9,
    ensures
        decomp_mod(qtarget(ts, prow, 9), qseq(prow, 9, s), qseq(prow, 9, a), b, c, r),
{
    let tq = qtarget(ts, prow, 9);
    let ps = qseq(prow, 9, s);
    let pa = qseq(prow, 9, a);
    assert forall|xx: u16, y: int| kills_all(ps, xx) && 0 <= y < 12 implies #[trigger] tx(tq, xx, y) == tsum(
        fterm(pa, b, c, xx, y),
        0,
        r,
    ) by {
        let q = tcol(tq, y);
        assert forall|i: int| 0 <= i < 9 implies #[trigger] q[i] == tx(ts, prow[i], y) by {
            assert((12 * i + y) / 12 == i && (12 * i + y) % 12 == y);
            assert(tq[12 * i + y] == qrow(ts, prow, 9, i, y));
        }
        lemma_tx_comb(ts, prow, q, xx, y, 9);
        let phi = comb(prow, xx, 9);
        assert forall|j: int| 0 <= j < s.len() implies !dot(#[trigger] s[j], phi) by {
            lemma_adjoint(prow, s[j], xx, 9);
            assert(ps[j] == qval(prow, 9, s[j]));
            assert(!dot(ps[j], xx));
        }
        assert(kills_all(s, phi));
        assert(tx(ts, phi, y) == tsum(fterm(a, b, c, phi, y), 0, r));
        let f = fterm(a, b, c, phi, y);
        let g = fterm(pa, b, c, xx, y);
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == g(t) by {
            lemma_adjoint(prow, a[t], xx, 9);
            assert(pa[t] == qval(prow, 9, a[t]));
        }
        lemma_tsum_agree(f, g, 0, r);
    }
}

/// **The swap**: a decomposition modulo s of a target gives the decomposition (a, c, b) of its swap, modulo s.
pub proof fn lemma_mod_swap(ts: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        decomp_mod(ts, s, a, b, c, r),
        forall|t: int| 0 <= t < r ==> #[trigger] b[t] < 4096,
    ensures
        decomp_mod(tswap(ts), s, a, c, b, r),
{
    let t2 = tswap(ts);
    assert forall|xx: u16, z: int| kills_all(s, xx) && 0 <= z < 12 implies #[trigger] tx(t2, xx, z) == tsum(
        fterm(a, c, b, xx, z),
        0,
        r,
    ) by {
        let lhs = tx(t2, xx, z);
        let rhs = tsum(fterm(a, c, b, xx, z), 0, r);
        let v2 = tcol(t2, z);
        assert forall|x: int| 0 <= x < 9 implies #[trigger] v2[x] == swrow(ts, x, z) by {
            assert((12 * x + z) / 12 == x && (12 * x + z) % 12 == z);
        }
        assert forall|y: int| 0 <= y < 16 implies #[trigger] bit(lhs, y) == bit(rhs, y) by {
            lemma_comb_bitsum(v2, xx, 9, y);
            lemma_tsum_bit(fterm(a, c, b, xx, z), 0, r, y);
            let gr = |t: int| bit(fterm(a, c, b, xx, z)(t), y);
            if y < 12 {
                // bit y of the swapped rows is bit z of the rows y
                assert forall|x: int| 0 <= x < 9 implies #[trigger] bit(v2[x], y) == bit(tcol(ts, y)[x], z) by {
                    lemma_mask_of_bit(|y2: int| bit(ts[12 * x + y2], z), 0, 12, y);
                }
                lemma_bsum_agree2(v2, tcol(ts, y), xx, 9, y, z);
                lemma_comb_bitsum(tcol(ts, y), xx, 9, z);
                assert(tx(ts, xx, y) == tsum(fterm(a, b, c, xx, y), 0, r));
                lemma_tsum_bit(fterm(a, b, c, xx, y), 0, r, z);
                let gl = |t: int| bit(fterm(a, b, c, xx, y)(t), z);
                assert forall|t: int| 0 <= t < r implies #[trigger] gl(t) == gr(t) by {
                    lemma_sel_bit(dot(a[t], xx) && bit(b[t], y), c[t], z);
                    lemma_sel_bit(dot(a[t], xx) && bit(c[t], z), b[t], y);
                }
                lemma_bxor_agree(gl, gr, 0, r);
            } else {
                assert forall|x: int| 0 <= x < 9 implies !#[trigger] bit(v2[x], y) by {
                    lemma_mask_of_bit(|y2: int| bit(ts[12 * x + y2], z), 0, 12, y);
                }
                lemma_bsum_false(v2, xx, 9, y);
                assert forall|t: int| 0 <= t < r implies !#[trigger] gr(t) by {
                    lemma_sel_bit(dot(a[t], xx) && bit(c[t], z), b[t], y);
                    lemma_high_bits(b[t], y);
                }
                lemma_bxor_false(gr, 0, r);
            }
        }
        lemma_u16_ext(lhs, rhs);
    }
}

/// The sum of the rows y of T(X) with bit y of m is the sum of the c_t over the terms with dot(a_t, X) = 1 and
/// b_t . m = 1 (the contraction over y, for a functional slice).
pub proof fn lemma_contract_xy(ts: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, xx: u16, m: u16, q: Seq<u16>, n: int)
    requires
        decomp_mod(ts, s, a, b, c, r),
        kills_all(s, xx),
        0 <= n <= 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] q[y] == tx(ts, xx, y),
    ensures
        comb(q, m, n) == tsum(|t: int| if dot(a[t], xx) && dotn(b[t], m, n) { c[t] } else { 0u16 }, 0, r),
    decreases n,
{
    let h = |t: int| if dot(a[t], xx) && dotn(b[t], m, n) { c[t] } else { 0u16 };
    if n == 0 {
        lemma_tsum_zero(h, 0, r);
    } else {
        lemma_contract_xy(ts, s, a, b, c, r, xx, m, q, n - 1);
        let f = |t: int| if dot(a[t], xx) && dotn(b[t], m, n - 1) { c[t] } else { 0u16 };
        let g = fterm(a, b, c, xx, n - 1);
        let p = comb(q, m, n - 1);
        if bit(m, n - 1) {
            assert(tx(ts, xx, n - 1) == tsum(g, 0, r));
            assert forall|t: int| 0 <= t < r implies #[trigger] h(t) == f(t) ^ g(t) by {
                lemma_sel_xor(dot(a[t], xx) && dotn(b[t], m, n - 1), dot(a[t], xx) && bit(b[t], n - 1), c[t]);
            }
            lemma_tsum_xor(f, g, h, 0, r);
        } else {
            assert(p ^ 0u16 == p) by (bit_vector);
            assert forall|t: int| 0 <= t < r implies #[trigger] h(t) == f(t) by {
            }
            lemma_tsum_agree(h, f, 0, r);
        }
    }
}

/// The sum over the slices x of X of the combinations of their rows with m is the combination with m of the rows
/// of T(X).
pub proof fn lemma_exchange(tin: Seq<u16>, xx: u16, m: u16, w: Seq<u16>, q: Seq<u16>, n: int)
    requires
        tin.len() == 108,
        0 <= n <= 12,
        w.len() == 9,
        q.len() == 12,
        forall|x: int| 0 <= x < 9 ==> #[trigger] w[x] == comb(slice(tin, x), m, n),
        forall|y: int| 0 <= y < 12 ==> #[trigger] q[y] == tx(tin, xx, y),
    ensures
        comb(w, xx, 9) == comb(q, m, n),
    decreases n,
{
    if n == 0 {
        assert forall|x: int| 0 <= x < 9 implies #[trigger] w[x] == 0u16 by {
        }
        lemma_comb_of_zeros(w, xx, 9);
    } else {
        let w0 = Seq::new(9, |x: int| comb(slice(tin, x), m, n - 1));
        lemma_exchange(tin, xx, m, w0, q, n - 1);
        if bit(m, n - 1) {
            let col = tcol(tin, n - 1);
            assert forall|x: int| 0 <= x < 9 implies #[trigger] w[x] == w0[x] ^ col[x] by {
                assert(slice(tin, x)[n - 1] == tin[12 * x + n - 1]);
            }
            lemma_comb_vec_xor(w0, col, w, xx, 9);
            assert(comb(col, xx, 9) == tx(tin, xx, n - 1));
        } else {
            assert forall|x: int| 0 <= x < 9 implies #[trigger] w[x] == w0[x] by {
                let v = w0[x];
                assert(v ^ 0u16 == v) by (bit_vector);
            }
            crate::tight::lemma_comb_agree(w, w0, xx, 9);
            let p = comb(q, m, n - 1);
            assert(p ^ 0u16 == p) by (bit_vector);
        }
    }
}

/// **Q and R on the second and third factors**: the maps with images bs and cs that send tin to tout (`inv2_ok`)
/// send a decomposition of tin modulo s to a decomposition of tout modulo s with the same first factors.
pub proof fn lemma_mod_second(tin: Seq<u16>, tout: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, bs: Seq<u16>, cs: Seq<u16>)
    requires
        decomp_mod(tin, s, a, b, c, r),
        inv2_ok(tin, tout, bs, cs),
        bs.len() == 12,
        tout.len() == 108,
    ensures
        decomp_mod(tout, s, a, act(bs, b), act(cs, c), r),
{
    let b1 = act(bs, b);
    let c1 = act(cs, c);
    assert forall|xx: u16, y2: int| kills_all(s, xx) && 0 <= y2 < 12 implies #[trigger] tx(tout, xx, y2) == tsum(
        fterm(a, b1, c1, xx, y2),
        0,
        r,
    ) by {
        let m = colm(bs, y2);
        let w = Seq::new(9, |x: int| comb(slice(tin, x), m, 12));
        let wi = tcol(tout, y2);
        assert forall|x: int| 0 <= x < 9 implies #[trigger] wi[x] == comb(cs, w[x], 12) by {
            assert(wi[x] == tout[12 * x + y2]);
        }
        lemma_comb_img(cs, w, wi, xx, 9);
        let q = Seq::new(12, |y: int| tx(tin, xx, y));
        lemma_exchange(tin, xx, m, w, q, 12);
        lemma_contract_xy(tin, s, a, b, c, r, xx, m, q, 12);
        let g = |t: int| if dot(a[t], xx) && dotn(b[t], m, 12) { c[t] } else { 0u16 };
        let s1 = fterm(a, b1, c1, xx, y2);
        assert forall|t: int| 0 <= t < r implies #[trigger] s1(t) == comb(cs, g(t), 12) by {
            lemma_img_bit(bs, b[t], y2, 12);
            lemma_comb_zero(cs, 12);
        }
        lemma_img_sum(cs, g, s1, r);
    }
}

/// The second and third factors cut to the r terms keep a decomposition modulo s.
pub proof fn lemma_mod_cut(ts: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        decomp_mod(ts, s, a, b, c, r),
    ensures
        decomp_mod(ts, s, a, b.subrange(0, r), c.subrange(0, r), r),
{
    let b2 = b.subrange(0, r);
    let c2 = c.subrange(0, r);
    assert forall|xx: u16, y: int| kills_all(s, xx) && 0 <= y < 12 implies #[trigger] tx(ts, xx, y) == tsum(
        fterm(a, b2, c2, xx, y),
        0,
        r,
    ) by {
        let f = fterm(a, b, c, xx, y);
        let f2 = fterm(a, b2, c2, xx, y);
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == f2(t) by {
        }
        lemma_tsum_agree(f, f2, 0, r);
    }
}

/// **Transport**: a symmetry of the target sends a decomposition modulo s with nonzero second and third factors to
/// a decomposition modulo P(s) with the first factors P(a) and nonzero second and third factors.
pub proof fn lemma_transport(ts: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, prow: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>, sw: bool) -> (out: (Seq<u16>, Seq<u16>))
    requires
        sym_wit(ts, 9, prow, bs, cs, sw),
        decomp_mod(ts, s, a, b, c, r),
        nz_pairs(b, c, r),
    ensures
        out.0.len() == r,
        out.1.len() == r,
        decomp_mod(ts, qseq(prow, 9, s), qseq(prow, 9, a), out.0, out.1, r),
        nz_pairs(out.0, out.1, r),
{
    lemma_mod_cut(ts, s, a, b, c, r);
    let b0 = b.subrange(0, r);
    let c0 = c.subrange(0, r);
    assert(b0.len() == r && c0.len() == r);
    assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] b0[t] < 4096 by {
        assert(b0[t] == b[t]);
    }
    assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] c0[t] < 4096 by {
        assert(1 <= b[t] < 4096 && 1 <= c[t] < 4096);
        assert(c0[t] == c[t]);
    }
    let tq = qtarget(ts, prow, 9);
    let ps = qseq(prow, 9, s);
    let pa = qseq(prow, 9, a);
    lemma_mod_first(ts, s, a, b0, c0, r, prow);
    assert(tq.len() == 108);
    if sw {
        lemma_mod_swap(tq, ps, pa, b0, c0, r);
        assert(tswap(tq).len() == 108);
        lemma_mod_second(tswap(tq), ts, ps, pa, c0, b0, r, bs, cs);
        lemma_act_range(bs, c0);
        lemma_act_range(cs, b0);
        (act(bs, c0), act(cs, b0))
    } else {
        lemma_mod_second(tq, ts, ps, pa, b0, c0, r, bs, cs);
        lemma_act_range(bs, b0);
        lemma_act_range(cs, c0);
        (act(bs, b0), act(cs, c0))
    }
}

// ---------------------------------------------------------------- the first factors under a bijection

/// P, with the functionals prow, is one to one on the 9-bit vectors.
pub open spec fn injective9(prow: Seq<u16>) -> bool {
    forall|v: u16, w: u16|
        v < 512 && w < 512 && #[trigger] qval(prow, 9, v) == #[trigger] qval(prow, 9, w) ==> v == w
}

/// The image of 0 is 0.
pub proof fn lemma_qval_zero(prow: Seq<u16>)
    requires
        prow.len() == 9,
    ensures
        qval(prow, 9, 0u16) == 0u16,
{
    let q = qval(prow, 9, 0u16);
    assert forall|l: int| 0 <= l < 16 implies #[trigger] bit(q, l) == bit(0u16, l) by {
        lemma_qval_bit(prow, 9, 0u16, l);
        lemma_dotn_zero(prow[l], 9);
        let tl = l as u16;
        assert((0u16 >> tl) & 1u16 == 0u16) by (bit_vector);
    }
    lemma_u16_ext(q, 0u16);
}

/// The image of a vector is a 9-bit vector.
pub proof fn lemma_qval_lt512(prow: Seq<u16>, v: u16)
    requires
        prow.len() == 9,
    ensures
        qval(prow, 9, v) < 512,
{
    let q = qval(prow, 9, v);
    assert forall|l: int| 9 <= l < 16 implies !#[trigger] bit(q, l) by {
        lemma_qval_bit(prow, 9, v, l);
    }
    assert(!bit(q, 9) && !bit(q, 10) && !bit(q, 11) && !bit(q, 12) && !bit(q, 13) && !bit(q, 14) && !bit(q, 15));
    assert(((q >> 9u16) & 1u16 != 1u16) && ((q >> 10u16) & 1u16 != 1u16) && ((q >> 11u16) & 1u16 != 1u16) && ((q
        >> 12u16) & 1u16 != 1u16) && ((q >> 13u16) & 1u16 != 1u16) && ((q >> 14u16) & 1u16 != 1u16) && ((q >> 15u16)
        & 1u16 != 1u16) ==> q < 512) by (bit_vector);
}

/// **A bijection keeps the first factors outside**: when P is one to one, the images of first factors that avoid s
/// avoid P(s).
pub proof fn lemma_avoid_map(s: Seq<u16>, a: Seq<u16>, r: int, prow: Seq<u16>)
    requires
        avoid(s, a, r),
        r <= a.len(),
        injective9(prow),
        prow.len() == 9,
        forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j] < 512,
    ensures
        avoid(qseq(prow, 9, s), qseq(prow, 9, a), r),
{
    let ps = qseq(prow, 9, s);
    let pa = qseq(prow, 9, a);
    lemma_qval_zero(prow);
    assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] pa[t] < 512 && !ps.contains(pa[t]) by {
        lemma_qval_lt512(prow, a[t]);
        assert(pa[t] == qval(prow, 9, a[t]));
        if pa[t] == 0u16 {
            assert(qval(prow, 9, a[t]) == qval(prow, 9, 0u16));
            assert(a[t] == 0u16);
        }
        if ps.contains(pa[t]) {
            let j = choose|j: int| 0 <= j < ps.len() && ps[j] == pa[t];
            assert(qval(prow, 9, s[j]) == qval(prow, 9, a[t]));
            assert(s[j] == a[t]);
            assert(s.contains(a[t]));
        }
    }
}

/// First factors that avoid a list avoid every list it holds.
pub proof fn lemma_avoid_holds(s1: Seq<u16>, s2: Seq<u16>, a: Seq<u16>, r: int)
    requires
        avoid(s1, a, r),
        holds_all(s1, s2),
    ensures
        avoid(s2, a, r),
{
    assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] a[t] < 512 && !s2.contains(a[t]) by {
        if s2.contains(a[t]) {
            let j = choose|j: int| 0 <= j < s2.len() && s2[j] == a[t];
            assert(s1.contains(s2[j]));
        }
    }
}

/// **A bound moves along the group**: when the subspace with the elements k has the bound l, and a symmetry with a
/// one-to-one P maps the elements u onto k, the subspace with the elements u has the bound l.
pub proof fn lemma_lb_transport(ts: Seq<u16>, u: Seq<u16>, k: Seq<u16>, l: int, prow: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>, sw: bool)
    requires
        sym_wit(ts, 9, prow, bs, cs, sw),
        injective9(prow),
        lb_ok(ts, k, l),
        holds_all(k, qseq(prow, 9, u)),
        holds_all(qseq(prow, 9, u), k),
        forall|j: int| 0 <= j < u.len() ==> #[trigger] u[j] < 512,
    ensures
        lb_ok(ts, u, l),
{
    let pu = qseq(prow, 9, u);
    assert forall|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int|
        #[trigger] decomp_mod(ts, u, a, b, c, r) && avoid(u, a, r) && nz_pairs(b, c, r) implies r >= l by {
        let out = lemma_transport(ts, u, a, b, c, r, prow, bs, cs, sw);
        let pa = qseq(prow, 9, a);
        lemma_mod_holds(ts, pu, k, pa, out.0, out.1, r);
        lemma_avoid_map(u, a, r, prow);
        lemma_avoid_holds(pu, k, pa, r);
        assert(decomp_mod(ts, k, pa, out.0, out.1, r) && avoid(k, pa, r) && nz_pairs(out.0, out.1, r));
    }
}

} // verus!
