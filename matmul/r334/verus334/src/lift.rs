//! The lift test of the finer last step (stage S9a of PLAN_334.md; ../exp/lift.rs of the main session is the unverified
//! test it follows).
//!
//! The r terms (a, b, c) of a decomposition of the target modulo the point v lift by taking for each term the first
//! factor a_t or a_t + v.  `small_lift` says that some lift and one more term v (x) x (x) y (x or y may be 0) decompose
//! the target exactly: T minus the lifted terms is v (x) x y^T, of rank 1 or 0.
//!
//! The test.  Let p be a bit of v and M_0 the 12 x 12 matrix with the rows T(e_p) + sum over the t with bit p of a_t
//! of the rows of b_t c_t^T (`m0_ok`).  A small lift gives M_0 = sum over the lifted t of b_t c_t^T + x y^T
//! (`lemma_m0_split`).  A certificate for x is a 12 x 12 matrix W (its rows w_0 .. w_11) with x^T W = 0 (the rows of W
//! with bit y of x sum to 0), b_t^T W c_t = 0 for every term, and <W, M_0> = 1 (`cert_ok`).  Then <W, M> = 0 for
//! every M = sum of some b_t c_t^T + x y^T, so no lift and no y fit (`lemma_no_lift`).  For x = 0 any certificate
//! does.  `check_no_lift` checks a certificate for each of the 4,095 vectors x != 0, which an unproved elimination
//! finds (`find_cert`).

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::ksym::comb12;
use crate::lsys::dot12;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, tx, tcol, lemma_dotn_comm};
#[cfg(verus_keep_ghost)]
use crate::quo::{lemma_dotn_xor, lemma_dotn_zero};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u64_trailing_zeros, u64_trailing_zeros};
#[cfg(verus_keep_ghost)]
use crate::tensor::trow;
#[cfg(verus_keep_ghost)]
use crate::sym::{sym_pair, act, nz_ok, lemma_sym_transform};
#[cfg(verus_keep_ghost)]
use crate::quot::{decomp_mod, kills_all, lemma_mod_of_decomp, nz_pairs, lemma_transport, lemma_quotient_mod};
#[cfg(verus_keep_ghost)]
use crate::ip_sym::{sym_wit, lemma_tsum_perm};
#[cfg(verus_keep_ghost)]
use crate::quo::{qval, qseq, is_quot, lemma_qval_bit};
#[cfg(verus_keep_ghost)]
use crate::tensor::lemma_u16_ext;
#[cfg(verus_keep_ghost)]
use crate::sym::lemma_bit_xor;
#[cfg(verus_keep_ghost)]
use crate::top::{completion_of, has_completion};

verus! {

// ---------------------------------------------------------------- the statement

/// a2 lifts a by v: each of the r first factors is a_t or a_t + v.
pub open spec fn is_lift(a: Seq<u16>, a2: Seq<u16>, v: u16, r: int) -> bool {
    &&& r <= a.len()
    &&& r <= a2.len()
    &&& forall|t: int| 0 <= t < r ==> #[trigger] a2[t] == a[t] || a2[t] == a[t] ^ v
}

/// The lift a2 of the r terms and one more term v (x) x (x) y decompose the target: for every functional X and row
/// yy, T(X) row yy is the sum of the terms with dot(a2_t, X) = 1 and bit yy of b_t, plus y when dot(v, X) = 1 and bit
/// yy of x.  x and y are 12-bit vectors (either may be 0).
pub open spec fn lift_dec(ts: Seq<u16>, v: u16, a: Seq<u16>, a2: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, x: u16, y: u16) -> bool {
    &&& is_lift(a, a2, v, r)
    &&& r <= b.len()
    &&& r <= c.len()
    &&& x < 4096
    &&& y < 4096
    &&& forall|xx: u16, yy: int|
        0 <= yy < 12 ==> #[trigger] tx(ts, xx, yy) == tsum(fterm(a2, b, c, xx, yy), 0, r) ^ (if dot(v, xx) && bit(x, yy) {
            y
        } else {
            0u16
        })
}

/// **A small lift** of the r terms (a, b, c) by v: some lift and one more term v (x) x (x) y decompose the target.
pub open spec fn small_lift(ts: Seq<u16>, v: u16, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    exists|a2: Seq<u16>, x: u16, y: u16| #[trigger] lift_dec(ts, v, a, a2, b, c, r, x, y)
}

/// **The claim of a leaf in lift mode**: the instance inst has no completion on the target ts (the quotient) whose
/// pairs have a small lift in the full target by v with the first factors reps.
pub open spec fn has_lift_completion(ts: Seq<u16>, inst: Seq<u16>, full: Seq<u16>, v: u16, reps: Seq<u16>) -> bool {
    exists|b: Seq<u16>, c: Seq<u16>| #[trigger] completion_of(ts, inst, b, c) && small_lift(full, v, reps, b, c, inst.len() as int)
}

/// A completion with a small lift is a completion.
pub proof fn lemma_lift_comp_comp(ts: Seq<u16>, inst: Seq<u16>, full: Seq<u16>, v: u16, reps: Seq<u16>)
    ensures
        has_lift_completion(ts, inst, full, v, reps) ==> has_completion(ts, inst),
{
    if has_lift_completion(ts, inst, full, v, reps) {
        let (b, c) = choose|b: Seq<u16>, c: Seq<u16>| #[trigger] completion_of(ts, inst, b, c) && small_lift(full, v, reps, b, c, inst.len() as int);
        assert(completion_of(ts, inst, b, c));
    }
}

// ---------------------------------------------------------------- the certificates

/// <W, M> on the first n rows: the parity of the products of the rows (12 bits each).
pub open spec fn ipn(w: Seq<u16>, m: Seq<u16>, n: int) -> bool
    decreases n,
{
    if n <= 0 {
        false
    } else {
        ipn(w, m, n - 1) != dotn(w[n - 1], m[n - 1], 12)
    }
}

/// M_0 for the bit p: row yy is T(e_p) row yy plus the rows yy of b_t c_t^T of the terms with bit p of a_t.
pub open spec fn m0_ok(m0: Seq<u16>, ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, p: int) -> bool {
    &&& m0.len() == 12
    &&& forall|yy: int| 0 <= yy < 12 ==> #[trigger] m0[yy] == tx(ts, unit16(p), yy) ^ tsum(fterm(a, b, c, unit16(p), yy), 0, r)
}

/// W is a certificate for x: x^T W = 0, b_t^T W c_t = 0 for the r terms, and <W, M_0> = 1.
pub open spec fn cert_ok(w: Seq<u16>, x: u16, m0: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    &&& w.len() == 12
    &&& comb(w, x, 12) == 0u16
    &&& forall|t: int| 0 <= t < r ==> !dotn(comb(w, #[trigger] b[t], 12), c[t], 12)
    &&& ipn(w, m0, 12)
}

/// Some W is a certificate for x.
pub open spec fn has_cert(x: u16, m0: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    exists|w: Seq<u16>| #[trigger] cert_ok(w, x, m0, b, c, r)
}

/// The rows of x y^T.
pub open spec fn outer_rows(x: u16, y: u16) -> Seq<u16> {
    Seq::new(12, |yy: int| if bit(x, yy) { y } else { 0u16 })
}

/// The terms that a2 lifts, seen at the bit p: those where a2_t and a_t differ in bit p.
pub open spec fn lamb(a: Seq<u16>, a2: Seq<u16>, p: int) -> spec_fn(int) -> bool {
    |t: int| bit(a2[t], p) != bit(a[t], p)
}

/// The term t of the sum of the lifted terms, row yy: b_t c_t^T when the term was lifted (lam).
pub open spec fn lterm(lam: spec_fn(int) -> bool, b: Seq<u16>, c: Seq<u16>, yy: int) -> spec_fn(int) -> u16 {
    |t: int| if lam(t) && bit(b[t], yy) { c[t] } else { 0u16 }
}

/// The rows of the sum of b_t c_t^T over the lifted terms among the first k.
pub open spec fn lrows(lam: spec_fn(int) -> bool, b: Seq<u16>, c: Seq<u16>, k: int) -> Seq<u16> {
    Seq::new(12, |yy: int| tsum(lterm(lam, b, c, yy), 0, k))
}

// ---------------------------------------------------------------- lemmas

/// Two sums of the same range add term by term.
pub proof fn lemma_tsum_xor3(f: spec_fn(int) -> u16, g: spec_fn(int) -> u16, h: spec_fn(int) -> u16, lo: int, hi: int)
    requires
        forall|t: int| lo <= t < hi ==> #[trigger] h(t) == f(t) ^ g(t),
    ensures
        tsum(f, lo, hi) ^ tsum(g, lo, hi) == tsum(h, lo, hi),
    decreases hi - lo,
{
    if hi <= lo {
        assert(0u16 ^ 0u16 == 0u16) by (bit_vector);
    } else {
        lemma_tsum_xor3(f, g, h, lo, hi - 1);
        let p = tsum(f, lo, hi - 1);
        let q = tsum(g, lo, hi - 1);
        let u = f(hi - 1);
        let w = g(hi - 1);
        assert((p ^ u) ^ (q ^ w) == (p ^ q) ^ (u ^ w)) by (bit_vector);
    }
}

/// <W, M> is linear in M.
pub proof fn lemma_ipn_xor(w: Seq<u16>, m1: Seq<u16>, m2: Seq<u16>, m3: Seq<u16>, n: int)
    requires
        0 <= n <= 12,
        n <= w.len(),
        n <= m1.len(),
        n <= m2.len(),
        n <= m3.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] m3[i] == m1[i] ^ m2[i],
    ensures
        ipn(w, m3, n) == (ipn(w, m1, n) != ipn(w, m2, n)),
    decreases n,
{
    if n > 0 {
        lemma_ipn_xor(w, m1, m2, m3, n - 1);
        let i = n - 1;
        lemma_dotn_comm(w[i], m3[i], 12);
        lemma_dotn_comm(w[i], m1[i], 12);
        lemma_dotn_comm(w[i], m2[i], 12);
        lemma_dotn_xor(m1[i], m2[i], w[i], 12);
    }
}

/// <W, x y^T> on the first n rows is the product of the combination of the rows of W by x with y.
pub proof fn lemma_ipn_outer(w: Seq<u16>, mo: Seq<u16>, x: u16, y: u16, n: int)
    requires
        0 <= n <= 12,
        n <= w.len(),
        n <= mo.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] mo[i] == (if bit(x, i) { y } else { 0u16 }),
    ensures
        ipn(w, mo, n) == dotn(comb(w, x, n), y, 12),
    decreases n,
{
    if n <= 0 {
        lemma_dotn_zero(y, 12);
    } else {
        lemma_ipn_outer(w, mo, x, y, n - 1);
        let i = n - 1;
        let s = if bit(x, i) { w[i] } else { 0u16 };
        lemma_dotn_xor(comb(w, x, n - 1), s, y, 12);
        if bit(x, i) {
        } else {
            lemma_dotn_zero(y, 12);
            lemma_dotn_comm(w[i], 0u16, 12);
            lemma_dotn_zero(w[i], 12);
        }
    }
}

/// The sum of the lifted terms is orthogonal to W when every b_t^T W c_t is 0.
pub proof fn lemma_ipn_lsum(w: Seq<u16>, lam: spec_fn(int) -> bool, b: Seq<u16>, c: Seq<u16>, k: int)
    requires
        w.len() == 12,
        0 <= k,
        k <= b.len(),
        k <= c.len(),
        forall|t: int| 0 <= t < k ==> !dotn(comb(w, #[trigger] b[t], 12), c[t], 12),
    ensures
        !ipn(w, lrows(lam, b, c, k), 12),
    decreases k,
{
    let rk = lrows(lam, b, c, k);
    if k <= 0 {
        // the zero rows
        assert forall|i: int| 0 <= i < 12 implies #[trigger] rk[i] == (if bit(0u16, i) { 0u16 } else { 0u16 }) by {}
        lemma_ipn_outer(w, rk, 0u16, 0u16, 12);
        lemma_dotn_zero(0u16, 12);
        lemma_dotn_comm(comb(w, 0u16, 12), 0u16, 12);
        lemma_dotn_zero(comb(w, 0u16, 12), 12);
    } else {
        lemma_ipn_lsum(w, lam, b, c, k - 1);
        let rp = lrows(lam, b, c, k - 1);
        let t = k - 1;
        let d = Seq::new(12, |yy: int| lterm(lam, b, c, yy)(t));
        assert forall|i: int| 0 <= i < 12 implies #[trigger] rk[i] == rp[i] ^ d[i] by {}
        lemma_ipn_xor(w, rp, d, rk, 12);
        if lam(t) {
            assert forall|i: int| 0 <= i < 12 implies #[trigger] d[i] == (if bit(b[t], i) { c[t] } else { 0u16 }) by {}
            lemma_ipn_outer(w, d, b[t], c[t], 12);
        } else {
            assert forall|i: int| 0 <= i < 12 implies #[trigger] d[i] == (if bit(0u16, i) { 0u16 } else { 0u16 }) by {}
            lemma_ipn_outer(w, d, 0u16, 0u16, 12);
            lemma_dotn_comm(comb(w, 0u16, 12), 0u16, 12);
            lemma_dotn_zero(comb(w, 0u16, 12), 12);
        }
    }
}

/// **M_0 of a small lift**: M_0 is the sum of b_t c_t^T over the lifted terms plus x y^T.
pub proof fn lemma_m0_split(
    ts: Seq<u16>,
    v: u16,
    a: Seq<u16>,
    a2: Seq<u16>,
    b: Seq<u16>,
    c: Seq<u16>,
    r: int,
    x: u16,
    y: u16,
    p: int,
    m0: Seq<u16>,
)
    requires
        0 <= p < 9,
        bit(v, p),
        lift_dec(ts, v, a, a2, b, c, r, x, y),
        m0_ok(m0, ts, a, b, c, r, p),
    ensures
        forall|yy: int| 0 <= yy < 12 ==> #[trigger] m0[yy] == lrows(lamb(a, a2, p), b, c, r)[yy] ^ outer_rows(x, y)[yy],
{
    let lam = lamb(a, a2, p);
    let ep = unit16(p);
    lemma_dotn_unit(v, p, 9);
    assert(dot(v, ep));
    assert forall|yy: int| 0 <= yy < 12 implies #[trigger] m0[yy] == lrows(lam, b, c, r)[yy] ^ outer_rows(x, y)[yy] by {
        let f2 = fterm(a2, b, c, ep, yy);
        let f1 = fterm(a, b, c, ep, yy);
        let h = lterm(lam, b, c, yy);
        assert forall|t: int| 0 <= t < r implies #[trigger] h(t) == f2(t) ^ f1(t) by {
            lemma_dotn_unit(a2[t], p, 9);
            lemma_dotn_unit(a[t], p, 9);
            let ct = c[t];
            assert(ct ^ ct == 0u16 && ct ^ 0u16 == ct && 0u16 ^ ct == ct && 0u16 ^ 0u16 == 0u16) by (bit_vector);
        }
        lemma_tsum_xor3(f2, f1, h, 0, r);
        let e = if dot(v, ep) && bit(x, yy) { y } else { 0u16 };
        assert(tx(ts, ep, yy) == tsum(f2, 0, r) ^ e);
        let s2 = tsum(f2, 0, r);
        let s1 = tsum(f1, 0, r);
        assert((s2 ^ e) ^ s1 == (s2 ^ s1) ^ e) by (bit_vector);
        assert(outer_rows(x, y)[yy] == e);
    }
}

/// **No small lift**: with a certificate for every x != 0, the r terms have no small lift by v.
pub proof fn lemma_no_lift(ts: Seq<u16>, v: u16, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, p: int, m0: Seq<u16>)
    requires
        0 <= r,
        0 <= p < 9,
        bit(v, p),
        m0_ok(m0, ts, a, b, c, r, p),
        forall|x: u16| 1 <= x < 4096 ==> #[trigger] has_cert(x, m0, b, c, r),
    ensures
        !small_lift(ts, v, a, b, c, r),
{
    if small_lift(ts, v, a, b, c, r) {
        let (a2, x, y) = choose|a2: Seq<u16>, x: u16, y: u16| #[trigger] lift_dec(ts, v, a, a2, b, c, r, x, y);
        let lam = lamb(a, a2, p);
        let xc: u16 = if x == 0 { 1u16 } else { x };
        assert(1 <= xc < 4096);
        assert(has_cert(xc, m0, b, c, r));
        let w = choose|w: Seq<u16>| #[trigger] cert_ok(w, xc, m0, b, c, r);
        lemma_m0_split(ts, v, a, a2, b, c, r, x, y, p, m0);
        let lr = lrows(lam, b, c, r);
        let ox = outer_rows(x, y);
        lemma_ipn_lsum(w, lam, b, c, r);
        assert forall|i: int| 0 <= i < 12 implies #[trigger] ox[i] == (if bit(x, i) { y } else { 0u16 }) by {}
        lemma_ipn_outer(w, ox, x, y, 12);
        if x == 0 {
            lemma_comb_zero(w, 12);
        }
        assert(comb(w, x, 12) == 0u16);
        lemma_dotn_zero(y, 12);
        assert forall|i: int| 0 <= i < 12 implies #[trigger] m0[i] == lr[i] ^ ox[i] by {}
        lemma_ipn_xor(w, lr, ox, m0, 12);
        assert(!ipn(w, m0, 12));
    }
}

// ---------------------------------------------------------------- a lift as r + 1 terms, and symmetries

/// The first r entries of s and then e.
pub open spec fn ext(s: Seq<u16>, r: int, e: u16) -> Seq<u16> {
    s.subrange(0, r).push(e)
}

/// **A lift as r + 1 terms**: the lifted terms and the term v (x) x (x) y decompose the target slice by slice.
pub proof fn lemma_lift_slices(ts: Seq<u16>, v: u16, a: Seq<u16>, a2: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, x: u16, y: u16)
    requires
        ts.len() == 108,
        0 <= r,
        lift_dec(ts, v, a, a2, b, c, r, x, y),
    ensures
        is_decomp32(ts, ext(a2, r, v), ext(b, r, x), ext(c, r, y), r + 1),
{
    let aa = ext(a2, r, v);
    let bb = ext(b, r, x);
    let cc = ext(c, r, y);
    assert forall|xs: int, y2: int| 0 <= xs < 9 && 0 <= y2 < 12 implies #[trigger] trow(ts, xs, y2) == tsum(sterm(aa, bb, cc, xs, y2), 0, r + 1) by {
        let e = unit16(xs);
        assert(tx(ts, e, y2) == tsum(fterm(a2, b, c, e, y2), 0, r) ^ (if dot(v, e) && bit(x, y2) { y } else { 0u16 }));
        lemma_comb_single(tcol(ts, y2), xs, 9);
        assert(tx(ts, e, y2) == trow(ts, xs, y2));
        let f = fterm(a2, b, c, e, y2);
        let g = sterm(aa, bb, cc, xs, y2);
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == g(t) by {
            lemma_dotn_unit(a2[t], xs, 9);
            assert(aa[t] == a2[t] && bb[t] == b[t] && cc[t] == c[t]);
        }
        lemma_tsum_agree(f, g, 0, r);
        lemma_dotn_unit(v, xs, 9);
        assert(aa[r] == v && bb[r] == x && cc[r] == y);
    }
}

/// **Back**: the r + 1 terms decompose the target slice by slice, and the first r lift a: a small lift.
pub proof fn lemma_slices_lift(ts: Seq<u16>, v: u16, a: Seq<u16>, a2: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, x: u16, y: u16)
    requires
        ts.len() == 108,
        0 <= r,
        r <= b.len(),
        r <= c.len(),
        x < 4096,
        y < 4096,
        is_lift(a, a2, v, r),
        is_decomp32(ts, ext(a2, r, v), ext(b, r, x), ext(c, r, y), r + 1),
    ensures
        lift_dec(ts, v, a, a2, b, c, r, x, y),
{
    let aa = ext(a2, r, v);
    let bb = ext(b, r, x);
    let cc = ext(c, r, y);
    lemma_mod_of_decomp(ts, aa, bb, cc, r + 1);
    assert forall|xx: u16, yy: int| 0 <= yy < 12 implies #[trigger] tx(ts, xx, yy) == tsum(fterm(a2, b, c, xx, yy), 0, r) ^ (if dot(v, xx)
        && bit(x, yy) {
        y
    } else {
        0u16
    }) by {
        assert(kills_all(Seq::<u16>::empty(), xx));
        assert(tx(ts, xx, yy) == tsum(fterm(aa, bb, cc, xx, yy), 0, r + 1));
        let f = fterm(aa, bb, cc, xx, yy);
        let g = fterm(a2, b, c, xx, yy);
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == g(t) by {
            assert(aa[t] == a2[t] && bb[t] == b[t] && cc[t] == c[t]);
        }
        lemma_tsum_agree(f, g, 0, r);
        assert(aa[r] == v && bb[r] == x && cc[r] == y);
    }
}

/// A small lift reads the second and third factors of the first r terms only.
pub proof fn lemma_lift_agree(ts: Seq<u16>, v: u16, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, b2: Seq<u16>, c2: Seq<u16>, r: int)
    requires
        0 <= r,
        r <= b.len(),
        r <= c.len(),
        r <= b2.len(),
        r <= c2.len(),
        forall|t: int| 0 <= t < r ==> #[trigger] b[t] == b2[t] && c[t] == c2[t],
    ensures
        small_lift(ts, v, a, b, c, r) == small_lift(ts, v, a, b2, c2, r),
{
    if small_lift(ts, v, a, b, c, r) {
        let (a2, x, y) = choose|a2: Seq<u16>, x: u16, y: u16| #[trigger] lift_dec(ts, v, a, a2, b, c, r, x, y);
        assert forall|xx: u16, yy: int| 0 <= yy < 12 implies #[trigger] tx(ts, xx, yy) == tsum(fterm(a2, b2, c2, xx, yy), 0, r) ^ (if dot(
            v,
            xx,
        ) && bit(x, yy) {
            y
        } else {
            0u16
        }) by {
            lemma_tsum_agree(fterm(a2, b, c, xx, yy), fterm(a2, b2, c2, xx, yy), 0, r);
        }
        assert(lift_dec(ts, v, a, a2, b2, c2, r, x, y));
    }
    if small_lift(ts, v, a, b2, c2, r) {
        let (a2, x, y) = choose|a2: Seq<u16>, x: u16, y: u16| #[trigger] lift_dec(ts, v, a, a2, b2, c2, r, x, y);
        assert forall|xx: u16, yy: int| 0 <= yy < 12 implies #[trigger] tx(ts, xx, yy) == tsum(fterm(a2, b, c, xx, yy), 0, r) ^ (if dot(
            v,
            xx,
        ) && bit(x, yy) {
            y
        } else {
            0u16
        }) by {
            lemma_tsum_agree(fterm(a2, b2, c2, xx, yy), fterm(a2, b, c, xx, yy), 0, r);
        }
        assert(lift_dec(ts, v, a, a2, b, c, r, x, y));
    }
}

/// **A symmetry of the second and third factors keeps small lifts**, when it keeps the target.
pub proof fn lemma_lift_sym(ts: Seq<u16>, v: u16, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, bs: Seq<u16>, cs: Seq<u16>)
    requires
        ts.len() == 108,
        0 <= r <= 31,
        b.len() == r,
        c.len() == r,
        sym_pair(ts, bs, cs),
        small_lift(ts, v, a, b, c, r),
    ensures
        small_lift(ts, v, a, act(bs, b), act(cs, c), r),
{
    let (a2, x, y) = choose|a2: Seq<u16>, x: u16, y: u16| #[trigger] lift_dec(ts, v, a, a2, b, c, r, x, y);
    lemma_lift_slices(ts, v, a, a2, b, c, r, x, y);
    let aa = ext(a2, r, v);
    let bb = ext(b, r, x);
    let cc = ext(c, r, y);
    assert(bb.len() == r + 1 && cc.len() == r + 1 && aa.len() == r + 1);
    lemma_sym_transform(ts, aa, bb, cc, r + 1, bs, cs);
    let b1 = act(bs, b);
    let c1 = act(cs, c);
    let x1 = comb(bs, x, 12);
    let y1 = comb(cs, y, 12);
    if x == 0 {
        lemma_comb_zero(bs, 12);
    }
    if y == 0 {
        lemma_comb_zero(cs, 12);
    }
    assert(x1 < 4096);
    assert(y1 < 4096);
    assert(act(bs, bb) =~= ext(b1, r, x1));
    assert(act(cs, cc) =~= ext(c1, r, y1));
    lemma_slices_lift(ts, v, a, a2, b1, c1, r, x1, y1);
}

// ---------------------------------------------------------------- lifts under the group of a point (stage S9c)

/// **A small lift as r + 1 terms modulo the empty list**: the lifted terms and v (x) x (x) y give T(X) for every
/// functional X.
pub proof fn lemma_lift_mod(ts: Seq<u16>, v: u16, a: Seq<u16>, a2: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, x: u16, y: u16)
    requires
        ts.len() == 108,
        0 <= r,
        lift_dec(ts, v, a, a2, b, c, r, x, y),
    ensures
        decomp_mod(ts, Seq::<u16>::empty(), ext(a2, r, v), ext(b, r, x), ext(c, r, y), r + 1),
{
    let aa = ext(a2, r, v);
    let bb = ext(b, r, x);
    let cc = ext(c, r, y);
    assert forall|xx: u16, yy: int| kills_all(Seq::<u16>::empty(), xx) && 0 <= yy < 12 implies #[trigger] tx(ts, xx, yy) == tsum(
        fterm(aa, bb, cc, xx, yy),
        0,
        r + 1,
    ) by {
        let f = fterm(aa, bb, cc, xx, yy);
        let g = fterm(a2, b, c, xx, yy);
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == g(t) by {
            assert(aa[t] == a2[t] && bb[t] == b[t] && cc[t] == c[t]);
        }
        lemma_tsum_agree(f, g, 0, r);
        assert(aa[r] == v && bb[r] == x && cc[r] == y);
    }
}

/// **Back**: r + 1 terms modulo the empty list whose first r lift a and whose last is v (x) x (x) y.
pub proof fn lemma_mod_lift(ts: Seq<u16>, v: u16, a: Seq<u16>, a2: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, x: u16, y: u16)
    requires
        0 <= r,
        r <= b.len(),
        r <= c.len(),
        x < 4096,
        y < 4096,
        is_lift(a, a2, v, r),
        decomp_mod(ts, Seq::<u16>::empty(), ext(a2, r, v), ext(b, r, x), ext(c, r, y), r + 1),
    ensures
        lift_dec(ts, v, a, a2, b, c, r, x, y),
{
    let aa = ext(a2, r, v);
    let bb = ext(b, r, x);
    let cc = ext(c, r, y);
    assert forall|xx: u16, yy: int| 0 <= yy < 12 implies #[trigger] tx(ts, xx, yy) == tsum(fterm(a2, b, c, xx, yy), 0, r) ^ (if dot(v, xx)
        && bit(x, yy) {
        y
    } else {
        0u16
    }) by {
        assert(kills_all(Seq::<u16>::empty(), xx));
        assert(tx(ts, xx, yy) == tsum(fterm(aa, bb, cc, xx, yy), 0, r + 1));
        let f = fterm(aa, bb, cc, xx, yy);
        let g = fterm(a2, b, c, xx, yy);
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == g(t) by {
            assert(aa[t] == a2[t] && bb[t] == b[t] && cc[t] == c[t]);
        }
        lemma_tsum_agree(f, g, 0, r);
        assert(aa[r] == v && bb[r] == x && cc[r] == y);
    }
}

/// A small lift whose last term is zero (x = 0 or y = 0): the lifted r terms alone decompose the target.
pub proof fn lemma_lift_mod0(ts: Seq<u16>, v: u16, a: Seq<u16>, a2: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, x: u16, y: u16)
    requires
        ts.len() == 108,
        0 <= r,
        lift_dec(ts, v, a, a2, b, c, r, x, y),
        x == 0 || y == 0,
    ensures
        decomp_mod(ts, Seq::<u16>::empty(), a2, b, c, r),
{
    assert forall|xx: u16, yy: int| kills_all(Seq::<u16>::empty(), xx) && 0 <= yy < 12 implies #[trigger] tx(ts, xx, yy) == tsum(
        fterm(a2, b, c, xx, yy),
        0,
        r,
    ) by {
        let p = tsum(fterm(a2, b, c, xx, yy), 0, r);
        let ty = yy as u16;
        assert(0 <= yy < 12);
        assert(((0u16 >> ty) & 1u16) != 1u16) by (bit_vector);
        assert(!bit(0u16, yy));
        assert(p ^ 0u16 == p) by (bit_vector);
    }
}

/// **Back**: r terms modulo the empty list that lift a are a small lift with the last term zero.
pub proof fn lemma_mod0_lift(ts: Seq<u16>, v: u16, a: Seq<u16>, a2: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        0 <= r,
        r <= b.len(),
        r <= c.len(),
        is_lift(a, a2, v, r),
        decomp_mod(ts, Seq::<u16>::empty(), a2, b, c, r),
    ensures
        lift_dec(ts, v, a, a2, b, c, r, 0u16, 0u16),
{
    assert forall|xx: u16, yy: int| 0 <= yy < 12 implies #[trigger] tx(ts, xx, yy) == tsum(fterm(a2, b, c, xx, yy), 0, r) ^ (if dot(v, xx)
        && bit(0u16, yy) {
        0u16
    } else {
        0u16
    }) by {
        assert(kills_all(Seq::<u16>::empty(), xx));
        let p = tsum(fterm(a2, b, c, xx, yy), 0, r);
        assert(p ^ 0u16 == p) by (bit_vector);
    }
}

/// The map P with nine functionals is linear: P(a + w) = P(a) + P(w).
pub proof fn lemma_qval_xor9(prow: Seq<u16>, a: u16, w: u16)
    requires
        prow.len() == 9,
    ensures
        qval(prow, 9, a ^ w) == qval(prow, 9, a) ^ qval(prow, 9, w),
{
    let q = qval(prow, 9, a ^ w);
    let qa = qval(prow, 9, a);
    let qw = qval(prow, 9, w);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] bit(q, i) == bit(qa ^ qw, i) by {
        lemma_qval_bit(prow, 9, a ^ w, i);
        lemma_qval_bit(prow, 9, a, i);
        lemma_qval_bit(prow, 9, w, i);
        lemma_bit_xor(qa, qw, i);
        if i < 9 {
            lemma_dotn_xor(a, w, prow[i], 9);
        }
    }
    lemma_u16_ext(q, qa ^ qw);
}

/// **A symmetry of the target that fixes v keeps small lifts** (with k = 9: P on the first factors, Q and R on the
/// second and third, and the swap).  The images P(a_t) are the first factors of the image, and the pairs of the
/// image are nonzero 12-bit vectors.
pub proof fn lemma_lift_transport(
    ts: Seq<u16>,
    v: u16,
    a: Seq<u16>,
    b: Seq<u16>,
    c: Seq<u16>,
    r: int,
    prow: Seq<u16>,
    bs: Seq<u16>,
    cs: Seq<u16>,
    sw: bool,
) -> (out: (Seq<u16>, Seq<u16>))
    requires
        sym_wit(ts, 9, prow, bs, cs, sw),
        qval(prow, 9, v) == v,
        0 <= r,
        b.len() == r,
        c.len() == r,
        nz_pairs(b, c, r),
        small_lift(ts, v, a, b, c, r),
    ensures
        out.0.len() == r,
        out.1.len() == r,
        nz_pairs(out.0, out.1, r),
        small_lift(ts, v, qseq(prow, 9, a), out.0, out.1, r),
{
    let (a2, x, y) = choose|a2: Seq<u16>, x: u16, y: u16| #[trigger] lift_dec(ts, v, a, a2, b, c, r, x, y);
    let pa = qseq(prow, 9, a);
    let pa2 = qseq(prow, 9, a2);
    assert forall|t: int| 0 <= t < r implies #[trigger] pa2[t] == pa[t] || pa2[t] == pa[t] ^ v by {
        if a2[t] != a[t] {
            assert(a2[t] == a[t] ^ v);
            lemma_qval_xor9(prow, a[t], v);
        }
    }
    assert(is_lift(pa, pa2, v, r));
    let e = Seq::<u16>::empty();
    assert(qseq(prow, 9, e) =~= e);
    if x != 0 && y != 0 {
        lemma_lift_mod(ts, v, a, a2, b, c, r, x, y);
        let aa = ext(a2, r, v);
        let bb = ext(b, r, x);
        let cc = ext(c, r, y);
        assert forall|t: int| 0 <= t < r + 1 implies 1 <= #[trigger] bb[t] < 4096 && 1 <= cc[t] < 4096 by {
            if t < r {
                assert(bb[t] == b[t] && cc[t] == c[t]);
            }
        }
        let o = lemma_transport(ts, e, aa, bb, cc, r + 1, prow, bs, cs, sw);
        assert(qseq(prow, 9, aa) =~= ext(pa2, r, v));
        let b1 = o.0.subrange(0, r);
        let c1 = o.1.subrange(0, r);
        let x1 = o.0[r];
        let y1 = o.1[r];
        assert(ext(b1, r, x1) =~= o.0);
        assert(ext(c1, r, y1) =~= o.1);
        assert(1 <= o.0[r] < 4096 && 1 <= o.1[r] < 4096);
        lemma_mod_lift(ts, v, pa, pa2, b1, c1, r, x1, y1);
        assert(lift_dec(ts, v, pa, pa2, b1, c1, r, x1, y1));
        assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] b1[t] < 4096 && 1 <= c1[t] < 4096 by {
            assert(b1[t] == o.0[t] && c1[t] == o.1[t]);
            assert(1 <= o.0[t] < 4096 && 1 <= o.1[t] < 4096);
        }
        (b1, c1)
    } else {
        lemma_lift_mod0(ts, v, a, a2, b, c, r, x, y);
        let o = lemma_transport(ts, e, a2, b, c, r, prow, bs, cs, sw);
        lemma_mod0_lift(ts, v, pa, pa2, o.0, o.1, r);
        assert(lift_dec(ts, v, pa, pa2, o.0, o.1, r, 0u16, 0u16));
        o
    }
}

/// **Other representatives of the cosets**: a small lift of a is one of a3 when each a3_t is a_t or a_t + v.
pub proof fn lemma_lift_rep(ts: Seq<u16>, v: u16, a: Seq<u16>, a3: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        small_lift(ts, v, a, b, c, r),
        r <= a3.len(),
        forall|t: int| 0 <= t < r ==> #[trigger] a3[t] == a[t] || a3[t] == a[t] ^ v,
    ensures
        small_lift(ts, v, a3, b, c, r),
{
    let (a2, x, y) = choose|a2: Seq<u16>, x: u16, y: u16| #[trigger] lift_dec(ts, v, a, a2, b, c, r, x, y);
    assert forall|t: int| 0 <= t < r implies #[trigger] a2[t] == a3[t] || a2[t] == a3[t] ^ v by {
        let p = a[t];
        assert((p ^ v) ^ v == p) by (bit_vector);
        assert(a2[t] == a[t] || a2[t] == a[t] ^ v);
    }
    assert(lift_dec(ts, v, a3, a2, b, c, r, x, y));
}

/// **The terms in another order**: s is a permutation of [0, r) with the inverse si.
pub proof fn lemma_lift_perm(
    ts: Seq<u16>,
    v: u16,
    a: Seq<u16>,
    b: Seq<u16>,
    c: Seq<u16>,
    r: int,
    s: spec_fn(int) -> int,
    si: spec_fn(int) -> int,
)
    requires
        0 <= r,
        forall|t: int| 0 <= t < r ==> 0 <= #[trigger] s(t) < r && si(s(t)) == t,
        forall|u: int| 0 <= u < r ==> 0 <= #[trigger] si(u) < r && s(si(u)) == u,
        small_lift(ts, v, a, b, c, r),
    ensures
        small_lift(
            ts,
            v,
            Seq::new(r as nat, |u: int| a[s(u)]),
            Seq::new(r as nat, |u: int| b[s(u)]),
            Seq::new(r as nat, |u: int| c[s(u)]),
            r,
        ),
{
    let (a2, x, y) = choose|a2: Seq<u16>, x: u16, y: u16| #[trigger] lift_dec(ts, v, a, a2, b, c, r, x, y);
    let pa = Seq::new(r as nat, |u: int| a[s(u)]);
    let pa2 = Seq::new(r as nat, |u: int| a2[s(u)]);
    let pb = Seq::new(r as nat, |u: int| b[s(u)]);
    let pc = Seq::new(r as nat, |u: int| c[s(u)]);
    assert forall|u: int| 0 <= u < r implies #[trigger] pa2[u] == pa[u] || pa2[u] == pa[u] ^ v by {
        assert(0 <= s(u) < r);
    }
    assert forall|xx: u16, yy: int| 0 <= yy < 12 implies #[trigger] tx(ts, xx, yy) == tsum(fterm(pa2, pb, pc, xx, yy), 0, r) ^ (if dot(
        v,
        xx,
    ) && bit(x, yy) {
        y
    } else {
        0u16
    }) by {
        let f = fterm(a2, b, c, xx, yy);
        let g = fterm(pa2, pb, pc, xx, yy);
        lemma_tsum_perm(f, s, si, r);
        assert forall|u: int| 0 <= u < r implies #[trigger] g(u) == (|t: int| f(s(t)))(u) by {
            assert(pa2[u] == a2[s(u)] && pb[u] == b[s(u)] && pc[u] == c[s(u)]);
        }
        lemma_tsum_agree(g, |t: int| f(s(t)), 0, r);
    }
    assert(lift_dec(ts, v, pa, pa2, pb, pc, r, x, y));
}

/// **A small lift is a decomposition modulo the point**: modulo every list that holds v, the r terms with their own
/// first factors (the lift and the last term vanish there).
pub proof fn lemma_lift_decmod(ts: Seq<u16>, v: u16, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        ts.len() == 108,
        0 <= r,
        s.contains(v),
        small_lift(ts, v, a, b, c, r),
    ensures
        decomp_mod(ts, s, a, b, c, r),
{
    let (a2, x, y) = choose|a2: Seq<u16>, x: u16, y: u16| #[trigger] lift_dec(ts, v, a, a2, b, c, r, x, y);
    assert forall|xx: u16, yy: int| kills_all(s, xx) && 0 <= yy < 12 implies #[trigger] tx(ts, xx, yy) == tsum(fterm(a, b, c, xx, yy), 0, r)
        by {
        let j = choose|j: int| 0 <= j < s.len() && s[j] == v;
        assert(!dot(s[j], xx));
        assert(!dot(v, xx));
        let f = fterm(a2, b, c, xx, yy);
        let g = fterm(a, b, c, xx, yy);
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == g(t) by {
            if a2[t] != a[t] {
                assert(a2[t] == a[t] ^ v);
                lemma_dotn_xor(a[t], v, xx, 9);
            }
        }
        lemma_tsum_agree(f, g, 0, r);
        let p = tsum(f, 0, r);
        assert(p ^ 0u16 == p) by (bit_vector);
    }
}

/// **A small lift gives a decomposition of the quotient**: under functionals that kill v, the images of the first
/// factors with the same pairs decompose the quotient target.
pub proof fn lemma_lift_quot(full: Seq<u16>, v: u16, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, fx: Seq<u16>, k: int, tq: Seq<u16>)
    requires
        full.len() == 108,
        0 <= r,
        0 <= k <= 9,
        fx.len() == 9,
        forall|i: int| 0 <= i < k ==> !dot(v, #[trigger] fx[i]),
        is_quot(full, fx, k, tq),
        small_lift(full, v, a, b, c, r),
    ensures
        is_decomp32(tq, qseq(fx, k, a), b, c, r),
{
    let s = seq![v];
    assert(s[0] == v);
    lemma_lift_decmod(full, v, s, a, b, c, r);
    assert forall|i: int| 0 <= i < k implies kills_all(s, #[trigger] fx[i]) by {
        assert forall|j: int| 0 <= j < s.len() implies !dot(#[trigger] s[j], fx[i]) by {
            assert(s[j] == v);
        }
    }
    lemma_quotient_mod(full, s, a, b, c, r, fx, k, tq);
}

// ---------------------------------------------------------------- the check at run time

/// The row y (12 bits) of a 144-bit vector (bit 12 y + z).
pub fn get12(w: &[u64; 3], y: usize) -> (r: u16)
    requires
        y < 12,
{
    proof {
        assert(12 * y < 144) by (nonlinear_arith)
            requires
                y < 12,
        ;
    }
    let pos = 12 * y;
    let wi = pos / 64;
    let sh = (pos % 64) as u64;
    let mut v = w[wi] >> sh;
    if sh > 52 && wi < 2 {
        v = v | (w[wi + 1] << (64u64 - sh));
    }
    (v & 0xfffu64) as u16
}

/// Row y (12 bits) into a 144-bit vector, by XOR.
pub fn put12(w: &mut [u64; 3], y: usize, val: u16)
    requires
        y < 12,
{
    proof {
        assert(12 * y < 144) by (nonlinear_arith)
            requires
                y < 12,
        ;
    }
    let pos = 12 * y;
    let wi = pos / 64;
    let sh = (pos % 64) as u64;
    let e64 = val as u64 & 0xfffu64;
    w[wi] = w[wi] ^ (e64 << sh);
    if sh > 52 && wi < 2 {
        w[wi + 1] = w[wi + 1] ^ (e64 >> (64u64 - sh));
    }
}

/// The rows of b c^T as a 144-bit vector.
pub fn outer144(b: u16, c: u16) -> (w: [u64; 3]) {
    let mut w = [0u64; 3];
    let mut y: usize = 0;
    while y < 12
        invariant
            y <= 12,
        decreases 12 - y,
    {
        if (b >> (y as u16)) & 1u16 == 1u16 {
            put12(&mut w, y, c);
        }
        y = y + 1;
    }
    w
}

/// An echelon system of rows of 144 bits with right sides: the pivot of a row is its lowest bit (unproved).
pub struct Ech144 {
    pub rows: [[u64; 3]; 48],
    pub rhs: [bool; 48],
    pub piv: [u8; 192],
    pub n: usize,
}

impl Ech144 {
    pub fn new() -> (e: Ech144) {
        Ech144 { rows: [[0u64; 3]; 48], rhs: [false; 48], piv: [255u8; 192], n: 0 }
    }

    /// Adds the row w with the right side rhs: false when it reduces to 0 = 1 (the system has no solution).
    pub fn insert(&mut self, w0: [u64; 3], rhs0: bool) -> (ok: bool) {
        let mut w = w0;
        let mut rhs = rhs0;
        let mut fuel: usize = 193;
        while fuel > 0
            decreases fuel,
        {
            fuel = fuel - 1;
            let wk: usize = if w[0] != 0 { 0 } else if w[1] != 0 { 1 } else if w[2] != 0 { 2 } else { 3 };
            if wk == 3 {
                return !rhs;
            }
            let word = w[wk];
            proof {
                axiom_u64_trailing_zeros(word);
            }
            let tz = word.trailing_zeros() as usize;
            let h = 64 * wk + tz;
            assert(h < 192);
            let pi = self.piv[h];
            if pi == 255u8 || (pi as usize) >= self.n || (pi as usize) >= 48 {
                if self.n >= 48 {
                    return false;
                }
                let k = self.n;
                self.rows[k] = w;
                self.rhs[k] = rhs;
                self.piv[h] = k as u8;
                self.n = k + 1;
                return true;
            }
            let i = pi as usize;
            w[0] = w[0] ^ self.rows[i][0];
            w[1] = w[1] ^ self.rows[i][1];
            w[2] = w[2] ^ self.rows[i][2];
            rhs = rhs != self.rhs[i];
        }
        false
    }

    /// A solution of the system (free bits 0), by back substitution from the highest pivot down.
    pub fn solve(&self) -> (w: [u64; 3]) {
        let mut w = [0u64; 3];
        let mut h: usize = 192;
        while h > 0
            invariant
                h <= 192,
            decreases h,
        {
            h = h - 1;
            let pi = self.piv[h];
            if pi != 255u8 && (pi as usize) < self.n && (pi as usize) < 48 {
                let i = pi as usize;
                let row = self.rows[i];
                let par = ((row[0] & w[0]).count_ones() ^ (row[1] & w[1]).count_ones() ^ (row[2] & w[2]).count_ones()) & 1u32;
                let val = (par == 1u32) != self.rhs[i];
                if val {
                    let wk: usize = if h < 64 { 0 } else if h < 128 { 1 } else { 2 };
                    let sh = (h - 64 * wk) as u64;
                    w[wk] = w[wk] | (1u64 << sh);
                }
            }
        }
        w
    }
}

/// A certificate for x (unproved): W orthogonal to the rows of S (the system s), to the 12 matrices x e_k^T, and with
/// <W, M_0> = 1.  The second value is false when the elimination finds none.
pub fn find_cert(s: &Ech144, m0w: &[u64; 3], x: u16) -> (out: ([u16; 12], bool)) {
    let mut e = Ech144 { rows: s.rows, rhs: s.rhs, piv: s.piv, n: s.n };
    let mut k: usize = 0;
    while k < 12
        invariant
            k <= 12,
        decreases 12 - k,
    {
        // x e_k^T: bit k of every row y with bit y of x
        let mut g = [0u64; 3];
        let mut y: usize = 0;
        while y < 12
            invariant
                y <= 12,
                k < 12,
            decreases 12 - y,
        {
            if (x >> (y as u16)) & 1u16 == 1u16 {
                put12(&mut g, y, 1u16 << (k as u16));
            }
            y = y + 1;
        }
        if !e.insert(g, false) {
            return ([0u16; 12], false);
        }
        k = k + 1;
    }
    if !e.insert(*m0w, true) {
        return ([0u16; 12], false);
    }
    let ww = e.solve();
    let mut out = [0u16; 12];
    let mut y: usize = 0;
    while y < 12
        invariant
            y <= 12,
        decreases 12 - y,
    {
        out[y] = get12(&ww, y);
        y = y + 1;
    }
    (out, true)
}

/// <W, M> for 12 rows at run time.
pub fn ip12(w: &[u16; 12], m: &[u16; 12]) -> (r: bool)
    requires
        forall|i: int| 0 <= i < 12 ==> #[trigger] m[i] < 4096,
    ensures
        r == ipn(w@, m@, 12),
{
    let mut acc = false;
    let mut i: usize = 0;
    while i < 12
        invariant
            i <= 12,
            acc == ipn(w@, m@, i as int),
            forall|i2: int| 0 <= i2 < 12 ==> #[trigger] m[i2] < 4096,
        decreases 12 - i,
    {
        let d = dot12(w[i], m[i]);
        acc = acc != d;
        i = i + 1;
    }
    acc
}

/// **The lift test**: true only when the r terms (a, b, c) have no small lift by v in the target ts.  Each of the
/// 4,095 certificates comes from `find_cert` and is checked here.
#[verifier::loop_isolation(false)]
pub fn check_no_lift(ts: &Vec<u16>, v: u16, a: &Vec<u16>, b: &Vec<u16>, c: &Vec<u16>, r: usize) -> (ok: bool)
    ensures
        ok ==> !small_lift(ts@, v, a@, b@, c@, r as int),
{
    if ts.len() != 108 || r > a.len() || r > b.len() || r > c.len() || r > 32 || v == 0 || v >= 512 {
        return false;
    }
    // every factor and target row of 12 bits
    let mut i: usize = 0;
    while i < 108
        invariant
            i <= 108,
            ts.len() == 108,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] ts[i2] < 4096,
        decreases 108 - i,
    {
        if ts[i] >= 4096 {
            return false;
        }
        i = i + 1;
    }
    let mut t: usize = 0;
    while t < r
        invariant
            t <= r,
            r <= b.len(),
            r <= c.len(),
            forall|t2: int| 0 <= t2 < t ==> #[trigger] b[t2] < 4096 && c[t2] < 4096,
        decreases r - t,
    {
        if b[t] >= 4096 || c[t] >= 4096 {
            return false;
        }
        t = t + 1;
    }
    // p: the lowest bit of v
    let mut p: usize = 0;
    while p < 9 && (v >> (p as u16)) & 1u16 == 0u16
        invariant
            p <= 9,
        decreases 9 - p,
    {
        p = p + 1;
    }
    if p >= 9 {
        return false;
    }
    proof {
        let pu = p as u16;
        assert(!((v >> pu) & 1u16 == 0u16) ==> (v >> pu) & 1u16 == 1u16) by (bit_vector);
    }
    assert(bit(v, p as int));
    // M_0
    let mut m0 = [0u16; 12];
    let ghost ep = unit16(p as int);
    let mut yy: usize = 0;
    while yy < 12
        invariant
            yy <= 12,
            p < 9,
            ts.len() == 108,
            ep == unit16(p as int),
            forall|y2: int| 0 <= y2 < yy ==> #[trigger] m0[y2] == tx(ts@, ep, y2),
            forall|i2: int| 0 <= i2 < 108 ==> #[trigger] ts[i2] < 4096,
            forall|y2: int| 0 <= y2 < yy ==> #[trigger] m0[y2] < 4096,
        decreases 12 - yy,
    {
        proof {
            assert(12 * p + yy < 108) by (nonlinear_arith)
                requires
                    p < 9,
                    yy < 12,
            ;
            lemma_comb_single(tcol(ts@, yy as int), p as int, 9);
            assert(tcol(ts@, yy as int)[p as int] == ts@[12 * (p as int) + yy as int]);
        }
        m0[yy] = ts[12 * p + yy];
        yy = yy + 1;
    }
    proof {
        assert forall|y2: int| 0 <= y2 < 12 implies #[trigger] m0[y2] == tx(ts@, ep, y2) ^ tsum(fterm(a@, b@, c@, ep, y2), 0, 0) by {
            let q = tx(ts@, ep, y2);
            assert(q ^ 0u16 == q) by (bit_vector);
        }
    }
    let mut t: usize = 0;
    while t < r
        invariant
            t <= r,
            r <= a.len(),
            r <= b.len(),
            r <= c.len(),
            p < 9,
            ep == unit16(p as int),
            forall|y2: int| 0 <= y2 < 12 ==> #[trigger] m0[y2] == tx(ts@, ep, y2) ^ tsum(fterm(a@, b@, c@, ep, y2), 0, t as int),
            forall|y2: int| 0 <= y2 < 12 ==> #[trigger] m0[y2] < 4096,
            forall|t2: int| 0 <= t2 < r ==> #[trigger] b[t2] < 4096 && c[t2] < 4096,
        decreases r - t,
    {
        let ghost mprev = m0@;
        proof {
            lemma_dotn_unit(a[t as int], p as int, 9);
        }
        let on = (a[t] >> (p as u16)) & 1u16 == 1u16;
        let bt = b[t];
        let ct = c[t];
        let mut y: usize = 0;
        while y < 12
            invariant
                y <= 12,
                t < r,
                bt == b[t as int],
                ct == c[t as int],
                ct < 4096,
                on == dot(a[t as int], ep),
                forall|y2: int| 0 <= y2 < y ==> #[trigger] m0[y2] == mprev[y2] ^ fterm(a@, b@, c@, ep, y2)(t as int),
                forall|y2: int| y <= y2 < 12 ==> #[trigger] m0[y2] == mprev[y2],
                forall|y2: int| 0 <= y2 < 12 ==> #[trigger] mprev[y2] < 4096,
                forall|y2: int| 0 <= y2 < 12 ==> #[trigger] m0[y2] < 4096,
            decreases 12 - y,
        {
            let my = m0[y];
            if on && (bt >> (y as u16)) & 1u16 == 1u16 {
                m0[y] = my ^ ct;
                proof {
                    assert(my < 4096u16 && ct < 4096u16 ==> (my ^ ct) < 4096u16) by (bit_vector);
                }
            } else {
                m0[y] = my ^ 0u16;
                proof {
                    assert(my ^ 0u16 == my) by (bit_vector);
                }
            }
            y = y + 1;
        }
        proof {
            assert forall|y2: int| 0 <= y2 < 12 implies #[trigger] m0[y2] == tx(ts@, ep, y2) ^ tsum(fterm(a@, b@, c@, ep, y2), 0, t as int + 1) by {
                let q = tx(ts@, ep, y2);
                let s = tsum(fterm(a@, b@, c@, ep, y2), 0, t as int);
                let f = fterm(a@, b@, c@, ep, y2)(t as int);
                assert((q ^ s) ^ f == q ^ (s ^ f)) by (bit_vector);
            }
        }
        t = t + 1;
    }
    assert(m0_ok(m0@, ts@, a@, b@, c@, r as int, p as int));
    // the system of S = span{b_t c_t^T}
    let mut s = Ech144::new();
    let mut t: usize = 0;
    while t < r
        invariant
            t <= r,
            r <= b.len(),
            r <= c.len(),
        decreases r - t,
    {
        let g = outer144(b[t], c[t]);
        let _ = s.insert(g, false);
        t = t + 1;
    }
    let mut m0w = [0u64; 3];
    let mut y: usize = 0;
    while y < 12
        invariant
            y <= 12,
        decreases 12 - y,
    {
        put12(&mut m0w, y, m0[y]);
        y = y + 1;
    }
    // a checked certificate for every x != 0
    let mut x: u16 = 1;
    while x < 4096
        invariant
            1 <= x <= 4096,
            r <= b.len(),
            r <= c.len(),
            forall|t2: int| 0 <= t2 < r ==> #[trigger] b[t2] < 4096 && c[t2] < 4096,
            forall|y2: int| 0 <= y2 < 12 ==> #[trigger] m0[y2] < 4096,
            forall|x2: u16| 1 <= x2 < x ==> #[trigger] has_cert(x2, m0@, b@, c@, r as int),
        decreases 4096 - x,
    {
        let (w, found) = find_cert(&s, &m0w, x);
        if !found {
            return false;
        }
        if comb12(&w, x) != 0 {
            return false;
        }
        let mut t: usize = 0;
        while t < r
            invariant
                t <= r,
                r <= b.len(),
                r <= c.len(),
                forall|t2: int| 0 <= t2 < r ==> #[trigger] b[t2] < 4096 && c[t2] < 4096,
                forall|t2: int| 0 <= t2 < t ==> !dotn(comb(w@, #[trigger] b[t2], 12), c[t2], 12),
            decreases r - t,
        {
            let u = comb12(&w, b[t]);
            if dot12(u, c[t]) {
                return false;
            }
            t = t + 1;
        }
        if !ip12(&w, &m0) {
            return false;
        }
        proof {
            assert(cert_ok(w@, x, m0@, b@, c@, r as int));
            assert forall|x2: u16| 1 <= x2 < x + 1 implies #[trigger] has_cert(x2, m0@, b@, c@, r as int) by {
                if x2 == x {
                    assert(cert_ok(w@, x2, m0@, b@, c@, r as int));
                }
            }
        }
        x = x + 1;
    }
    proof {
        lemma_no_lift(ts@, v, a@, b@, c@, r as int, p as int, m0@);
    }
    true
}

} // verus!
