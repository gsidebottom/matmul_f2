//! Linear systems over F2 in twelve unknowns (stage S2 of PLAN_334.md): `Sys` of ../ccore.rs, which holds the
//! conditions on the second factor b of a term, and on its third factor c once b is chosen.
//!
//! An equation is a mask and a right side: dotn(v, mask, 12) = rhs.  The system keeps at most one equation for each
//! leading bit h of a mask (`m[h]`, `r[h]`), and `bad` when an added equation contradicts the others.  Here:
//! - `dot12`: the dot product of two vectors at run time (the parity of a popcount);
//! - `Sys::add`: the solutions after an added equation are the solutions before that satisfy it;
//! - `Sys::back_sub`: the solution with given bits at the places without an equation;
//! - `Sys::null_basis`: vectors whose combinations are all the solutions of the equations with right sides 0
//!   (`lemma_null_complete`), and `lemma_unique`, on which that rests: a solution with the bit 0 at every place
//!   without an equation is 0;
//! - the Gray code: step g of a walk changes one selected vector (`lemma_gray_step`), and the walk over
//!   g = 1 .. 2^n - 1 meets every nonzero selection (`lemma_gray_onto`).
//! The completion search only needs that an enumeration misses no solution, so nothing here says that the vectors
//! of the null basis are independent.

use vstd::prelude::*;
use crate::linalg::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{
    axiom_u16_leading_zeros, u16_leading_zeros, axiom_u16_trailing_zeros, u16_trailing_zeros, nat_count_ones,
};
#[cfg(verus_keep_ghost)]
use crate::dim::below;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dotn, lemma_dotn_comm, lemma_u16_ext, mask_of, lemma_mask_of_bit};
#[cfg(verus_keep_ghost)]
use crate::quo::{lemma_dotn_xor, lemma_dotn_zero};
#[cfg(verus_keep_ghost)]
use crate::kterm::{unit16, lemma_dotn_unit};
#[cfg(verus_keep_ghost)]
use crate::sym::lemma_bit_xor;
#[cfg(verus_keep_ghost)]
use crate::ip_sym::lemma_high_bits;
#[cfg(verus_keep_ghost)]
use crate::info::lemma_comb_lt4096;

verus! {

// ---------------------------------------------------------------- the dot product at run time

/// The xor of the bits below n of x, from bit 0 up.
proof fn lemma_dotn_shift(x: u16, n: int)
    requires
        1 <= n <= 15,
    ensures
        dotn(x, 0xffffu16, n) == (bit(x, 0) != dotn(x >> 1u16, 0xffffu16, n - 1)),
    decreases n,
{
    let f = 0xffffu16;
    let tn = (n - 1) as u16;
    assert(tn < 16 ==> (0xffffu16 >> tn) & 1u16 == 1u16) by (bit_vector);
    if n == 1 {
        assert(!dotn(x, f, 0));
        assert(!dotn(x >> 1u16, f, 0));
    } else {
        lemma_dotn_shift(x, n - 1);
        let tm = (n - 2) as u16;
        assert(tm < 14 ==> (0xffffu16 >> tm) & 1u16 == 1u16) by (bit_vector);
        assert(tm < 14 && tn == tm + 1 ==> ((x >> 1u16) >> tm) & 1u16 == (x >> tn) & 1u16) by (bit_vector);
        assert(bit(x >> 1u16, n - 2) == bit(x, n - 1));
    }
}

/// The number of one bits of x is odd exactly when the xor of its bits is 1 (x below bit n).
proof fn lemma_pc_par(x: u16, n: int)
    requires
        0 <= n <= 15,
        below(x, n),
    ensures
        (nat_count_ones(x as nat) % 2 == 1) == dotn(x, 0xffffu16, n),
        nat_count_ones(x as nat) <= n,
    decreases n,
{
    if n == 0 {
        assert((x >> 0u16) == x) by (bit_vector);
    } else {
        let y = x >> 1u16;
        let tn = n as u16;
        let tm = (n - 1) as u16;
        assert(tn >= 1 && tn <= 15 && (x >> tn) == 0u16 && tm == tn - 1 ==> ((x >> 1u16) >> tm) == 0u16) by (bit_vector);
        lemma_pc_par(y, n - 1);
        lemma_dotn_shift(x, n);
        assert(x / 2 == x >> 1u16) by (bit_vector);
        assert(x % 2 == x & 1u16) by (bit_vector);
        assert((x >> 0u16) & 1u16 == x & 1u16) by (bit_vector);
        assert(x & 1u16 == 0u16 || x & 1u16 == 1u16) by (bit_vector);
        if x == 0 {
            lemma_dotn_comm(x, 0xffffu16, n);
            lemma_dotn_comm(0u16, 0xffffu16, n);
            lemma_dotn_zero(0xffffu16, n);
        } else {
            assert(nat_count_ones(x as nat) == (x as nat) % 2 + nat_count_ones((x as nat) / 2));
            assert((x as nat) / 2 == y as nat);
        }
    }
}

/// The dot product of v and m is the xor of the bits of v & m.
proof fn lemma_dotn_and(v: u16, m: u16, n: int)
    requires
        0 <= n <= 16,
    ensures
        dotn(v & m, 0xffffu16, n) == dotn(v, m, n),
    decreases n,
{
    if n > 0 {
        lemma_dotn_and(v, m, n - 1);
        let t = (n - 1) as u16;
        assert(t < 16 ==> (0xffffu16 >> t) & 1u16 == 1u16) by (bit_vector);
        assert(t < 16 ==> ((((v & m) >> t) & 1u16 == 1u16) == (((v >> t) & 1u16 == 1u16) && ((m >> t) & 1u16 == 1u16))))
            by (bit_vector);
    }
}

/// dotn(v, m, 12) at run time, for a mask of 12 bits.
#[inline(always)]
pub fn dot12(v: u16, m: u16) -> (r: bool)
    requires
        m < 4096,
    ensures
        r == dotn(v, m, 12),
{
    let x = v & m;
    proof {
        assert(m < 4096u16 ==> ((v & m) >> 12u16) == 0u16) by (bit_vector);
        lemma_pc_par(x, 12);
        lemma_dotn_and(v, m, 12);
        let c = x.count_ones();
        assert(c as nat == nat_count_ones(x as nat));
        assert(c & 1u32 == c % 2) by (bit_vector);
    }
    x.count_ones() & 1 == 1
}

/// The leading bit of a nonzero vector of 12 bits.
#[inline(always)]
pub fn top_bit(v: u16) -> (h: usize)
    requires
        0 < v < 4096,
    ensures
        h < 12,
        lead(v, h as int),
{
    proof {
        axiom_u16_leading_zeros(v);
    }
    let lz = v.leading_zeros();
    proof {
        let t = sub(15u16, lz as u16);
        assert(lz < 16);
        assert(v < 4096u16 && (v >> t) & 1u16 != 0u16 ==> t < 12u16) by (bit_vector);
        assert((v >> t) & 1u16 != 0u16 && v >> sub(16, lz as u16) == 0 && lz < 16 ==> (v >> t) == 1u16) by (bit_vector)
            requires
                t == sub(15u16, lz as u16),
        ;
    }
    (15 - lz) as usize
}

// ---------------------------------------------------------------- facts about dot products

/// A dot product with a mask that has no bit from k on reads the first k bits only.
pub proof fn lemma_dotn_trunc(v: u16, m: u16, k: int, n: int)
    requires
        0 <= k <= n <= 16,
        forall|j: int| k <= j < n ==> !#[trigger] bit(m, j),
    ensures
        dotn(v, m, n) == dotn(v, m, k),
    decreases n,
{
    if n > k {
        lemma_dotn_trunc(v, m, k, n - 1);
        assert(!bit(m, n - 1));
    }
}

/// A vector whose first k bits are 0 has the dot product 0 over the first k bits.
pub proof fn lemma_dotn_lowzero(v: u16, m: u16, k: int)
    requires
        0 <= k,
        forall|j: int| 0 <= j < k ==> !#[trigger] bit(v, j),
    ensures
        !dotn(v, m, k),
    decreases k,
{
    if k > 0 {
        lemma_dotn_lowzero(v, m, k - 1);
        assert(!bit(v, k - 1));
    }
}

/// A combination of vectors that are orthogonal to m is orthogonal to m.
pub proof fn lemma_dotn_comb_zero(out: Seq<u16>, sel: u16, n: int, m: u16)
    requires
        0 <= n <= 16,
        n <= out.len(),
        forall|j: int| 0 <= j < n ==> !dotn(#[trigger] out[j], m, 12),
    ensures
        !dotn(comb(out, sel, n), m, 12),
    decreases n,
{
    if n > 0 {
        lemma_dotn_comb_zero(out, sel, n - 1, m);
        let c = comb(out, sel, n - 1);
        let s = if bit(sel, n - 1) { out[n - 1] } else { 0u16 };
        lemma_dotn_xor(c, s, m, 12);
        lemma_dotn_zero(m, 12);
        assert(!dotn(out[n - 1], m, 12));
    } else {
        lemma_dotn_zero(m, 12);
    }
}

/// Bit l of a vector with the leading bit h.
pub proof fn lemma_lead_bits(x: u16, h: int, l: int)
    requires
        lead(x, h),
        0 <= l < 16,
    ensures
        bit(x, l) ==> l <= h,
        bit(x, h),
        h < 12 ==> x < 4096,
        x != 0,
{
    let th = h as u16;
    let tl = l as u16;
    assert(th < 16 && tl < 16 && (x >> th) == 1u16 && tl > th ==> (x >> tl) & 1u16 == 0u16) by (bit_vector);
    assert(th < 16 && (x >> th) == 1u16 ==> (x >> th) & 1u16 == 1u16 && x != 0u16) by (bit_vector);
    assert(th < 12 && (x >> th) == 1u16 ==> x < 4096u16) by (bit_vector);
}

/// A vector with no bit from n on is below bit n.
pub proof fn lemma_below_from_bits(x: u16, n: int)
    requires
        0 <= n < 16,
        forall|l: int| n <= l < 16 ==> !#[trigger] bit(x, l),
    ensures
        below(x, n),
{
    let tn = n as u16;
    let y = x >> tn;
    assert forall|l: int| 0 <= l < 16 implies #[trigger] bit(y, l) == bit(0u16, l) by {
        let tl = l as u16;
        lemma_bit_xor(0u16, 0u16, l);
        if l + n < 16 {
            let ts = (l + n) as u16;
            assert(tn < 16 && tl < 16 && ts == tl + tn && ts < 16 ==> ((x >> tn) >> tl) & 1u16 == (x >> ts) & 1u16)
                by (bit_vector);
            assert(!bit(x, l + n));
        } else {
            assert(tn < 16 && tl < 16 && tl + tn >= 16 ==> ((x >> tn) >> tl) & 1u16 == 0u16) by (bit_vector);
        }
    }
    lemma_u16_ext(y, 0u16);
}

// ---------------------------------------------------------------- the system

/// A system of linear equations over F2 in the 12 bits of a vector (ccore's Sys): the equation with the leading bit h
/// has the mask m[h] and the right side r[h]; m[h] = 0 when there is none.
#[derive(Clone, Copy)]
pub struct Sys {
    pub m: [u16; 12],
    pub r: [u8; 12],
    pub bad: bool,
}

impl Sys {
    /// Each mask is 0 or has its leading bit at its place, and the right sides are 0 or 1.
    pub open spec fn wf(&self) -> bool {
        &&& forall|h: int| 0 <= h < 12 ==> (#[trigger] self.m[h] == 0 || lead(self.m[h], h))
        &&& forall|h: int| 0 <= h < 12 ==> #[trigger] self.r[h] <= 1
    }

    /// v satisfies every equation; with hom, every equation with its right side taken as 0.
    pub open spec fn sat_h(&self, v: u16, hom: bool) -> bool {
        forall|h: int| 0 <= h < 12 && (#[trigger] self.m[h]) != 0 ==> dotn(v, self.m[h], 12) == (!hom && self.r[h] == 1)
    }

    /// v is a solution of the system.
    pub open spec fn sat(&self, v: u16) -> bool {
        !self.bad && self.sat_h(v, false)
    }

    /// Every right side is 0, and no equation contradicts the others.
    pub open spec fn hom(&self) -> bool {
        &&& !self.bad
        &&& forall|h: int| 0 <= h < 12 ==> #[trigger] self.r[h] == 0
    }

    /// A solution of a system whose right sides are all 0 solves the equations with right sides 0.
    pub proof fn lemma_hom_sat(&self, v: u16)
        requires
            self.hom(),
            self.sat(v),
        ensures
            self.sat_h(v, true),
    {
        assert forall|h: int| 0 <= h < 12 && (#[trigger] self.m[h]) != 0 implies !dotn(v, self.m[h], 12) by {
            assert(self.r[h] == 0);
        }
    }

    /// The system without an equation.
    pub fn new() -> (s: Sys)
        ensures
            s.wf(),
            !s.bad,
            forall|v: u16| #[trigger] s.sat(v),
            forall|h: int| 0 <= h < 12 ==> #[trigger] s.m[h] == 0,
            s.hom(),
    {
        Sys { m: [0u16; 12], r: [0u8; 12], bad: false }
    }

    /// One more equation: dotn(v, mask, 12) = rhs (ccore's add).
    #[verifier::loop_isolation(false)]
    #[inline(always)]
    pub fn add(&mut self, mask: u16, rhs: u8)
        requires
            old(self).wf(),
            mask < 4096,
            rhs <= 1,
        ensures
            final(self).wf(),
            forall|v: u16| #[trigger] final(self).sat(v) <==> (old(self).sat(v) && dotn(v, mask, 12) == (rhs == 1)),
            final(self).bad || forall|v: u16| #[trigger] final(self).sat_h(v, true) <==> (old(self).sat_h(v, true) && !dotn(v, mask, 12)),
            old(self).bad ==> final(self).bad,
            old(self).hom() && rhs == 0 ==> final(self).hom(),
    {
        let ghost s0 = *self;
        let mut mk = mask;
        let mut rh = rhs;
        if self.bad {
            return;
        }
        while mk != 0
            invariant
                *self == s0,
                s0.wf(),
                !s0.bad,
                mk < 4096,
                rh <= 1,
                forall|v: u16| #[trigger] s0.sat_h(v, false) ==> ((dotn(v, mk, 12) == (rh == 1)) == (dotn(v, mask, 12) == (rhs == 1))),
                forall|v: u16| #[trigger] s0.sat_h(v, true) ==> (dotn(v, mk, 12) == dotn(v, mask, 12)),
                s0.hom() && rhs == 0 ==> rh == 0,
            decreases mk,
        {
            let h = top_bit(mk);
            if self.m[h] == 0 {
                let mut mm = self.m;
                let mut rr = self.r;
                mm[h] = mk;
                rr[h] = rh;
                self.m = mm;
                self.r = rr;
                proof {
                    let s1 = *self;
                    assert forall|v: u16| #[trigger] s1.sat(v) <==> (s0.sat(v) && dotn(v, mask, 12) == (rhs == 1)) by {
                        if s1.sat(v) {
                            assert forall|h2: int| 0 <= h2 < 12 && (#[trigger] s0.m[h2]) != 0 implies dotn(v, s0.m[h2], 12) == (
                            s0.r[h2] == 1) by {
                                assert(s1.m[h2] == s0.m[h2] && s1.r[h2] == s0.r[h2]);
                                assert(s1.m[h2] != 0);
                            }
                            assert(s0.sat_h(v, false));
                            assert(s1.m[h as int] != 0);
                            assert(dotn(v, mk, 12) == (rh == 1));
                        }
                        if s0.sat(v) && dotn(v, mask, 12) == (rhs == 1) {
                            assert(s0.sat_h(v, false));
                            assert forall|h2: int| 0 <= h2 < 12 && (#[trigger] s1.m[h2]) != 0 implies dotn(v, s1.m[h2], 12) == (
                            s1.r[h2] == 1) by {
                                if h2 != h as int {
                                    assert(s1.m[h2] == s0.m[h2] && s1.r[h2] == s0.r[h2]);
                                    assert(s0.m[h2] != 0);
                                }
                            }
                        }
                    }
                    assert forall|v: u16| #[trigger] s1.sat_h(v, true) <==> (s0.sat_h(v, true) && !dotn(v, mask, 12)) by {
                        if s1.sat_h(v, true) {
                            assert forall|h2: int| 0 <= h2 < 12 && (#[trigger] s0.m[h2]) != 0 implies !dotn(v, s0.m[h2], 12) by {
                                assert(s1.m[h2] == s0.m[h2]);
                                assert(s1.m[h2] != 0);
                            }
                            assert(s0.sat_h(v, true));
                            assert(s1.m[h as int] != 0);
                            assert(!dotn(v, mk, 12));
                        }
                        if s0.sat_h(v, true) && !dotn(v, mask, 12) {
                            assert forall|h2: int| 0 <= h2 < 12 && (#[trigger] s1.m[h2]) != 0 implies !dotn(v, s1.m[h2], 12) by {
                                if h2 != h as int {
                                    assert(s1.m[h2] == s0.m[h2]);
                                    assert(s0.m[h2] != 0);
                                }
                            }
                        }
                    }
                    assert forall|h2: int| 0 <= h2 < 12 implies (#[trigger] s1.m[h2] == 0 || lead(s1.m[h2], h2)) by {
                        if h2 != h as int {
                            assert(s1.m[h2] == s0.m[h2]);
                        }
                    }
                    assert forall|h2: int| 0 <= h2 < 12 implies #[trigger] s1.r[h2] <= 1 by {
                        if h2 != h as int {
                            assert(s1.r[h2] == s0.r[h2]);
                        }
                    }
                    if s0.hom() && rhs == 0 {
                        assert forall|h2: int| 0 <= h2 < 12 implies #[trigger] s1.r[h2] == 0 by {
                            if h2 != h as int {
                                assert(s1.r[h2] == s0.r[h2]);
                            }
                        }
                    }
                }
                return;
            }
            let w = self.m[h];
            let q = self.r[h];
            proof {
                let th = h as u16;
                assert(lead(w, h as int));
                assert(q <= 1);
                assert(th < 16 && (mk >> th) == 1u16 && (w >> th) == 1u16 ==> (mk ^ w) < mk) by (bit_vector);
                assert(th < 12 && (w >> th) == 1u16 ==> w < 4096u16) by (bit_vector);
                assert(mk < 4096u16 && w < 4096u16 ==> (mk ^ w) < 4096u16) by (bit_vector);
                assert(rh <= 1u8 && q <= 1u8 ==> (rh ^ q) <= 1u8 && (((rh ^ q) == 1u8) == ((rh == 1u8) != (q == 1u8))))
                    by (bit_vector);
                assert(0u8 ^ 0u8 == 0u8) by (bit_vector);
                assert(s0.hom() ==> q == 0) by {
                    if s0.hom() {
                        assert(s0.r[h as int] == 0);
                    }
                }
                assert forall|v: u16| #[trigger] s0.sat_h(v, false) implies ((dotn(v, mk ^ w, 12) == ((rh ^ q) == 1)) == (dotn(
                    v,
                    mask,
                    12,
                ) == (rhs == 1))) by {
                    assert(s0.m[h as int] != 0);
                    assert(dotn(v, w, 12) == (q == 1));
                    lemma_dotn_comm(v, mk ^ w, 12);
                    lemma_dotn_xor(mk, w, v, 12);
                    lemma_dotn_comm(mk, v, 12);
                    lemma_dotn_comm(w, v, 12);
                }
                assert forall|v: u16| #[trigger] s0.sat_h(v, true) implies (dotn(v, mk ^ w, 12) == dotn(v, mask, 12)) by {
                    assert(s0.m[h as int] != 0);
                    assert(!dotn(v, w, 12));
                    lemma_dotn_comm(v, mk ^ w, 12);
                    lemma_dotn_xor(mk, w, v, 12);
                    lemma_dotn_comm(mk, v, 12);
                    lemma_dotn_comm(w, v, 12);
                }
            }
            mk = mk ^ w;
            rh = rh ^ q;
        }
        proof {
            assert forall|v: u16| !#[trigger] dotn(v, 0u16, 12) by {
                lemma_dotn_comm(v, 0u16, 12);
                lemma_dotn_zero(v, 12);
            }
        }
        if rh != 0 {
            self.bad = true;
            proof {
                let s1 = *self;
                assert forall|v: u16| #[trigger] s1.sat(v) <==> (s0.sat(v) && dotn(v, mask, 12) == (rhs == 1)) by {
                    if s0.sat(v) {
                        assert(s0.sat_h(v, false));
                        assert(!dotn(v, 0u16, 12));
                    }
                }
            }
        } else {
            proof {
                assert forall|v: u16| #[trigger] s0.sat(v) <==> (s0.sat(v) && dotn(v, mask, 12) == (rhs == 1)) by {
                    if s0.sat(v) {
                        assert(s0.sat_h(v, false));
                        assert(!dotn(v, 0u16, 12));
                    }
                }
                assert forall|v: u16| #[trigger] s0.sat_h(v, true) <==> (s0.sat_h(v, true) && !dotn(v, mask, 12)) by {
                    if s0.sat_h(v, true) {
                        assert(!dotn(v, 0u16, 12));
                    }
                }
            }
        }
    }

    /// The number of equations (ccore's rank).
    #[inline(always)]
    pub fn rank(&self) -> (k: usize)
        ensures
            k <= 12,
    {
        let mut k: usize = 0;
        let mut h: usize = 0;
        while h < 12
            invariant
                h <= 12,
                k <= h,
            decreases 12 - h,
        {
            if self.m[h] != 0 {
                k = k + 1;
            }
            h = h + 1;
        }
        k
    }

    /// Does b satisfy every equation with its right side taken as 0 (ccore's holds0)?
    #[inline(always)]
    pub fn holds0(&self, b: u16) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok == self.sat_h(b, true),
    {
        let mut h: usize = 0;
        while h < 12
            invariant
                h <= 12,
                self.wf(),
                forall|h2: int| 0 <= h2 < h && (#[trigger] self.m[h2]) != 0 ==> !dotn(b, self.m[h2], 12),
            decreases 12 - h,
        {
            let w = self.m[h];
            if w != 0 {
                proof {
                    assert(lead(w, h as int));
                    lemma_lead_bits(w, h as int, 0);
                }
                if dot12(b, w) {
                    assert(self.m[h as int] != 0);
                    return false;
                }
            }
            h = h + 1;
        }
        true
    }

    /// The vector with the bits of c0 at the places without an equation and, at every place h with an equation, the
    /// bit that makes equation h hold (with hom: for the right side 0).  c0 has no bit at a place with an equation.
    #[verifier::loop_isolation(false)]
    #[inline(always)]
    pub fn back_sub(&self, c0: u16, hom: bool) -> (c: u16)
        requires
            self.wf(),
            c0 < 4096,
            forall|h: int| 0 <= h < 12 && (#[trigger] self.m[h]) != 0 ==> !bit(c0, h),
        ensures
            c < 4096,
            forall|h: int| 0 <= h < 12 && (#[trigger] self.m[h]) == 0 ==> bit(c, h) == bit(c0, h),
            self.sat_h(c, hom),
    {
        let mut c = c0;
        let mut h: usize = 0;
        while h < 12
            invariant
                h <= 12,
                c < 4096,
                forall|j: int| 0 <= j < 12 && (#[trigger] self.m[j]) == 0 ==> bit(c, j) == bit(c0, j),
                forall|j: int| h <= j < 12 && (#[trigger] self.m[j]) != 0 ==> !bit(c, j),
                forall|j: int| 0 <= j < h && (#[trigger] self.m[j]) != 0 ==> dotn(c, self.m[j], 12) == (!hom && self.r[j] == 1),
            decreases 12 - h,
        {
            let w = self.m[h];
            if w != 0 {
                proof {
                    assert(lead(w, h as int));
                    lemma_lead_bits(w, h as int, 0);
                    assert(self.m[h as int] != 0);
                }
                let p = dot12(c, w);
                let want = !hom && self.r[h] == 1;
                if p != want {
                    let ghost cb = c;
                    let ghost eh = 1u16 << (h as u16);
                    proof {
                        let th = h as u16;
                        assert(!bit(cb, h as int));
                        assert(th < 12 && (cb >> th) & 1u16 != 1u16 ==> (cb | (1u16 << th)) == (cb ^ (1u16 << th))) by (bit_vector);
                        assert(th < 12 && cb < 4096u16 ==> (cb | (1u16 << th)) < 4096u16) by (bit_vector);
                        assert(eh == unit16(h as int));
                        // equation h now holds
                        lemma_dotn_xor(cb, eh, w, 12);
                        lemma_dotn_comm(eh, w, 12);
                        lemma_dotn_unit(w, h as int, 12);
                        assert(bit(w, h as int));
                        // the earlier equations keep their values
                        assert forall|j: int| 0 <= j < h && (#[trigger] self.m[j]) != 0 implies dotn(cb ^ eh, self.m[j], 12) == (
                        !hom && self.r[j] == 1) by {
                            let wj = self.m[j];
                            assert(lead(wj, j));
                            lemma_lead_bits(wj, j, h as int);
                            lemma_dotn_xor(cb, eh, wj, 12);
                            lemma_dotn_comm(eh, wj, 12);
                            lemma_dotn_unit(wj, h as int, 12);
                        }
                        // the other bits stay
                        assert forall|j: int| 0 <= j < 16 && j != h as int implies bit(cb ^ eh, j) == bit(cb, j) by {
                            let tj = j as u16;
                            assert(th < 16 && tj < 16 && tj != th ==> ((cb ^ (1u16 << th)) >> tj) & 1u16 == (cb >> tj) & 1u16)
                                by (bit_vector);
                        }
                    }
                    c = c | (1u16 << (h as u16));
                    proof {
                        assert(c == cb ^ eh);
                        assert forall|j: int| 0 <= j < 12 && (#[trigger] self.m[j]) == 0 implies bit(c, j) == bit(c0, j) by {
                            assert(j != h as int);
                            assert(bit(cb ^ eh, j) == bit(cb, j));
                        }
                        assert forall|j: int| h + 1 <= j < 12 && (#[trigger] self.m[j]) != 0 implies !bit(c, j) by {
                            assert(bit(cb ^ eh, j) == bit(cb, j));
                        }
                    }
                }
            }
            h = h + 1;
        }
        c
    }

    /// The bits below h of a solution of the equations with right sides 0 are 0, when its bits at the places without
    /// an equation are 0.
    proof fn lemma_low_zero(&self, z: u16, h: int)
        requires
            self.wf(),
            self.sat_h(z, true),
            forall|j: int| 0 <= j < 12 && (#[trigger] self.m[j]) == 0 ==> !bit(z, j),
            0 <= h <= 12,
        ensures
            forall|j: int| 0 <= j < h ==> !#[trigger] bit(z, j),
        decreases h,
    {
        if h > 0 {
            self.lemma_low_zero(z, h - 1);
            let k = h - 1;
            let w = self.m[k];
            if w != 0 {
                assert(lead(w, k));
                assert forall|j: int| k + 1 <= j < 12 implies !#[trigger] bit(w, j) by {
                    lemma_lead_bits(w, k, j);
                }
                lemma_dotn_trunc(z, w, k + 1, 12);
                lemma_dotn_lowzero(z, w, k);
                lemma_lead_bits(w, k, 0);
                assert(!dotn(z, w, 12));
                assert(dotn(z, w, k + 1) == (dotn(z, w, k) != (bit(z, k) && bit(w, k))));
            }
        }
    }

    /// A solution of the equations with right sides 0 whose bits at the places without an equation are 0 is 0.
    pub proof fn lemma_unique(&self, z: u16)
        requires
            self.wf(),
            z < 4096,
            self.sat_h(z, true),
            forall|j: int| 0 <= j < 12 && (#[trigger] self.m[j]) == 0 ==> !bit(z, j),
        ensures
            z == 0,
    {
        self.lemma_low_zero(z, 12);
        assert forall|l: int| 0 <= l < 16 implies #[trigger] bit(z, l) == bit(0u16, l) by {
            lemma_bit_xor(0u16, 0u16, l);
            if l >= 12 {
                lemma_high_bits(z, l);
            }
        }
        lemma_u16_ext(z, 0u16);
    }

    /// The sum of two solutions of the equations, one with their right sides and one with 0 or both with their right
    /// sides, is a solution with the sum of the right sides.
    pub proof fn lemma_sum(&self, v: u16, w: u16, hv: bool, hw: bool)
        requires
            self.sat_h(v, hv),
            self.sat_h(w, hw),
        ensures
            self.sat_h(v ^ w, hv == hw),
    {
        assert forall|h: int| 0 <= h < 12 && (#[trigger] self.m[h]) != 0 implies dotn(v ^ w, self.m[h], 12) == (!(hv == hw)
            && self.r[h] == 1) by {
            lemma_dotn_xor(v, w, self.m[h], 12);
        }
    }

    /// The facts that `null_basis` keeps about its vectors: fr[j] is the place without an equation of vector j.
    pub open spec fn null_ok(&self, out: Seq<u16>, nf: int, fr: Seq<int>, upto: int) -> bool {
        &&& 0 <= nf <= 12
        &&& nf <= out.len()
        &&& fr.len() == nf
        &&& forall|j: int| 0 <= j < nf ==> 0 <= #[trigger] fr[j] < upto && self.m[fr[j]] == 0
        &&& forall|i: int, j: int| 0 <= i < j < nf ==> fr[i] < fr[j]
        &&& forall|h: int| 0 <= h < upto && (#[trigger] self.m[h]) == 0 ==> exists|j: int| 0 <= j < nf && fr[j] == h
        &&& forall|j: int| 0 <= j < nf ==> #[trigger] out[j] < 4096 && self.sat_h(out[j], true)
        &&& forall|j: int, h: int| 0 <= j < nf && 0 <= h < 12 && self.m[h] == 0 ==> #[trigger] bit(out[j], h) == (h == fr[j])
    }

    /// Every solution of the equations with right sides 0 is a combination of the vectors of the null basis.
    pub proof fn lemma_null_complete(&self, out: Seq<u16>, nf: int, fr: Seq<int>, v: u16) -> (sel: u16)
        requires
            self.wf(),
            self.null_ok(out, nf, fr, 12),
            v < 4096,
            self.sat_h(v, true),
        ensures
            below(sel, nf),
            v == comb(out, sel, nf),
    {
        let f = |j: int| bit(v, fr[j]);
        let sel = mask_of(f, 0, nf);
        assert forall|l: int| nf <= l < 16 implies !#[trigger] bit(sel, l) by {
            lemma_mask_of_bit(f, 0, nf, l);
        }
        lemma_below_from_bits(sel, nf);
        let w = comb(out, sel, nf);
        lemma_comb_lt4096(out, sel, nf);
        let z = v ^ w;
        assert(v < 4096u16 && w < 4096u16 ==> (v ^ w) < 4096u16) by (bit_vector);
        // w solves the equations with right sides 0
        assert forall|h: int| 0 <= h < 12 && (#[trigger] self.m[h]) != 0 implies !dotn(w, self.m[h], 12) by {
            assert forall|j: int| 0 <= j < nf implies !dotn(#[trigger] out[j], self.m[h], 12) by {
                assert(self.sat_h(out[j], true));
            }
            lemma_dotn_comb_zero(out, sel, nf, self.m[h]);
        }
        assert(self.sat_h(w, true));
        self.lemma_sum(v, w, true, true);
        // z has the bit 0 at every place without an equation
        assert forall|h: int| 0 <= h < 12 && (#[trigger] self.m[h]) == 0 implies !bit(z, h) by {
            let j0 = choose|j: int| 0 <= j < nf && fr[j] == h;
            assert forall|j: int| 0 <= j < nf && j != j0 && #[trigger] bit(sel, j) implies !bit(out[j], h) by {
                assert(bit(out[j], h) == (h == fr[j]));
                if j < j0 {
                    assert(fr[j] < fr[j0]);
                } else {
                    assert(fr[j0] < fr[j]);
                }
            }
            lemma_comb_bit(out, sel, nf, j0, h);
            lemma_mask_of_bit(f, 0, nf, j0);
            assert(bit(out[j0], h) == (h == fr[j0]));
            lemma_bit_xor(v, w, h);
        }
        self.lemma_unique(z);
        assert((v ^ w) == 0u16 ==> v == w) by (bit_vector);
        sel
    }

    /// Vectors whose combinations are all the solutions of the equations with right sides 0 (ccore's null_basis):
    /// one for each place f without an equation, with the bit f and with no bit at another such place.
    #[verifier::loop_isolation(false)]
    pub fn null_basis(&self, out: &mut [u16; 12]) -> (res: (usize, Ghost<Seq<int>>))
        requires
            self.wf(),
        ensures
            self.null_ok(final(out)@, res.0 as int, res.1@, 12),
    {
        let mut nf: usize = 0;
        let ghost mut fr: Seq<int> = Seq::empty();
        let mut f: usize = 0;
        while f < 12
            invariant
                f <= 12,
                nf <= f,
                self.null_ok(out@, nf as int, fr, f as int),
            decreases 12 - f,
        {
            if self.m[f] == 0 {
                let c0 = 1u16 << (f as u16);
                proof {
                    let tf = f as u16;
                    assert(tf < 12 ==> (1u16 << tf) < 4096u16) by (bit_vector);
                    assert forall|h: int| 0 <= h < 12 && (#[trigger] self.m[h]) != 0 implies !bit(c0, h) by {
                        let th = h as u16;
                        assert(th < 16 && tf < 16 && th != tf ==> ((1u16 << tf) >> th) & 1u16 == 0u16) by (bit_vector);
                    }
                }
                let c = self.back_sub(c0, true);
                let ghost out0 = out@;
                let ghost fr0 = fr;
                out[nf] = c;
                proof {
                    fr = fr0.push(f as int);
                    let n1 = nf + 1;
                    let o1 = out@;
                    assert forall|j: int| 0 <= j < n1 implies 0 <= #[trigger] fr[j] < f + 1 && self.m[fr[j]] == 0 by {
                        if j < nf {
                            assert(fr[j] == fr0[j]);
                        }
                    }
                    assert forall|i: int, j: int| 0 <= i < j < n1 implies fr[i] < fr[j] by {
                        assert(fr[i] == fr0[i]);
                        if j < nf {
                            assert(fr[j] == fr0[j]);
                        }
                    }
                    assert forall|h: int| 0 <= h < f + 1 && (#[trigger] self.m[h]) == 0 implies exists|j: int|
                        0 <= j < n1 && fr[j] == h by {
                        if h < f {
                            let j = choose|j: int| 0 <= j < nf && fr0[j] == h;
                            assert(fr[j] == h);
                        } else {
                            assert(fr[nf as int] == h);
                        }
                    }
                    assert forall|j: int| 0 <= j < n1 implies #[trigger] o1[j] < 4096 && self.sat_h(o1[j], true) by {
                        if j < nf {
                            assert(o1[j] == out0[j]);
                        }
                    }
                    assert forall|j: int, h: int| 0 <= j < n1 && 0 <= h < 12 && self.m[h] == 0 implies #[trigger] bit(o1[j], h) == (
                    h == fr[j]) by {
                        if j < nf {
                            assert(o1[j] == out0[j]);
                            assert(fr[j] == fr0[j]);
                            assert(bit(out0[j], h) == (h == fr0[j]));
                        } else {
                            let tf = f as u16;
                            let th = h as u16;
                            assert(th < 16 && tf < 16 ==> ((((1u16 << tf) >> th) & 1u16 == 1u16) == (th == tf))) by (bit_vector);
                            assert(bit(c, h) == bit(c0, h));
                        }
                    }
                }
                nf = nf + 1;
            } else {
                proof {
                    assert forall|h: int| 0 <= h < f + 1 && (#[trigger] self.m[h]) == 0 implies exists|j: int|
                        0 <= j < nf && fr[j] == h by {
                        assert(h < f);
                    }
                }
            }
            f = f + 1;
        }
        (nf, Ghost(fr))
    }
}

// ---------------------------------------------------------------- the Gray code

/// The selection at step g of the walk.
pub open spec fn gray(g: u16) -> u16 {
    g ^ (g >> 1u16)
}

/// Step g of the walk changes the one vector at the number of trailing zeros of g.
pub proof fn lemma_gray_step(g: u16, n: int)
    requires
        0 <= n <= 12,
        1 <= g,
        g < (1u16 << (n as u16)),
    ensures
        u16_trailing_zeros(g) < n,
        gray(g) == gray((g - 1) as u16) ^ (1u16 << (u16_trailing_zeros(g) as u16)),
{
    axiom_u16_trailing_zeros(g);
    let tz = u16_trailing_zeros(g) as u16;
    let tn = n as u16;
    let g1 = (g - 1) as u16;
    assert(g1 == sub(g, 1u16));
    assert(tz < 16 && tn <= 12 && g >= 1u16 && g < (1u16 << tn) && (g >> tz) & 1u16 == 1u16 ==> tz < tn) by (bit_vector);
    assert(tz < 16 && g >= 1u16 && (g >> tz) & 1u16 == 1u16 && (g << sub(16u16, tz)) == 0u16 ==> (g ^ (g >> 1u16)) == (sub(g, 1u16) ^ (
        sub(g, 1u16) >> 1u16)) ^ (1u16 << tz)) by (bit_vector);
}

/// Every selection below bit n is the selection of a step below 2^n of the walk, and of a step from 1 on when it
/// is not 0.
pub proof fn lemma_gray_onto(sel: u16, n: int) -> (g: u16)
    requires
        0 <= n <= 12,
        below(sel, n),
    ensures
        g < (1u16 << (n as u16)),
        gray(g) == sel,
        sel != 0 ==> g >= 1,
{
    let tn = n as u16;
    let g = sel ^ (sel >> 1u16) ^ (sel >> 2u16) ^ (sel >> 3u16) ^ (sel >> 4u16) ^ (sel >> 5u16) ^ (sel >> 6u16) ^ (sel >> 7u16) ^ (sel
        >> 8u16) ^ (sel >> 9u16) ^ (sel >> 10u16) ^ (sel >> 11u16);
    assert(tn <= 12 && (sel >> tn) == 0u16 && g == sel ^ (sel >> 1u16) ^ (sel >> 2u16) ^ (sel >> 3u16) ^ (sel >> 4u16) ^ (sel >> 5u16)
        ^ (sel >> 6u16) ^ (sel >> 7u16) ^ (sel >> 8u16) ^ (sel >> 9u16) ^ (sel >> 10u16) ^ (sel >> 11u16) ==> g < (1u16 << tn) && (g ^ (g
        >> 1u16)) == sel && (sel != 0u16 ==> g >= 1u16)) by (bit_vector);
    g
}

} // verus!
