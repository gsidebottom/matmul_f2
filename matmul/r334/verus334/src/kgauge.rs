//! The rule for equal first factors in the search (stage S2 of PLAN_334.md): `gauge_of` of ../ccore.rs, and what
//! the search looks for when the rule is on.
//!
//! With the switch `gauge` the search looks only for completions in normal form (`normal_all`: in every group of
//! terms with one first factor, the leading bits of the second factors rise with the term index, and no second
//! factor has the leading bit of an earlier one).  gauge.rs proves that an instance with a completion has one in
//! normal form when no shorter instance has a completion.
//!
//! For an unassigned term l, the assigned terms of its group limit its second factor b (`gauge_rule`):
//! - b has no bit at the leading bit of an assigned term before l (`gz_zero`);
//! - the leading bit of b is at or above `gz_lo`: above the leading bits of the assigned terms before l, with room
//!   for the terms of the group between;
//! - it is at or below `gz_hi`: below the leading bits of the assigned terms after l, with room for the terms
//!   between, and with room below place 12 for the terms after l;
//! - no assigned term after l has a bit at the leading bit of b (`gz_forbid`).
//! `lemma_gauge_rule` proves the rule for the second factor of l in every normal form that has the assigned second
//! factors.  `Kern::gauge_of` computes the two masks of ccore: the bits that b must not have, and the places that the
//! leading bit of b may take.
//!
//! `Kern::inp` is what the search looks for (a decomposition that completes the assigned terms, in normal form when
//! the switch is on), `Kern::nc` says that there is none, and `Kern::grules` are the rules of a term with the rule
//! for equal first factors.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::kstate::*;
use crate::kinf::*;
use crate::kcand::*;
use crate::gauge::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u16_leading_zeros, u16_leading_zeros};
#[cfg(verus_keep_ghost)]
use crate::sym::lemma_bit_xor;

#[cfg(verus_keep_ghost)]
use crate::lift::small_lift;

verus! {

/// The terms with the first factor v.
pub open spec fn samev(a: Seq<u16>, v: u16) -> spec_fn(int) -> bool {
    |t: int| a[t] == v
}

/// The normal form on every group.
pub open spec fn normal_all(a: Seq<u16>, b: Seq<u16>, r: int) -> bool {
    forall|t1: int, t2: int| 0 <= t1 < t2 < r && a[t1] == a[t2] ==> #[trigger] gpair_ok(b, t1, t2)
}

/// The last term below n with the first factor v, or -1.
pub open spec fn last_same(a: Seq<u16>, v: u16, n: int) -> int
    decreases n,
{
    if n <= 0 {
        -1
    } else if a[n - 1] == v {
        n - 1
    } else {
        last_same(a, v, n - 1)
    }
}

pub proof fn lemma_last_same(a: Seq<u16>, v: u16, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        -1 <= last_same(a, v, n) < n,
        last_same(a, v, n) >= 0 ==> a[last_same(a, v, n)] == v && ccount(samev(a, v), n) == ccount(
            samev(a, v),
            last_same(a, v, n),
        ) + 1,
        last_same(a, v, n) < 0 ==> ccount(samev(a, v), n) == 0,
        forall|t: int| last_same(a, v, n) < t < n ==> a[t] != v,
    decreases n,
{
    if n > 0 {
        lemma_last_same(a, v, n - 1);
        let p = samev(a, v);
        assert(p(n - 1) == (a[n - 1] == v));
    }
}

pub proof fn lemma_ccount_mono(p: spec_fn(int) -> bool, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        ccount(p, i) <= ccount(p, j),
    decreases j - i,
{
    if i < j {
        lemma_ccount_mono(p, i, j - 1);
    }
}

/// In a normal form the leading bits of the terms of a group rise by at least one from a term to the next.
pub proof fn lemma_room(a: Seq<u16>, b: Seq<u16>, r: int, i: int, j: int)
    requires
        0 <= i <= j < r,
        r <= a.len(),
        a[i] == a[j],
        normal_all(a, b, r),
    ensures
        hb(b[j]) - hb(b[i]) >= ccount(samev(a, a[i]), j) - ccount(samev(a, a[i]), i),
    decreases j - i,
{
    let v = a[i];
    if i < j {
        lemma_last_same(a, v, j);
        let m = last_same(a, v, j);
        assert(m >= i);
        lemma_room(a, b, r, i, m);
        assert(gpair_ok(b, m, j));
    }
}

/// The leading bit of a term is at or above the number of terms of its group before it.
pub proof fn lemma_room_low(a: Seq<u16>, b: Seq<u16>, r: int, j: int)
    requires
        0 <= j < r,
        r <= a.len(),
        normal_all(a, b, r),
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] b[t] < 4096,
    ensures
        hb(b[j]) >= ccount(samev(a, a[j]), j),
    decreases j,
{
    let v = a[j];
    lemma_last_same(a, v, j);
    let m = last_same(a, v, j);
    assert(1 <= b[j] < 4096);
    lemma_hb(b[j]);
    if m >= 0 {
        lemma_room_low(a, b, r, m);
        assert(gpair_ok(b, m, j));
    }
}

/// The leading bit of a term leaves room below place 12 for the terms of its group after it.
pub proof fn lemma_room_high(a: Seq<u16>, b: Seq<u16>, r: int, j: int)
    requires
        0 <= j < r,
        r <= a.len(),
        normal_all(a, b, r),
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] b[t] < 4096,
    ensures
        hb(b[j]) + (ccount(samev(a, a[j]), r) - ccount(samev(a, a[j]), j) - 1) <= 11,
{
    let v = a[j];
    lemma_last_same(a, v, r);
    let m = last_same(a, v, r);
    assert(m >= j);
    lemma_room(a, b, r, j, m);
    assert(1 <= b[m] < 4096);
    lemma_hb(b[m]);
}

// ---------------------------------------------------------------- the rule

/// The bits that the second factor of l must not have: the leading bits of the assigned terms of its group before
/// it, over the terms below n.
pub open spec fn gz_zero(a: Seq<u16>, asg: u32, bs: Seq<u16>, l: int, n: int) -> u16
    decreases n,
{
    if n <= 0 {
        0u16
    } else {
        let z = gz_zero(a, asg, bs, l, n - 1);
        if a[n - 1] == a[l] && n - 1 < l && abit(asg, n - 1) {
            z | (1u16 << (hb(bs[n - 1]) as u16))
        } else {
            z
        }
    }
}

/// The bits of the assigned terms of the group after l, over the terms below n.
pub open spec fn gz_forbid(a: Seq<u16>, asg: u32, bs: Seq<u16>, l: int, n: int) -> u16
    decreases n,
{
    if n <= 0 {
        0u16
    } else {
        let z = gz_forbid(a, asg, bs, l, n - 1);
        if a[n - 1] == a[l] && n - 1 > l && abit(asg, n - 1) {
            z | bs[n - 1]
        } else {
            z
        }
    }
}

/// The least place of the leading bit, over the terms below n.
pub open spec fn gz_lo(a: Seq<u16>, asg: u32, bs: Seq<u16>, l: int, n: int) -> int
    decreases n,
{
    if n <= 0 {
        ccount(samev(a, a[l]), l) as int
    } else {
        let z = gz_lo(a, asg, bs, l, n - 1);
        if a[n - 1] == a[l] && n - 1 < l && abit(asg, n - 1) {
            let w = hb(bs[n - 1]) + (ccount(samev(a, a[l]), l) - ccount(samev(a, a[l]), n - 1));
            if w > z {
                w
            } else {
                z
            }
        } else {
            z
        }
    }
}

/// The greatest place of the leading bit, over the terms below n (r terms in all).
pub open spec fn gz_hi(a: Seq<u16>, asg: u32, bs: Seq<u16>, l: int, n: int, r: int) -> int
    decreases n,
{
    if n <= 0 {
        11 - (ccount(samev(a, a[l]), r) - ccount(samev(a, a[l]), l) - 1)
    } else {
        let z = gz_hi(a, asg, bs, l, n - 1, r);
        if a[n - 1] == a[l] && n - 1 > l && abit(asg, n - 1) {
            let w = hb(bs[n - 1]) - (ccount(samev(a, a[l]), n - 1) - ccount(samev(a, a[l]), l));
            if w < z {
                w
            } else {
                z
            }
        } else {
            z
        }
    }
}

/// **The rule for equal first factors** for the second factor b of term l.
pub open spec fn gauge_rule(a: Seq<u16>, asg: u32, bs: Seq<u16>, l: int, r: int, b: u16) -> bool {
    &&& b & gz_zero(a, asg, bs, l, r) == 0
    &&& gz_lo(a, asg, bs, l, r) <= hb(b) <= gz_hi(a, asg, bs, l, r, r)
    &&& !bit(gz_forbid(a, asg, bs, l, r), hb(b))
}

/// The second factor of term l in a normal form b2 that has the assigned second factors obeys the rule (the four
/// parts, over the terms below n).
pub proof fn lemma_gauge_rule(a: Seq<u16>, asg: u32, bs: Seq<u16>, l: int, r: int, b2: Seq<u16>, n: int)
    requires
        0 <= l < r <= 32,
        r <= a.len(),
        r <= bs.len(),
        b2.len() == r,
        0 <= n <= r,
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] b2[t] < 4096,
        forall|t: int| 0 <= t < r && abit(asg, t) ==> #[trigger] b2[t] == bs[t],
        normal_all(a, b2, r),
    ensures
        b2[l] & gz_zero(a, asg, bs, l, n) == 0,
        gz_lo(a, asg, bs, l, n) <= hb(b2[l]),
        hb(b2[l]) <= gz_hi(a, asg, bs, l, n, r),
        !bit(gz_forbid(a, asg, bs, l, n), hb(b2[l])),
    decreases n,
{
    let b = b2[l];
    assert(1 <= b2[l] < 4096);
    lemma_hb(b);
    let h = hb(b);
    if n <= 0 {
        assert(b & 0u16 == 0u16) by (bit_vector);
        lemma_room_low(a, b2, r, l);
        lemma_room_high(a, b2, r, l);
        lemma_bit_xor(0u16, 0u16, h);
    } else {
        let t = n - 1;
        lemma_gauge_rule(a, asg, bs, l, r, b2, t);
        if a[t] == a[l] && abit(asg, t) && t != l {
            assert(b2[t] == bs[t]);
            assert(1 <= b2[t] < 4096);
            lemma_hb(b2[t]);
            let ht = hb(b2[t]) as u16;
            if t < l {
                assert(gpair_ok(b2, t, l));
                let z = gz_zero(a, asg, bs, l, t);
                assert(ht < 16 && b & z == 0u16 && !((b >> ht) & 1u16 == 1u16) ==> b & (z | (1u16 << ht)) == 0u16) by (bit_vector);
                lemma_room(a, b2, r, t, l);
            } else {
                assert(gpair_ok(b2, l, t));
                let z = gz_forbid(a, asg, bs, l, t);
                let bt = bs[t];
                let hh = h as u16;
                assert(hh < 16 && !((z >> hh) & 1u16 == 1u16) && !((bt >> hh) & 1u16 == 1u16) ==> !(((z | bt) >> hh) & 1u16
                    == 1u16)) by (bit_vector);
                lemma_room(a, b2, r, l, t);
            }
        }
    }
}

/// The place of the leading bit of a nonzero vector.
#[inline(always)]
pub fn hb_exec(v: u16) -> (h: u16)
    requires
        v != 0,
    ensures
        h as int == hb(v),
        h < 16,
        v < 4096 ==> h < 12,
{
    proof {
        axiom_u16_leading_zeros(v);
        lemma_hb(v);
    }
    let lz = v.leading_zeros();
    (15 - lz) as u16
}

impl Kern {
    /// The premise of the rule for equal first factors, when the rule is on: no instance with fewer first factors
    /// has a completion.  The search does not require it: it is a part of what the search looks for (`inp`), so
    /// every statement of a node holds without it, and `solve` gives its verdict under it.
    pub open spec fn prem(&self) -> bool {
        self.opt.gauge ==> short_free(self.tb.ts@, self.tb.xl as int, self.r as int)
    }

    /// **What the search looks for**: a decomposition that completes the assigned terms, in normal form when the
    /// rule for equal first factors is on, under the premise of that rule.
    pub open spec fn inp(&self, b2: Seq<u16>, c2: Seq<u16>) -> bool {
        &&& completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int)
        &&& is_decomp32(self.tb.ts@, self.a@, b2, c2, self.r as int)
        &&& (self.opt.gauge ==> normal_all(self.a@, b2, self.r as int))
        &&& self.prem()
        &&& (self.lift.on ==> {
            &&& !self.opt.gauge
            &&& self.r <= 31
            &&& self.lift.full@.len() == 108
            &&& small_lift(self.lift.full@, self.lift.v, self.lift.reps@, b2, c2, self.r as int)
        })
    }

    /// **The statement of a node**: nothing that the search looks for completes the assigned terms.
    pub open spec fn nc(&self) -> bool {
        forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] self.inp(b2, c2)
    }

    /// The rule for equal first factors for term l in this state.
    pub open spec fn grule(&self, l: int, b: u16) -> bool {
        gauge_rule(self.a@, self.assigned, self.bsel@, l, self.r as int, b)
    }

    /// **The rules of term l with the rule for equal first factors.**
    pub open spec fn grules(&self, l: int, b: u16, c: u16) -> bool {
        self.rules(l, b, c) && (self.opt.gauge ==> self.grule(l, b))
    }

    /// The pair of term l in what the search looks for obeys the rules.
    pub proof fn lemma_grules(&self, l: int, b2: Seq<u16>, c2: Seq<u16>)
        requires
            self.state_ok(),
            self.infs_ok_for(l),
            0 <= l < self.r,
            !abit(self.assigned, l),
            self.inp(b2, c2),
        ensures
            self.grules(l, b2[l], c2[l]),
            1 <= b2[l] < 4096,
            1 <= c2[l] < 4096,
    {
        self.lemma_rules(l, b2, c2);
        if self.opt.gauge {
            lemma_gauge_rule(self.a@, self.assigned, self.bsel@, l, self.r as int, b2, self.r as int);
        }
    }

    /// A term without a pair that obeys its rules: the node has nothing.
    pub proof fn lemma_gdead(&self, l: int)
        requires
            self.state_ok(),
            self.infs_ok_for(l),
            0 <= l < self.r,
            !abit(self.assigned, l),
            forall|b: u16, c: u16| 1 <= b < 4096 ==> !#[trigger] self.grules(l, b, c),
        ensures
            self.nc(),
    {
        assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] self.inp(b2, c2) by {
            if self.inp(b2, c2) {
                self.lemma_grules(l, b2, c2);
            }
        }
    }

    /// ccore's gauge_of: the bits that the second factor of term l must not have (the first value), and the places
    /// that its leading bit may take (the second value).
    #[verifier::loop_isolation(false)]
    pub fn gauge_of(&self, l: usize) -> (out: (u16, u16))
        requires
            self.state_ok(),
            l < self.r,
        ensures
            out.0 == gz_zero(self.a@, self.assigned, self.bsel@, l as int, self.r as int),
            out.0 < 4096,
            forall|h: int|
                0 <= h < 16 ==> #[trigger] bit(out.1, h) == (gz_lo(self.a@, self.assigned, self.bsel@, l as int, self.r as int) <= h
                    <= gz_hi(self.a@, self.assigned, self.bsel@, l as int, self.r as int, self.r as int) && !bit(
                    gz_forbid(self.a@, self.assigned, self.bsel@, l as int, self.r as int),
                    h,
                )),
    {
        let r = self.r;
        let v = self.a[l];
        let ghost a = self.a@;
        let ghost asg = self.assigned;
        let ghost bs = self.bsel@;
        let ghost p = samev(a, v);
        // the terms of the group before l, and all of them
        let mut below: i32 = 0;
        let mut tot: i32 = 0;
        let mut t: usize = 0;
        while t < r
            invariant
                t <= r,
                0 <= below <= tot <= t,
                tot == ccount(p, t as int),
                below == ccount(p, if t <= l { t as int } else { l as int }),
                t > l ==> tot >= below + 1,
            decreases r - t,
        {
            proof {
                assert(p(t as int) == (a[t as int] == v));
            }
            if self.a[t] == v {
                if t < l {
                    below = below + 1;
                }
                tot = tot + 1;
            }
            t = t + 1;
        }
        let above: i32 = tot - below - 1;
        let mut lo: i32 = below;
        let mut hi: i32 = 11 - above;
        let mut zero: u16 = 0;
        let mut forbid: u16 = 0;
        let mut pc: i32 = 0;
        let mut t: usize = 0;
        while t < r
            invariant
                t <= r,
                0 <= pc <= t,
                pc == ccount(p, t as int),
                below == ccount(p, l as int),
                tot == ccount(p, r as int),
                above == tot - below - 1,
                0 <= above <= 32,
                0 <= below <= 32,
                zero == gz_zero(a, asg, bs, l as int, t as int),
                forbid == gz_forbid(a, asg, bs, l as int, t as int),
                lo == gz_lo(a, asg, bs, l as int, t as int),
                hi == gz_hi(a, asg, bs, l as int, t as int, r as int),
                zero < 4096,
                forbid < 4096,
                0 <= lo <= 64,
                -64 <= hi <= 11,
            decreases r - t,
        {
            proof {
                assert(p(t as int) == (a[t as int] == v));
                lemma_ccount_mono(p, t as int, r as int);
                lemma_ccount_bound(p, r as int);
                let tt = t as u32;
                assert((asg >> tt) & 1u32 == 0u32 || (asg >> tt) & 1u32 == 1u32) by (bit_vector);
            }
            if self.a[t] == v {
                if t != l && (self.assigned >> (t as u32)) & 1 == 1 {
                    let bt = self.bsel[t];
                    proof {
                        assert(abit(asg, t as int));
                        assert(1 <= self.bsel[t as int] < 4096);
                    }
                    let h2 = hb_exec(bt);
                    if t < l {
                        let ghost z0 = zero;
                        proof {
                            assert(h2 < 12u16 && z0 < 4096u16 ==> (z0 | (1u16 << h2)) < 4096u16) by (bit_vector);
                        }
                        zero = zero | (1u16 << h2);
                        let w: i32 = (h2 as i32) + (below - pc);
                        if w > lo {
                            lo = w;
                        }
                    } else {
                        let ghost f0 = forbid;
                        proof {
                            assert(bt < 4096u16 && f0 < 4096u16 ==> (f0 | bt) < 4096u16) by (bit_vector);
                            lemma_ccount_mono(p, l as int, t as int);
                        }
                        forbid = forbid | bt;
                        let w: i32 = (h2 as i32) - (pc - below);
                        if w < hi {
                            hi = w;
                        }
                    }
                }
                pc = pc + 1;
            }
            t = t + 1;
        }
        if lo > hi {
            proof {
                assert forall|h: int| 0 <= h < 16 implies !#[trigger] bit(0u16, h) by {
                    lemma_bit_xor(0u16, 0u16, h);
                }
            }
            return (zero, 0);
        }
        let lo16 = lo as u16;
        let hi16 = hi as u16;
        proof {
            assert(hi16 <= 11u16 ==> (1u16 << add(hi16, 1u16)) >= 1u16) by (bit_vector);
            assert(lo16 <= 11u16 ==> (1u16 << lo16) >= 1u16) by (bit_vector);
        }
        let m_hi: u16 = (1u16 << (hi16 + 1)) - 1;
        let m_lo: u16 = (1u16 << lo16) - 1;
        let allowed: u16 = (m_hi & !m_lo) & !forbid;
        proof {
            assert forall|h: int| 0 <= h < 16 implies #[trigger] bit(allowed, h) == (lo <= h <= hi && !bit(forbid, h)) by {
                let hh = h as u16;
                assert(lo16 <= hi16 && hi16 <= 11u16 && hh < 16u16 ==> (((((sub(1u16 << add(hi16, 1u16), 1u16) & !sub(
                    1u16 << lo16,
                    1u16,
                )) & !forbid) >> hh) & 1u16 == 1u16) == (lo16 <= hh && hh <= hi16 && !((forbid >> hh) & 1u16 == 1u16))))
                    by (bit_vector);
            }
        }
        (zero, allowed)
    }
}

} // verus!
