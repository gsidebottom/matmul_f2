//! The kernel (full ckern, stage 4), part C: the search (ckern's dfs without the symmetry and without the order of
//! equal first factors) and its completeness: when it ends neither found nor aborted, no completion of the
//! assigned terms is a decomposition of the target.

use vstd::prelude::*;
use crate::kern::*;
use crate::cands::*;
use crate::order::*;
#[cfg(verus_keep_ghost)]
use crate::search::lemma_add_outer_twice;
#[cfg(verus_keep_ghost)]
use crate::resid::among;
#[cfg(verus_keep_ghost)]
use crate::tensor::dot;
#[cfg(verus_keep_ghost)]
use crate::tensor::tx;
#[cfg(verus_keep_ghost)]
use crate::sym::*;
#[cfg(verus_keep_ghost)]
use crate::bits::mbit;
#[cfg(verus_keep_ghost)]
use crate::linalg::comb;
#[cfg(verus_keep_ghost)]
use crate::kterm::*;

verus! {

/// The unassigned terms.
pub open spec fn free(asg: u32) -> spec_fn(int) -> bool {
    |t: int| !abit(asg, t)
}

/// The number of unassigned terms below r.
pub open spec fn nfree(asg: u32, r: int) -> nat {
    ccount(free(asg), r)
}

/// Assigning the unassigned term l lowers the number of unassigned terms below n by one when l < n.
pub proof fn lemma_nfree_assign(asg: u32, l: int, n: int)
    requires
        0 <= l < 32,
        0 <= n <= 32,
        !abit(asg, l),
    ensures
        nfree(asg | (1u32 << (l as u32)), n) + (if l < n { 1nat } else { 0nat }) == nfree(asg, n),
    decreases n,
{
    if n > 0 {
        lemma_nfree_assign(asg, l, n - 1);
        let tl = l as u32;
        let tt = (n - 1) as u32;
        assert(tl < 32 && tt < 32 ==> (((asg | (1u32 << tl)) >> tt) & 1u32 == 1u32) == ((((asg >> tt) & 1u32) == 1u32)
            || tt == tl)) by (bit_vector);
    }
}

/// The set of the terms below r (ckern's full).
pub open spec fn full_mask(r: int) -> u32 {
    if r == 32 {
        0xffff_ffffu32
    } else {
        sub(1u32 << (r as u32), 1u32)
    }
}

/// Two words that agree on the bits from k up agree shifted right by k.
proof fn lemma_u32_ext(x: u32, y: u32, k: u32)
    requires
        k <= 31,
        forall|t: u32| k <= t < 32 ==> #[trigger] ((x >> t) & 1u32) == ((y >> t) & 1u32),
    ensures
        (x >> k) == (y >> k),
    decreases 31 - k,
{
    if k == 31 {
        assert(((x >> 31u32) & 1u32) == ((y >> 31u32) & 1u32));
        assert(((x >> 31u32) & 1u32) == ((y >> 31u32) & 1u32) ==> (x >> 31u32) == (y >> 31u32)) by (bit_vector);
    } else {
        lemma_u32_ext(x, y, (k + 1) as u32);
        let k1 = (k + 1) as u32;
        assert(((x >> k) & 1u32) == ((y >> k) & 1u32));
        assert(k < 31 && k1 == k + 1 && (x >> k1) == (y >> k1) && ((x >> k) & 1u32) == ((y >> k) & 1u32) ==> (x >> k)
            == (y >> k)) by (bit_vector);
    }
}

/// The bits of full_mask(r) are the terms below r, and a set with the same bits is full_mask(r).
pub proof fn lemma_full(asg: u32, r: int)
    requires
        0 <= r <= 32,
    ensures
        forall|t: int| 0 <= t < r ==> #[trigger] abit(full_mask(r), t),
        forall|t: int| r <= t < 32 ==> !#[trigger] abit(full_mask(r), t),
        (forall|t: int| 0 <= t < r ==> #[trigger] abit(asg, t)) && (forall|t: int| r <= t < 32 ==> !#[trigger] abit(asg, t))
            ==> asg == full_mask(r),
{
    let f = full_mask(r);
    assert forall|t: int| 0 <= t < 32 implies #[trigger] abit(f, t) == (t < r) by {
        let tt = t as u32;
        if r == 32 {
            assert(tt < 32 ==> ((0xffff_ffffu32 >> tt) & 1u32 == 1u32)) by (bit_vector);
        } else {
            let rr = r as u32;
            assert(rr < 32 && tt < 32 ==> (((sub(1u32 << rr, 1u32) >> tt) & 1u32 == 1u32) == (tt < rr))) by (bit_vector);
        }
    }
    if (forall|t: int| 0 <= t < r ==> #[trigger] abit(asg, t)) && (forall|t: int| r <= t < 32 ==> !#[trigger] abit(asg, t)) {
        assert forall|t: u32| 0 <= t < 32 implies #[trigger] ((asg >> t) & 1u32) == ((f >> t) & 1u32) by {
            assert(abit(asg, t as int) == abit(f, t as int));
            assert(((asg >> t) & 1u32 == 1u32) == ((f >> t) & 1u32 == 1u32) ==> ((asg >> t) & 1u32) == ((f >> t) & 1u32))
                by (bit_vector);
        }
        lemma_u32_ext(asg, f, 0);
        assert((asg >> 0u32) == asg && (f >> 0u32) == f) by (bit_vector);
    }
}

/// Two terms that satisfy p below n make the count at least 2.
proof fn lemma_ccount_two(p: spec_fn(int) -> bool, i: int, j: int, n: int)
    requires
        0 <= i < n,
        0 <= j < n,
        i != j,
        p(i),
        p(j),
    ensures
        ccount(p, n) >= 2,
    decreases n,
{
    if n - 1 == i || n - 1 == j {
        let k = if n - 1 == i { j } else { i };
        lemma_ccount_one(p, k, n - 1);
    } else {
        lemma_ccount_two(p, i, j, n - 1);
    }
}

proof fn lemma_ccount_one(p: spec_fn(int) -> bool, i: int, n: int)
    requires
        0 <= i < n,
        p(i),
    ensures
        ccount(p, n) >= 1,
    decreases n,
{
    if n - 1 != i {
        lemma_ccount_one(p, i, n - 1);
    }
}

/// When the count is n, every t below n satisfies p.
proof fn lemma_ccount_all(p: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
        ccount(p, n) == n,
    ensures
        forall|t: int| 0 <= t < n ==> #[trigger] p(t),
    decreases n,
{
    if n > 0 {
        lemma_ccount_bound(p, n - 1);
        lemma_ccount_all(p, n - 1);
    }
}

impl Kern {
    /// Term l has a first factor no other term has.
    pub open spec fn unique(&self, l: int) -> bool {
        forall|t: int| 0 <= t < self.r && t != l ==> self.a@[t] != self.a@[l]
    }

    /// No term is assigned.
    pub open spec fn at_root(&self) -> bool {
        forall|t: int| 0 <= t < self.r ==> !#[trigger] abit(self.assigned, t)
    }

    /// No sorted completion with b_l in orbit_min is a decomposition.
    pub open spec fn no_sorted_completion_om(&self, l: int) -> bool {
        forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) && sorted(
                self.a@,
                b2,
                c2,
                self.r as int,
            ) && mbit(self.tg.orbit_min, b2[l] as int) ==> !is_decomp32(self.tg.ts@, self.a@, b2, c2, self.r as int)
    }

    /// A group of one term: its first factor is unique.
    pub proof fn lemma_unique(&self, l: int)
        requires
            self.state_ok(),
            0 <= l < self.r,
            self.gsz[self.grp[l] as int] == 1,
        ensures
            self.unique(l),
    {
        assert(grp_ok(self.a@, self.grp@, l));
        assert forall|t: int| 0 <= t < self.r && t != l implies self.a@[t] != self.a@[l] by {
            if self.a@[t] == self.a@[l] {
                assert(grp_ok(self.a@, self.grp@, t));
                if self.grp[t] < self.grp[l] {
                    assert(self.a@[self.grp[t] as int] == self.a@[l]);
                } else if self.grp[l] < self.grp[t] {
                    assert(self.a@[self.grp[l] as int] == self.a@[t]);
                }
                let g = self.grp[l] as int;
                assert(self.gsz[g] as int == ccount(grpf(self.grp@, g), self.r as int));
                lemma_ccount_two(grpf(self.grp@, g), t, l, self.r as int);
            }
        }
    }

    /// At depth 0 no term is assigned.
    pub proof fn lemma_at_root(&self)
        requires
            self.r <= 32,
            nfree(self.assigned, self.r as int) == self.r,
        ensures
            self.at_root(),
    {
        lemma_ccount_all(free(self.assigned), self.r as int);
        assert forall|t: int| 0 <= t < self.r implies !#[trigger] abit(self.assigned, t) by {
            assert(free(self.assigned)(t));
        }
    }

    /// The symmetry at the root: a term with a first factor of its own may take its b in orbit_min.  For a sorted
    /// decomposition, the symmetry that takes b_l into orbit_min gives a decomposition (lemma_sym_transform), and
    /// sorting it (lemma_sort) keeps the pair of term l.
    pub proof fn lemma_wlog(&self, l: int)
        requires
            self.state_ok(),
            self.tg.sym,
            self.at_root(),
            0 <= l < self.r,
            self.unique(l),
            self.no_sorted_completion_om(l),
        ensures
            self.no_sorted_completion(),
    {
        let r = self.r as int;
        let ts = self.tg.ts@;
        let a = self.a@;
        let om = self.tg.orbit_min;
        assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, r) && sorted(a, b2, c2, r) implies !is_decomp32(
            ts,
            a,
            b2,
            c2,
            r,
        ) by {
            if is_decomp32(ts, a, b2, c2, r) {
                assert(1 <= b2[l] < 512);
                assert(sym_ok(ts, om));
                assert(has_wit(ts, om, b2[l] as int));
                let (bs, cs) = choose|bs: Seq<u16>, cs: Seq<u16>| #[trigger] sym_pair(ts, bs, cs) && mbit(
                    om,
                    comb(bs, (b2[l] as int) as u16, 9) as int,
                );
                lemma_sym_transform(ts, a, b2, c2, r, bs, cs);
                assert forall|t: int| 0 <= t < b2.len() implies 1 <= #[trigger] b2[t] < 512 by {
                }
                assert forall|t: int| 0 <= t < c2.len() implies 1 <= #[trigger] c2[t] < 512 by {
                }
                lemma_act_range(bs, b2);
                lemma_act_range(cs, c2);
                let b3 = act(bs, b2);
                let c3 = act(cs, c2);
                assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] b3[t] < 512 && 1 <= c3[t] < 512 by {
                }
                let (b4, c4) = lemma_sort(ts, a, b3, c3, r);
                assert(b4[l] == b3[l]);
                assert(b3[l] == comb(bs, b2[l], 9));
                assert forall|t: int| 0 <= t < r && abit(self.assigned, t) implies #[trigger] b4[t] == self.bsel@[t] by {
                }
                assert forall|t: int| 0 <= t < r && abit(self.assigned, t) implies #[trigger] c4[t] == self.csel@[t] by {
                }
                assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] c4[t] < 512 by {
                    assert(1 <= b4[t] < 512 && 1 <= c4[t] < 512);
                }
                assert(completes32(self.bsel@, self.csel@, self.assigned, b4, c4, r));
            }
        }
    }

    /// A zero count (with sym only for a unique term at the root with the symmetry) leaves no sorted completion.
    pub proof fn lemma_nc_sorted(&self, l: int, sym: bool)
        requires
            self.state_ok(),
            0 <= l < self.r,
            self.no_completion_if(l, sym),
            sym ==> self.tg.sym && self.at_root() && self.unique(l),
        ensures
            self.no_sorted_completion(),
    {
        if sym {
            assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) && sorted(
                    self.a@,
                    b2,
                    c2,
                    self.r as int,
                ) && mbit(self.tg.orbit_min, b2[l] as int) implies !is_decomp32(self.tg.ts@, self.a@, b2, c2, self.r as int)
                by {
            }
            self.lemma_wlog(l);
        } else {
            assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) && sorted(
                    self.a@,
                    b2,
                    c2,
                    self.r as int,
                ) implies !is_decomp32(self.tg.ts@, self.a@, b2, c2, self.r as int) by {
            }
        }
    }
}

impl Kern {
    /// No completion of the assigned terms that is sorted (order.rs) is a decomposition of the target.
    pub open spec fn no_sorted_completion(&self) -> bool {
        forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) && sorted(
                self.a@,
                b2,
                c2,
                self.r as int,
            ) ==> !is_decomp32(self.tg.ts@, self.a@, b2, c2, self.r as int)
    }

    /// ckern's order test: the pair (b, c) for term l would put the pairs of terms with its first factor out of order
    /// against an assigned term, so no sorted completion has it.
    fn out_of_order(&self, l: usize, b: u16, c: u16) -> (bad: bool)
        requires
            self.state_ok(),
            l < self.r,
            b < 512,
            c < 512,
        ensures
            bad ==> forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) && b2[l as int] == b
                    && c2[l as int] == c ==> !sorted(self.a@, b2, c2, self.r as int),
    {
        let key = 512 * b as u32 + c as u32;
        let r = self.r;
        let mut bad = false;
        let mut l2: usize = 0;
        while l2 < r && !bad
            invariant
                r == self.r,
                l < r,
                self.state_ok(),
                key == 512 * b + c,
                bad ==> forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                    completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) && b2[l as int] == b
                        && c2[l as int] == c ==> !sorted(self.a@, b2, c2, self.r as int),
            decreases r - l2,
        {
            if l2 != l && self.grp[l2] == self.grp[l] && (self.assigned >> (l2 as u32)) & 1 == 1 {
                proof {
                    assert(abit(self.assigned, l2 as int));
                    assert(1 <= self.bsel[l2 as int] < 512 && 1 <= self.csel[l2 as int] < 512);
                }
                let k2 = 512 * self.bsel[l2] as u32 + self.csel[l2] as u32;
                if (l2 < l && key < k2) || (l2 > l && key > k2) {
                    proof {
                        assert(grp_ok(self.a@, self.grp@, l as int));
                        assert(grp_ok(self.a@, self.grp@, l2 as int));
                        assert(self.a@[l2 as int] == self.a@[l as int]);
                        assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) && b2[l as int]
                                == b && c2[l as int] == c implies !sorted(self.a@, b2, c2, self.r as int) by {
                            assert(b2[l2 as int] == self.bsel@[l2 as int] && c2[l2 as int] == self.csel@[l2 as int]);
                            assert(crate::order::key(b2, c2, l2 as int) == k2 as int);
                            assert(crate::order::key(b2, c2, l as int) == key as int);
                            if l2 < l {
                                assert(!(crate::order::key(b2, c2, l2 as int) <= crate::order::key(b2, c2, l as int)));
                            } else {
                                assert(!(crate::order::key(b2, c2, l as int) <= crate::order::key(b2, c2, l2 as int)));
                            }
                        }
                    }
                    bad = true;
                }
            }
            l2 = l2 + 1;
        }
        bad
    }

    /// The fields that state_ok reads.
    pub open spec fn same_data(&self, other: &Kern) -> bool {
        &&& self.tg == other.tg
        &&& self.r == other.r
        &&& self.a@ == other.a@
        &&& self.res@ == other.res@
        &&& self.rest@ == other.rest@
        &&& self.u@ == other.u@
        &&& self.assigned == other.assigned
        &&& self.bsel@ == other.bsel@
        &&& self.csel@ == other.csel@
        &&& self.grp@ == other.grp@
        &&& self.gsz@ == other.gsz@
        &&& self.killer.len() == other.killer.len()
    }

    /// state_ok reads only those fields.
    pub proof fn lemma_same_data(&self, other: &Kern)
        requires
            self.state_ok(),
            self.same_data(other),
        ensures
            other.state_ok(),
    {
        assert forall|x: int| 1 <= x < other.tg.xl implies #[trigger] other.x_ok(x) by {
            assert(self.x_ok(x));
        }
    }

    /// What the search keeps: the tables, the terms, the assigned set and the pairs of the assigned terms.
    pub open spec fn frame(&self, other: &Kern) -> bool {
        &&& self.tg == other.tg
        &&& self.r == other.r
        &&& self.a@ == other.a@
        &&& self.grp@ == other.grp@
        &&& self.killer.len() == other.killer.len()
        &&& self.maxnodes == other.maxnodes
        &&& self.fast_dead == other.fast_dead
        &&& self.assigned == other.assigned
        &&& self.bsel.len() == other.bsel.len()
        &&& self.csel.len() == other.csel.len()
        &&& forall|t: int| 0 <= t < self.r && #[trigger] abit(self.assigned, t) ==> self.bsel[t] == other.bsel[t]
            && self.csel[t] == other.csel[t]
    }

    /// The residuals (as rows), the levels, the depth, the snapshots and the first levels of prev are back.
    pub open spec fn restored(&self, other: &Kern) -> bool {
        &&& self.res.len() == other.res.len()
        &&& self.rest.len() == other.rest.len()
        &&& forall|x: int| 0 <= x < self.res.len() ==> #[trigger] self.res[x]@ == other.res[x]@
        &&& forall|x: int| 0 <= x < self.rest.len() ==> #[trigger] self.rest[x]@ == other.rest[x]@
        &&& self.lvl@ == other.lvl@
        &&& self.dep@ == other.dep@
        &&& self.hres@ == other.hres@
        &&& self.hrest@ == other.hrest@
        &&& self.prev.len() == other.prev.len()
        &&& forall|j: int| 0 <= j < (other.dep@ + 1) * other.tg.xl ==> #[trigger] self.prev[j] == other.prev[j]
    }
    /// The scheme found: the first factors with sol_b and sol_c give T(X) for every functional X of the target.
    pub open spec fn sol_valid(&self) -> bool {
        decomp_on(self.tg.ts@, self.a@, self.sol_b@, self.sol_c@, self.r as int, self.tg.xl as int)
    }

    /// When every term is assigned and every residual is zero, the assigned pairs give T(X) for every functional X.
    proof fn lemma_leaf_found(&self)
        requires
            self.state_ok(),
            forall|t: int| 0 <= t < self.r ==> #[trigger] abit(self.assigned, t),
            forall|x2: int, y2: int| 1 <= x2 < self.tg.xl && 0 <= y2 < 9 ==> #[trigger] self.res[x2]@[y2] == 0u16,
        ensures
            decomp_on(self.tg.ts@, self.a@, self.bsel@, self.csel@, self.r as int, self.tg.xl as int),
    {
        let r = self.r as int;
        assert forall|xx: u16, y: int| 1 <= xx < self.tg.xl && 0 <= y < 9 implies #[trigger] tx(self.tg.ts@, xx, y) == tsum(
            fterm(self.a@, self.bsel@, self.csel@, xx, y),
            0,
            r,
        ) by {
            assert(self.x_ok(xx as int));
            assert(self.res[xx as int]@[y] == 0u16);
            let f = aterm(self.a@, self.bsel@, self.csel@, self.assigned, true, xx, y);
            let g = fterm(self.a@, self.bsel@, self.csel@, xx, y);
            assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == g(t) by {
                assert(abit(self.assigned, t));
            }
            lemma_tsum_agree(f, g, 0, r);
            let p = tx(self.tg.ts@, xx, y);
            let q = tsum(f, 0, r);
            assert(self.res[xx as int]@[y] == p ^ q);
            assert(p ^ q == 0u16 ==> p == q) by (bit_vector);
        }
        assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] self.bsel@[t] < 512 && 1 <= self.csel@[t] < 512 by {
            assert(abit(self.assigned, t));
        }
    }

    /// When every term is assigned, a nonzero residual leaves no decomposition.
    proof fn lemma_leaf(&self, x: int, y: int)
        requires
            self.state_ok(),
            forall|t: int| 0 <= t < self.r ==> #[trigger] abit(self.assigned, t),
            1 <= x < self.tg.xl,
            0 <= y < 9,
            self.res[x][y] != 0,
        ensures
            self.no_completion(),
    {
        let r = self.r as int;
        assert(self.x_ok(x));
        assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, r) implies !is_decomp32(self.tg.ts@, self.a@, b2, c2, r) by {
            if is_decomp32(self.tg.ts@, self.a@, b2, c2, r) {
                lemma_resid32_rest(self.tg.ts@, self.a@, self.bsel@, self.csel@, self.assigned, b2, c2, r, x as u16, y);
                let f = aterm(self.a@, b2, c2, self.assigned, false, x as u16, y);
                assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == 0u16 by {
                    assert(abit(self.assigned, t));
                }
                lemma_tsum_zero(f, 0, r);
                assert(self.res[x]@[y] == resid32(self.tg.ts@, self.a@, self.bsel@, self.csel@, self.assigned, x as u16, y, r));
            }
        }
    }

    /// Is some term alone in its group (ckern's (0..r).any(|l| gsz[grp[l]] == 1))?
    fn any_unique(&self) -> (any: bool)
        requires
            self.state_ok(),
    {
        let r = self.r;
        let mut any = false;
        for l in 0..r
            invariant
                r == self.r,
                self.state_ok(),
        {
            proof {
                assert(grp_ok(self.a@, self.grp@, l as int));
            }
            if self.gsz[self.grp[l] as usize] == 1 {
                any = true;
            }
        }
        any
    }

    /// ckern's dead test (fast_dead): a term with no candidate kills the node.  It starts with the term that killed
    /// the last node of this depth; at the root with the symmetry it tests the terms alone in their group, with b in
    /// orbit_min.  Change: a function of its own.
    #[verifier::loop_isolation(false)]
    fn dead_scan(&mut self, depth: usize, sym_scan: bool) -> (dead: bool)
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            depth < 33,
            sym_scan ==> old(self).tg.sym && old(self).at_root(),
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).same_core(old(self)),
            final(self).found == old(self).found,
            final(self).sol_b@ == old(self).sol_b@,
            final(self).sol_c@ == old(self).sol_c@,
            final(self).aborted == old(self).aborted,
            final(self).nodes == old(self).nodes,
            final(self).maxnodes == old(self).maxnodes,
            final(self).fast_dead == old(self).fast_dead,
            dead ==> old(self).no_sorted_completion(),
    {
        let ghost s0 = *self;
        let r = self.r;
        let k = self.killer[depth] as usize;
        if !sym_scan && k < r && (self.assigned >> (k as u32)) & 1 == 0 {
            proof {
                let a = self.assigned;
                let kk = k as u32;
                assert(((a >> kk) & 1u32 == 0u32) ==> !((a >> kk) & 1u32 == 1u32)) by (bit_vector);
            }
            if self.count(k, 0, false) == 0 {
                proof {
                    self.lemma_nc_sorted(k as int, false);
                }
                return true;
            }
        }
        let mut seen: u32 = 0;
        let mut l: usize = 0;
        while l < r
            invariant
                l <= r,
                r == self.r,
                self.state_ok(),
                self.cache_ok(),
                self.same_but_cache(&s0),
                sym_scan ==> self.tg.sym && self.at_root(),
                depth < 33,
            decreases r - l,
        {
            if (self.assigned >> (l as u32)) & 1 == 0 {
                proof {
                    let a = self.assigned;
                    let ll = l as u32;
                    assert(((a >> ll) & 1u32 == 0u32) ==> !((a >> ll) & 1u32 == 1u32)) by (bit_vector);
                    assert(grp_ok(self.a@, self.grp@, l as int));
                }
                let g = self.grp[l];
                let mut test = false;
                if sym_scan {
                    test = self.gsz[g as usize] == 1;
                } else if (seen >> (g as u32)) & 1 == 0 && l != k {
                    seen = seen | (1u32 << (g as u32));
                    test = true;
                }
                if test {
                    proof {
                        if sym_scan {
                            self.lemma_unique(l as int);
                        }
                    }
                    if self.count(l, 0, sym_scan) == 0 {
                        proof {
                            self.lemma_nc_sorted(l as int, sym_scan);
                        }
                        let ghost s1 = *self;
                        self.killer.set(depth, l as u8);
                        proof {
                            s1.lemma_same_data(self);
                            s1.lemma_cache_same(self);
                        }
                        return true;
                    }
                }
            }
            l = l + 1;
        }
        false
    }
    /// ckern's choice of term: the first term with the fewest candidates (a later term with the same first factor has
    /// the same count); at the root with the symmetry, among the terms alone in their group, with b in orbit_min.
    /// Change: a function of its own.
    #[verifier::loop_isolation(false)]
    #[verifier::allow_complex_invariants]
    fn choose_term(&mut self, sym_scan: bool) -> (out: (usize, u64, bool))
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            sym_scan ==> old(self).tg.sym && old(self).at_root(),
            exists|t: int| 0 <= t < old(self).r && !abit(old(self).assigned, t),
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).same_but_cache(old(self)),
            out.0 < old(self).r,
            !abit(old(self).assigned, out.0 as int),
            out.1 == 0 ==> old(self).no_sorted_completion(),
            out.2 ==> sym_scan && old(self).unique(out.0 as int),
    {
        let ghost s0 = *self;
        let r = self.r;
        let mut best: usize = usize::MAX;
        let mut bc: u64 = u64::MAX;
        let mut sym_now = false;
        if sym_scan {
            let mut l: usize = 0;
            while l < r
                invariant
                    l <= r,
                    r == self.r,
                    self.state_ok(),
                    self.cache_ok(),
                    self.same_but_cache(&s0),
                    s0.tg.sym && s0.at_root(),
                    !sym_now ==> best == usize::MAX && bc == u64::MAX,
                    sym_now ==> best < r && s0.unique(best as int) && (bc == 0 ==> s0.no_sorted_completion()),
                decreases r - l,
            {
                proof {
                    assert(grp_ok(self.a@, self.grp@, l as int));
                }
                if self.gsz[self.grp[l] as usize] == 1 {
                    proof {
                        self.lemma_unique(l as int);
                        assert(!abit(self.assigned, l as int));
                    }
                    let c = self.count(l, bc, true);
                    if c < bc {
                        bc = c;
                        best = l;
                        sym_now = true;
                        proof {
                            if c == 0 {
                                self.lemma_nc_sorted(l as int, true);
                            }
                        }
                        if c == 0 {
                            break;
                        }
                    }
                }
                l = l + 1;
            }
        }
        if !sym_now {
            bc = u64::MAX;
            best = usize::MAX;
            let mut seen: u32 = 0;
            let mut l: usize = 0;
            while l < r
                invariant
                    l <= r,
                    r == self.r,
                    self.state_ok(),
                    self.cache_ok(),
                    self.same_but_cache(&s0),
                    !sym_now,
                    best == usize::MAX ==> (seen == 0 && bc == u64::MAX && forall|t: int| 0 <= t < l ==> #[trigger] abit(
                        s0.assigned,
                        t,
                    )),
                    best != usize::MAX ==> (best < r && !abit(s0.assigned, best as int) && (bc == 0
                        ==> s0.no_sorted_completion())),
                ensures
                    best == usize::MAX ==> forall|t: int| 0 <= t < r ==> #[trigger] abit(s0.assigned, t),
                decreases r - l,
            {
                if (self.assigned >> (l as u32)) & 1 == 0 {
                    proof {
                        let a = self.assigned;
                        let ll = l as u32;
                        assert(((a >> ll) & 1u32 == 0u32) ==> !((a >> ll) & 1u32 == 1u32)) by (bit_vector);
                    }
                    let g = self.grp[l] as u32;
                    if (seen >> g) & 1 == 0 {
                        seen = seen | (1u32 << g);
                        let c = self.count(l, bc, false);
                        if c < bc {
                            bc = c;
                            best = l;
                            proof {
                                if c == 0 {
                                    self.lemma_nc_sorted(l as int, false);
                                }
                            }
                            if c == 0 {
                                break;
                            }
                        }
                    } else {
                        proof {
                            if best == usize::MAX {
                                assert(seen == 0);
                                assert((0u32 >> g) & 1u32 == 0u32) by (bit_vector);
                            }
                        }
                    }
                } else {
                    proof {
                        let a = self.assigned;
                        let ll = l as u32;
                        assert(!((a >> ll) & 1u32 == 0u32) ==> ((a >> ll) & 1u32 == 1u32)) by (bit_vector);
                    }
                }
                l = l + 1;
            }
            proof {
                if best == usize::MAX {
                    let t = choose|t: int| 0 <= t < s0.r && !abit(s0.assigned, t);
                    assert(abit(s0.assigned, t));
                }
            }
        }
        proof {
            if sym_now {
                assert(!abit(s0.assigned, best as int));
            }
        }
        (best, bc, sym_now)
    }

    /// One candidate pair (b, c) of term l: ckern's apply, the search below, unapply; with the level bookkeeping of
    /// the caches (enter, leave).  Change: a function of its own.
    #[verifier::loop_isolation(false)]
    fn branch(&mut self, l: usize, b: u16, c: u16, depth: usize)
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            old(self).dep@ == depth,
            depth + nfree(old(self).assigned, old(self).r as int) == old(self).r,
            l < old(self).r,
            !abit(old(self).assigned, l as int),
            1 <= b < 512,
            1 <= c < 512,
            old(self).found ==> old(self).sol_valid(),
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).frame(old(self)),
            final(self).restored(old(self)),
            final(self).found ==> final(self).sol_valid(),
            !final(self).found && !final(self).aborted ==> forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                completes32(old(self).bsel@, old(self).csel@, old(self).assigned, b2, c2, old(self).r as int) && sorted(
                    old(self).a@,
                    b2,
                    c2,
                    old(self).r as int,
                ) && is_decomp32(old(self).tg.ts@, old(self).a@, b2, c2, old(self).r as int) ==> (b2[l as int], c2[l as int])
                    != (b, c),
        decreases 2 * (old(self).r - depth),
    {
        let ghost pre = *self;
        let r = self.r;
        let xl = self.tg.xl;
        let ghost asg0 = self.assigned;
        let tl = l as u32;
        proof {
            lemma_nfree_assign(asg0, l as int, r as int);
        }
        let child = depth + 1;
        self.apply(l, b, c);
        let ghost s_app = *self;
        let ghost xs = pre.tg.xs_of[pre.a[l as int] as int]@;
        proof {
            pre.lemma_entries_same(self, pre.dep@);
            assert forall|x: int| 1 <= x < xl implies among(xs, xs.len() as int, x) == pre.touched(l as int, x) by {
                let v = pre.a[l as int] as int;
                assert(1 <= v < xl);
                assert(pre.a@[l as int] == v as u16);
                if among(xs, xs.len() as int, x) {
                    let j = choose|j: int| 0 <= j < xs.len() && xs[j] as int == x;
                    assert(dot(v as u16, pre.tg.xs_of[v][j]));
                }
                if pre.touched(l as int, x) {
                    assert(dot(v as u16, x as u16));
                }
            }
            assert forall|x: int| 1 <= x < xl && !self.touched(l as int, x) implies #[trigger] self.res[x]@ == self.hres@[self.lvl[
                x] as int][x]@ && self.rest[x]@ == self.hrest@[self.lvl[x] as int][x]@ by {
                assert(pre.res[x]@ == pre.hres@[pre.lvl[x] as int][x]@);
                assert(pre.rest[x]@ == pre.hrest@[pre.lvl[x] as int][x]@);
            }
            assert forall|x: int| 1 <= x < xl implies #[trigger] self.lvl[x] < child by {
                assert(pre.lvl[x] <= pre.dep@);
            }
        }
        self.enter(l, child);
        proof {
            s_app.lemma_same_data(self);
        }
        let ghost mid = *self;
        self.dfs(child);
        proof {
            assert(tl < 32 ==> (((asg0 | (1u32 << tl)) >> tl) & 1u32 == 1u32)) by (bit_vector);
            assert(abit(self.assigned, l as int));
        }
        let ghost s_dfs = *self;
        self.unapply(l, b, c);
        let ghost s_un = *self;
        proof {
            s_dfs.lemma_entries_same(self, s_dfs.dep@);
            assert forall|x: int| 1 <= x < xl && self.touched(l as int, x) implies #[trigger] self.prev[child * xl + x] < child
                && self.res[x]@ == self.hres@[self.prev[child * xl + x] as int][x]@ && self.rest[x]@ == self.hrest@[self.prev[
                child * xl + x] as int][x]@ by {
                crate::kload::lemma_slot_div(child as int, x, xl as int, 33);
                assert(child * xl + x < (child + 1) * xl) by (nonlinear_arith)
                    requires
                        x < xl,
                ;
                assert(self.prev[child * xl + x] == mid.prev[child * xl + x]);
                assert(pre.touched(l as int, x));
                assert(mid.prev[child * xl + x] == pre.lvl[x]);
                assert(among(xs, xs.len() as int, x));
                lemma_add_outer_twice(pre.res[x]@, b, c);
                lemma_add_outer_twice(pre.rest[x]@, c, b);
                assert(self.res[x]@ =~= pre.res[x]@);
                assert(self.rest[x]@ =~= pre.rest[x]@);
                assert(pre.res[x]@ == pre.hres@[pre.lvl[x] as int][x]@);
                assert(pre.rest[x]@ == pre.hrest@[pre.lvl[x] as int][x]@);
                assert(pre.lvl[x] <= pre.dep@);
            }
            assert forall|x: int| 1 <= x < xl && !self.touched(l as int, x) implies #[trigger] self.lvl[x] < child
                && self.res[x]@ == self.hres@[self.lvl[x] as int][x]@ && self.rest[x]@ == self.hrest@[self.lvl[x] as int][x]@ by {
                assert(!pre.touched(l as int, x));
                assert(!among(xs, xs.len() as int, x));
                assert(self.lvl[x] == mid.lvl[x] && mid.lvl[x] == pre.lvl[x]);
                assert(pre.res[x]@ == pre.hres@[pre.lvl[x] as int][x]@);
                assert(pre.rest[x]@ == pre.hrest@[pre.lvl[x] as int][x]@);
                assert(pre.lvl[x] <= pre.dep@);
            }
        }
        self.leave(l, child);
        proof {
            s_un.lemma_same_data(self);
            assert(tl < 32 && !(((asg0 >> tl) & 1u32) == 1u32) ==> ((asg0 | (1u32 << tl)) & !(1u32 << tl)) == asg0)
                by (bit_vector);
            assert(self.assigned == asg0);
            // the frame
            assert forall|t: int| 0 <= t < self.r && #[trigger] abit(self.assigned, t) implies self.bsel[t] == pre.bsel[t]
                && self.csel[t] == pre.csel[t] by {
                let tt = t as u32;
                assert(tt < 32 && tl < 32 && (((asg0 >> tt) & 1u32) == 1u32) && !(((asg0 >> tl) & 1u32) == 1u32)
                    ==> ((((asg0 | (1u32 << tl)) >> tt) & 1u32) == 1u32) && tt != tl) by (bit_vector);
                assert(abit(mid.assigned, t));
            }
            // restored
            assert forall|x: int| 0 <= x < self.res.len() implies #[trigger] self.res[x]@ == pre.res[x]@ by {
                lemma_add_outer_twice(pre.res[x]@, b, c);
            }
            assert forall|x: int| 0 <= x < self.rest.len() implies #[trigger] self.rest[x]@ == pre.rest[x]@ by {
                lemma_add_outer_twice(pre.rest[x]@, c, b);
            }
            assert(self.lvl@ =~= pre.lvl@) by {
                assert forall|x: int| 0 <= x < pre.lvl.len() implies self.lvl@[x] == pre.lvl@[x] by {
                    if pre.touched(l as int, x) {
                        crate::kload::lemma_slot_div(child as int, x, xl as int, 33);
                        assert(child * xl + x < (child + 1) * xl) by (nonlinear_arith)
                            requires
                                x < xl,
                        ;
                    }
                }
            }
            assert(self.hres@ =~= pre.hres@);
            assert(self.hrest@ =~= pre.hrest@);
            assert(child * xl <= (child + 1) * xl && (child + 1) * xl <= 33 * xl) by (nonlinear_arith)
                requires
                    child <= 32,
            ;
            assert forall|j: int| 0 <= j < (pre.dep@ + 1) * pre.tg.xl implies #[trigger] self.prev[j] == pre.prev[j] by {
                assert((pre.dep@ + 1) * xl == child * xl);
                assert(s_app.prev[j] == pre.prev[j]);
                assert(mid.prev[j] == s_app.prev[j]);
                assert(s_dfs.prev[j] == mid.prev[j]);
                assert(s_un.prev[j] == s_dfs.prev[j]);
            }
            // the pair (b, c) at l: the child search covers it
            if !self.found && !self.aborted {
                assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                    completes32(pre.bsel@, pre.csel@, pre.assigned, b2, c2, pre.r as int) && sorted(pre.a@, b2, c2, pre.r as int)
                        && is_decomp32(pre.tg.ts@, pre.a@, b2, c2, pre.r as int) implies (b2[l as int], c2[l as int]) != (b, c) by {
                    if (b2[l as int], c2[l as int]) == (b, c) {
                        assert forall|t: int| 0 <= t < r && abit(mid.assigned, t) implies #[trigger] b2[t] == mid.bsel@[t] by {
                            let tt = t as u32;
                            assert(tt < 32 && tl < 32 ==> ((((asg0 | (1u32 << tl)) >> tt) & 1u32) == 1u32) == ((((asg0 >> tt)
                                & 1u32) == 1u32) || tt == tl)) by (bit_vector);
                        }
                        assert forall|t: int| 0 <= t < r && abit(mid.assigned, t) implies #[trigger] c2[t] == mid.csel@[t] by {
                            let tt = t as u32;
                            assert(tt < 32 && tl < 32 ==> ((((asg0 | (1u32 << tl)) >> tt) & 1u32) == 1u32) == ((((asg0 >> tt)
                                & 1u32) == 1u32) || tt == tl)) by (bit_vector);
                        }
                        assert(forall|t: int| 0 <= t < r ==> 1 <= #[trigger] b2[t] < 512);
                        assert(forall|t: int| 0 <= t < r ==> 1 <= #[trigger] c2[t] < 512);
                        assert(completes32(mid.bsel@, mid.csel@, mid.assigned, b2, c2, r as int));
                    }
                }
            }
        }
    }

    /// ckern's dfs.  Changes from ckern: the assigned bit of
    /// the branching term is set by apply and cleared by unapply, list returns a new vector, and the node counter adds
    /// with wrapping_add (ckern's += in a release build).
    #[verifier::loop_isolation(false)]
    #[verifier::allow_complex_invariants]
    pub fn dfs(&mut self, depth: usize)
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            old(self).dep@ == depth,
            depth + nfree(old(self).assigned, old(self).r as int) == old(self).r,
            old(self).found ==> old(self).sol_valid(),
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).frame(old(self)),
            final(self).restored(old(self)),
            !final(self).found && !final(self).aborted ==> old(self).no_sorted_completion(),
            final(self).found ==> final(self).sol_valid(),
        decreases 2 * (old(self).r - depth) + 1,
    {
        if self.aborted || self.found {
            return;
        }
        let ghost s_in = *self;
        self.nodes = self.nodes.wrapping_add(1);
        proof {
            s_in.lemma_same_data(self);
            s_in.lemma_cache_same(self);
        }
        if self.nodes > self.maxnodes {
            self.aborted = true;
            proof {
                s_in.lemma_same_data(self);
                s_in.lemma_cache_same(self);
            }
            return;
        }
        let r = self.r;
        let full: u32 = if r == 32 {
            0xffff_ffffu32
        } else {
            proof {
                let rr = r as u32;
                assert(rr < 32 ==> (1u32 << rr) >= 1u32) by (bit_vector);
            }
            (1u32 << (r as u32)) - 1
        };
        proof {
            lemma_full(self.assigned, r as int);
            assert(full == full_mask(r as int));
        }
        if self.assigned == full {
            // the leaf: every residual must be zero
            let mut x: usize = 1;
            while x < self.tg.xl
                invariant
                    1 <= x <= self.tg.xl,
                    forall|t: int| 0 <= t < self.r ==> #[trigger] abit(self.assigned, t),
                    forall|x2: int, y2: int| 1 <= x2 < x && 0 <= y2 < 9 ==> #[trigger] self.res[x2]@[y2] == 0u16,
                decreases self.tg.xl - x,
            {
                for y in 0..9
                    invariant
                        1 <= x < self.tg.xl,
                        forall|y2: int| 0 <= y2 < y ==> #[trigger] self.res[x as int]@[y2] == 0u16,
                {
                    if self.res[x][y] != 0 {
                        proof {
                            self.lemma_leaf(x as int, y as int);
                        }
                        return;
                    }
                }
                proof {
                    assert forall|x2: int, y2: int| 1 <= x2 < x + 1 && 0 <= y2 < 9 implies #[trigger] self.res[x2]@[y2]
                        == 0u16 by {
                        if x2 < x {
                        }
                    }
                }
                x = x + 1;
            }
            // ckern's copy of the scheme (sol), without the first factors
            let mut sb: Vec<u16> = Vec::new();
            let mut sc: Vec<u16> = Vec::new();
            let mut l: usize = 0;
            while l < r
                invariant
                    l <= r,
                    r == self.r,
                    self.bsel.len() == r,
                    self.csel.len() == r,
                    sb@ == self.bsel@.subrange(0, l as int),
                    sc@ == self.csel@.subrange(0, l as int),
                decreases r - l,
            {
                sb.push(self.bsel[l]);
                sc.push(self.csel[l]);
                proof {
                    assert(self.bsel@.subrange(0, l as int + 1) =~= self.bsel@.subrange(0, l as int).push(self.bsel@[l as int]));
                    assert(self.csel@.subrange(0, l as int + 1) =~= self.csel@.subrange(0, l as int).push(self.csel@[l as int]));
                }
                l = l + 1;
            }
            proof {
                assert(sb@ =~= self.bsel@);
                assert(sc@ =~= self.csel@);
                self.lemma_leaf_found();
            }
            self.found = true;
            self.sol_b = sb;
            self.sol_c = sc;
            proof {
                s_in.lemma_same_data(self);
                s_in.lemma_cache_same(self);
            }
            return;
        }
        // the symmetry at the root: terms alone in their group take b in orbit_min
        let sym_scan = self.tg.sym && depth == 0 && self.any_unique();
        proof {
            if sym_scan {
                self.lemma_at_root();
            }
        }
        if self.fast_dead {
            if self.dead_scan(depth, sym_scan) {
                return;
            }
        }
        proof {
            if forall|t: int| 0 <= t < r ==> abit(self.assigned, t) {
                assert forall|t: int| r <= t < 32 implies !#[trigger] abit(self.assigned, t) by {
                }
                assert(self.assigned == full_mask(r as int));
            }
            assert(exists|t: int| 0 <= t < self.r && !abit(self.assigned, t));
            if sym_scan {
                assert(self.at_root());
            }
        }
        let (best, bc, sym_now) = self.choose_term(sym_scan);
        if best == usize::MAX || bc == 0 {
            return;
        }
        let l = best;
        let cands = self.list(l, sym_now);
        let n = cands.len();
        proof {
            assert(grp_ok(self.a@, self.grp@, l as int));
        }
        let in_group = self.gsz[self.grp[l] as usize] > 1;
        let ghost s0 = *self;
        let ghost asg0 = self.assigned;
        let mut i: usize = 0;
        while i < n
            invariant_except_break
                !self.found && !self.aborted,
                forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] completes32(s0.bsel@, s0.csel@, asg0, b2, c2, r as int)
                    && sorted(s0.a@, b2, c2, r as int) && (sym_now ==> mbit(s0.tg.orbit_min, b2[l as int] as int))
                    && is_decomp32(s0.tg.ts@, s0.a@, b2, c2, r as int) ==> forall|j: int| 0 <= j < i ==> cands@[j] != (
                    b2[l as int],
                    c2[l as int],
                ),
            invariant
                i <= n,
                n == cands.len(),
                l < r,
                r == self.r,
                r == s0.r,
                asg0 == s0.assigned,
                self.state_ok(),
                self.cache_ok(),
                self.frame(&s0),
                self.restored(&s0),
                self.dep@ == depth,
                self.found ==> self.sol_valid(),
                !abit(asg0, l as int),
                depth + nfree(asg0, r as int) == r,
                forall|j: int| 0 <= j < cands.len() ==> 1 <= (#[trigger] cands@[j]).0 < 512 && 1 <= cands@[j].1 < 512,
            ensures
                !self.found && !self.aborted ==> forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                    completes32(s0.bsel@, s0.csel@, asg0, b2, c2, r as int) && sorted(s0.a@, b2, c2, r as int) && (
                    sym_now ==> mbit(s0.tg.orbit_min, b2[l as int] as int)) && is_decomp32(s0.tg.ts@, s0.a@, b2, c2, r as int)
                    ==> forall|j: int| 0 <= j < n ==> cands@[j] != (b2[l as int], c2[l as int]),
            decreases n - i,
        {
            let (b, c) = cands[i];
            proof {
                assert(1 <= cands@[i as int].0 < 512 && 1 <= cands@[i as int].1 < 512);
            }
            let skip = in_group && self.out_of_order(l, b, c);
            if skip {
                proof {
                    assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                        completes32(s0.bsel@, s0.csel@, asg0, b2, c2, r as int) && sorted(s0.a@, b2, c2, r as int) && (
                        sym_now ==> mbit(s0.tg.orbit_min, b2[l as int] as int)) && is_decomp32(
                            s0.tg.ts@,
                            s0.a@,
                            b2,
                            c2,
                            r as int,
                        ) implies cands@[i as int] != (b2[l as int], c2[l as int]) by {
                        if cands@[i as int] == (b2[l as int], c2[l as int]) {
                            assert forall|t: int| 0 <= t < r && abit(self.assigned, t) implies #[trigger] b2[t]
                                == self.bsel@[t] by {
                                assert(self.bsel[t] == s0.bsel[t]);
                            }
                            assert forall|t: int| 0 <= t < r && abit(self.assigned, t) implies #[trigger] c2[t]
                                == self.csel@[t] by {
                                assert(self.csel[t] == s0.csel[t]);
                            }
                            assert(completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int));
                        }
                    }
                }
            } else {
                let ghost pre = *self;
                self.branch(l, b, c, depth);
                proof {
                    if !self.found && !self.aborted {
                        assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                            completes32(s0.bsel@, s0.csel@, asg0, b2, c2, r as int) && sorted(s0.a@, b2, c2, r as int)
                                && (sym_now ==> mbit(s0.tg.orbit_min, b2[l as int] as int)) && is_decomp32(
                                s0.tg.ts@,
                                s0.a@,
                                b2,
                                c2,
                                r as int,
                            ) implies cands@[i as int] != (b2[l as int], c2[l as int]) by {
                            if cands@[i as int] == (b2[l as int], c2[l as int]) {
                                assert forall|t: int| 0 <= t < r && abit(pre.assigned, t) implies #[trigger] b2[t]
                                    == pre.bsel@[t] by {
                                    assert(pre.bsel[t] == s0.bsel[t]);
                                }
                                assert forall|t: int| 0 <= t < r && abit(pre.assigned, t) implies #[trigger] c2[t]
                                    == pre.csel@[t] by {
                                    assert(pre.csel[t] == s0.csel[t]);
                                }
                                assert(completes32(pre.bsel@, pre.csel@, pre.assigned, b2, c2, pre.r as int));
                            }
                        }
                    }
                    assert forall|t: int| 0 <= t < self.r && #[trigger] abit(self.assigned, t) implies self.bsel[t]
                        == s0.bsel[t] && self.csel[t] == s0.csel[t] by {
                        assert(abit(pre.assigned, t));
                    }
                    assert forall|x: int| 0 <= x < self.res.len() implies #[trigger] self.res[x]@ == s0.res[x]@ by {
                        assert(pre.res[x]@ == s0.res[x]@);
                    }
                    assert forall|x: int| 0 <= x < self.rest.len() implies #[trigger] self.rest[x]@ == s0.rest[x]@ by {
                        assert(pre.rest[x]@ == s0.rest[x]@);
                    }
                    assert forall|j: int| 0 <= j < (s0.dep@ + 1) * s0.tg.xl implies #[trigger] self.prev[j] == s0.prev[j] by {
                        assert(pre.prev[j] == s0.prev[j]);
                    }
                }
            }
            i = i + 1;
            if self.found || self.aborted {
                break;
            }
        }
        proof {
            if !self.found && !self.aborted {
                assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                    completes32(s0.bsel@, s0.csel@, asg0, b2, c2, r as int) && sorted(s0.a@, b2, c2, r as int) && (sym_now
                        ==> mbit(s0.tg.orbit_min, b2[l as int] as int)) implies !is_decomp32(
                    s0.tg.ts@,
                    s0.a@,
                    b2,
                    c2,
                    r as int,
                ) by {
                    if is_decomp32(s0.tg.ts@, s0.a@, b2, c2, r as int) {
                        assert(has_pair(cands@, b2[l as int], c2[l as int]));
                        let j = choose|j: int| 0 <= j < cands@.len() && cands@[j] == (b2[l as int], c2[l as int]);
                        assert(cands@[j] != (b2[l as int], c2[l as int]));
                    }
                }
                if sym_now {
                    assert(s0.no_sorted_completion_om(l as int));
                    s0.lemma_wlog(l as int);
                }
            }
        }
    }
}
} // verus!
