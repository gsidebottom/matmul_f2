//! The completion search (stage S2 of PLAN_334.md): `choose`, `children`, `node_body` and `dfs_from` of
//! ../ccore.rs, with its three switches (`Opt` in kstate.rs): the rule for equal first factors (ccore's --gauge),
//! Tomar's root rule, and the symmetry of the pairs (ccore's --pairsym).
//!
//! `Kern::dfs` is the search below a node.  It leaves the state as it found it, and when it ends without a
//! completion and within the node limit, the node has nothing that the search looks for (`Kern::nc` of kgauge.rs:
//! no decomposition completes the assigned terms, in normal form when the rule for equal first factors is on).
//! The proof is the induction over the tree:
//! - `choose` returns no term only when some term has no pair that obeys its rules (`count`, `count_root`);
//! - `children` holds the pair of the branching term in every least element of what the search looks for (the
//!   order is by the pair of that term; kroot.rs).  Without a symmetric rule these are all pairs that obey the
//!   rules of the term (`list`); the symmetric rules leave out pairs that a symmetry lowers, and a least element
//!   has no such pair;
//! - so when the search looks for something, a least element has its pair among the children, and the search
//!   below that child finds it or stops at the node limit.
//! `Kern::solve` is one instance from a state at rest.  Its answer 0 says that the instance has no completion; with
//! the rule for equal first factors on, this uses the premise of the rule (no shorter instance has a completion:
//! gauge.rs).

use vstd::prelude::*;
use crate::linalg::*;
use crate::resid::*;
use crate::kterm::*;
use crate::filters::*;
use crate::info::*;
use crate::ktab::*;
use crate::kstate::*;
use crate::kinf::*;
use crate::kcand::*;
use crate::kcount::*;
use crate::kgauge::*;
use crate::gauge::*;
use crate::ksym::*;
use crate::kroot::*;
use crate::sym::*;
use crate::lsys::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, tx};
#[cfg(verus_keep_ghost)]
use crate::top::{completion_of, has_completion};

use crate::lift::check_no_lift;
#[cfg(verus_keep_ghost)]
use crate::lift::{small_lift, lemma_lift_agree, has_lift_completion, lemma_lift_comp_comp};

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

/// The set of the terms below r (ccore's full).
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

/// No term changed: the search starts at the root.
pub const NOCH: usize = 0xffff;

/// The product of a first factor with a functional (both below 512), by the parity of the common bits.
#[inline(always)]
pub fn dot9(a: u16, x: u16) -> (r: bool)
    requires
        x < 512,
    ensures
        r == dot(a, x),
{
    proof {
        assert forall|j: int| 9 <= j < 12 implies !#[trigger] bit(x, j) by {
            let tj = j as u16;
            assert(x < 512u16 && 9u16 <= tj && tj < 12u16 ==> (x >> tj) & 1u16 != 1u16) by (bit_vector);
        }
        lemma_dotn_trunc(a, x, 9, 12);
    }
    dot12(a, x)
}

/// The first n places of ord in the order of decreasing keys, equal keys in their old order (the insertion sort of
/// ccore's choose).  Every place keeps a term that was in the list: a property p of all of them stays.
#[verifier::loop_isolation(false)]
pub fn sort_desc(ord: &mut [usize; 32], key: &mut [usize; 32], n: usize, Ghost(p): Ghost<spec_fn(usize) -> bool>)
    requires
        n <= 32,
        forall|i: int| 0 <= i < n ==> p(#[trigger] old(ord)[i]),
    ensures
        forall|i: int| 0 <= i < n ==> p(#[trigger] final(ord)[i]),
{
    let mut i: usize = 1;
    while i < n
        invariant
            1 <= i,
            forall|i2: int| 0 <= i2 < n ==> p(#[trigger] ord[i2]),
        decreases n - i,
    {
        let o = ord[i];
        let k = key[i];
        let mut j: usize = i;
        while j > 0 && key[j - 1] < k
            invariant
                j <= i,
                i < n,
                p(o),
                forall|i2: int| 0 <= i2 < n ==> p(#[trigger] ord[i2]),
            decreases j,
        {
            ord[j] = ord[j - 1];
            key[j] = key[j - 1];
            j = j - 1;
        }
        ord[j] = o;
        key[j] = k;
        i = i + 1;
    }
}

/// r twice has the same value as r once: the flip of a residual twice.
pub proof fn lemma_add_outer_twice(r: Seq<u16>, bb: u16, cc: u16)
    requires
        r.len() == 12,
    ensures
        add_outer(add_outer(r, bb, cc), bb, cc) =~= r,
{
    assert forall|y: int| 0 <= y < 12 implies #[trigger] add_outer(add_outer(r, bb, cc), bb, cc)[y] == r[y] by {
        let v = r[y];
        let s = if bit(bb, y) { cc } else { 0u16 };
        assert((v ^ s) ^ s == v) by (bit_vector);
    }
}

/// completes32 reads the pairs of the assigned terms only.
pub proof fn lemma_completes_agree(b: Seq<u16>, c: Seq<u16>, b1: Seq<u16>, c1: Seq<u16>, asg: u32, b2: Seq<u16>, c2: Seq<u16>, r: int)
    requires
        completes32(b, c, asg, b2, c2, r),
        forall|t: int| 0 <= t < r && #[trigger] abit(asg, t) ==> b1[t] == b[t] && c1[t] == c[t],
    ensures
        completes32(b1, c1, asg, b2, c2, r),
{
}

impl Kern {
    /// What the search keeps: the tables, the terms, the assigned set and the pairs of the assigned terms.
    pub open spec fn frame(&self, other: &Kern) -> bool {
        &&& self.tb == other.tb
        &&& self.r == other.r
        &&& self.a@ == other.a@
        &&& self.lift == other.lift
        &&& self.grp@ == other.grp@
        &&& self.gsz@ == other.gsz@
        &&& self.maxnodes == other.maxnodes
        &&& self.opt == other.opt
        &&& self.assigned == other.assigned
        &&& self.bsel.len() == other.bsel.len()
        &&& self.csel.len() == other.csel.len()
        &&& forall|t: int| 0 <= t < self.r && #[trigger] abit(self.assigned, t) ==> self.bsel[t] == other.bsel[t]
            && self.csel[t] == other.csel[t]
    }

    /// The residuals (as rows), the counts, the information and the stack are back.
    pub open spec fn restored(&self, other: &Kern) -> bool {
        &&& self.res.len() == other.res.len()
        &&& self.rest.len() == other.rest.len()
        &&& forall|x: int| 0 <= x < self.res.len() ==> #[trigger] self.res[x]@ == other.res[x]@
        &&& forall|x: int| 0 <= x < self.rest.len() ==> #[trigger] self.rest[x]@ == other.rest[x]@
        &&& self.u@ == other.u@
        &&& self.inf@ == other.inf@
        &&& self.saved@ == other.saved@
    }

    /// The completion found: the first factors with sol_b and sol_c give T(X) for every functional X of the target.
    pub open spec fn sol_valid(&self) -> bool {
        decomp_on(self.tb.ts@, self.a@, self.sol_b@, self.sol_c@, self.r as int, self.tb.xl as int)
    }

    /// The information is that of the residuals in a state whose residuals, counts and information are those of a
    /// state where it was.
    pub proof fn lemma_restored_infs(&self, pre: &Kern)
        requires
            pre.infs_ok(),
            pre.state_ok(),
            self.state_ok(),
            self.tb == pre.tb,
            self.a@ == pre.a@,
            self.restored(pre),
        ensures
            self.infs_ok(),
    {
        assert forall|x: int| 1 <= x < self.tb.xl implies #[trigger] self.inf_ok(x) by {
            assert(pre.inf_ok(x));
            assert(self.res[x]@ == pre.res[x]@);
            assert(self.rest[x]@ == pre.rest[x]@);
            pre.lemma_inf_keep(self, x);
        }
    }

    /// When every term is assigned and every residual is zero, the assigned pairs give T(X) for every functional X.
    proof fn lemma_leaf_found(&self)
        requires
            self.state_ok(),
            forall|t: int| 0 <= t < self.r ==> #[trigger] abit(self.assigned, t),
            forall|x2: int, y2: int| 1 <= x2 < self.tb.xl && 0 <= y2 < 12 ==> #[trigger] self.res[x2]@[y2] == 0u16,
        ensures
            decomp_on(self.tb.ts@, self.a@, self.bsel@, self.csel@, self.r as int, self.tb.xl as int),
    {
        let r = self.r as int;
        assert forall|xx: u16, y: int| 1 <= xx < self.tb.xl && 0 <= y < 12 implies #[trigger] tx(self.tb.ts@, xx, y) == tsum(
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
            let p = tx(self.tb.ts@, xx, y);
            let q = tsum(f, 0, r);
            assert(self.res[xx as int]@[y] == p ^ q);
            assert(p ^ q == 0u16 ==> p == q) by (bit_vector);
        }
        assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] self.bsel@[t] < 4096 && 1 <= self.csel@[t] < 4096 by {
            assert(abit(self.assigned, t));
        }
    }

    /// Lift mode: when every term is assigned and the assigned pairs have no small lift, the search has nothing to
    /// look for (the only completion of the node is its own pairs).
    proof fn lemma_leaf_nolift(&self)
        requires
            self.state_ok(),
            self.lift.on,
            forall|t: int| 0 <= t < self.r ==> #[trigger] abit(self.assigned, t),
            !small_lift(self.lift.full@, self.lift.v, self.lift.reps@, self.bsel@, self.csel@, self.r as int),
        ensures
            self.nc(),
    {
        let r = self.r as int;
        assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] self.inp(b2, c2) by {
            if self.inp(b2, c2) {
                assert forall|t: int| 0 <= t < r implies #[trigger] b2[t] == self.bsel@[t] && c2[t] == self.csel@[t] by {
                    assert(abit(self.assigned, t));
                }
                lemma_lift_agree(self.lift.full@, self.lift.v, self.lift.reps@, b2, c2, self.bsel@, self.csel@, r);
            }
        }
    }

    /// When every term is assigned, a nonzero residual leaves no decomposition.
    proof fn lemma_leaf(&self, x: int, y: int)
        requires
            self.state_ok(),
            forall|t: int| 0 <= t < self.r ==> #[trigger] abit(self.assigned, t),
            1 <= x < self.tb.xl,
            0 <= y < 12,
            self.res[x]@[y] != 0,
        ensures
            self.no_completion(),
            self.nc(),
    {
        let r = self.r as int;
        assert(self.x_ok(x));
        assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, r) implies !is_decomp32(self.tb.ts@, self.a@, b2, c2, r) by {
            if is_decomp32(self.tb.ts@, self.a@, b2, c2, r) {
                lemma_resid32_rest(self.tb.ts@, self.a@, self.bsel@, self.csel@, self.assigned, b2, c2, r, x as u16, y);
                let f = aterm(self.a@, b2, c2, self.assigned, false, x as u16, y);
                assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == 0u16 by {
                    assert(abit(self.assigned, t));
                }
                lemma_tsum_zero(f, 0, r);
                assert(self.res[x]@[y] == resid32(self.tb.ts@, self.a@, self.bsel@, self.csel@, self.assigned, x as u16, y, r));
            }
        }
        self.lemma_nc_of();
    }

    /// When no decomposition completes the assigned terms, the search has nothing to look for.
    pub proof fn lemma_nc_of(&self)
        requires
            self.no_completion(),
        ensures
            self.nc(),
    {
        assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] self.inp(b2, c2) by {
            if self.inp(b2, c2) {
                assert(completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int));
            }
        }
    }

    /// What the search looks for reads the pairs of the assigned terms only: two states with one frame look for
    /// the same things.
    pub proof fn lemma_inp_frame(&self, other: &Kern, b2: Seq<u16>, c2: Seq<u16>)
        requires
            self.frame(other),
        ensures
            self.inp(b2, c2) == other.inp(b2, c2),
    {
        let r = self.r as int;
        if self.inp(b2, c2) {
            lemma_completes_agree(self.bsel@, self.csel@, other.bsel@, other.csel@, self.assigned, b2, c2, r);
        }
        if other.inp(b2, c2) {
            lemma_completes_agree(other.bsel@, other.csel@, self.bsel@, self.csel@, self.assigned, b2, c2, r);
        }
    }

    /// The number of tight functionals of term l (the first sort key of ccore's choose).
    fn ntight(&self, l: usize) -> (n: usize)
        requires
            self.state_ok(),
            l < self.r,
        ensures
            n <= 512,
    {
        let v = self.a[l] as usize;
        proof {
            assert(1 <= self.a[l as int] < self.tb.xl);
        }
        let len = self.tb.xs[v].len();
        let mut n: usize = 0;
        let mut i: usize = 0;
        while i < len && i < 512
            invariant
                i <= 512,
                n <= i,
                self.state_ok(),
                1 <= v < self.tb.xl,
                len == self.tb.xs[v as int].len(),
            decreases len - i,
        {
            let x = self.tb.xs[v][i] as usize;
            proof {
                assert(1 <= self.tb.xs[v as int][i as int] < self.tb.xl);
            }
            if self.u[x] as i32 == self.inf[x].rk as i32 {
                n = n + 1;
            }
            i = i + 1;
        }
        n
    }

    /// Is no group of equal first factors assigned in part?  (ccore's mixed_group, negated: every term is assigned
    /// exactly when the first term of its group is.)
    #[verifier::loop_isolation(false)]
    pub fn unmixed_x(&self) -> (res: bool)
        requires
            self.state_ok(),
        ensures
            res ==> self.unmixed(),
    {
        let r = self.r;
        let asg = self.assigned;
        let mut t: usize = 0;
        while t < r
            invariant
                t <= r,
                forall|t2: int| 0 <= t2 < t ==> abit(asg, t2) == abit(asg, #[trigger] self.grp[t2] as int),
            decreases r - t,
        {
            let g = self.grp[t] as u32;
            proof {
                assert(self.grp[t as int] < 32);
            }
            let tt = t as u32;
            if ((asg >> tt) & 1) != ((asg >> g) & 1) {
                return false;
            }
            t = t + 1;
        }
        proof {
            assert forall|t1: int, t2: int|
                #![trigger self.a[t1], self.a[t2]]
                0 <= t1 < self.r && 0 <= t2 < self.r && self.a[t1] == self.a[t2] implies abit(self.assigned, t1) == abit(
                self.assigned,
                t2,
            ) by {
                self.lemma_grp_same(t1, t2);
                assert(abit(asg, t1) == abit(asg, self.grp[t1] as int));
                assert(abit(asg, t2) == abit(asg, self.grp[t2] as int));
            }
        }
        true
    }

    /// Does the table element g fix the pair of every assigned term?
    #[verifier::loop_isolation(false)]
    pub fn fixes_x(&self, sy: &Gl4, g: usize) -> (res: bool)
        requires
            self.state_ok(),
            sy.wf(),
            g < sy.gb.len(),
        ensures
            res ==> fixes(sy.gb[g as int]@, sy.gc[g as int]@, self.bsel@, self.csel@, self.assigned, self.r as int),
    {
        let r = self.r;
        let mut t: usize = 0;
        while t < r
            invariant
                t <= r,
                forall|t2: int|
                    0 <= t2 < t && abit(self.assigned, t2) ==> comb(sy.gb[g as int]@, #[trigger] self.bsel@[t2], 12) == self.bsel@[t2]
                        && comb(sy.gc[g as int]@, self.csel@[t2], 12) == self.csel@[t2],
            decreases r - t,
        {
            if (self.assigned >> (t as u32)) & 1 == 1 {
                let bt = self.bsel[t];
                let ct = self.csel[t];
                if comb12(&sy.gb[g], bt) != bt || comb12(&sy.gc[g], ct) != ct {
                    return false;
                }
            }
            t = t + 1;
        }
        true
    }

    /// The information of the functionals of the changed term that the mode selects: all of them (mode 2), those
    /// that the first factor `at` reaches (mode 1), or those that it does not reach (mode 0).  The functionals in
    /// `done` had their turn before.  (The loops of ccore's dfs_from.)
    #[verifier::loop_isolation(false)]
    pub fn update_sel(
        &mut self,
        changed: usize,
        sbase: usize,
        at: u16,
        mode: u8,
        Ghost(pinf): Ghost<Seq<Info>>,
        Ghost(psaved): Ghost<Seq<(u16, Info)>>,
        Ghost(done): Ghost<spec_fn(int) -> bool>,
        pv: bool,
    )
        requires
            old(self).state_ok(),
            old(self).saved_ok(0),
            changed < old(self).r,
            pv && mode == 1 ==> forall|x: int|
                1 <= x < old(self).tb.xl && dot(old(self).a[changed as int], x as u16) ==> #[trigger] old(self).pinf_ok(
                    x,
                    old(self).bsel[changed as int],
                    old(self).csel[changed as int],
                ),
            sbase <= old(self).saved.len(),
            old(self).saved@.subrange(0, sbase as int) == psaved,
            undo(old(self).inf@, old(self).saved@, sbase as int) == pinf,
            forall|x: int|
                1 <= x < old(self).tb.xl && (!dot(old(self).a[changed as int], x as u16) || done(x)) ==> #[trigger] old(self).inf_ok(x),
        ensures
            final(self).state_ok(),
            final(self).saved_ok(0),
            final(self).same_core(old(self)),
            final(self).saved.len() >= sbase,
            final(self).saved@.subrange(0, sbase as int) == psaved,
            undo(final(self).inf@, final(self).saved@, sbase as int) == pinf,
            forall|x: int|
                1 <= x < final(self).tb.xl && (!dot(final(self).a[changed as int], x as u16) || done(x) || mode == 2 || (dot(
                    at,
                    x as u16,
                ) == (mode == 1))) ==> #[trigger] final(self).inf_ok(x),
    {
        let ghost pre = *self;
        let v = self.a[changed] as usize;
        proof {
            assert(1 <= self.a[changed as int] < self.tb.xl);
        }
        let n = self.tb.xs[v].len();
        let ghost xs = self.tb.xs[v as int]@;
        let ghost sel = |x: int| mode == 2 || (dot(at, x as u16) == (mode == 1));
        proof {
            if pv && mode == 1 {
                assert forall|k2: int| 0 <= k2 < n implies #[trigger] self.pinf_ok(
                    xs[k2] as int,
                    pre.bsel[changed as int],
                    pre.csel[changed as int],
                ) by {
                    assert(1 <= xs[k2] < self.tb.xl);
                    assert(dot(v as u16, self.tb.xs[v as int][k2]));
                }
            }
        }
        let mut k: usize = 0;
        while k < n
            invariant
                k <= n,
                n == xs.len(),
                xs == self.tb.xs[v as int]@,
                self.state_ok(),
                self.same_core(&pre),
                forall|x: int| 1 <= x < self.tb.xl && (!dot(self.a[changed as int], x as u16) || done(x)) ==> #[trigger] self.inf_ok(x),
                forall|k2: int| 0 <= k2 < k && sel(xs[k2] as int) ==> self.inf_ok(#[trigger] xs[k2] as int),
                pv && mode == 1 ==> forall|k2: int| k <= k2 < n ==> #[trigger] self.pinf_ok(
                    xs[k2] as int,
                    pre.bsel[changed as int],
                    pre.csel[changed as int],
                ),
                self.saved.len() >= sbase,
                self.saved_ok(0),
                self.saved@.subrange(0, sbase as int) == psaved,
                undo(self.inf@, self.saved@, sbase as int) == pinf,
            decreases n - k,
        {
            let x = self.tb.xs[v][k] as usize;
            proof {
                assert(1 <= xs[k as int] < self.tb.xl);
            }
            let sel_x = mode == 2 || (dot9(at, x as u16) == (mode == 1));
            // Stage S7 (ccore's child of 2026-12-24).  Mode 1 (the functionals that the first test reads): one with
            // slack 5 or more at the parent has slack 3 or more here and waits (no rule reads it; ccore waits from
            // slack 4 on, which the invariant could not cover, see inf_ok); one whose parent had its information
            // (slack 0 or 1, or a full information at slack 2 or 3) gets the information derived from it (kvirt.rs).
            // Mode 0 (the child lives on): also those that waited or got a derived information, by an elimination,
            // so that the counts of choose and the children read informations of eliminations as before.
            let ux = self.u[x] as i32;
            let rkx = self.inf[x].rk as i32;
            let wait = mode == 1 && sel_x && ux >= rkx + 4;
            let virt = mode == 1 && sel_x && !wait && (ux <= rkx || (self.inf[x].kf != 0 && ux <= rkx + 2));
            let catchup = mode == 0 && !sel_x && (ux >= rkx + 4 || self.inf[x].vcase != 0);
            // a derived information becomes that of an elimination, with its families and kernels at any slack
            // (ccore's materialize)
            let full = catchup && self.inf[x].vcase != 0;
            if wait {
                proof {
                    assert(self.inf_ok(x as int));
                }
            }
            let take = (sel_x && !wait) || catchup;
            if take {
                let ghost s0 = *self;
                if virt {
                    let bb = self.bsel[changed];
                    let cc = self.csel[changed];
                    self.update_virtual(x, bb, cc, pv);
                } else {
                    self.update_info(x, full);
                }
                proof {
                    lemma_undo_push(s0.inf@, s0.saved@, sbase as int, x as int, self.inf[x as int]);
                    assert(self.saved@.subrange(0, sbase as int) =~= s0.saved@.subrange(0, sbase as int));
                    assert forall|x2: int| 1 <= x2 < self.tb.xl && (!dot(self.a[changed as int], x2 as u16) || done(x2)) implies #[trigger] self.inf_ok(
                        x2,
                    ) by {
                        if x2 != x as int {
                            assert(s0.inf_ok(x2));
                            s0.lemma_inf_keep(self, x2);
                        }
                    }
                    assert forall|k2: int| 0 <= k2 < k + 1 && sel(xs[k2] as int) implies self.inf_ok(#[trigger] xs[k2] as int) by {
                        if k2 < k {
                            assert(s0.inf_ok(xs[k2] as int));
                            assert(xs[k2] < xs[k as int]);
                            s0.lemma_inf_keep(self, xs[k2] as int);
                        }
                    }
                    if pv && mode == 1 {
                        assert forall|k2: int| k + 1 <= k2 < n implies #[trigger] self.pinf_ok(
                            xs[k2] as int,
                            pre.bsel[changed as int],
                            pre.csel[changed as int],
                        ) by {
                            assert(s0.pinf_ok(xs[k2] as int, pre.bsel[changed as int], pre.csel[changed as int]));
                            assert(xs[k as int] < xs[k2]);
                            s0.lemma_pinf_keep(self, xs[k2] as int, pre.bsel[changed as int], pre.csel[changed as int]);
                        }
                    }
                }
            }
            k = k + 1;
        }
        proof {
            assert forall|x2: int| 1 <= x2 < self.tb.xl && (!dot(self.a[changed as int], x2 as u16) || done(x2) || sel(x2)) implies #[trigger] self.inf_ok(
                x2,
            ) by {
                if dot(self.a[changed as int], x2 as u16) && !done(x2) {
                    assert(dot(v as u16, x2 as u16));
                    assert(among(xs, xs.len() as int, x2));
                    let j = choose|j: int| 0 <= j < xs.len() && xs[j] as int == x2;
                    assert(self.inf_ok(xs[j] as int));
                }
            }
        }
    }

    /// ccore's expand: before the children of a node with term l (when there are 4 or more), every functional of l
    /// that a child can still reach and whose information is not full gets its full information, so that the first
    /// test of each child derives its own from it (stage S7).
    #[verifier::loop_isolation(false)]
    pub fn fill_info(&mut self, l: usize, sbase: usize, Ghost(pinf): Ghost<Seq<Info>>, Ghost(psaved): Ghost<Seq<(u16, Info)>>)
        requires
            old(self).state_ok(),
            old(self).infs_ok(),
            old(self).saved_ok(0),
            l < old(self).r,
            sbase <= old(self).saved.len(),
            old(self).saved@.subrange(0, sbase as int) == psaved,
            undo(old(self).inf@, old(self).saved@, sbase as int) == pinf,
        ensures
            final(self).state_ok(),
            final(self).infs_ok(),
            final(self).saved_ok(0),
            final(self).same_core(old(self)),
            final(self).saved.len() >= sbase,
            final(self).saved@.subrange(0, sbase as int) == psaved,
            undo(final(self).inf@, final(self).saved@, sbase as int) == pinf,
    {
        let ghost pre = *self;
        let v = self.a[l] as usize;
        proof {
            assert(1 <= self.a[l as int] < self.tb.xl);
        }
        let n = self.tb.xs[v].len();
        let ghost xs = self.tb.xs[v as int]@;
        let mut k: usize = 0;
        while k < n
            invariant
                k <= n,
                n == xs.len(),
                xs == self.tb.xs[v as int]@,
                self.state_ok(),
                self.same_core(&pre),
                self.infs_ok(),
                self.saved.len() >= sbase,
                self.saved_ok(0),
                self.saved@.subrange(0, sbase as int) == psaved,
                undo(self.inf@, self.saved@, sbase as int) == pinf,
            decreases n - k,
        {
            let x = self.tb.xs[v][k] as usize;
            proof {
                assert(1 <= xs[k as int] < self.tb.xl);
            }
            if self.inf[x].kf == 0 && self.u[x] > 1 {
                let ghost s0 = *self;
                self.update_info(x, true);
                proof {
                    lemma_undo_push(s0.inf@, s0.saved@, sbase as int, x as int, self.inf[x as int]);
                    assert(self.saved@.subrange(0, sbase as int) =~= s0.saved@.subrange(0, sbase as int));
                    assert forall|x2: int| 1 <= x2 < self.tb.xl implies #[trigger] self.inf_ok(x2) by {
                        if x2 != x as int {
                            assert(s0.inf_ok(x2));
                            s0.lemma_inf_keep(self, x2);
                        }
                    }
                }
            }
            k = k + 1;
        }
    }

    /// ccore's choose: the term with the fewest candidate pairs, ties to the lowest term; None when a term has no
    /// candidate pair, and then the node has nothing.  At the root with the root rule on, only the terms whose first
    /// factor no other term has are taken when there is one, and their candidate pairs have a second factor of
    /// `omin` (the second value says so).  The last value: the term without a candidate pair (255: none).
    #[verifier::loop_isolation(false)]
    pub fn choose(&self, sy: &Gl4, rt: &KRoot, root: bool, run4: bool) -> (out: (Option<(usize, bool)>, usize))
        requires
            self.state_ok(),
            self.infs_ok(),
            self.assigned != full_mask(self.r as int),
            root ==> self.at_rest(),
            self.syms(sy, rt),
        ensures
            out.0 matches Some((l, sn)) ==> l < self.r && !abit(self.assigned, l as int) && (sn ==> root && self.opt.rsym && self.lone(
                l as int,
            )),
            out.0 is None ==> self.nc(),
    {
        let r = self.r;
        let mut ord = [0usize; 32];
        let mut key = [0usize; 32];
        let mut n: usize = 0;
        let mut sym_now = false;
        if root && self.opt.rsym {
            proof {
                assert forall|t: int| 0 <= t < 32 implies !#[trigger] abit(self.assigned, t) by {
                    let tt = t as u32;
                    assert((0u32 >> tt) & 1u32 == 0u32) by (bit_vector);
                }
            }
            let mut l: usize = 0;
            while l < r
                invariant
                    l <= r,
                    n <= l,
                    forall|i: int| 0 <= i < n ==> (#[trigger] ord[i]) < r && !abit(self.assigned, ord[i] as int) && self.lone(ord[i] as int),
                decreases r - l,
            {
                proof {
                    assert(self.grp[l as int] < 32);
                    assert(grp_ok(self.a@, self.grp@, l as int));
                }
                if self.gsz[self.grp[l] as usize] == 1 {
                    proof {
                        self.lemma_gsz_lone(l as int);
                    }
                    ord[n] = l;
                    n = n + 1;
                }
                l = l + 1;
            }
            sym_now = n > 0;
        }
        if !sym_now {
            n = 0;
            let mut l: usize = 0;
            while l < r
                invariant
                    l <= r,
                    n <= l,
                    forall|i: int| 0 <= i < n ==> (#[trigger] ord[i]) < r && !abit(self.assigned, ord[i] as int),
                    n == 0 ==> forall|t: int| 0 <= t < l ==> #[trigger] abit(self.assigned, t),
                decreases r - l,
            {
                proof {
                    let a = self.assigned;
                    let sl = l as u32;
                    assert((a >> sl) & 1u32 == 0u32 || (a >> sl) & 1u32 == 1u32) by (bit_vector);
                }
                if (self.assigned >> (l as u32)) & 1 == 0 {
                    ord[n] = l;
                    n = n + 1;
                }
                l = l + 1;
            }
            proof {
                if n == 0 {
                    lemma_full(self.assigned, r as int);
                }
            }
        }
        let ghost p = |l: usize| l < r && !abit(self.assigned, l as int) && (sym_now ==> self.lone(l as int));
        proof {
            assert forall|i: int| 0 <= i < n implies p(#[trigger] ord[i]) by {
                assert(ord[i] < r && !abit(self.assigned, ord[i] as int));
            }
        }
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                forall|i2: int| 0 <= i2 < n ==> p(#[trigger] ord[i2]),
            decreases n - i,
        {
            proof {
                assert(p(ord[i as int]));
            }
            key[i] = self.ntight(ord[i]);
            i = i + 1;
        }
        sort_desc(&mut ord, &mut key, n, Ghost(p));
        // most nodes end here: a term without any candidate.  At a depth where the last four nodes all lived on
        // (run4), this pass is left out: the pass of the exact counts below finds a term without a candidate as well
        // (ccore of 2026-12-24); which pass finds it changes the work only.
        let single = run4 && !sym_now;
        let mut i: usize = if single { n } else { 0 };
        while i < n
            invariant
                i <= n,
                forall|i2: int| 0 <= i2 < n ==> p(#[trigger] ord[i2]),
            decreases n - i,
        {
            let lt = ord[i];
            proof {
                assert(p(ord[i as int]));
            }
            let c = if sym_now {
                self.count_root(sy, rt, lt, 0)
            } else {
                self.count(lt, 0)
            };
            if c == 0 {
                proof {
                    if sym_now {
                        self.lemma_root_dead(sy, lt as int);
                    } else {
                        self.lemma_gdead(lt as int);
                    }
                }
                return (None, lt);
            }
            i = i + 1;
        }
        if !sym_now {
            // the exact counts, the terms with the fewest second factors first
            let mut i: usize = 0;
            while i < n
                invariant
                    i <= n,
                    forall|i2: int| 0 <= i2 < n ==> p(#[trigger] ord[i2]),
                decreases n - i,
            {
                let lt = ord[i];
                proof {
                    assert(p(ord[i as int]));
                }
                let mut tight = [0u16; 512];
                let mut s1 = [0u16; 512];
                let (nta, _nsa) = self.classify(lt, &mut tight, &mut s1);
                let bs = self.mk_sys(lt, &tight, nta, true);
                key[i] = bs.rank();
                i = i + 1;
            }
            sort_desc(&mut ord, &mut key, n, Ghost(p));
        }
        let mut best: usize = 0xffff;
        let mut bc: u64 = 0xffff_ffff_ffff_ffff;
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                forall|i2: int| 0 <= i2 < n ==> p(#[trigger] ord[i2]),
                best == 0xffff || p(best),
            decreases n - i,
        {
            let lt = ord[i];
            proof {
                assert(p(ord[i as int]));
            }
            let c = if sym_now {
                self.count_root(sy, rt, lt, bc)
            } else {
                self.count(lt, bc)
            };
            if c == 0 {
                proof {
                    if sym_now {
                        self.lemma_root_dead(sy, lt as int);
                    } else {
                        self.lemma_gdead(lt as int);
                    }
                }
                return (None, lt);
            }
            if c < bc || (c == bc && lt < best) {
                bc = c;
                best = lt;
            }
            i = i + 1;
        }
        proof {
            assert(n > 0);
            assert(p(ord[0]));
        }
        if best == 0xffff {
            (Some((ord[0], sym_now)), 255)
        } else {
            (Some((best, sym_now)), 255)
        }
    }

    /// The children of the node for its branching term l (ccore's children).  sn: the node is the root and l is a
    /// term for the root rule.  Below the root, with the symmetry of the pairs on, for a term whose first factor
    /// no other term has, and when no group is assigned in part: a pair is left out when a table element that
    /// fixes every assigned pair lowers it.  **The pair of l in every least element of what the search looks for
    /// is a child.**
    #[verifier::loop_isolation(false)]
    pub fn children(&self, sy: &Gl4, rt: &KRoot, l: usize, sn: bool, out: &mut Vec<(u16, u16)>)
        requires
            self.state_ok(),
            self.infs_ok(),
            l < self.r,
            !abit(self.assigned, l as int),
            self.syms(sy, rt),
            sn ==> self.at_rest() && self.opt.rsym && self.lone(l as int),
        ensures
            forall|j: int| 0 <= j < final(out).len() ==> pair_rng(#[trigger] final(out)[j]),
            forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] self.least(l as int, b2, c2) ==> has_pair(final(out)@, b2[l as int], c2[l as int]),
    {
        let r = self.r;
        if sn {
            self.list_root(sy, rt, l, out);
            proof {
                assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] self.least(l as int, b2, c2) implies has_pair(
                    out@,
                    b2[l as int],
                    c2[l as int],
                ) by {
                    self.lemma_least_omin(sy, l as int, b2, c2);
                    self.lemma_grules(l as int, b2, c2);
                    let i = sy.oidx[b2[l as int] as int] as int;
                    assert(self.rules(l as int, sy.omin[i], c2[l as int]));
                    assert(has_pair(out@, sy.omin[i], c2[l as int]));
                }
            }
            return;
        }
        // the table elements that fix every assigned pair, from the list of the second factor of the first
        // assigned term
        let mut h: Vec<u32> = Vec::new();
        let mut filt = false;
        proof {
            assert(self.grp[l as int] < 32);
            assert(grp_ok(self.a@, self.grp@, l as int));
        }
        if self.opt.psym && self.gsz[self.grp[l] as usize] == 1 && self.unmixed_x() {
            proof {
                self.lemma_gsz_lone(l as int);
            }
            let mut t0: usize = 0;
            while t0 < r && (self.assigned >> (t0 as u32)) & 1 == 0
                invariant
                    t0 <= r,
                decreases r - t0,
            {
                t0 = t0 + 1;
            }
            if t0 < r {
                proof {
                    let asg = self.assigned;
                    let tt = t0 as u32;
                    assert((asg >> tt) & 1u32 == 0u32 || (asg >> tt) & 1u32 == 1u32) by (bit_vector);
                    assert(abit(self.assigned, t0 as int));
                    assert(1 <= self.bsel[t0 as int] < 4096);
                }
                let b0 = self.bsel[t0] as usize;
                proof {
                    assert(sy.wf());
                    sy.lemma_stab_range(b0 as int);
                }
                let lo = sy.stab_off[b0];
                let hi = sy.stab_off[b0 + 1];
                let mut k: usize = lo;
                while k < hi
                    invariant
                        lo <= k <= hi,
                        hi <= sy.stab_g.len(),
                        forall|j: int|
                            0 <= j < h.len() ==> (#[trigger] h[j] as int) < sy.gb.len() && fixes(
                                sy.gb[h[j] as int]@,
                                sy.gc[h[j] as int]@,
                                self.bsel@,
                                self.csel@,
                                self.assigned,
                                r as int,
                            ),
                    decreases hi - k,
                {
                    let g = sy.stab_g[k];
                    proof {
                        assert((sy.stab_g[k as int] as int) < sy.gb.len());
                    }
                    if self.fixes_x(sy, g as usize) {
                        let ghost h0 = h@;
                        h.push(g);
                        proof {
                            assert forall|j: int| 0 <= j < h.len() implies (#[trigger] h[j] as int) < sy.gb.len() && fixes(
                                sy.gb[h[j] as int]@,
                                sy.gc[h[j] as int]@,
                                self.bsel@,
                                self.csel@,
                                self.assigned,
                                r as int,
                            ) by {
                                if j < h0.len() {
                                    assert(h[j] == h0[j]);
                                }
                            }
                        }
                    }
                    k = k + 1;
                }
                filt = h.len() > 1;
            }
        }
        if !filt {
            self.list(l, out);
            proof {
                assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] self.least(l as int, b2, c2) implies has_pair(
                    out@,
                    b2[l as int],
                    c2[l as int],
                ) by {
                    self.lemma_grules(l as int, b2, c2);
                }
            }
        } else {
            let mut tmp: Vec<(u16, u16)> = Vec::new();
            self.list(l, &mut tmp);
            out.clear();
            let nh = h.len();
            let mut i: usize = 0;
            while i < tmp.len()
                invariant
                    i <= tmp.len(),
                    nh == h.len(),
                    forall|j: int| 0 <= j < out.len() ==> pair_rng(#[trigger] out[j]),
                    forall|j: int|
                        0 <= j < i && keeps(sy.gb@, sy.gc@, h@, nh as int, #[trigger] tmp[j]) ==> has_pair(out@, tmp[j].0, tmp[j].1),
                decreases tmp.len() - i,
            {
                let (b, c) = tmp[i];
                proof {
                    assert(pair_rng(tmp[i as int]));
                }
                let mut keep = true;
                let mut j: usize = 0;
                while j < nh && keep
                    invariant
                        j <= nh,
                        nh == h.len(),
                        keep ==> keeps(sy.gb@, sy.gc@, h@, j as int, (b, c)),
                        !keep ==> !keeps(sy.gb@, sy.gc@, h@, nh as int, (b, c)),
                    decreases nh - j,
                {
                    let g = h[j] as usize;
                    proof {
                        assert((h[j as int] as int) < sy.gb.len());
                    }
                    let b1 = comb12(&sy.gb[g], b);
                    let c1 = comb12(&sy.gc[g], c);
                    if b1 < b || (b1 == b && c1 < c) {
                        keep = false;
                        proof {
                            assert(plow(comb(sy.gb@[h@[j as int] as int]@, b, 12), comb(sy.gc@[h@[j as int] as int]@, c, 12), b, c));
                        }
                    }
                    j = j + 1;
                }
                if keep {
                    let ghost prev = out@;
                    out.push((b, c));
                    proof {
                        assert forall|j2: int| 0 <= j2 < i && keeps(sy.gb@, sy.gc@, h@, nh as int, #[trigger] tmp[j2]) implies has_pair(
                            out@,
                            tmp[j2].0,
                            tmp[j2].1,
                        ) by {
                            lemma_has_pair_push(prev, (b, c), tmp[j2].0, tmp[j2].1);
                        }
                        lemma_has_pair_push(prev, (b, c), b, c);
                    }
                }
                i = i + 1;
            }
            proof {
                assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] self.least(l as int, b2, c2) implies has_pair(
                    out@,
                    b2[l as int],
                    c2[l as int],
                ) by {
                    self.lemma_grules(l as int, b2, c2);
                    let pb = b2[l as int];
                    let pc = c2[l as int];
                    assert(has_pair(tmp@, pb, pc));
                    let j0 = choose|j0: int| 0 <= j0 < tmp.len() && tmp@[j0] == (pb, pc);
                    assert forall|j: int| 0 <= j < nh implies !plow(
                        comb(sy.gb@[#[trigger] h@[j] as int]@, pb, 12),
                        comb(sy.gc@[h@[j] as int]@, pc, 12),
                        pb,
                        pc,
                    ) by {
                        let g = h@[j] as int;
                        assert(nz_ok(sy.gb[g]@) && nz_ok(sy.gc[g]@));
                        assert(inv_ok(self.tb.ts@, sy.gb[g]@, sy.gc[g]@));
                        assert(self.lift.on ==> inv_ok(self.lift.full@, sy.gb[g]@, sy.gc[g]@));
                        self.lemma_sym_min(l as int, b2, c2, sy.gb[g]@, sy.gc[g]@);
                        assert(1 <= comb(sy.gc[g]@, pc, 12) < 4096);
                    }
                    assert(keeps(sy.gb@, sy.gc@, h@, nh as int, tmp[j0]));
                }
            }
        }
    }

    /// One child of a node: term l gets the pair (b, c), the search below it runs, and the assignment is taken back.
    /// When it ends without a completion and within the node limit, nothing that the search looks for has the pair
    /// (b, c) at l.
    #[verifier::loop_isolation(false)]
    pub fn branch(&mut self, sy: &Gl4, rt: &KRoot, l: usize, b: u16, c: u16, depth: usize)
        requires
            old(self).state_ok(),
            old(self).infs_ok(),
            old(self).saved_ok(0),
            old(self).syms(sy, rt),
            l < old(self).r,
            !abit(old(self).assigned, l as int),
            1 <= b < 4096,
            1 <= c < 4096,
            old(self).found ==> old(self).sol_valid(),
        ensures
            final(self).state_ok(),
            final(self).infs_ok(),
            final(self).saved_ok(0),
            final(self).frame(old(self)),
            final(self).restored(old(self)),
            final(self).found ==> final(self).sol_valid(),
            !final(self).found && !final(self).aborted ==> forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                old(self).inp(b2, c2) ==> (b2[l as int], c2[l as int]) != (b, c),
        decreases nfree(old(self).assigned, old(self).r as int), 0int,
    {
        let ghost pre = *self;
        let ghost r = self.r;
        let ghost asg0 = self.assigned;
        let ghost tl = l as u32;
        let ghost v = self.a[l as int] as int;
        self.apply(l, b, c);
        let ghost mid = *self;
        proof {
            assert(1 <= pre.a[l as int] < pre.tb.xl);
            assert(pre.infs_ok_off(l as int));
            pre.lemma_off_keeps(&mid, l as int, b, c, -1);
            lemma_nfree_assign(asg0, l as int, r as int);
            assert(mid.saved_ok(0));
            assert(mid.found ==> mid.sol_valid());
            assert(tl < 32 ==> ((asg0 | (1u32 << tl)) >> tl) & 1u32 == 1u32) by (bit_vector);
            assert(abit(mid.assigned, l as int));
        }
        proof {
            // the stored information of the functionals that l reaches is that of the residuals before the pair
            let xs = pre.tb.xs[v]@;
            assert forall|x: int| 1 <= x < mid.tb.xl && dot(mid.a[l as int], x as u16) implies #[trigger] mid.pinf_ok(
                x,
                mid.bsel[l as int],
                mid.csel[l as int],
            ) by {
                assert(dot(v as u16, x as u16));
                assert(among(xs, xs.len() as int, x));
                assert(mid.bsel[l as int] == b && mid.csel[l as int] == c);
                assert(mid.res[x]@ == add_outer(pre.res[x]@, b, c));
                assert(mid.inf[x] == pre.inf[x]);
                if mid.u[x] as int <= mid.inf[x].rk as int || (mid.inf[x].kf != 0 && mid.u[x] as int <= mid.inf[x].rk as int
                    + 2) {
                    pre.lemma_u_pos(l as int, x);
                    assert(mid.u[x] == pre.u[x] - 1);
                    assert(pre.inf_ok(x));
                    lemma_add_outer_twice(pre.res[x]@, b, c);
                    assert(add_outer(mid.res[x]@, b, c) =~= pre.res[x]@);
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger]
                        rank_witness(pre.res[x]@, bas, gk, gr, pre.inf[x].rk as nat);
                    assert(rank_witness(add_outer(mid.res[x]@, b, c), bas, gk, gr, mid.inf[x].rk as nat));
                }
            }
        }
        self.dfs(sy, rt, l, if depth < 1000 { depth + 1 } else { depth }, true);
        let ghost s_dfs = *self;
        proof {
            assert(abit(s_dfs.assigned, l as int));
            assert(s_dfs.bsel[l as int] == b && s_dfs.csel[l as int] == c);
        }
        self.unapply(l, b, c);
        proof {
            assert(tl < 32 && !(((asg0 >> tl) & 1u32) == 1u32) ==> ((asg0 | (1u32 << tl)) & !(1u32 << tl)) == asg0) by (bit_vector);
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
            let xs = pre.tb.xs[v]@;
            assert forall|x: int| 0 <= x < self.res.len() implies #[trigger] self.res[x]@ == pre.res[x]@ by {
                assert(pre.x_ok(x) || x == 0 || true);
                assert(mid.res[x]@ == (if among(xs, xs.len() as int, x) { add_outer(pre.res[x]@, b, c) } else { pre.res[x]@ }));
                assert(s_dfs.res[x]@ == mid.res[x]@);
                assert(self.res[x]@ == (if among(xs, xs.len() as int, x) { add_outer(s_dfs.res[x]@, b, c) } else { s_dfs.res[x]@ }));
                lemma_add_outer_twice(pre.res[x]@, b, c);
            }
            assert forall|x: int| 0 <= x < self.rest.len() implies #[trigger] self.rest[x]@ == pre.rest[x]@ by {
                assert(mid.rest[x]@ == (if among(xs, xs.len() as int, x) { add_outer(pre.rest[x]@, c, b) } else { pre.rest[x]@ }));
                assert(s_dfs.rest[x]@ == mid.rest[x]@);
                assert(self.rest[x]@ == (if among(xs, xs.len() as int, x) { add_outer(s_dfs.rest[x]@, c, b) } else { s_dfs.rest[x]@ }));
                lemma_add_outer_twice(pre.rest[x]@, c, b);
            }
            assert(self.u@ =~= pre.u@);
            self.lemma_restored_infs(&pre);
            // the pair (b, c) at l: the search below covers it
            if !self.found && !self.aborted {
                assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] pre.inp(b2, c2) implies (b2[l as int], c2[l as int]) != (b, c) by {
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
                        assert(completes32(mid.bsel@, mid.csel@, mid.assigned, b2, c2, r as int));
                        assert(mid.inp(b2, c2));
                        s_dfs.lemma_inp_frame(&mid, b2, c2);
                        assert(s_dfs.nc());
                    }
                }
            }
        }
    }

    /// ccore's dfs_from and node_body: the search below the node of the assigned terms.  `changed` is the term that
    /// the parent assigned (NOCH at the root): the information of its functionals is computed first.  The state is
    /// left as it was found.
    #[verifier::loop_isolation(false)]
    #[verifier::rlimit(60)]
    pub fn dfs(&mut self, sy: &Gl4, rt: &KRoot, changed: usize, depth: usize, pv: bool)
        requires
            old(self).state_ok(),
            old(self).saved_ok(0),
            old(self).syms(sy, rt),
            changed == NOCH ==> old(self).infs_ok() && old(self).at_rest(),
            changed != NOCH ==> changed < old(self).r && old(self).infs_ok_off(changed as int),
            changed != NOCH && pv ==> forall|x: int|
                1 <= x < old(self).tb.xl && dot(old(self).a[changed as int], x as u16) ==> #[trigger] old(self).pinf_ok(
                    x,
                    old(self).bsel[changed as int],
                    old(self).csel[changed as int],
                ),
            old(self).found ==> old(self).sol_valid(),
        ensures
            final(self).state_ok(),
            final(self).saved_ok(0),
            final(self).frame(old(self)),
            final(self).restored(old(self)),
            final(self).found ==> final(self).sol_valid(),
            !final(self).found && !final(self).aborted ==> final(self).nc(),
        decreases nfree(old(self).assigned, old(self).r as int), 1int,
    {
        let ghost pre = *self;
        if self.aborted || self.found {
            return;
        }
        if self.nodes >= self.maxnodes {
            self.aborted = true;
            proof {
                pre.lemma_same_but_flags(self);
            }
            return;
        }
        self.nodes = self.nodes + 1;
        let ghost base = *self;
        proof {
            pre.lemma_same_but_flags(self);
            if changed == NOCH {
                assert forall|x: int| 1 <= x < self.tb.xl implies #[trigger] self.inf_ok(x) by {
                    assert(pre.inf_ok(x));
                    pre.lemma_inf_keep(self, x);
                }
            } else {
                assert forall|x: int| 1 <= x < self.tb.xl && !dot(self.a[changed as int], x as u16) implies #[trigger] self.inf_ok(x) by {
                    assert(pre.inf_ok(x));
                    pre.lemma_inf_keep(self, x);
                }
            }
        }
        let r = self.r;
        let xl = self.tb.xl;
        proof {
            let rr = r as u32;
            assert(rr < 32 ==> (1u32 << rr) >= 1u32) by (bit_vector);
        }
        let full: u32 = if r == 32 { 0xffff_ffffu32 } else { (1u32 << (r as u32)) - 1 };
        proof {
            assert(full == full_mask(r as int));
            lemma_full(self.assigned, r as int);
        }
        if self.assigned == full {
            let mut x: usize = 1;
            while x < xl
                invariant
                    1 <= x <= xl,
                    forall|x2: int, y2: int| 1 <= x2 < x && 0 <= y2 < 12 ==> #[trigger] self.res[x2]@[y2] == 0u16,
                decreases xl - x,
            {
                let row = self.res[x];
                let mut y: usize = 0;
                while y < 12
                    invariant
                        y <= 12,
                        row@ == self.res[x as int]@,
                        forall|y2: int| 0 <= y2 < y ==> #[trigger] row@[y2] == 0u16,
                    decreases 12 - y,
                {
                    if row[y] != 0 {
                        proof {
                            self.lemma_leaf(x as int, y as int);
                        }
                        return;
                    }
                    y = y + 1;
                }
                x = x + 1;
            }
            // lift mode (stage S9b): a completion that has no small lift is not what the search looks for
            if self.lift.on {
                let nolift = check_no_lift(&self.lift.full, self.lift.v, &self.lift.reps, &self.bsel, &self.csel, self.r);
                if nolift {
                    proof {
                        self.lemma_leaf_nolift();
                    }
                    let ghost s1 = *self;
                    if self.lift_n < 0xffff_ffff_ffff_ffffu64 {
                        self.lift_n = self.lift_n + 1;
                    }
                    proof {
                        s1.lemma_hint(self, &pre);
                        assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] self.inp(b2, c2) by {
                            assert(self.inp(b2, c2) == s1.inp(b2, c2));
                        }
                    }
                    return;
                }
            }
            proof {
                self.lemma_leaf_found();
            }
            self.found = true;
            self.sol_b.clear();
            self.sol_c.clear();
            let mut t: usize = 0;
            while t < r
                invariant
                    t <= r,
                    self.sol_b.len() == t,
                    self.sol_c.len() == t,
                    forall|t2: int| 0 <= t2 < t ==> #[trigger] self.sol_b[t2] == self.bsel[t2],
                    forall|t2: int| 0 <= t2 < t ==> #[trigger] self.sol_c[t2] == self.csel[t2],
                    self.bsel@ == pre.bsel@,
                    self.csel@ == pre.csel@,
                decreases r - t,
            {
                let bv = self.bsel[t];
                let cv = self.csel[t];
                self.sol_b.push(bv);
                self.sol_c.push(cv);
                t = t + 1;
            }
            proof {
                assert(self.sol_b@ =~= self.bsel@);
                assert(self.sol_c@ =~= self.csel@);
                pre.lemma_same_but_flags(self);
            }
            return;
        }
        let sbase = self.saved.len();
        proof {
            assert(self.saved@.subrange(0, sbase as int) =~= pre.saved@);
        }
        if changed != NOCH {
            // most dead nodes of one parent have the same term without a candidate pair: first the functionals
            // that this term reaches and its test, then the others (ccore's lastdead; the node is dead exactly
            // when it was before)
            let t: usize = if depth < 40 { self.lastdead[depth] as usize } else { 255 };
            let ghost none = |x: int| false;
            if t < r && (self.assigned >> (t as u32)) & 1 == 0 {
                let at = self.a[t];
                proof {
                    if pv {
                        assert forall|x: int| 1 <= x < self.tb.xl && dot(self.a[changed as int], x as u16) implies #[trigger] self.pinf_ok(
                            x,
                            self.bsel[changed as int],
                            self.csel[changed as int],
                        ) by {
                            assert(pre.pinf_ok(x, pre.bsel[changed as int], pre.csel[changed as int]));
                            pre.lemma_pinf_keep(self, x, pre.bsel[changed as int], pre.csel[changed as int]);
                        }
                    }
                }
                self.update_sel(changed, sbase, at, 1, Ghost(pre.inf@), Ghost(pre.saved@), Ghost(none), pv);
                if self.count(t, 0) == 0 {
                    proof {
                        self.lemma_gdead(t as int);
                    }
                    let ghost s_end = *self;
                    self.restore(sbase);
                    proof {
                        s_end.lemma_same_core(self);
                        assert(self.saved@ =~= pre.saved@);
                        assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] self.inp(b2, c2) by {
                            assert(self.inp(b2, c2) == s_end.inp(b2, c2));
                        }
                    }
                    return;
                }
                let ghost done1 = |x: int| dot(at, x as u16);
                self.update_sel(changed, sbase, at, 0, Ghost(pre.inf@), Ghost(pre.saved@), Ghost(done1), false);
            } else {
                self.update_sel(changed, sbase, 0, 2, Ghost(pre.inf@), Ghost(pre.saved@), Ghost(none), false);
            }
        }
        let ghost node = *self;
        let run4 = depth < 40 && self.alive_run[depth] >= 4;
        let (chosen, dead) = self.choose(sy, rt, changed == NOCH, run4);
        let alive_now = chosen.is_some();
        match chosen {
            None => {},
            Some((l, sn)) => {
                let mut cand: Vec<(u16, u16)> = Vec::new();
                self.children(sy, rt, l, sn, &mut cand);
                if cand.len() >= 4 {
                    self.fill_info(l, sbase, Ghost(pre.inf@), Ghost(pre.saved@));
                }
                let ghost node1 = *self;
                proof {
                    assert(node1.frame(&node));
                }
                let mut i: usize = 0;
                while i < cand.len() && !self.found && !self.aborted
                    invariant
                        i <= cand.len(),
                        self.state_ok(),
                        self.infs_ok(),
                        self.saved_ok(0),
                        self.frame(&node),
                        self.restored(&node1),
                        self.found ==> self.sol_valid(),
                        forall|i2: int| 0 <= i2 < cand.len() ==> pair_rng(#[trigger] cand[i2]),
                        !self.found && !self.aborted ==> forall|b2: Seq<u16>, c2: Seq<u16>, i2: int|
                            #![trigger node.inp(b2, c2), cand[i2]]
                            0 <= i2 < i && node.inp(b2, c2) ==> (b2[l as int], c2[l as int]) != cand[i2],
                    decreases cand.len() - i,
                {
                    let (b, c) = cand[i];
                    let ghost s0 = *self;
                    proof {
                        assert(pair_rng(cand[i as int]));
                    }
                    self.branch(sy, rt, l, b, c, depth);
                    proof {
                        if !self.found && !self.aborted {
                            assert forall|b2: Seq<u16>, c2: Seq<u16>, i2: int|
                                #![trigger node.inp(b2, c2), cand[i2]]
                                0 <= i2 < i + 1 && node.inp(b2, c2) implies (b2[l as int], c2[l as int]) != cand[i2] by {
                                if i2 == i as int {
                                    s0.lemma_inp_frame(&node, b2, c2);
                                }
                            }
                        }
                    }
                    i = i + 1;
                }
                proof {
                    if !self.found && !self.aborted {
                        assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] self.inp(b2, c2) by {
                            if self.inp(b2, c2) {
                                self.lemma_inp_frame(&node, b2, c2);
                                let (b4, c4) = node.lemma_least_exists(l as int, b2, c2);
                                assert(node.least(l as int, b4, c4));
                                assert(has_pair(cand@, b4[l as int], c4[l as int]));
                                let i2 = choose|i2: int| 0 <= i2 < cand.len() && cand[i2] == (b4[l as int], c4[l as int]);
                                assert(i == cand.len());
                                assert(node.inp(b4, c4));
                            }
                        }
                    }
                }
            },
        }
        let ghost s_end = *self;
        self.restore(sbase);
        proof {
            s_end.lemma_same_core(self);
            assert(self.saved@ =~= pre.saved@);
            if !self.found && !self.aborted {
                assert(s_end.nc());
                assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] self.inp(b2, c2) by {
                    assert(self.inp(b2, c2) == s_end.inp(b2, c2));
                }
            }
        }
        // the hints for the next node of this depth
        if depth < 40 && dead < 255 {
            let ghost s2 = *self;
            self.lastdead[depth] = dead as u8;
            proof {
                s2.lemma_hint(self, &pre);
            }
        }
        if depth < 40 {
            let ghost s3 = *self;
            let ar = self.alive_run[depth];
            self.alive_run[depth] = if !alive_now { 0 } else if ar < 255 { ar + 1 } else { 255 };
            proof {
                s3.lemma_hint(self, &pre);
            }
        }
    }

    /// No predicate of the search reads the hints: a state that differs in them only has the same properties.
    pub proof fn lemma_hint(&self, other: &Kern, o: &Kern)
        requires
            other.tb == self.tb,
            other.r == self.r,
            other.a == self.a,
            other.lift == self.lift,
            other.grp == self.grp,
            other.gsz == self.gsz,
            other.res == self.res,
            other.rest == self.rest,
            other.u == self.u,
            other.inf == self.inf,
            other.assigned == self.assigned,
            other.bsel == self.bsel,
            other.csel == self.csel,
            other.saved == self.saved,
            other.nodes == self.nodes,
            other.maxnodes == self.maxnodes,
            other.aborted == self.aborted,
            other.found == self.found,
            other.sol_b == self.sol_b,
            other.sol_c == self.sol_c,
            other.opt == self.opt,
        ensures
            self.state_ok() ==> other.state_ok(),
            self.saved_ok(0) ==> other.saved_ok(0),
            self.infs_ok() ==> other.infs_ok(),
            self.at_rest() ==> other.at_rest(),
            self.frame(o) ==> other.frame(o),
            self.restored(o) ==> other.restored(o),
            self.sol_valid() ==> other.sol_valid(),
            self.nc() ==> other.nc(),
    {
        if self.state_ok() {
            assert forall|x: int| 1 <= x < other.tb.xl implies #[trigger] other.x_ok(x) by {
                assert(self.x_ok(x));
            }
        }
        if self.infs_ok() {
            assert forall|x: int| 1 <= x < other.tb.xl implies #[trigger] other.inf_ok(x) by {
                assert(self.inf_ok(x));
            }
        }
        if self.nc() {
            assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] other.inp(b2, c2) by {
                assert(other.inp(b2, c2) == self.inp(b2, c2));
            }
        }
    }

    /// One instance from a state at rest.  0: no completion; 1: a completion was found (sol_b, sol_c); 2: the node
    /// limit was reached; 3: not an instance of this target (more than 32 first factors, or one outside [1, xl)).
    /// With the rule for equal first factors on, the answer 0 says "no completion" under the premise of the rule: no
    /// instance with fewer first factors has a completion.  The premise is not required of the caller, who may
    /// have it only under a hypothesis of his own theorem (the ladder has it under the premise on Tomar's table).
    #[verifier::loop_isolation(false)]
    pub fn solve(&mut self, sy: &Gl4, rt: &KRoot, inst: &Vec<u16>) -> (v: u8)
        requires
            old(self).at_rest(),
            old(self).syms(sy, rt),
        ensures
            final(self).at_rest(),
            final(self).tb == old(self).tb,
            final(self).maxnodes == old(self).maxnodes,
            final(self).opt == old(self).opt,
            final(self).lift == old(self).lift,
            v == 0 && !old(self).lift.on && (old(self).opt.gauge ==> short_free(old(self).tb.ts@, old(self).tb.xl as int, inst.len() as int))
                ==> !has_completion(old(self).tb.ts@, inst@),
            v == 0 && old(self).lift.on ==> !has_lift_completion(
                old(self).tb.ts@,
                inst@,
                old(self).lift.full@,
                old(self).lift.v,
                old(self).lift.reps@,
            ),
            v == 1 ==> final(self).a@ == inst@ && final(self).sol_valid(),
    {
        if inst.len() > 32 {
            return 3;
        }
        // lift mode (stage S9b): without the rule for equal first factors, at most 31 terms, a full target of 108 rows
        if self.lift.on && (self.opt.gauge || inst.len() > 31 || self.lift.full.len() != 108) {
            return 3;
        }
        let mut l: usize = 0;
        while l < inst.len()
            invariant
                l <= inst.len(),
                forall|l2: int| 0 <= l2 < l ==> 1 <= #[trigger] inst[l2] < self.tb.xl,
                *self == *old(self),
            decreases inst.len() - l,
        {
            if inst[l] == 0 || inst[l] as usize >= self.tb.xl {
                return 3;
            }
            l = l + 1;
        }
        let ok = self.load(inst);
        let ghost s0 = *self;
        if !ok {
            proof {
                self.lemma_root_theorem(inst@);
                lemma_lift_comp_comp(self.tb.ts@, inst@, self.lift.full@, self.lift.v, self.lift.reps@);
            }
            return 0;
        }
        let ghost s1 = *self;
        self.lastdead = [255u8; 40];
        self.alive_run = [0u8; 40];
        proof {
            s1.lemma_hint(self, &s1);
        }
        self.dfs(sy, rt, NOCH, 0, false);
        proof {
            assert forall|x: int| 0 <= x < self.tb.xl implies #[trigger] self.res[x]@ == self.tb.tx[x]@ by {
                assert(self.res[x]@ == s0.res[x]@);
            }
            assert forall|x: int| 0 <= x < self.tb.xl implies #[trigger] self.rest[x]@ == self.tb.txt[x]@ by {
                assert(self.rest[x]@ == s0.rest[x]@);
            }
        }
        if self.found {
            1
        } else if self.aborted {
            2
        } else {
            proof {
                if self.lift.on {
                    self.lemma_root_nc_lift(inst@);
                } else if self.prem() {
                    self.lemma_root_nc(inst@);
                }
            }
            0
        }
    }

    /// With no term assigned, a search that has nothing to look for says that the instance has no completion: a
    /// completion has a normal form when no shorter instance has a completion (gauge.rs).
    proof fn lemma_root_nc(&self, inst: Seq<u16>)
        requires
            self.state_ok(),
            self.assigned == 0,
            self.a@ == inst,
            self.nc(),
            !self.lift.on,
            self.opt.gauge ==> short_free(self.tb.ts@, self.tb.xl as int, self.r as int),
        ensures
            !has_completion(self.tb.ts@, inst),
    {
        let r = self.r as int;
        if has_completion(self.tb.ts@, inst) {
            let (b, c) = choose|b: Seq<u16>, c: Seq<u16>| completion_of(self.tb.ts@, inst, b, c);
            assert forall|t: int| 0 <= t < r implies !#[trigger] abit(self.assigned, t) by {
                let tt = t as u32;
                assert((0u32 >> tt) & 1u32 == 0u32) by (bit_vector);
            }
            if self.opt.gauge {
                let fr = |t: int| true;
                let (b1, c1) = lemma_normalize(self.tb.ts@, inst, b, c, r, self.tb.xl as int, fr);
                assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] c1[t] < 4096 by {
                    assert(1 <= b1[t] < 4096);
                }
                assert forall|t1: int, t2: int| 0 <= t1 < t2 < r && inst[t1] == inst[t2] implies #[trigger] gpair_ok(b1, t1, t2) by {
                    assert(fr(t1) && fr(t2));
                }
                assert(self.inp(b1, c1));
            } else {
                assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] c[t] < 4096 by {
                    assert(1 <= b[t] < 4096);
                }
                assert(self.inp(b, c));
            }
        }
    }

    /// Lift mode: with no term assigned, a search that has nothing to look for says that the instance has no
    /// completion with a small lift.
    proof fn lemma_root_nc_lift(&self, inst: Seq<u16>)
        requires
            self.state_ok(),
            self.assigned == 0,
            self.a@ == inst,
            self.nc(),
            self.lift.on,
            !self.opt.gauge,
            self.r <= 31,
            self.lift.full@.len() == 108,
        ensures
            !has_lift_completion(self.tb.ts@, inst, self.lift.full@, self.lift.v, self.lift.reps@),
    {
        let r = self.r as int;
        if has_lift_completion(self.tb.ts@, inst, self.lift.full@, self.lift.v, self.lift.reps@) {
            let (b, c) = choose|b: Seq<u16>, c: Seq<u16>| #[trigger] completion_of(self.tb.ts@, inst, b, c) && small_lift(
                self.lift.full@,
                self.lift.v,
                self.lift.reps@,
                b,
                c,
                inst.len() as int,
            );
            assert forall|t: int| 0 <= t < r implies !#[trigger] abit(self.assigned, t) by {
                let tt = t as u32;
                assert((0u32 >> tt) & 1u32 == 0u32) by (bit_vector);
            }
            assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] c[t] < 4096 by {
                assert(1 <= b[t] < 4096);
            }
            assert(self.inp(b, c));
        }
    }

    /// With no term assigned, "no decomposition completes the assigned terms" says that the instance has no
    /// completion.
    proof fn lemma_root_theorem(&self, inst: Seq<u16>)
        requires
            self.state_ok(),
            self.assigned == 0,
            self.a@ == inst,
            self.no_completion(),
        ensures
            !has_completion(self.tb.ts@, inst),
    {
        if has_completion(self.tb.ts@, inst) {
            let (b, c) = choose|b: Seq<u16>, c: Seq<u16>| completion_of(self.tb.ts@, inst, b, c);
            assert forall|t: int| 0 <= t < self.r implies !#[trigger] abit(self.assigned, t) by {
                let tt = t as u32;
                assert((0u32 >> tt) & 1u32 == 0u32) by (bit_vector);
            }
            assert forall|t: int| 0 <= t < self.r implies 1 <= #[trigger] c[t] < 4096 by {
                assert(1 <= b[t] < 4096);
            }
            assert(completes32(self.bsel@, self.csel@, self.assigned, b, c, self.r as int));
        }
    }

    /// state_ok does not read the flags, the node count and the found solution.
    proof fn lemma_same_but_flags(&self, other: &Kern)
        requires
            self.state_ok(),
            self.tb == other.tb,
            self.r == other.r,
            self.a@ == other.a@,
            self.grp@ == other.grp@,
            self.gsz@ == other.gsz@,
            self.res@ == other.res@,
            self.rest@ == other.rest@,
            self.u@ == other.u@,
            self.inf.len() == other.inf.len(),
            self.assigned == other.assigned,
            self.bsel@ == other.bsel@,
            self.csel@ == other.csel@,
        ensures
            other.state_ok(),
    {
        assert forall|x: int| 1 <= x < other.tb.xl implies #[trigger] other.x_ok(x) by {
            assert(self.x_ok(x));
        }
    }
}

} // verus!
