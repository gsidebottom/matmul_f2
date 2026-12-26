//! Pieces of one leaf (2026-12-25): the completion search of one hard leaf, cut into pieces for many threads.
//!
//! A piece of a leaf is a path from the root of its completion search: a list of steps (a term and its pair).  The
//! search of a piece (`Kern::solve_piece`) assigns the steps of its path one after the other, each as `branch`
//! assigns a pair, and then searches the node at the end of the path as `dfs` does.  The expansion of a piece lists
//! the children of that node instead: the pairs of the term that `choose` picks there, as `children` lists them.
//!
//! What a piece looks for (`piece_inp`): a completion of the instance (in normal form when the rule for equal first
//! factors is on, under the premise of that rule) with the pairs of the path.  The search of a piece that answers
//! 0 says that the piece has none; the expansion that answers 0 says that a piece that has one has a child that has
//! one.  A leaf with a completion has a root piece with one (`lemma_leaf_piece`).  So when every piece of a list that
//! came from the root by expansions is refuted, the leaf is refuted, whatever the order of the pieces and whatever
//! thread searched them.  The paths come from expansions, but each step is checked when it is taken (a term that is
//! assigned already, or a pair out of range: the answer 3 and no claim).

use vstd::prelude::*;
use crate::resid::*;
use crate::kterm::*;
use crate::kstate::*;
use crate::kinf::*;
use crate::kcand::*;
use crate::kgauge::*;
use crate::gauge::*;
use crate::ksym::*;
use crate::kroot::*;
use crate::ksearch::*;
#[cfg(verus_keep_ghost)]
use crate::top::{completion_of, has_completion};

verus! {

/// A step of a path: a term and its pair (b, c).
pub type Step = (u16, u16, u16);

/// The pair of (b2, c2) at the term of the step is the pair of the step.
pub open spec fn kid_pair(s: Step, b2: Seq<u16>, c2: Seq<u16>) -> bool {
    b2[s.0 as int] == s.1 && c2[s.0 as int] == s.2
}

/// The steps of the path from index i on have the pairs of (b2, c2).
pub open spec fn matches(path: Seq<Step>, i: int, b2: Seq<u16>, c2: Seq<u16>) -> bool {
    forall|k: int| i <= k < path.len() ==> kid_pair(#[trigger] path[k], b2, c2)
}

/// **What the search of a piece looks for**: a completion of the instance on the target ts, in normal form when the
/// rule for equal first factors is on (gauge), under the premise of that rule, with the pairs of the path.
pub open spec fn piece_inp(ts: Seq<u16>, xl: int, gauge: bool, inst: Seq<u16>, path: Seq<Step>, b2: Seq<u16>, c2: Seq<u16>) -> bool {
    let r = inst.len() as int;
    &&& b2.len() == r
    &&& c2.len() == r
    &&& forall|t: int| 0 <= t < r ==> 1 <= #[trigger] b2[t] < 4096
    &&& forall|t: int| 0 <= t < r ==> 1 <= #[trigger] c2[t] < 4096
    &&& is_decomp32(ts, inst, b2, c2, r)
    &&& (gauge ==> normal_all(inst, b2, r))
    &&& (gauge ==> short_free(ts, xl, r))
    &&& matches(path, 0, b2, c2)
}

/// The piece has something to look for.
pub open spec fn piece_has(ts: Seq<u16>, xl: int, gauge: bool, inst: Seq<u16>, path: Seq<Step>) -> bool {
    exists|b2: Seq<u16>, c2: Seq<u16>| #[trigger] piece_inp(ts, xl, gauge, inst, path, b2, c2)
}

/// The step at index i and the steps after it.
pub proof fn lemma_matches_step(path: Seq<Step>, i: int, b2: Seq<u16>, c2: Seq<u16>)
    requires
        0 <= i < path.len(),
    ensures
        matches(path, i, b2, c2) == (kid_pair(path[i], b2, c2) && matches(path, i + 1, b2, c2)),
{
    if kid_pair(path[i], b2, c2) && matches(path, i + 1, b2, c2) {
        assert forall|k: int| i <= k < path.len() implies kid_pair(#[trigger] path[k], b2, c2) by {
            if k > i {
                assert(i + 1 <= k);
            }
        }
    }
}

/// One step more at the end of a path.
pub proof fn lemma_matches_push(path: Seq<Step>, s: Step, b2: Seq<u16>, c2: Seq<u16>)
    ensures
        matches(path.push(s), 0, b2, c2) == (matches(path, 0, b2, c2) && kid_pair(s, b2, c2)),
{
    let p2 = path.push(s);
    if matches(p2, 0, b2, c2) {
        assert forall|k: int| 0 <= k < path.len() implies kid_pair(#[trigger] path[k], b2, c2) by {
            assert(p2[k] == path[k]);
        }
        assert(p2[path.len() as int] == s);
    }
    if matches(path, 0, b2, c2) && kid_pair(s, b2, c2) {
        assert forall|k: int| 0 <= k < p2.len() implies kid_pair(#[trigger] p2[k], b2, c2) by {
            if k < path.len() {
                assert(p2[k] == path[k]);
            }
        }
    }
}

/// **A leaf with a completion has a root piece with one**: a completion in normal form when the rule for equal
/// first factors is on (gauge.rs), as `lemma_root_nc` of the search takes it.
pub proof fn lemma_leaf_piece(ts: Seq<u16>, xl: int, gauge: bool, inst: Seq<u16>)
    requires
        inst.len() <= 32,
        forall|t: int| 0 <= t < inst.len() ==> 1 <= #[trigger] inst[t] < xl,
        has_completion(ts, inst),
        gauge ==> short_free(ts, xl, inst.len() as int),
    ensures
        piece_has(ts, xl, gauge, inst, Seq::<Step>::empty()),
{
    let r = inst.len() as int;
    let e = Seq::<Step>::empty();
    let (b, c) = choose|b: Seq<u16>, c: Seq<u16>| completion_of(ts, inst, b, c);
    if gauge {
        let fr = |t: int| true;
        let (b1, c1) = lemma_normalize(ts, inst, b, c, r, xl, fr);
        assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] c1[t] < 4096 by {
            assert(1 <= b1[t] < 4096);
        }
        assert forall|t1: int, t2: int| 0 <= t1 < t2 < r && inst[t1] == inst[t2] implies #[trigger] gpair_ok(b1, t1, t2) by {
            assert(fr(t1) && fr(t2));
        }
        assert(piece_inp(ts, xl, gauge, inst, e, b1, c1));
    } else {
        assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] c[t] < 4096 by {
            assert(1 <= b[t] < 4096);
        }
        assert(piece_inp(ts, xl, gauge, inst, e, b, c));
    }
}

impl Kern {
    /// At the root (nothing assigned), what the search looks for with the pairs of a path is what the piece of the
    /// path looks for.
    pub proof fn lemma_root_piece(&self, path: Seq<Step>, b2: Seq<u16>, c2: Seq<u16>)
        requires
            self.assigned == 0,
            self.r == self.a.len(),
            !self.lift.on,
        ensures
            (self.inp(b2, c2) && matches(path, 0, b2, c2)) == piece_inp(
                self.tb.ts@,
                self.tb.xl as int,
                self.opt.gauge,
                self.a@,
                path,
                b2,
                c2,
            ),
    {
        assert forall|t: int| 0 <= t < self.r implies !#[trigger] abit(self.assigned, t) by {
            let tt = t as u32;
            assert((0u32 >> tt) & 1u32 == 0u32) by (bit_vector);
        }
    }

    /// No completion that the search of this node looks for has the pairs of the path from index i on.
    pub open spec fn none_on(&self, path: Seq<Step>, i: int) -> bool {
        forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] self.inp(b2, c2) ==> !matches(path, i, b2, c2)
    }

    /// When the search of this node looks for a completion with the pairs of the path from index i on, it looks
    /// for one with those pairs and the pair of a kid from index j0 on.
    pub open spec fn kids_cover(&self, path: Seq<Step>, i: int, kids: Seq<Step>, j0: int) -> bool {
        forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            self.inp(b2, c2) && matches(path, i, b2, c2) ==> exists|j: int, b4: Seq<u16>, c4: Seq<u16>|
                #![trigger kids[j], self.inp(b4, c4)]
                j0 <= j < kids.len() && self.inp(b4, c4) && matches(path, i, b4, c4) && kid_pair(kids[j], b4, c4)
    }

    /// **The children of a node**: the pairs of the term that `choose` picks, as `children` lists them, appended to
    /// kids as steps.  A node with every term assigned is searched (`dfs`) and has no child.
    #[verifier::loop_isolation(false)]
    pub fn expand_node(&mut self, sy: &Gl4, rt: &KRoot, changed: usize, depth: usize, kids: &mut Vec<Step>)
        requires
            old(self).state_ok(),
            old(self).saved_ok(0),
            old(self).syms(sy, rt),
            changed == NOCH ==> old(self).infs_ok() && old(self).at_rest(),
            changed != NOCH ==> changed < old(self).r && old(self).infs_ok_off(changed as int),
            old(self).found ==> old(self).sol_valid(),
        ensures
            final(self).state_ok(),
            final(self).saved_ok(0),
            final(self).frame(old(self)),
            final(self).restored(old(self)),
            final(self).found ==> final(self).sol_valid(),
            final(kids).len() >= old(kids).len(),
            forall|j: int| 0 <= j < old(kids).len() ==> #[trigger] final(kids)[j] == old(kids)[j],
            !final(self).found && !final(self).aborted ==> old(self).kids_cover(
                Seq::<Step>::empty(),
                0,
                final(kids)@,
                old(kids).len() as int,
            ),
    {
        let ghost pre = *self;
        let ghost k0 = kids@;
        let ghost e = Seq::<Step>::empty();
        if self.aborted || self.found {
            return;
        }
        let r = self.r;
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
            // every term assigned: the search of the node says whether it is a completion
            self.dfs(sy, rt, changed, depth, false);
            proof {
                if !self.found && !self.aborted {
                    assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] pre.inp(b2, c2) && matches(e, 0, b2, c2) implies exists|j: int, b4: Seq<u16>, c4: Seq<u16>|
                        #![trigger kids@[j], pre.inp(b4, c4)]
                        k0.len() <= j < kids@.len() && pre.inp(b4, c4) && matches(e, 0, b4, c4) && kid_pair(kids@[j], b4, c4) by {
                        self.lemma_inp_frame(&pre, b2, c2);
                        assert(!self.inp(b2, c2));
                    }
                }
            }
            return;
        }
        let sbase = self.saved.len();
        proof {
            assert(self.saved@.subrange(0, sbase as int) =~= pre.saved@);
        }
        if changed != NOCH {
            let ghost none = |x: int| false;
            self.update_sel(changed, sbase, 0, 2, Ghost(pre.inf@), Ghost(pre.saved@), Ghost(none), false);
        }
        let ghost node = *self;
        proof {
            assert forall|x: int| 1 <= x < self.tb.xl implies #[trigger] self.inf_ok(x) by {
                if changed == NOCH {
                    assert(pre.inf_ok(x));
                }
            }
            assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] node.inp(b2, c2) == pre.inp(b2, c2) by {}
        }
        let (chosen, _dead) = self.choose(sy, rt, changed == NOCH, false);
        match chosen {
            None => {
                proof {
                    assert(node.nc());
                    assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] pre.inp(b2, c2) by {
                        assert(node.inp(b2, c2) == pre.inp(b2, c2));
                    }
                }
            },
            Some((l, sn)) => {
                let mut cand: Vec<(u16, u16)> = Vec::new();
                self.children(sy, rt, l, sn, &mut cand);
                let n0 = kids.len();
                let mut i: usize = 0;
                while i < cand.len()
                    invariant
                        i <= cand.len(),
                        n0 == k0.len(),
                        kids.len() == n0 + i,
                        l < 32,
                        forall|j: int| 0 <= j < n0 ==> #[trigger] kids@[j] == k0[j],
                        forall|i2: int| 0 <= i2 < i ==> #[trigger] kids@[n0 + i2] == (l as u16, cand@[i2].0, cand@[i2].1),
                    decreases cand.len() - i,
                {
                    let (bb, cc) = cand[i];
                    kids.push((l as u16, bb, cc));
                    proof {
                        assert(kids@[n0 + i] == (l as u16, cand@[i as int].0, cand@[i as int].1));
                    }
                    i = i + 1;
                }
                proof {
                    assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] pre.inp(b2, c2) && matches(e, 0, b2, c2) implies exists|j: int, b4: Seq<u16>, c4: Seq<u16>|
                        #![trigger kids@[j], pre.inp(b4, c4)]
                        k0.len() <= j < kids@.len() && pre.inp(b4, c4) && matches(e, 0, b4, c4) && kid_pair(kids@[j], b4, c4) by {
                        assert(node.inp(b2, c2));
                        let (b4, c4) = node.lemma_least_exists(l as int, b2, c2);
                        assert(node.least(l as int, b4, c4));
                        assert(has_pair(cand@, b4[l as int], c4[l as int]));
                        let i2 = choose|i2: int| 0 <= i2 < cand.len() && cand@[i2] == (b4[l as int], c4[l as int]);
                        let j = n0 + i2;
                        assert(kids@[j] == (l as u16, cand@[i2].0, cand@[i2].1));
                        assert(pre.inp(b4, c4));
                        assert(kid_pair(kids@[j], b4, c4));
                        assert(matches(e, 0, b4, c4));
                    }
                }
            },
        }
        let ghost s_end = *self;
        self.restore(sbase);
        proof {
            s_end.lemma_same_core(self);
            assert(self.saved@ =~= pre.saved@);
            assert(!self.found && !self.aborted);
            assert(pre.kids_cover(e, 0, kids@, k0.len() as int));
        }
    }

    /// **The search of a piece below a node**: the steps of the path from index pi on, each assigned as `branch`
    /// assigns a pair, then at the end of the path the search of the node (expand false) or its children (expand
    /// true, appended to kids).  False: a step that cannot be taken (its term is assigned, or its pair is out of
    /// range); then no claim.
    #[verifier::loop_isolation(false)]
    pub fn dfs_path(
        &mut self,
        sy: &Gl4,
        rt: &KRoot,
        changed: usize,
        depth: usize,
        path: &Vec<Step>,
        pi: usize,
        expand: bool,
        kids: &mut Vec<Step>,
    ) -> (ok: bool)
        requires
            old(self).state_ok(),
            old(self).saved_ok(0),
            old(self).syms(sy, rt),
            changed == NOCH ==> old(self).infs_ok() && old(self).at_rest(),
            changed != NOCH ==> changed < old(self).r && old(self).infs_ok_off(changed as int),
            old(self).found ==> old(self).sol_valid(),
            pi <= path.len(),
        ensures
            final(self).state_ok(),
            final(self).saved_ok(0),
            final(self).frame(old(self)),
            final(self).restored(old(self)),
            final(self).found ==> final(self).sol_valid(),
            final(kids).len() >= old(kids).len(),
            forall|j: int| 0 <= j < old(kids).len() ==> #[trigger] final(kids)[j] == old(kids)[j],
            ok && !final(self).found && !final(self).aborted && !expand ==> old(self).none_on(path@, pi as int),
            ok && !final(self).found && !final(self).aborted && expand ==> old(self).kids_cover(
                path@,
                pi as int,
                final(kids)@,
                old(kids).len() as int,
            ),
        decreases nfree(old(self).assigned, old(self).r as int), 2int,
    {
        let ghost pre = *self;
        let ghost k0 = kids@;
        let ghost e = Seq::<Step>::empty();
        if self.aborted || self.found {
            return true;
        }
        if pi == path.len() {
            if !expand {
                self.dfs(sy, rt, changed, depth, false);
                proof {
                    if !self.found && !self.aborted {
                        assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] pre.inp(b2, c2) implies !matches(path@, pi as int, b2, c2) by {
                            self.lemma_inp_frame(&pre, b2, c2);
                            assert(!self.inp(b2, c2));
                        }
                    }
                }
            } else {
                self.expand_node(sy, rt, changed, depth, kids);
                proof {
                    if !self.found && !self.aborted {
                        assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] pre.inp(b2, c2) && matches(path@, pi as int, b2, c2) implies exists|j: int, b4: Seq<u16>, c4: Seq<u16>|
                            #![trigger kids@[j], pre.inp(b4, c4)]
                            k0.len() <= j < kids@.len() && pre.inp(b4, c4) && matches(path@, pi as int, b4, c4) && kid_pair(kids@[j], b4, c4) by {
                            assert(matches(e, 0, b2, c2));
                            let (j, b4, c4) = choose|j: int, b4: Seq<u16>, c4: Seq<u16>|
                                #![trigger kids@[j], pre.inp(b4, c4)]
                                k0.len() <= j < kids@.len() && pre.inp(b4, c4) && matches(e, 0, b4, c4) && kid_pair(kids@[j], b4, c4);
                            assert(matches(path@, pi as int, b4, c4));
                        }
                    }
                }
            }
            return true;
        }
        // a step of the path: first the information of the term that the parent assigned, as dfs does it
        let sbase = self.saved.len();
        proof {
            assert(self.saved@.subrange(0, sbase as int) =~= pre.saved@);
        }
        if changed != NOCH {
            let ghost none = |x: int| false;
            self.update_sel(changed, sbase, 0, 2, Ghost(pre.inf@), Ghost(pre.saved@), Ghost(none), false);
        }
        let ghost node = *self;
        proof {
            assert forall|x: int| 1 <= x < self.tb.xl implies #[trigger] self.inf_ok(x) by {
                if changed == NOCH {
                    assert(pre.inf_ok(x));
                }
            }
            assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] node.inp(b2, c2) == pre.inp(b2, c2) by {}
        }
        let st = path[pi];
        let l = st.0 as usize;
        let b = st.1;
        let c = st.2;
        let mut ok = false;
        if l < self.r && (self.assigned >> (l as u32)) & 1u32 != 1u32 && 1 <= b && b < 4096 && 1 <= c && c < 4096 {
            ok = self.branch_path(sy, rt, l, b, c, depth, path, pi + 1, expand, kids);
        }
        let ghost s_br = *self;
        let ghost kb = kids@;
        let ghost s_end = *self;
        self.restore(sbase);
        proof {
            s_end.lemma_same_core(self);
            assert(self.saved@ =~= pre.saved@);
            if ok && !self.found && !self.aborted {
                assert(l == path@[pi as int].0 as int);
                if !expand {
                    assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] pre.inp(b2, c2) implies !matches(path@, pi as int, b2, c2) by {
                        if matches(path@, pi as int, b2, c2) {
                            lemma_matches_step(path@, pi as int, b2, c2);
                            assert(kid_pair(path@[pi as int], b2, c2));
                            assert(node.inp(b2, c2));
                        }
                    }
                } else {
                    assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] pre.inp(b2, c2) && matches(path@, pi as int, b2, c2) implies exists|j: int, b4: Seq<u16>, c4: Seq<u16>|
                        #![trigger kids@[j], pre.inp(b4, c4)]
                        k0.len() <= j < kids@.len() && pre.inp(b4, c4) && matches(path@, pi as int, b4, c4) && kid_pair(kids@[j], b4, c4) by {
                        lemma_matches_step(path@, pi as int, b2, c2);
                        assert(kid_pair(path@[pi as int], b2, c2));
                        assert(node.inp(b2, c2));
                        let (j, b4, c4) = choose|j: int, b4: Seq<u16>, c4: Seq<u16>|
                            #![trigger kids@[j], node.inp(b4, c4)]
                            k0.len() <= j < kids@.len() && node.inp(b4, c4) && b4[l as int] == b && c4[l as int] == c && matches(
                                path@,
                                pi + 1,
                                b4,
                                c4,
                            ) && kid_pair(kids@[j], b4, c4);
                        lemma_matches_step(path@, pi as int, b4, c4);
                        assert(pre.inp(b4, c4));
                    }
                }
            }
        }
        ok
    }

    /// The step (l, b, c) of a path, then the rest of the path from index pi on (`dfs_path`); the state is left as
    /// it was found, as `branch` leaves it.
    pub fn branch_path(
        &mut self,
        sy: &Gl4,
        rt: &KRoot,
        l: usize,
        b: u16,
        c: u16,
        depth: usize,
        path: &Vec<Step>,
        pi: usize,
        expand: bool,
        kids: &mut Vec<Step>,
    ) -> (ok: bool)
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
            pi <= path.len(),
        ensures
            final(self).state_ok(),
            final(self).infs_ok(),
            final(self).saved_ok(0),
            final(self).frame(old(self)),
            final(self).restored(old(self)),
            final(self).found ==> final(self).sol_valid(),
            final(kids).len() >= old(kids).len(),
            forall|j: int| 0 <= j < old(kids).len() ==> #[trigger] final(kids)[j] == old(kids)[j],
            ok && !final(self).found && !final(self).aborted && !expand ==> forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                old(self).inp(b2, c2) && b2[l as int] == b && c2[l as int] == c ==> !matches(path@, pi as int, b2, c2),
            ok && !final(self).found && !final(self).aborted && expand ==> forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                old(self).inp(b2, c2) && b2[l as int] == b && c2[l as int] == c && matches(path@, pi as int, b2, c2) ==> exists|
                j: int,
                b4: Seq<u16>,
                c4: Seq<u16>,
            |
                #![trigger final(kids)@[j], old(self).inp(b4, c4)]
                old(kids).len() <= j < final(kids)@.len() && old(self).inp(b4, c4) && b4[l as int] == b && c4[l as int] == c
                    && matches(path@, pi as int, b4, c4) && kid_pair(final(kids)@[j], b4, c4),
        decreases nfree(old(self).assigned, old(self).r as int), 0int,
    {
        let ghost pre = *self;
        let ghost r = self.r;
        let ghost asg0 = self.assigned;
        let ghost tl = l as u32;
        let ghost v = self.a[l as int] as int;
        let ghost k0 = kids@;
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
        let ok = self.dfs_path(sy, rt, l, if depth < 1000 { depth + 1 } else { depth }, path, pi, expand, kids);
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
            // what mid looks for: what pre looks for with the pair (b, c) at l
            assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger] pre.inp(b2, c2) && b2[l as int] == b && c2[l as int] == c implies mid.inp(b2, c2) by {
                assert forall|t: int| 0 <= t < r && abit(mid.assigned, t) implies #[trigger] b2[t] == mid.bsel@[t] by {
                    let tt = t as u32;
                    assert(tt < 32 && tl < 32 ==> ((((asg0 | (1u32 << tl)) >> tt) & 1u32) == 1u32) == ((((asg0 >> tt) & 1u32) == 1u32)
                        || tt == tl)) by (bit_vector);
                }
                assert forall|t: int| 0 <= t < r && abit(mid.assigned, t) implies #[trigger] c2[t] == mid.csel@[t] by {
                    let tt = t as u32;
                    assert(tt < 32 && tl < 32 ==> ((((asg0 | (1u32 << tl)) >> tt) & 1u32) == 1u32) == ((((asg0 >> tt) & 1u32) == 1u32)
                        || tt == tl)) by (bit_vector);
                }
                assert(completes32(mid.bsel@, mid.csel@, mid.assigned, b2, c2, r as int));
            }
            assert forall|b4: Seq<u16>, c4: Seq<u16>| #[trigger] mid.inp(b4, c4) implies pre.inp(b4, c4) && b4[l as int] == b && c4[l as int] == c by {
                assert(mid.bsel@[l as int] == b && mid.csel@[l as int] == c);
                assert forall|t: int| 0 <= t < r && abit(pre.assigned, t) implies #[trigger] b4[t] == pre.bsel@[t] by {
                    let tt = t as u32;
                    assert(tt < 32 && tl < 32 && (((asg0 >> tt) & 1u32) == 1u32) && !(((asg0 >> tl) & 1u32) == 1u32)
                        ==> ((((asg0 | (1u32 << tl)) >> tt) & 1u32) == 1u32) && tt != tl) by (bit_vector);
                    assert(abit(mid.assigned, t));
                }
                assert forall|t: int| 0 <= t < r && abit(pre.assigned, t) implies #[trigger] c4[t] == pre.csel@[t] by {
                    let tt = t as u32;
                    assert(tt < 32 && tl < 32 && (((asg0 >> tt) & 1u32) == 1u32) && !(((asg0 >> tl) & 1u32) == 1u32)
                        ==> ((((asg0 | (1u32 << tl)) >> tt) & 1u32) == 1u32) && tt != tl) by (bit_vector);
                    assert(abit(mid.assigned, t));
                }
                assert(completes32(pre.bsel@, pre.csel@, pre.assigned, b4, c4, r as int));
            }
        }
        ok
    }

    /// **A piece of a leaf**: the instance inst and the path; with expand false the search of the piece, with
    /// expand true its children (in kids, which is cleared first).  0: the claim; 1: a completion was found; 2: the
    /// node limit; 3: not an instance, or a step of the path that cannot be taken.
    pub fn solve_piece(&mut self, sy: &Gl4, rt: &KRoot, inst: &Vec<u16>, path: &Vec<Step>, expand: bool, kids: &mut Vec<Step>) -> (v: u8)
        requires
            old(self).at_rest(),
            old(self).syms(sy, rt),
            !old(self).lift.on,
        ensures
            final(self).lift == old(self).lift,
            final(self).at_rest(),
            final(self).tb == old(self).tb,
            final(self).maxnodes == old(self).maxnodes,
            final(self).opt == old(self).opt,
            v == 0 && !expand ==> !piece_has(old(self).tb.ts@, old(self).tb.xl as int, old(self).opt.gauge, inst@, path@),
            v == 0 && expand ==> (piece_has(old(self).tb.ts@, old(self).tb.xl as int, old(self).opt.gauge, inst@, path@) ==> exists|j: int|
                0 <= j < final(kids).len() && #[trigger] piece_has(
                    old(self).tb.ts@,
                    old(self).tb.xl as int,
                    old(self).opt.gauge,
                    inst@,
                    path@.push(final(kids)[j]),
                )),
            v == 1 ==> final(self).a@ == inst@ && final(self).sol_valid(),
    {
        let ghost ts = self.tb.ts@;
        let ghost xl = self.tb.xl as int;
        let ghost gauge = self.opt.gauge;
        kids.clear();
        if inst.len() > 32 {
            return 3;
        }
        let mut l: usize = 0;
        while l < inst.len()
            invariant
                l <= inst.len(),
                forall|l2: int| 0 <= l2 < l ==> 1 <= #[trigger] inst[l2] < self.tb.xl,
                *self == *old(self),
                self.at_rest(),
            decreases inst.len() - l,
        {
            if inst[l] == 0 || inst[l] as usize >= self.tb.xl {
                return 3;
            }
            l = l + 1;
        }
        let ok = self.load(inst);
        if !ok {
            proof {
                assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] piece_inp(ts, xl, gauge, inst@, path@, b2, c2) by {
                    if piece_inp(ts, xl, gauge, inst@, path@, b2, c2) {
                        self.lemma_root_piece(path@, b2, c2);
                        assert(completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int));
                    }
                }
            }
            return 0;
        }
        let ghost s0 = *self;
        let ghost s1 = *self;
        self.lastdead = [255u8; 40];
        self.alive_run = [0u8; 40];
        proof {
            s1.lemma_hint(self, &s1);
        }
        let ghost s2 = *self;
        let pok = self.dfs_path(sy, rt, NOCH, 0, path, 0, expand, kids);
        proof {
            assert forall|x: int| 0 <= x < self.tb.xl implies #[trigger] self.res[x]@ == self.tb.tx[x]@ by {
                assert(self.res[x]@ == s0.res[x]@);
            }
            assert forall|x: int| 0 <= x < self.tb.xl implies #[trigger] self.rest[x]@ == self.tb.txt[x]@ by {
                assert(self.rest[x]@ == s0.rest[x]@);
            }
        }
        if !pok {
            return 3;
        }
        if self.found {
            1
        } else if self.aborted {
            2
        } else {
            proof {
                if !expand {
                    assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] piece_inp(ts, xl, gauge, inst@, path@, b2, c2) by {
                        s2.lemma_root_piece(path@, b2, c2);
                    }
                } else {
                    if piece_has(ts, xl, gauge, inst@, path@) {
                        let (b2, c2) = choose|b2: Seq<u16>, c2: Seq<u16>| #[trigger] piece_inp(ts, xl, gauge, inst@, path@, b2, c2);
                        s2.lemma_root_piece(path@, b2, c2);
                        assert(s2.inp(b2, c2) && matches(path@, 0, b2, c2));
                        let (j, b4, c4) = choose|j: int, b4: Seq<u16>, c4: Seq<u16>|
                            #![trigger kids@[j], s2.inp(b4, c4)]
                            0 <= j < kids@.len() && s2.inp(b4, c4) && matches(path@, 0, b4, c4) && kid_pair(kids@[j], b4, c4);
                        lemma_matches_push(path@, kids@[j], b4, c4);
                        s2.lemma_root_piece(path@.push(kids@[j]), b4, c4);
                        assert(piece_inp(ts, xl, gauge, inst@, path@.push(kids@[j]), b4, c4));
                        assert(piece_has(ts, xl, gauge, inst@, path@.push(kids@[j])));
                    }
                }
            }
            0
        }
    }
}

} // verus!
