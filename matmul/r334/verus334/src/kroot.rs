//! The symmetric rules of the search (stage S2 of PLAN_334.md): Tomar's root rule and the symmetry of the pairs of
//! ../ccore.rs (`--pairsym`), and the counts and the list of the root.
//!
//! The argument has no group theory.  Order what the search looks for at a node (`Kern::inp`) by the pair of the
//! branching term l, with the key 4096 b + c, and take a least element (`least`, `lemma_least_exists`).  Let (gb, gc)
//! be the two maps of a table element that keeps the target and fixes every assigned pair.  The image of the least
//! element is a decomposition that completes the assigned terms.  With the rule for equal first factors on, it is
//! put in normal form again on the unassigned terms (gauge.rs; this is where the premise `prem` enters): that keeps
//! the assigned terms, and it keeps term l when no other term has its first factor (`lone`).  When no group of
//! equal first factors is assigned in part (`unmixed`) the result is in normal form on every group.  So the image
//! is again something that the search looks for, and its pair at l is not below the least one
//! (`lemma_sym_min`).  The children of a node may therefore leave out every pair that some such element lowers.
//!
//! At the root nothing is assigned, so every table element counts: the second factor of l is one that no element
//! lowers (`omin`), and the third factor is one that no element fixing the second factor lowers (`cmin`)
//! (`lemma_least_omin`).  `count_root` and `list_root` are ccore's count and list with sym: they run over the
//! second factors of `omin` with the tables of the class (ksym.rs, `KRoot`).

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::sym::*;
use crate::info::*;
use crate::ktab::*;
use crate::kstate::*;
use crate::kinf::*;
use crate::kcand::*;
use crate::kcount::*;
use crate::kgauge::*;
use crate::gauge::*;
use crate::ksym::*;
use crate::lsys::*;
#[cfg(verus_keep_ghost)]
use crate::top::completion_of;
#[cfg(verus_keep_ghost)]
use crate::lift::lemma_lift_sym;

verus! {

/// The key of a pair: 4096 b + c.
pub open spec fn pkey(b: u16, c: u16) -> int {
    4096 * (b as int) + c as int
}

/// The pair (b1, c1) is below the pair (b, c).
pub open spec fn plow(b1: u16, c1: u16, b: u16, c: u16) -> bool {
    b1 < b || (b1 == b && c1 < c)
}

/// The maps (gb, gc) of an element fix the pairs of the assigned terms.
pub open spec fn fixes(gbs: Seq<u16>, gcs: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>, asg: u32, r: int) -> bool {
    forall|t: int| 0 <= t < r && abit(asg, t) ==> comb(gbs, #[trigger] bs[t], 12) == bs[t] && comb(gcs, cs[t], 12) == cs[t]
}

/// No element of the first n of the list h lowers the pair p.
pub open spec fn keeps(gb: Seq<[u16; 12]>, gc: Seq<[u16; 12]>, h: Seq<u32>, n: int, p: (u16, u16)) -> bool {
    forall|j: int|
        0 <= j < n ==> !plow(comb(gb[#[trigger] h[j] as int]@, p.0, 12), comb(gc[h[j] as int]@, p.1, 12), p.0, p.1)
}

/// Two terms that hold with a predicate below n make its count at least 2.
pub proof fn lemma_ccount_two(p: spec_fn(int) -> bool, i: int, j: int, n: int)
    requires
        0 <= i < j < n,
        p(i),
        p(j),
    ensures
        ccount(p, n) >= 2,
{
    lemma_ccount_mono(p, 0, i);
    assert(ccount(p, i + 1) == ccount(p, i) + 1);
    lemma_ccount_mono(p, i + 1, j);
    assert(ccount(p, j + 1) == ccount(p, j) + 1);
    lemma_ccount_mono(p, j + 1, n);
}

impl Kern {
    /// No other term has the first factor of term l.
    pub open spec fn lone(&self, l: int) -> bool {
        forall|t: int| 0 <= t < self.r && t != l ==> #[trigger] self.a[t] != self.a[l]
    }

    /// No group of terms with one first factor is assigned in part.
    pub open spec fn unmixed(&self) -> bool {
        forall|t1: int, t2: int|
            #![trigger self.a[t1], self.a[t2]]
            0 <= t1 < self.r && 0 <= t2 < self.r && self.a[t1] == self.a[t2] ==> abit(self.assigned, t1) == abit(self.assigned, t2)
    }

    /// (b2, c2) is something that the search looks for, with the least pair at term l.
    pub open spec fn least(&self, l: int, b2: Seq<u16>, c2: Seq<u16>) -> bool {
        &&& self.inp(b2, c2)
        &&& forall|b3: Seq<u16>, c3: Seq<u16>| #[trigger] self.inp(b3, c3) ==> pkey(b3[l], c3[l]) >= pkey(b2[l], c2[l])
    }

    /// The tables of the symmetry are those of this target.
    pub open spec fn syms(&self, sy: &Gl4, rt: &KRoot) -> bool {
        (self.opt.rsym || self.opt.psym) ==> sy.wf() && rt.ok(&self.tb, sy) && (self.lift.on ==> sy.inv_for(self.lift.full@))
    }

    /// When the search looks for something, it looks for something with the least pair at term l.
    pub proof fn lemma_least_exists(&self, l: int, b2: Seq<u16>, c2: Seq<u16>) -> (out: (Seq<u16>, Seq<u16>))
        requires
            self.inp(b2, c2),
        ensures
            self.least(l, out.0, out.1),
    {
        let p = |x: (Seq<u16>, Seq<u16>)| self.inp(x.0, x.1);
        let m = |x: (Seq<u16>, Seq<u16>)| pkey(x.0[l], x.1[l]) as nat;
        assert(p((b2, c2)));
        let x = lemma_argmin(p, m, (b2, c2));
        assert forall|b3: Seq<u16>, c3: Seq<u16>| #[trigger] self.inp(b3, c3) implies pkey(b3[l], c3[l]) >= pkey(x.0[l], x.1[l]) by {
            assert(p((b3, c3)));
            assert(m((b3, c3)) >= m(x));
        }
        x
    }

    /// Two terms with one first factor have one first term of their group.
    pub proof fn lemma_grp_same(&self, t1: int, t2: int)
        requires
            self.state_ok(),
            0 <= t1 < self.r,
            0 <= t2 < self.r,
            self.a[t1] == self.a[t2],
        ensures
            self.grp[t1] == self.grp[t2],
    {
        assert(grp_ok(self.a@, self.grp@, t1));
        assert(grp_ok(self.a@, self.grp@, t2));
    }

    /// A term whose group has one term is alone with its first factor.
    pub proof fn lemma_gsz_lone(&self, l: int)
        requires
            self.state_ok(),
            0 <= l < self.r,
            self.gsz[self.grp[l] as int] == 1,
        ensures
            self.lone(l),
    {
        let g = self.grp[l] as int;
        assert(grp_ok(self.a@, self.grp@, l));
        let p = grpf(self.grp@, g);
        assert forall|t: int| 0 <= t < self.r && t != l implies #[trigger] self.a[t] != self.a[l] by {
            if self.a[t] == self.a[l] {
                self.lemma_grp_same(t, l);
                assert(p(t) && p(l));
                if t < l {
                    lemma_ccount_two(p, t, l, self.r as int);
                } else {
                    lemma_ccount_two(p, l, t, self.r as int);
                }
            }
        }
    }

    /// **The symmetry of the pairs.**  An element that keeps the target and fixes the assigned pairs does not lower
    /// the pair of term l in a least element, when no other term has the first factor of l and no group is assigned
    /// in part.
    pub proof fn lemma_sym_min(&self, l: int, b2: Seq<u16>, c2: Seq<u16>, gbs: Seq<u16>, gcs: Seq<u16>)
        requires
            self.state_ok(),
            0 <= l < self.r,
            self.lone(l),
            self.unmixed(),
            self.least(l, b2, c2),
            sym_pair(self.tb.ts@, gbs, gcs),
            self.lift.on ==> sym_pair(self.lift.full@, gbs, gcs),
            fixes(gbs, gcs, self.bsel@, self.csel@, self.assigned, self.r as int),
        ensures
            pkey(comb(gbs, b2[l], 12), comb(gcs, c2[l], 12)) >= pkey(b2[l], c2[l]),
    {
        let r = self.r as int;
        let ts = self.tb.ts@;
        let a = self.a@;
        let asg = self.assigned;
        let b3 = act(gbs, b2);
        let c3 = act(gcs, c2);
        lemma_sym_transform(ts, a, b2, c2, r, gbs, gcs);
        lemma_act_range(gbs, b2);
        lemma_act_range(gcs, c2);
        assert forall|t: int| 0 <= t < r && abit(asg, t) implies #[trigger] b3[t] == self.bsel@[t] by {
            assert(b2[t] == self.bsel@[t]);
            assert(comb(gbs, self.bsel@[t], 12) == self.bsel@[t]);
        }
        assert forall|t: int| 0 <= t < r && abit(asg, t) implies #[trigger] c3[t] == self.csel@[t] by {
            assert(c2[t] == self.csel@[t]);
            assert(comb(gbs, self.bsel@[t], 12) == self.bsel@[t] && comb(gcs, self.csel@[t], 12) == self.csel@[t]);
        }
        assert(completes32(self.bsel@, self.csel@, asg, b3, c3, r));
        assert(b3[l] == comb(gbs, b2[l], 12) && c3[l] == comb(gcs, c2[l], 12));
        if !self.opt.gauge {
            if self.lift.on {
                lemma_lift_sym(self.lift.full@, self.lift.v, self.lift.reps@, b2, c2, r, gbs, gcs);
            }
            assert(self.inp(b3, c3));
        } else {
            let fr = |t: int| !abit(asg, t);
            assert forall|t: int| 0 <= t < a.len() implies 1 <= #[trigger] b3[t] < 4096 && 1 <= c3[t] < 4096 by {
                assert(1 <= c3[t] < 4096);
            }
            assert(completion_of(ts, a, b3, c3));
            let (b4, c4) = lemma_normalize(ts, a, b3, c3, r, self.tb.xl as int, fr);
            assert forall|t1: int, t2: int| 0 <= t1 < t2 < r && a[t1] == a[t2] implies #[trigger] gpair_ok(b4, t1, t2) by {
                assert(self.a[t1] == self.a[t2]);
                assert(abit(asg, t1) == abit(asg, t2));
                if abit(asg, t1) {
                    assert(!fr(t1) && !fr(t2));
                    assert(b4[t1] == b3[t1] && b4[t2] == b3[t2]);
                    assert(b3[t1] == b2[t1] && b3[t2] == b2[t2]);
                    assert(gpair_ok(b2, t1, t2));
                } else {
                    assert(fr(t1) && fr(t2));
                }
            }
            assert forall|t: int| 0 <= t < r && abit(asg, t) implies #[trigger] b4[t] == self.bsel@[t] by {
                assert(!fr(t));
                assert(b4[t] == b3[t]);
            }
            assert forall|t: int| 0 <= t < r && abit(asg, t) implies #[trigger] c4[t] == self.csel@[t] by {
                assert(!fr(t));
                assert(b4[t] == b3[t] && c4[t] == c3[t]);
            }
            assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] c4[t] < 4096 by {
                assert(1 <= b4[t] < 4096);
            }
            assert(completes32(self.bsel@, self.csel@, asg, b4, c4, r));
            assert(self.inp(b4, c4));
            assert(forall|t2: int| 0 <= t2 < r && t2 != l ==> a[t2] != a[l]);
            assert(b4[l] == b3[l]);
            assert(c4[l] == c3[l]);
        }
    }

    /// At the root, the pair of a lone term l in a least element: no table element lowers its second factor, and
    /// no table element that fixes the second factor lowers its third factor.
    pub proof fn lemma_least_omin(&self, sy: &Gl4, l: int, b2: Seq<u16>, c2: Seq<u16>)
        requires
            self.state_ok(),
            0 <= l < self.r,
            self.lone(l),
            self.assigned == 0,
            self.least(l, b2, c2),
            sy.wf(),
            sy.inv_for(self.tb.ts@),
            self.lift.on ==> sy.inv_for(self.lift.full@),
        ensures
            1 <= b2[l] < 4096,
            1 <= c2[l] < 4096,
            sy.oidx[b2[l] as int] != 255,
            sy.oidx[b2[l] as int] < sy.omin.len(),
            sy.omin[sy.oidx[b2[l] as int] as int] == b2[l],
            cbit(sy.cmin[sy.oidx[b2[l] as int] as int]@, c2[l] as int),
    {
        let r = self.r as int;
        let b = b2[l];
        let c = c2[l];
        assert(1 <= b2[l] < 4096);
        assert(1 <= c2[l] < 4096);
        assert forall|t: int| 0 <= t < 32 implies !#[trigger] abit(self.assigned, t) by {
            let tt = t as u32;
            assert((0u32 >> tt) & 1u32 == 0u32) by (bit_vector);
        }
        assert(self.unmixed());
        assert(omin_ok(sy.gb@, sy.omin@, sy.oidx@, 4096));
        let oi = sy.oidx@[b as int];
        if oi == 255 {
            assert(lowers_b(sy.gb@, b));
            let g = choose|g: int| 0 <= g < sy.gb.len() && comb(#[trigger] sy.gb@[g]@, b, 12) < b;
            assert(nz_ok(sy.gb[g]@) && nz_ok(sy.gc[g]@));
            assert(inv_ok(self.tb.ts@, sy.gb[g]@, sy.gc[g]@));
            assert(self.lift.on ==> inv_ok(self.lift.full@, sy.gb[g]@, sy.gc[g]@));
            self.lemma_sym_min(l, b2, c2, sy.gb[g]@, sy.gc[g]@);
            assert(1 <= comb(sy.gc[g]@, c, 12) < 4096);
        }
        let i = oi as int;
        if !cbit(sy.cmin[i]@, c as int) {
            assert(lowers_c(sy.gb@, sy.gc@, sy.omin[i], c));
            let g = choose|g: int| 0 <= g < sy.gb.len() && comb(#[trigger] sy.gb@[g]@, b, 12) == b && comb(sy.gc@[g]@, c, 12) < c;
            assert(nz_ok(sy.gb[g]@) && nz_ok(sy.gc[g]@));
            assert(inv_ok(self.tb.ts@, sy.gb[g]@, sy.gc[g]@));
            assert(self.lift.on ==> inv_ok(self.lift.full@, sy.gb[g]@, sy.gc[g]@));
            self.lemma_sym_min(l, b2, c2, sy.gb[g]@, sy.gc[g]@);
        }
    }

    /// At the root, a lone term without a pair that obeys its rules among the second factors of `omin`: the node
    /// has nothing.
    pub proof fn lemma_root_dead(&self, sy: &Gl4, l: int)
        requires
            self.state_ok(),
            self.infs_ok(),
            0 <= l < self.r,
            self.lone(l),
            self.assigned == 0,
            sy.wf(),
            sy.inv_for(self.tb.ts@),
            self.lift.on ==> sy.inv_for(self.lift.full@),
            forall|i: int, c: u16| 0 <= i < sy.omin.len() ==> !#[trigger] self.rules(l, sy.omin[i], c),
        ensures
            self.nc(),
    {
        assert forall|b2: Seq<u16>, c2: Seq<u16>| !#[trigger] self.inp(b2, c2) by {
            if self.inp(b2, c2) {
                let (b4, c4) = self.lemma_least_exists(l, b2, c2);
                self.lemma_least_omin(sy, l, b4, c4);
                let tl = l as u32;
                assert((0u32 >> tl) & 1u32 == 0u32) by (bit_vector);
                self.lemma_grules(l, b4, c4);
                let i = sy.oidx[b4[l] as int] as int;
                assert(self.rules(l, sy.omin[i], c4[l]));
            }
        }
    }

    /// The state of the walk for the second factor omin[i] at the root, from the tables of the class.
    #[verifier::loop_isolation(false)]
    pub fn root_walk(
        &self,
        sy: &Gl4,
        rt: &KRoot,
        l: usize,
        tight: &[u16; 512],
        nt: usize,
        s1: &[u16; 512],
        ns: usize,
        i: usize,
        tok: &mut [bool; 64],
        xcur: &mut [u16; 64],
        mcur: &mut [u16; 64],
    )
        requires
            self.state_ok(),
            self.at_rest(),
            sy.wf(),
            rt.ok(&self.tb, sy),
            l < self.r,
            nt <= 64,
            ns <= 64,
            i < sy.omin.len(),
            forall|q: int| 0 <= q < nt ==> self.is_tight(l as int, #[trigger] tight[q] as int),
            forall|q: int| 0 <= q < ns ==> self.is_slack1(l as int, #[trigger] s1[q] as int),
        ensures
            self.walk_ok(tight@, nt as int, s1@, ns as int, final(tok)@, final(xcur)@, final(mcur)@, sy.omin[i as int]),
    {
        let ghost b = sy.omin[i as int];
        let mut q: usize = 0;
        while q < nt
            invariant
                q <= nt,
                forall|q2: int| 0 <= q2 < q && tok[q2] ==> self.xrel(tight[q2] as int, #[trigger] xcur[q2], b),
            decreases nt - q,
        {
            let x = tight[q] as usize;
            proof {
                assert(self.is_tight(l as int, tight[q as int] as int));
                assert(1 <= x < self.tb.xl);
                assert(self.rest[x as int]@ == self.tb.txt[x as int]@);
            }
            let xv = rt.xcol[x][i];
            if xv == NOCOL {
                tok[q] = false;
            } else {
                tok[q] = true;
                xcur[q] = xv;
                proof {
                    assert(rt.xcol[x as int][i as int] != NOCOL);
                }
            }
            q = q + 1;
        }
        let mut q: usize = 0;
        while q < ns
            invariant
                q <= ns,
                forall|q2: int| 0 <= q2 < nt && tok[q2] ==> self.xrel(tight[q2] as int, #[trigger] xcur[q2], b),
                forall|q2: int| 0 <= q2 < q ==> mrel(self.inf[s1[q2] as int], #[trigger] mcur[q2], b),
            decreases ns - q,
        {
            let x = s1[q] as usize;
            proof {
                assert(self.is_slack1(l as int, s1[q as int] as int));
                assert(1 <= x < self.tb.xl);
                assert(self.inf@[x as int] == self.tb.inf@[x as int]);
                assert(mrel(self.tb.inf[x as int], rt.mcol[x as int][i as int], sy.omin[i as int]));
            }
            mcur[q] = rt.mcol[x][i];
            q = q + 1;
        }
    }

    /// ccore's count with sym, for a term at the root: the number of candidate pairs whose second factor is in
    /// `omin`, exact up to cap.  **0 only when no pair with a second factor of `omin` obeys the rules.**
    #[verifier::loop_isolation(false)]
    pub fn count_root(&self, sy: &Gl4, rt: &KRoot, l: usize, cap: u64) -> (n: u64)
        requires
            self.state_ok(),
            self.infs_ok(),
            self.at_rest(),
            l < self.r,
            !abit(self.assigned, l as int),
            sy.wf(),
            rt.ok(&self.tb, sy),
        ensures
            n == 0 ==> forall|i: int, c: u16| 0 <= i < sy.omin.len() ==> !#[trigger] self.rules(l as int, sy.omin[i], c),
    {
        let mut tight = [0u16; 512];
        let mut s1 = [0u16; 512];
        let (nta, nsa) = self.classify(l, &mut tight, &mut s1);
        let bs = self.mk_sys(l, &tight, nta, true);
        let base = self.mk_sys(l, &tight, nta, false);
        let nt = if nta < 64 { nta } else { 64 };
        let ns = if nsa < 64 { nsa } else { 64 };
        let mut tok = [true; 64];
        let mut xcur = [0u16; 64];
        let mut mcur = [0u16; 64];
        let no = sy.omin.len();
        let mut tot: u64 = 0;
        let mut i: usize = 0;
        while i < no
            invariant
                i <= no,
                no == sy.omin.len(),
                tot <= 4096 * i,
                tot == 0 ==> forall|i2: int, c: u16| 0 <= i2 < i ==> !#[trigger] self.rules(l as int, sy.omin[i2], c),
            decreases no - i,
        {
            let b = sy.omin[i];
            if bs.holds0(b) {
                self.root_walk(sy, rt, l, &tight, nt, &s1, ns, i, &mut tok, &mut xcur, &mut mcur);
                let s = self.csys(l, &base, &tight, nt, &s1, ns, &tok, &xcur, &mcur, Ghost(nta as int), Ghost(b));
                if !s.bad {
                    let rk = s.rank();
                    proof {
                        let sh = (12 - rk) as u64;
                        assert(sh <= 12 ==> (1u64 << sh) <= 4096u64 && (1u64 << sh) >= 1u64) by (bit_vector);
                    }
                    tot = tot + (1u64 << ((12 - rk) as u64));
                    if tot > cap {
                        return tot;
                    }
                } else {
                    proof {
                        assert forall|c: u16| !#[trigger] self.rules(l as int, b, c) by {
                            if self.rules(l as int, b, c) {
                                assert(s.sat(c));
                            }
                        }
                    }
                }
            } else {
                proof {
                    assert forall|c: u16| !#[trigger] self.rules(l as int, b, c) by {
                        if self.rules(l as int, b, c) {
                            self.lemma_rules_b(l as int, tight@, nta as int, b, c);
                            assert(bs.sat(b));
                            bs.lemma_hom_sat(b);
                        }
                    }
                }
            }
            i = i + 1;
        }
        tot
    }

    /// ccore's list with sym, for a term at the root: **every pair of nonzero vectors that obeys the rules, with a
    /// second factor of `omin`, and with a third factor of `cmin` when the symmetry of the pairs is on.**
    #[verifier::loop_isolation(false)]
    pub fn list_root(&self, sy: &Gl4, rt: &KRoot, l: usize, out: &mut Vec<(u16, u16)>)
        requires
            self.state_ok(),
            self.infs_ok(),
            self.at_rest(),
            l < self.r,
            !abit(self.assigned, l as int),
            sy.wf(),
            rt.ok(&self.tb, sy),
        ensures
            forall|i: int, c: u16|
                0 <= i < sy.omin.len() && 1 <= c < 4096 && self.rules(l as int, sy.omin[i], c) && (self.opt.psym ==> cbit(
                    sy.cmin[i]@,
                    c as int,
                )) ==> #[trigger] has_pair(final(out)@, sy.omin[i], c),
            forall|j: int| 0 <= j < final(out).len() ==> pair_rng(#[trigger] final(out)[j]),
    {
        out.clear();
        let mut tight = [0u16; 512];
        let mut s1 = [0u16; 512];
        let (nta, nsa) = self.classify(l, &mut tight, &mut s1);
        let bs = self.mk_sys(l, &tight, nta, true);
        let base = self.mk_sys(l, &tight, nta, false);
        let nt = if nta < 64 { nta } else { 64 };
        let ns = if nsa < 64 { nsa } else { 64 };
        let mut tok = [true; 64];
        let mut xcur = [0u16; 64];
        let mut mcur = [0u16; 64];
        let no = sy.omin.len();
        let use_m = self.opt.psym;
        let mut i: usize = 0;
        while i < no
            invariant
                i <= no,
                no == sy.omin.len(),
                forall|j: int| 0 <= j < out.len() ==> pair_rng(#[trigger] out[j]),
                forall|i2: int, c: u16|
                    0 <= i2 < i && 1 <= c < 4096 && self.rules(l as int, sy.omin[i2], c) && (use_m ==> cbit(sy.cmin[i2]@, c as int))
                        ==> #[trigger] has_pair(out@, sy.omin[i2], c),
            decreases no - i,
        {
            let b = sy.omin[i];
            let ghost prev = out@;
            proof {
                assert(1 <= sy.omin[i as int] < 4096);
            }
            if bs.holds0(b) {
                self.root_walk(sy, rt, l, &tight, nt, &s1, ns, i, &mut tok, &mut xcur, &mut mcur);
                let s = self.csys(l, &base, &tight, nt, &s1, ns, &tok, &xcur, &mcur, Ghost(nta as int), Ghost(b));
                if !s.bad {
                    push_solutions(&s, b, out, &sy.cmin[i], use_m);
                }
                proof {
                    assert forall|c: u16| 1 <= c < 4096 && self.rules(l as int, b, c) && (use_m ==> cbit(sy.cmin[i as int]@, c as int)) implies #[trigger] has_pair(
                        out@,
                        b,
                        c,
                    ) by {
                        assert(s.sat(c));
                    }
                }
            } else {
                proof {
                    assert forall|c: u16| !#[trigger] self.rules(l as int, b, c) by {
                        if self.rules(l as int, b, c) {
                            self.lemma_rules_b(l as int, tight@, nta as int, b, c);
                            assert(bs.sat(b));
                            bs.lemma_hom_sat(b);
                        }
                    }
                }
            }
            proof {
                assert forall|i2: int, c: u16|
                    0 <= i2 < i + 1 && 1 <= c < 4096 && self.rules(l as int, sy.omin[i2], c) && (use_m ==> cbit(sy.cmin[i2]@, c as int)) implies #[trigger] has_pair(
                    out@,
                    sy.omin[i2],
                    c,
                ) by {
                    if i2 < i {
                        assert(has_pair(prev, sy.omin[i2], c));
                    }
                }
            }
            i = i + 1;
        }
    }
}

} // verus!
