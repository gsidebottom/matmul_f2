//! The leaf of a raise: the completion search on the instance of a solution (2026-12-25; the place of ip_leaf.rs of
//! the <3,3,3> crate).
//!
//! A solution of the IP is a sequence of elements.  Its instance is the value of each element: the image of the
//! vector of its label under the map modulo E.  `KernSink` is the sink of the profile search that gives every
//! instance to the completion search (ksearch.rs).
//!
//! What a refuted leaf says is `leaf_claim`: the instance has no completion on the quotient target, **under the
//! premise of the rule for equal first factors** when that rule is on (no instance with fewer first factors has a
//! completion).  The premise is not known at run time.  The ladder has it under its own premise on Tomar's table, so
//! the claim keeps it as a hypothesis, and raise.rs discharges it.
//!
//! A leaf that the search does not refute within the node limit, or for which it finds a completion, goes to the
//! hard list.  `refute_hard` searches those again with another node limit.

use vstd::prelude::*;
use std::sync::Arc;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_dfs::*;
use crate::ip_inst::*;
use crate::ktab::KTab;
use crate::kstate::{Kern, Opt};
use crate::ksym::{Gl4, KRoot};
#[cfg(verus_keep_ghost)]
use crate::top::has_completion;
#[cfg(verus_keep_ghost)]
use crate::gauge::short_free;

verus! {

/// s is in the hard list.
pub open spec fn hard_has(hard: Seq<Vec<u16>>, s: Seq<int>) -> bool {
    exists|i: int| 0 <= i < hard.len() && as_ints(#[trigger] hard[i]@) == s
}

/// A leaf of the hard list is a job: the sequence extends itself.
pub proof fn lemma_hard_in_jobs(h: Seq<Vec<u16>>, f: Seq<int>)
    requires
        hard_has(h, f),
    ensures
        in_jobs(h, f),
{
    let i = choose|i: int| 0 <= i < h.len() && as_ints(#[trigger] h[i]@) == f;
    assert(f.subrange(0, f.len() as int) =~= f);
    assert(extends(f, as_ints(h[i]@)));
}

/// **What a refuted leaf says.**  With the rule for equal first factors on (gauge), under its premise: the instance
/// of the solution f has no completion on the target tq.
pub open spec fn leaf_claim(tq: Seq<u16>, xl: int, gauge: bool, r: int, ival: Seq<u16>, f: Seq<int>) -> bool {
    (gauge ==> short_free(tq, xl, r)) ==> !has_completion(tq, inst_of(ival, f))
}

/// The sink of a raise.
pub struct KernSink {
    /// The completion search on the quotient target, with its symmetry tables.
    pub kern: Kern,
    pub sy: Arc<Gl4>,
    pub rt: KRoot,
    /// The value of each element, and the size of a solution.
    pub ival: Vec<u16>,
    pub r: usize,
    /// The instance of the present leaf.
    pub inst: Vec<u16>,
    /// The leaves that were not refuted, as their elements, each with the answer of the search (1: a completion
    /// was found; 2: the node limit; 3: not an instance of the target).
    pub hard: Vec<Vec<u16>>,
    pub hkind: Vec<u8>,
    /// Counts: leaves refuted, with a completion, over the limit, not instances; the nodes of the completion search.
    pub n_unsat: u64,
    pub n_sat: u64,
    pub n_abort: u64,
    pub n_bad: u64,
    pub kn_nodes: u64,
}

impl KernSink {
    pub open spec fn wf(&self) -> bool {
        &&& self.kern.at_rest()
        &&& !self.kern.lift.on
        &&& self.kern.syms(&self.sy, &self.rt)
        &&& self.hkind.len() == self.hard.len()
    }

    /// The claim of this sink for the solution f.
    pub open spec fn claim(&self, f: Seq<int>) -> bool {
        leaf_claim(self.kern.tb.ts@, self.kern.tb.xl as int, self.kern.opt.gauge, self.r as int, self.ival@, f)
    }

    /// What the claim reads: the target, the values, and the numbers xl, gauge and r.
    pub open spec fn ckey(&self) -> SinkKey {
        SinkKey {
            a: self.kern.tb.ts@,
            b: self.ival@,
            n: seq![self.kern.tb.xl as int, if self.kern.opt.gauge { 1int } else { 0int }, self.r as int],
        }
    }

    /// A sink for the target with the rows trows and the functionals below xl.  None when a symmetry table is
    /// asked for and an element of the group does not keep the target.
    pub fn new(trows: &Vec<u16>, xl: usize, ival: &Vec<u16>, sy: Arc<Gl4>, opt: Opt, maxnodes: u64, r: usize) -> (res: Option<KernSink>)
        requires
            trows.len() == 108,
            forall|i: int| 0 <= i < 108 ==> #[trigger] trows[i] < 4096,
            2 <= xl <= 512,
            sy.wf(),
        ensures
            res matches Some(ks) ==> {
                &&& ks.wf()
                &&& ks.kern.tb.ts@ == trows@
                &&& ks.kern.tb.xl == xl
                &&& ks.kern.opt == opt
                &&& ks.kern.maxnodes == maxnodes
                &&& ks.ival@ == ival@
                &&& ks.r == r
                &&& ks.hard.len() == 0
            },
    {
        let ts = copy_set(trows);
        let iv = copy_set(ival);
        let tb = KTab::new(ts, xl);
        let rt = if opt.rsym || opt.psym {
            match KRoot::new(&tb, &sy) {
                Some(rt) => rt,
                None => {
                    return None;
                },
            }
        } else {
            KRoot { xcol: Vec::new(), mcol: Vec::new() }
        };
        let mut kern = Kern::new(tb, maxnodes);
        kern.opt = opt;
        Some(
            KernSink {
                kern,
                sy,
                rt,
                ival: iv,
                r,
                inst: Vec::new(),
                hard: Vec::new(),
                hkind: Vec::new(),
                n_unsat: 0,
                n_sat: 0,
                n_abort: 0,
                n_bad: 0,
                kn_nodes: 0,
            },
        )
    }

    /// The completion search on the instance of the sequence `set`.  The answer of `Kern::solve`; 0 says the claim
    /// of the sink for that sequence.
    pub fn check(&mut self, set: &Vec<u16>) -> (v: u8)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).kern.tb == old(self).kern.tb,
            final(self).kern.opt == old(self).kern.opt,
            final(self).kern.maxnodes == old(self).kern.maxnodes,
            final(self).ival == old(self).ival,
            final(self).r == old(self).r,
            final(self).hard == old(self).hard,
            final(self).hkind == old(self).hkind,
            final(self).sy == old(self).sy,
            v == 0 && set.len() == old(self).r ==> final(self).claim(as_ints(set@)),
    {
        // the instance: the value of each element
        self.inst.clear();
        let n = set.len();
        let mut t: usize = 0;
        while t < n
            invariant
                t <= n,
                n == set.len(),
                self.inst.len() == t,
                forall|j: int| 0 <= j < t ==> (#[trigger] set[j] as int) < self.ival.len() && self.inst[j] == self.ival[set[j] as int],
                self.wf(),
                self.kern == old(self).kern,
                self.ival == old(self).ival,
                self.r == old(self).r,
                self.hard == old(self).hard,
                self.hkind == old(self).hkind,
                self.sy == old(self).sy,
                self.rt == old(self).rt,
            decreases n - t,
        {
            let x = set[t] as usize;
            if x >= self.ival.len() {
                self.n_bad = self.n_bad.wrapping_add(1);
                return 3;
            }
            self.inst.push(self.ival[x]);
            t = t + 1;
        }
        proof {
            assert(self.inst@ =~= inst_of(self.ival@, as_ints(set@)));
        }
        let v = self.kern.solve(&self.sy, &self.rt, &self.inst);
        self.kn_nodes = self.kn_nodes.wrapping_add(self.kern.nodes);
        if v == 0 {
            self.n_unsat = self.n_unsat.wrapping_add(1);
        } else if v == 1 {
            self.n_sat = self.n_sat.wrapping_add(1);
        } else if v == 2 {
            self.n_abort = self.n_abort.wrapping_add(1);
        } else {
            self.n_bad = self.n_bad.wrapping_add(1);
        }
        v
    }
}

impl LeafSink for KernSink {
    open spec fn inv(&self, md: &IpModel) -> bool {
        &&& self.wf()
        &&& self.r == md.r
        &&& forall|i: int| 0 <= i < self.hard.len() ==> (#[trigger] self.hard[i]).len() == md.r
    }

    open spec fn key(&self) -> SinkKey {
        self.ckey()
    }

    open spec fn depth(&self, md: &IpModel) -> int {
        md.r as int
    }

    open spec fn done(&self, f: Seq<int>) -> bool {
        self.claim(f) || hard_has(self.hard@, f)
    }

    fn leaf(&mut self, md: &IpModel, set: &Vec<u16>) {
        let ghost h0 = self.hard@;
        let v = self.check(set);
        if v != 0 {
            let c = copy_set(set);
            self.hard.push(c);
            self.hkind.push(v);
        }
        proof {
            let s = as_ints(set@);
            if v != 0 {
                let n = h0.len() as int;
                assert(self.hard@[n]@ == set@);
                assert(hard_has(self.hard@, s));
            }
            assert forall|i: int| 0 <= i < self.hard.len() implies (#[trigger] self.hard[i]).len() == md.r by {
                if i < h0.len() {
                    assert(self.hard@[i] == h0[i]);
                }
            }
            assert(self.done(s));
            assert forall|f: Seq<int>| #[trigger] extends(f, s) && md.feasible(f) && canonical(md, f) implies self.done(f) by {
                assert(f =~= f.subrange(0, set.len() as int));
            }
            assert forall|g: Seq<int>| old(self).done(g) implies #[trigger] self.done(g) by {
                if hard_has(h0, g) {
                    let i = choose|i: int| 0 <= i < h0.len() && as_ints(#[trigger] h0[i]@) == g;
                    assert(self.hard@[i] == h0[i]);
                }
            }
        }
    }
}

/// **The hard list, searched again** with the node limit hardmax.  True: every sequence that the sink accounts
/// for has the claim of the sink.  The leaves that stay open are left in the hard list of the sink (`left`: their
/// number), with the answer of the second search.
#[verifier::loop_isolation(false)]
pub fn refute_hard(ks: &mut KernSink, hardmax: u64) -> (ok: bool)
    requires
        old(ks).wf(),
    ensures
        final(ks).wf(),
        final(ks).kern.tb == old(ks).kern.tb,
        final(ks).kern.opt == old(ks).kern.opt,
        final(ks).ival == old(ks).ival,
        final(ks).r == old(ks).r,
        ok ==> forall|f: Seq<int>| #[trigger] old(ks).done(f) ==> final(ks).claim(f),
{
    let ghost h0 = ks.hard@;
    let ghost k0 = *ks;
    let limit = ks.kern.maxnodes;
    let mut hard: Vec<Vec<u16>> = Vec::new();
    let mut hkind: Vec<u8> = Vec::new();
    std::mem::swap(&mut hard, &mut ks.hard);
    std::mem::swap(&mut hkind, &mut ks.hkind);
    ks.kern.maxnodes = hardmax;
    let mut left: Vec<Vec<u16>> = Vec::new();
    let mut lkind: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < hard.len()
        invariant
            i <= hard.len(),
            hard@ == h0,
            ks.wf(),
            ks.hard.len() == 0,
            ks.kern.tb == k0.kern.tb,
            ks.kern.opt == k0.kern.opt,
            ks.ival == k0.ival,
            ks.r == k0.r,
            left.len() == lkind.len(),
            left.len() == 0 ==> forall|i2: int| 0 <= i2 < i ==> ks.claim(as_ints(#[trigger] h0[i2]@)),
        decreases hard.len() - i,
    {
        let h = &hard[i];
        let v = if h.len() == ks.r {
            ks.check(h)
        } else {
            3u8
        };
        if v != 0 {
            left.push(copy_set(h));
            lkind.push(v);
        }
        i = i + 1;
    }
    let ok = left.len() == 0;
    ks.hard = left;
    ks.hkind = lkind;
    ks.kern.maxnodes = limit;
    proof {
        if ok {
            assert forall|f: Seq<int>| #[trigger] k0.done(f) implies ks.claim(f) by {
                if hard_has(h0, f) {
                    let i2 = choose|i2: int| 0 <= i2 < h0.len() && as_ints(#[trigger] h0[i2]@) == f;
                    assert(ks.claim(as_ints(h0[i2]@)));
                }
            }
        }
    }
    ok
}

} // verus!
