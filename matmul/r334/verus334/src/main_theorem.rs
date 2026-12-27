//! The one call (2026-12-25; PLAN_334.md, "The goal").
//!
//! `rank334_prove` takes Tomar's table as the driver read it (the basis and the bound of each class) and a script:
//! the part of the driver that hands over, step by step, what it read or found for the steps of the route (an IP
//! with its witnesses and oracles, the symmetry of a step by the transposition, the witnesses of the last step).
//! Nothing that the script gives is trusted.  The function has no precondition, and its contract names only the
//! table:
//!
//!   when it returns true, and every class of the table has the bound of the table (`tomar_premise`), then <3,3,4>
//!   over F2 has no decomposition into 27 terms or fewer (`rank_ge_28`).
//!
//! It also returns the bounds of the ladder at its end, with a second statement that holds for every run, also one
//! that stops early: when every class of the table has the bound of the table, every class has the bound that is
//! returned.  A later call can take the returned bounds as its table; the two statements then give the theorem
//! together, on paper, and what is trusted in between is only that the second run read what the first one wrote.
//!
//! The function builds the ladder from the table (the elements of each class from its basis, by verified code),
//! runs the steps of the script through `Ladder::raise`, `Ladder::raise_lift` (a point in lift mode, stage S9c) and
//! `Ladder::mono`, and ends with `Ladder::last_step` or `Ladder::last_step_fine` (stage S9d: the bound 27 of the
//! point of rank two, the bound 26 of the point of rank three and no small lift of 26 terms there).  The script
//! decides the order and the content of the steps; the ladder accepts a step only when its checks pass, so a wrong
//! script can make the call return false, never true.

use vstd::prelude::*;
use crate::quot::*;
use crate::qmap::*;
use crate::ip_dfs::IpOracle;
use crate::ip_run::JobPlan;
use crate::ip_build::IpFile;
use crate::ip_entry::{GroupWit, IpReport};
use crate::kstate::Opt;
use crate::ladder::*;
#[cfg(verus_keep_ghost)]
use crate::raise::{lemma_span_same, lemma_lb_same};
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm334, rank_le, rank_ge_28, lemma_mm334_unique};

verus! {

/// **The premise T**: every class of the table has its bound.  For <3,3,4>, the span of the basis of class c,
/// given as any list of its nonzero elements, has the bound bounds[c] (`lb_ok` of quot.rs).
pub open spec fn tomar_premise(bases: Seq<Vec<u16>>, bounds: Seq<u8>) -> bool {
    forall|ts: Seq<u16>, c: int, elist: Seq<u16>|
        is_mm334(ts) && 0 <= c < bases.len() && #[trigger] span_list(bases[c]@, elist) ==> #[trigger] lb_ok(ts, elist, bounds[c] as int)
}

/// The inputs of a raise (the arguments of `Ladder::raise`).
pub struct RaiseIn<O> {
    pub c: usize,
    pub ip: IpFile,
    pub order: Vec<usize>,
    pub vecs: Vec<u32>,
    pub e: Vec<u16>,
    pub syms: Vec<SymW>,
    pub rowc: Vec<usize>,
    pub rowg: Vec<usize>,
    pub wits: Vec<Option<GroupWit>>,
    pub orcs: Vec<O>,
    pub split: usize,
    pub rounds: usize,
    pub opt: Opt,
    pub maxnodes: u64,
    pub hardmax: u64,
    pub secondmax: u64,
}

/// A step of the script.
pub enum StepIn<O> {
    /// The raise of a class by its IP.
    Raise(RaiseIn<O>),
    /// The raise of a point class by its IP in lift mode (no small lift of R terms; the rule for equal first
    /// factors must be off).
    RaiseLift(RaiseIn<O>),
    /// Class c gets the bound of class c2 by the symmetry w.
    Mono { c: usize, c2: usize, w: SymW },
    /// The last step, with the classes c2 and c3 of the two points.
    Last { syms: Vec<SymW>, kind: Vec<u8>, wa: Vec<u16>, wb: Vec<u16>, c2: usize, c3: usize },
    /// The finer last step, with the classes c2 and c3 of the two points.
    LastFine { syms: Vec<SymW>, kind: Vec<u8>, wa: Vec<u16>, wb: Vec<u16>, c2: usize, c3: usize },
    /// The script gives up.
    Stop,
}

/// The script of a run: the next step, given the bounds of the ladder, and a word after every step for its record.
/// It is also the plan of the jobs of a raise.  No contract.
pub trait Script<O>: JobPlan {
    fn next(&mut self, lb: &Vec<u8>) -> StepIn<O>;

    /// Step number `step` ended: kind 0 a raise, 1 a step by a symmetry, 2 the last step (either one), 3 a raise in
    /// lift mode; the class, whether the ladder accepted the step, the bound of the class now (for kind 3 the size
    /// of its fact no_lift), and the report of a raise.
    fn done(&mut self, step: usize, kind: u8, c: usize, ok: bool, bound: u8, rep: &IpReport);
}

/// A copy of a list of bounds.
pub fn copy_bounds(v: &Vec<u8>) -> (c: Vec<u8>)
    ensures
        c@ == v@,
{
    let mut c: Vec<u8> = Vec::new();
    let mut t: usize = 0;
    while t < v.len()
        invariant
            t <= v.len(),
            c@ == v@.subrange(0, t as int),
        decreases v.len() - t,
    {
        c.push(v[t]);
        proof {
            assert(c@ =~= v@.subrange(0, t + 1));
        }
        t = t + 1;
    }
    proof {
        assert(v@.subrange(0, v.len() as int) =~= v@);
    }
    c
}

/// The bounds of a ladder are a table: under the premise of the ladder, every class has the bound of the ladder,
/// for every list of the nonzero elements of the span of its basis.
pub proof fn lemma_ladder_table(ld: &Ladder, bases: Seq<Vec<u16>>)
    requires
        ld.inv(),
        ld.premise(),
        ld.reps.len() == bases.len(),
        forall|c: int| 0 <= c < bases.len() ==> span_list(bases[c]@, #[trigger] ld.reps[c]@),
    ensures
        tomar_premise(bases, ld.lb@),
{
    assert forall|ts: Seq<u16>, c: int, elist: Seq<u16>|
        is_mm334(ts) && 0 <= c < bases.len() && #[trigger] span_list(bases[c]@, elist) implies #[trigger] lb_ok(ts, elist, ld.lb@[c] as int) by {
        lemma_mm334_unique(ts, ld.trows@);
        assert(lb_ok(ld.trows@, ld.reps[c]@, ld.lb[c] as int));
        assert(span_list(bases[c]@, ld.reps[c]@));
        lemma_span_same(bases[c]@, ld.reps[c]@, elist);
        lemma_lb_same(ts, ld.reps[c]@, elist, ld.lb[c] as int);
    }
}

/// **The one call.**  The first value is true only when, under the premise on the table, <3,3,4> has rank 28 at
/// least.  The second value is the bounds of the ladder at the end: under the premise on the table, every class
/// has that bound.
#[verifier::loop_isolation(false)]
pub fn rank334_prove<O: IpOracle + Send + 'static, S: Script<O>>(bases: &Vec<Vec<u16>>, bounds: &Vec<u8>, script: &mut S, maxsteps: usize) -> (res: (bool, Vec<u8>))
    ensures
        res.0 ==> (tomar_premise(bases@, bounds@) ==> rank_ge_28()),
        tomar_premise(bases@, bounds@) ==> tomar_premise(bases@, res.1@),
{
    let n = bases.len();
    if bounds.len() != n {
        return (false, copy_bounds(bounds));
    }
    // the elements of each class, and a copy of the bounds
    let mut reps: Vec<Vec<u16>> = Vec::new();
    let mut tab: Vec<u8> = Vec::new();
    let mut c: usize = 0;
    while c < n
        invariant
            c <= n,
            reps.len() == c,
            tab.len() == c,
            forall|c2: int| 0 <= c2 < c ==> span_list(bases[c2]@, #[trigger] reps[c2]@),
            forall|c2: int| 0 <= c2 < c ==> #[trigger] tab[c2] == bounds[c2],
        decreases n - c,
    {
        match span_exec(&bases[c]) {
            Some(l) => {
                reps.push(l);
            },
            None => {
                return (false, copy_bounds(bounds));
            },
        }
        tab.push(bounds[c]);
        c = c + 1;
    }
    let ghost reps0 = reps@;
    let ghost tab0 = tab@;
    let mut ld = match Ladder::new(reps, tab) {
        Some(l) => l,
        None => {
            return (false, copy_bounds(bounds));
        },
    };
    proof {
        assert(tab0 =~= bounds@);
        // the premise on the table is the premise of the ladder
        if tomar_premise(bases@, bounds@) {
            assert forall|c2: int| 0 <= c2 < ld.reps.len() implies lb_ok(ld.trows@, #[trigger] ld.reps[c2]@, ld.tab[c2] as int) by {
                assert(ld.reps[c2] == reps0[c2]);
                assert(span_list(bases[c2]@, reps0[c2]@));
                assert(ld.tab[c2] == bounds[c2]);
            }
            assert(ld.premise());
        }
    }
    let ghost g_trows = ld.trows@;
    let ghost g_reps = ld.reps@;
    let ghost g_tab = ld.tab@;
    let mut proved = false;
    let mut step: usize = 0;
    while step < maxsteps
        invariant
            ld.inv(),
            ld.trows@ == g_trows,
            ld.reps@ == g_reps,
            ld.tab@ == g_tab,
            tomar_premise(bases@, bounds@) ==> ld.premise(),
            proved ==> (tomar_premise(bases@, bounds@) ==> rank_ge_28()),
        decreases maxsteps - step,
    {
        match script.next(&ld.lb) {
            StepIn::Raise(x) => {
                let cc = x.c;
                let (ok, rep) = ld.raise(cc, &x.ip, &x.order, &x.vecs, &x.e, x.syms, &x.rowc, &x.rowg, &x.wits, x.orcs, script, x.split, x.rounds, x.opt, x.maxnodes, x.hardmax, x.secondmax);
                let b = if cc < ld.lb.len() {
                    ld.lb[cc]
                } else {
                    0
                };
                script.done(step, 0, cc, ok, b, &rep);
            },
            StepIn::RaiseLift(x) => {
                let cc = x.c;
                let (ok, rep) = ld.raise_lift(cc, &x.ip, &x.order, &x.vecs, &x.e, x.syms, &x.rowc, &x.rowg, &x.wits, x.orcs, script, x.split, x.rounds, x.opt, x.maxnodes, x.hardmax, x.secondmax);
                let b = if cc < ld.nl.len() {
                    ld.nl[cc]
                } else {
                    0
                };
                script.done(step, 3, cc, ok, b, &rep);
            },
            StepIn::Mono { c, c2, w } => {
                let ok = ld.mono(c, c2, &w);
                let b = if c < ld.lb.len() {
                    ld.lb[c]
                } else {
                    0
                };
                let rep = crate::ip_entry::empty_report();
                script.done(step, 1, c, ok, b, &rep);
            },
            StepIn::Last { syms, kind, wa, wb, c2, c3 } => {
                let ok = ld.last_step(syms, &kind, &wa, &wb, c2, c3);
                let rep = crate::ip_entry::empty_report();
                script.done(step, 2, c2, ok, 0, &rep);
                if ok {
                    proof {
                        if tomar_premise(bases@, bounds@) {
                            assert(ld.premise());
                            assert forall|ts: Seq<u16>, r: int| is_mm334(ts) && 0 <= r <= 27 implies !#[trigger] rank_le(ts, r) by {
                                lemma_mm334_unique(ts, ld.trows@);
                            }
                        }
                    }
                    proved = true;
                }
                break;
            },
            StepIn::LastFine { syms, kind, wa, wb, c2, c3 } => {
                let ok = ld.last_step_fine(syms, &kind, &wa, &wb, c2, c3);
                let rep = crate::ip_entry::empty_report();
                script.done(step, 2, c2, ok, 0, &rep);
                if ok {
                    proof {
                        if tomar_premise(bases@, bounds@) {
                            assert(ld.premise());
                            assert forall|ts: Seq<u16>, r: int| is_mm334(ts) && 0 <= r <= 27 implies !#[trigger] rank_le(ts, r) by {
                                lemma_mm334_unique(ts, ld.trows@);
                            }
                        }
                    }
                    proved = true;
                }
                break;
            },
            StepIn::Stop => {
                break;
            },
        }
        proof {
            // the premise of the ladder reads its rows, its classes and the table: a step keeps them
            if tomar_premise(bases@, bounds@) {
                assert forall|c2: int| 0 <= c2 < ld.reps.len() implies lb_ok(ld.trows@, #[trigger] ld.reps[c2]@, ld.tab[c2] as int) by {
                    assert(g_reps[c2] == reps0[c2]);
                    assert(span_list(bases[c2]@, reps0[c2]@));
                    assert(g_tab[c2] == bounds[c2]);
                }
            }
        }
        step = step + 1;
    }
    let lb = copy_bounds(&ld.lb);
    proof {
        if tomar_premise(bases@, bounds@) {
            assert forall|c2: int| 0 <= c2 < ld.reps.len() implies lb_ok(ld.trows@, #[trigger] ld.reps[c2]@, ld.tab[c2] as int) by {
                assert(g_reps[c2] == reps0[c2]);
                assert(span_list(bases[c2]@, reps0[c2]@));
                assert(g_tab[c2] == bounds[c2]);
            }
            assert(ld.premise());
            assert forall|c2: int| 0 <= c2 < bases.len() implies span_list(bases[c2]@, #[trigger] ld.reps[c2]@) by {
                assert(ld.reps[c2] == reps0[c2]);
            }
            lemma_ladder_table(&ld, bases@);
        }
    }
    (proved, lb)
}

} // verus!
