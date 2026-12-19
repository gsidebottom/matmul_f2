//! The rank bound in one call (stage R6 of PLAN_reduction.md): the ladder from the bounds of Rudich and Rousseau
//! (stage R3), the checks of the reduction (stage R4), the boxes of the search at rank 22 and their cover (stage R5),
//! joined by `theorem_main`.
//!
//! `rank_prove` has no precondition, as `ip_prove` has none, so a caller outside the proof cannot break one.  Its
//! inputs are what the driver reads or finds: the class table (the representatives and the bounds of Rudich and
//! Rousseau), the steps of the ladder (the raise of a class by its IP, or a step of monotonicity), the symmetries of
//! the group, the witnesses of the closure classes, of the points and of the rows of the kept table, the kept table,
//! and the boxes.  The call has six phases:
//! 1. the ladder starts from the bounds `start` (`Ladder::new`);
//! 2. the steps of the ladder, in the given order (`Ladder::raise`, `Ladder::mono`);
//! 3. the group (`SymTab::new`), the closure classes (`closure_class`), the points (`points_check`) and the rows of
//!    the kept table (`kept_check`);
//! 4. the boxes (`box_prove`), on the kept table of phase 3;
//! 5. the cover of the open types by the boxes (`cover_check`);
//! 6. the proof: `theorem_main`.
//!
//! Its contract names only the inputs.  When it returns true, and
//! - every class has the bound of Rudich and Rousseau (the premise RR, `rr_premise`),
//! - the claim of a restart on the bounds holds (RR gives the bounds `start`),
//! - the claimed boxes have their theorems (`claims_hold`),
//! - and, with tc, no decomposition into 22 terms has a type that Tomar's Corollary 4.6 excludes (`types_hold`),
//!
//! then <3,3,3> has no decomposition with 22 terms or fewer (`rank_ge_23`).
//!
//! A restart.  A run from the start has start = rr and no claimed box: the second result says so, and then the two
//! claims are empty.  A restarted run starts the ladder from the bounds that an earlier process reported after its
//! last finished step, with the steps after that one; it does not run the boxes that an earlier process proved
//! (`claimed`).  Its theorem then rests also on the record of the earlier process.
//!
//! The driver hears of the progress through `Report`, a trait without a contract: the call tells it each finished
//! step, check and box, and the driver writes the record.  The call gives it only shared references, so nothing that
//! the driver does there changes the data of the call.
use vstd::prelude::*;
use crate::quot::*;
use crate::reduce::*;
use crate::ip_build::IpFile;
use crate::ip_entry::{GroupWit, IpReport};
use crate::ladder::*;
use crate::reduce_run::*;
use crate::main_search::*;
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm3, rank_ge_23};

verus! {

/// The inputs of the raise of class c by its IP (`Ladder::raise`).
pub struct RaiseIn {
    pub c: usize,
    pub ip: IpFile,
    pub order: Vec<usize>,
    pub vecs: Vec<u32>,
    pub e: Vec<u16>,
    pub rowc: Vec<usize>,
    pub roww: Vec<SymW>,
    pub maxnodes: u64,
    pub wits: Vec<Option<GroupWit>>,
    pub split: usize,
    pub heavy: Vec<bool>,
    pub split2: usize,
    pub hardmax: u64,
}

/// A step of the ladder: the raise of a class by its IP, or `Mono(c, c2, w)`: class c gets the bound of class c2,
/// with a symmetry w that maps the representative of c into that of c2.
pub enum Step {
    Raise(RaiseIn),
    Mono(usize, usize, SymW),
}

/// A closure class: the class, its capacity, and the subspaces inside it with their classes and symmetries.
pub struct ClosureIn {
    pub c: usize,
    pub k: u8,
    pub subs: Vec<Vec<u16>>,
    pub subc: Vec<usize>,
    pub subg: Vec<usize>,
}

/// A box (r1, r2, r3) with the options of its search (`box_prove`).  With claimed the call does not run it: its
/// theorem comes from the record of an earlier process.
pub struct BoxIn {
    pub r1: u8,
    pub r2: u8,
    pub r3: u8,
    pub order: Vec<usize>,
    pub gp: Vec<usize>,
    pub maxnodes: u64,
    pub split: usize,
    pub heavy: Vec<bool>,
    pub split2: usize,
    pub hardmax: u64,
    pub claimed: bool,
}

/// What the driver hears of the progress: after each step of the ladder (with the bounds of that time), after each
/// check of phases 3 and 5 (what: 0 the group, 1 a closure class, 2 the points, 3 the kept table, 4 the cover), and
/// after each box.  No contract.
pub trait Report {
    fn step(&self, i: usize, ok: bool, lb: &Vec<u8>, rep: &IpReport);

    fn check(&self, what: u8, j: usize, ok: bool);

    fn boxed(&self, j: usize, ok: bool, rep: &IpReport);
}

/// Every class c has the bound b[c] on the target ts.
pub open spec fn class_bounds(ts: Seq<u16>, reps: Seq<Vec<u16>>, b: Seq<u8>) -> bool {
    forall|c: int| 0 <= c < reps.len() && c < b.len() ==> lb_ok(ts, #[trigger] reps[c]@, b[c] as int)
}

/// **The premise RR** for a class table: on <3,3,3>, every class has its bound in rr.
pub open spec fn rr_premise(reps: Seq<Vec<u16>>, rr: Seq<u8>) -> bool {
    forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> class_bounds(ts, reps, rr)
}

/// The claimed boxes have their theorems on <3,3,3>.
pub open spec fn claims_hold(boxes: Seq<BoxIn>, rows: Seq<Seq<u16>>, caps: Seq<int>) -> bool {
    forall|ts: Seq<u16>, j: int|
        #![trigger is_mm3(ts), boxes[j]]
        is_mm3(ts) && 0 <= j < boxes.len() && boxes[j].claimed ==> box_ok(
            ts,
            rows,
            caps,
            boxes[j].r1 as int,
            boxes[j].r2 as int,
            boxes[j].r3 as int,
        )
}

/// **The premise on the types** (Tomar's Corollary 4.6) on <3,3,3>.
pub open spec fn types_hold() -> bool {
    forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> types_ok(ts)
}

/// The triples of the boxes.
pub open spec fn triples(boxes: Seq<BoxIn>) -> Seq<(u8, u8, u8)> {
    Seq::new(boxes.len(), |j: int| (boxes[j].r1, boxes[j].r2, boxes[j].r3))
}

/// Two lists of bytes are equal.
fn same_bytes(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    assert(a@ =~= b@);
    true
}

/// **The rank bound in one call.**  The first result true means: with the premise RR, the claims of a restart and,
/// with tc, the premise on the types, <3,3,3> has no decomposition with 22 terms or fewer.  The second result true
/// means that the run has no claim: it started from RR's bounds and ran every box.
#[verifier::loop_isolation(false)]
pub fn rank_prove<R: Report>(
    reps: Vec<Vec<u16>>,
    rr: Vec<u8>,
    start: Vec<u8>,
    steps: Vec<Step>,
    syms: Vec<SymW>,
    closures: Vec<ClosureIn>,
    pc: Vec<usize>,
    pg: Vec<usize>,
    rows: Vec<Vec<u16>>,
    caps: Vec<u8>,
    rc: Vec<u16>,
    rg: Vec<u32>,
    boxes: Vec<BoxIn>,
    tc: bool,
    nt: usize,
    round_robin: bool,
    report: &R,
) -> (res: (bool, bool))
    ensures
        res.0 ==> (rr_premise(reps@, rr@) && (rr_premise(reps@, rr@) ==> rr_premise(reps@, start@)) && claims_hold(
            boxes@,
            rows_view(rows@),
            caps_view(caps@),
        ) && (tc ==> types_hold()) ==> rank_ge_23()),
        res.1 ==> res.0 && start@ == rr@ && forall|j: int| 0 <= j < boxes.len() ==> !(#[trigger] boxes@[j]).claimed,
{
    let ghost reps0 = reps@;
    let ghost start0 = start@;
    let from_rr = same_bytes(&start, &rr);
    // phase 1: the ladder starts from the bounds start
    let mut ld = match Ladder::new(reps, start) {
        Some(l) => l,
        None => {
            report.check(5, 0, false);
            return (false, false);
        },
    };
    // phase 2: the steps of the ladder
    let mut i: usize = 0;
    while i < steps.len()
        invariant
            ld.inv(),
            ld.reps@ == reps0,
            ld.rr@ == start0,
        decreases steps.len() - i,
    {
        let (ok, rep) = match &steps[i] {
            Step::Raise(r) => ld.raise(
                r.c,
                &r.ip,
                &r.order,
                &r.vecs,
                &r.e,
                &r.rowc,
                &r.roww,
                r.maxnodes,
                &r.wits,
                r.split,
                &r.heavy,
                r.split2,
                nt,
                round_robin,
                r.hardmax,
            ),
            Step::Mono(c, c2, w) => (ld.mono(*c, *c2, w), empty_report()),
        };
        report.step(i, ok, &ld.lb, &rep);
        if !ok {
            return (false, false);
        }
        i = i + 1;
    }
    // phase 3: the group, the closure classes, the points and the kept table
    let st = match SymTab::new(&ld.trows, syms) {
        Some(s) => s,
        None => {
            report.check(0, 0, false);
            return (false, false);
        },
    };
    report.check(0, 0, true);
    let mut cc = cc_new(&ld);
    let mut k: usize = 0;
    while k < closures.len()
        invariant
            ld.inv(),
            st.ok(ld.trows@),
            cc_ok(&ld, cc@),
        decreases closures.len() - k,
    {
        let cl = &closures[k];
        let ok = closure_class(&ld, &st, &mut cc, cl.c, cl.k, &cl.subs, &cl.subc, &cl.subg);
        report.check(1, k, ok);
        if !ok {
            return (false, false);
        }
        k = k + 1;
    }
    let ok_points = points_check(&ld, &st, &pc, &pg);
    report.check(2, 0, ok_points);
    if !ok_points {
        return (false, false);
    }
    let ok_kept = kept_check(&ld, &st, &cc, &rows, &caps, &rc, &rg);
    report.check(3, 0, ok_kept);
    if !ok_kept {
        return (false, false);
    }
    // phase 4: the boxes on the kept table of phase 3
    let ghost ts0 = ld.trows@;
    let ghost rowsv = rows_view(rows@);
    let ghost capsv = caps_view(caps@);
    let mut no_claim = true;
    let mut j: usize = 0;
    while j < boxes.len()
        invariant
            ld.inv(),
            ts0 == ld.trows@,
            st.ok(ld.trows@),
            rowsv == rows_view(rows@),
            capsv == caps_view(caps@),
            no_claim ==> forall|j2: int| 0 <= j2 < j ==> !(#[trigger] boxes@[j2]).claimed,
            forall|j2: int|
                0 <= j2 < j && !(#[trigger] boxes@[j2]).claimed ==> box_ok(
                    ts0,
                    rowsv,
                    capsv,
                    boxes@[j2].r1 as int,
                    boxes@[j2].r2 as int,
                    boxes@[j2].r3 as int,
                ),
        decreases boxes.len() - j,
    {
        let b = &boxes[j];
        if b.claimed {
            no_claim = false;
        } else {
            let (ok, rep) = box_prove(
                &ld.trows,
                &st,
                &rows,
                &caps,
                b.r1,
                b.r2,
                b.r3,
                &b.order,
                &b.gp,
                b.maxnodes,
                b.split,
                &b.heavy,
                b.split2,
                nt,
                round_robin,
                b.hardmax,
            );
            report.boxed(j, ok, &rep);
            if !ok {
                return (false, false);
            }
        }
        j = j + 1;
    }
    // phase 5: the boxes hold every open type
    let mut tri: Vec<(u8, u8, u8)> = Vec::new();
    let mut j3: usize = 0;
    while j3 < boxes.len()
        invariant
            j3 <= boxes.len(),
            tri@ =~= triples(boxes@).subrange(0, j3 as int),
        decreases boxes.len() - j3,
    {
        tri.push((boxes[j3].r1, boxes[j3].r2, boxes[j3].r3));
        j3 = j3 + 1;
    }
    assert(tri@ =~= triples(boxes@));
    let ok_cover = cover_check(&tri, tc);
    report.check(4, 0, ok_cover);
    if !ok_cover {
        return (false, false);
    }
    // phase 6: the proof
    proof {
        let bxs = boxes_view(tri@);
        if rr_premise(reps0, rr@) && (rr_premise(reps0, rr@) ==> rr_premise(reps0, start0)) && claims_hold(
            boxes@,
            rowsv,
            capsv,
        ) && (tc ==> types_hold()) {
            assert(is_mm3(ts0));
            assert(class_bounds(ts0, reps0, start0));
            assert(ld.rr_ok()) by {
                assert forall|c: int| 0 <= c < ld.reps.len() implies lb_ok(
                    ld.trows@,
                    #[trigger] ld.reps[c]@,
                    ld.rr[c] as int,
                ) by {
                    assert(ld.reps[c] == reps0[c]);
                    assert(ld.rr[c] == start0[c]);
                }
            }
            assert(points_ok(ts0));
            assert(kept_ok(ts0, rowsv, capsv));
            assert forall|i2: int| 0 <= i2 < bxs.len() implies box_ok(
                ts0,
                rowsv,
                capsv,
                (#[trigger] bxs[i2]).0,
                bxs[i2].1,
                bxs[i2].2,
            ) by {
                assert(bxs[i2] == (boxes@[i2].r1 as int, boxes@[i2].r2 as int, boxes@[i2].r3 as int));
                if boxes@[i2].claimed {
                    assert(is_mm3(ts0) && 0 <= i2 < boxes@.len() && boxes@[i2].claimed);
                }
            }
            if tc {
                assert(types_ok(ts0));
            }
            theorem_main(ts0, rowsv, capsv, bxs, tc);
        }
    }
    (true, from_rr && no_claim)
}

} // verus!
