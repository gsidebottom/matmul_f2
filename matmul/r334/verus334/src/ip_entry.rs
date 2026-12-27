//! One verified entry point for the theorem of an IP (2026-12-25; from ip_entry.rs of the <3,3,3> crate).
//!
//! `ip_prove` does every step of the search of one IP itself: the model (`build`), the map modulo E with its checks
//! (`QMap::new`), the quotient target, the value of every element, the check of every group element with its
//! witnesses, the jobs (a split of the search and the cuts of the plan), the threads, and the second search of the
//! hard leaves.  Its inputs are what the driver reads or finds; none of them is trusted.  The oracles and the plan
//! have no contract.
//!
//! Its contract is `ip_proved`, which names only the inputs.  Against the <3,3,3> crate it differs in three points:
//!
//! - no row has a witness under a group element.  The rows are semantic (ip_sem.rs): the first factors of a
//!   decomposition keep every row whose subspace has its bound, and the ladder has those bounds only under its
//!   premise.  So `ip_proved` keeps the two facts that the run checks (every group element is a symmetry that
//!   acts on the values as on the elements, and every canonical solution is refuted), and raise.rs puts them
//!   together with the bounds of the rows;
//! - a refuted leaf is refuted under the premise of the rule for equal first factors (`leaf_claim`, kleaf.rs);
//! - the map modulo E comes with its checks (`QMap::ok`), which raise.rs needs for the way back from the quotient.

use vstd::prelude::*;
use std::sync::Arc;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_dfs::*;
use crate::ip_run::*;
use crate::ip_build::*;
use crate::ip_inst::*;
use crate::ip_orbit::*;
use crate::ip_sem::*;
use crate::qmap::*;
use crate::kleaf::*;
use crate::ip_par::*;
use crate::kstate::Opt;
use crate::ksym::Gl4;
use crate::quo::{quot_rows, qval_exec};
use crate::raise_lift::{GroupCheckLift, element_reps};
use crate::top::mm334_rows;
#[cfg(verus_keep_ghost)]
use crate::quo::{qval, is_quot};
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm334, lemma_mm334_unique};
#[cfg(verus_keep_ghost)]
use crate::raise_lift::{ip_proved_lift, ip_lift_with, g_lift};
#[cfg(verus_keep_ghost)]
use crate::lift::has_lift_completion;

verus! {

/// The witnesses of one group element of the model, as `GroupCheckSel::check` takes them: the permutation p of the
/// file with its inverse pinv, and the symmetry (k, prow, bs, cs, sw) of the quotient target.  In lift mode
/// (`GroupCheckLift::check`, raise_lift.rs) the symmetry of the full target is (fprow, bs, cs, sw): fprow has the
/// nine functionals of P.
pub struct GroupWit {
    pub p: usize,
    pub pinv: Vec<u16>,
    pub k: usize,
    pub prow: Vec<u16>,
    pub bs: Vec<u16>,
    pub cs: Vec<u16>,
    pub sw: bool,
    pub fprow: Vec<u16>,
}

/// What `ip_prove` did, for the driver's output.  It carries no proof.
pub struct IpReport {
    /// How far the run came: 0 the build refused the file; 1 the map modulo E failed a check; 2 a label has no
    /// vector, or a vector in E; 3 a group element is without witnesses or failed its check; 4 no oracle, or a
    /// solution has more than 32 elements; 5 the search ran.
    pub stage: u8,
    /// The model: the size of a solution, the elements, the rows that can bind, the group elements.
    pub r: usize,
    pub nx: usize,
    pub nrows: usize,
    pub ng: usize,
    /// The number of functionals of the quotient target, plus 1.
    pub xl: usize,
    /// The group elements with witnesses, and those that passed the check.
    pub n_wit: usize,
    pub n_ok: usize,
    /// The jobs, the jobs that the plan cut again, and the nodes of the searches that made the jobs.
    pub njobs: usize,
    pub ncut: usize,
    pub top_nodes: u64,
    /// The threads: every job ran, the counts, and the leaves that stayed open with the answer of the second search.
    pub ran_all: bool,
    /// The rounds of the threads, and the jobs that the threads gave back (the spill).
    pub rounds: usize,
    pub nspill: u64,
    /// The hard leaves of the first pass, and the pieces of hard leaves that were searched (each of at most hardmax
    /// nodes).
    pub nhard: u64,
    pub npieces: u64,
    /// The hard leaves that the second pass left for the pieces, and the counts of the second pass.
    pub nhard2: u64,
    pub st2: RunStats,
    pub st: RunStats,
    pub open: Vec<Vec<u16>>,
    pub okind: Vec<u8>,
}

/// `ip_proved` with its witnesses: the built model b, the map qm modulo E, the quotient target tq, and the value
/// ival of each element.
pub open spec fn ip_proved_with(ip: &IpFile, vecs: Seq<u32>, e: Seq<u16>, gauge: bool, b: IpBuilt, qm: QMap, tq: Seq<u16>, ival: Seq<u16>) -> bool {
    // the model and the layout of the elements are those of the IP
    &&& build_ok(ip, &b)
    &&& ip.r <= 32
    // the map modulo E, with its checks
    &&& qm.ok(e)
    // tq is the quotient of <3,3,4> under the map
    &&& forall|ts: Seq<u16>| #[trigger] is_mm334(ts) ==> is_quot(ts, qm.fx@, qm.k as int, tq)
    // the value of an element is the image of the vector of its label, and it is not zero
    &&& ival.len() == b.md.nx
    &&& forall|x: int|
        0 <= x < b.md.nx ==> (#[trigger] b.lay.elab[x] as int) < vecs.len() && vecs[b.lay.elab[x] as int] < 512
    &&& forall|x: int|
        0 <= x < b.md.nx ==> #[trigger] ival[x] == qval(qm.fx@, qm.k as int, vecs[b.lay.elab[x] as int] as u16) && ival[x] != 0
    // every group element of the model is a symmetry of tq that acts on the values as on the elements
    &&& forall|g: int| 0 <= g < b.md.ng ==> #[trigger] g_good_sel(ip, &b, tq, ival, Seq::<usize>::empty(), g)
    // every canonical solution of the model is refuted
    &&& forall|f: Seq<int>| #[trigger]
        b.md.feasible(f) && canonical(&b.md, f) ==> leaf_claim(tq, qm.lift.len() as int, gauge, ip.r as int, ival, f)
}

/// **The theorem of the search of an IP, on its inputs.**  For the IP of the file, the vectors vecs of its labels
/// and the vectors e that span E: every group element of the IP is a symmetry of the quotient of <3,3,4> by E, and
/// the instance of every canonical solution has no completion on that quotient (with gauge: under the premise that
/// no instance with fewer first factors has one).
pub open spec fn ip_proved(ip: &IpFile, vecs: Seq<u32>, e: Seq<u16>, gauge: bool) -> bool {
    exists|b: IpBuilt, qm: QMap, tq: Seq<u16>, ival: Seq<u16>| #[trigger] ip_proved_with(ip, vecs, e, gauge, b, qm, tq, ival)
}

pub fn empty_report() -> IpReport {
    IpReport {
        stage: 0,
        r: 0,
        nx: 0,
        nrows: 0,
        ng: 0,
        xl: 0,
        n_wit: 0,
        n_ok: 0,
        njobs: 0,
        ncut: 0,
        top_nodes: 0,
        ran_all: false,
        rounds: 0,
        nspill: 0,
        nhard: 0,
        npieces: 0,
        nhard2: 0,
        st2: zero_stats(),
        st: zero_stats(),
        open: Vec::new(),
        okind: Vec::new(),
    }
}

/// The value of every element: the image of the vector of its label.  None when a label has no vector, a vector
/// that is not a 9-bit vector, or a vector with the image 0 (a vector of E).
#[verifier::loop_isolation(false)]
pub fn element_values(b: &IpBuilt, vecs: &Vec<u32>, qm: &QMap) -> (res: Option<Vec<u16>>)
    requires
        b.lay.elab.len() == b.md.nx,
        qm.fx.len() == 9,
        qm.k <= 9,
    ensures
        res matches Some(ival) ==> {
            &&& ival.len() == b.md.nx
            &&& forall|x: int|
                0 <= x < b.md.nx ==> (#[trigger] b.lay.elab[x] as int) < vecs.len() && vecs[b.lay.elab[x] as int] < 512
            &&& forall|x: int|
                0 <= x < b.md.nx ==> #[trigger] ival[x] == qval(qm.fx@, qm.k as int, vecs[b.lay.elab[x] as int] as u16) && ival[x] != 0
        },
{
    let nx = b.md.nx;
    let mut ival: Vec<u16> = Vec::new();
    let mut x: usize = 0;
    while x < nx
        invariant
            x <= nx,
            ival.len() == x,
            forall|x2: int| 0 <= x2 < x ==> (#[trigger] b.lay.elab[x2] as int) < vecs.len() && vecs[b.lay.elab[x2] as int] < 512,
            forall|x2: int|
                0 <= x2 < x ==> #[trigger] ival[x2] == qval(qm.fx@, qm.k as int, vecs[b.lay.elab[x2] as int] as u16) && ival[x2] != 0,
        decreases nx - x,
    {
        let l = b.lay.elab[x] as usize;
        if l >= vecs.len() || vecs[l] >= 512 {
            return None;
        }
        let v = qval_exec(&qm.fx, qm.k, vecs[l] as u16);
        if v == 0 {
            return None;
        }
        ival.push(v);
        x = x + 1;
    }
    Some(ival)
}

/// **The entry point.**  Returns true only when `ip_proved` holds (with `lift`: `ip_proved_lift`, the raise of the
/// point e[0] in lift mode, raise_lift.rs).  The oracles (one for each thread; the first one also serves the
/// searches that make the jobs) and the plan of the jobs are not trusted.  `split` is the depth of the first cut of
/// the search into jobs, and the plan may cut jobs again, `rounds` times at most.  The node limits of the
/// completion search (maxnodes, hardmax and secondmax; ip_par.rs) change only the time of the run.
#[verifier::loop_isolation(false)]
pub fn ip_prove<O: IpOracle + Send + 'static, P: JobPlan>(
    ip: &IpFile,
    order: &Vec<usize>,
    vecs: &Vec<u32>,
    e: &Vec<u16>,
    wits: &Vec<Option<GroupWit>>,
    orcs: Vec<O>,
    plan: &mut P,
    split: usize,
    rounds: usize,
    sy: Arc<Gl4>,
    opt: Opt,
    maxnodes: u64,
    hardmax: u64,
    secondmax: u64,
    lift: bool,
) -> (res: (bool, IpReport))
    requires
        sy.wf(),
    ensures
        res.0 && !lift ==> ip_proved(ip, vecs@, e@, opt.gauge),
        res.0 && lift ==> ip_proved_lift(ip, vecs@, e@),
{
    let mut rep = empty_report();
    // the model
    let b = match build(ip, order) {
        Some(b) => b,
        None => {
            return (false, rep);
        },
    };
    rep.stage = 1;
    rep.r = b.md.r;
    rep.nx = b.md.nx;
    rep.nrows = b.md.rows.len();
    rep.ng = b.md.ng;
    // the map modulo E and the quotient target
    let qm = match QMap::new(e) {
        Some(q) => q,
        None => {
            return (false, rep);
        },
    };
    let xl = qm.lift.len();
    let trows = quot_rows(&qm.fx, qm.k);
    rep.stage = 2;
    rep.xl = xl;
    // the values of the elements
    let ival = match element_values(&b, vecs, &qm) {
        Some(v) => v,
        None => {
            return (false, rep);
        },
    };
    // lift mode: a point, no rule for equal first factors, at most 31 terms; the full target and the representative
    // of each element
    let full = mm334_rows();
    let rvec = if lift {
        if e.len() != 1 || e[0] == 0 || opt.gauge || b.md.r > 31 {
            return (false, rep);
        }
        match element_reps(&b, vecs) {
            Some(rv) => rv,
            None => {
                return (false, rep);
            },
        }
    } else {
        Vec::new()
    };
    let v = if lift {
        e[0]
    } else {
        0u16
    };
    rep.stage = 3;
    // the group
    let sel: Vec<usize> = Vec::new();
    let nowit: Vec<usize> = Vec::new();
    let mut gc = GroupCheckSel::new(b.md.ng);
    let mut gl = GroupCheckLift::new(b.md.ng);
    let mut g: usize = 0;
    let mut n_wit: usize = 0;
    let mut n_ok: usize = 0;
    while g < wits.len()
        invariant
            build_ok(ip, &b),
            gc.good(ip, &b, trows@, ival@, sel@),
            gl.good(ip, &b, full@, v, rvec@),
            lift ==> rvec.len() == b.md.nx,
            full.len() == 108,
            trows.len() == 108,
            ival.len() == b.md.nx,
            sel.len() == 0,
            nowit.len() == 0,
            g <= wits.len(),
            n_wit <= g,
            n_ok <= g,
        decreases wits.len() - g,
    {
        match &wits[g] {
            Some(w) => {
                n_wit = n_wit + 1;
                if lift {
                    if gl.check(ip, &b, &full, v, &rvec, g, w.p, &w.pinv, &w.fprow, &w.bs, &w.cs, w.sw) {
                        n_ok = n_ok + 1;
                    }
                } else if gc.check(ip, &b, &trows, &ival, &sel, g, w.p, &w.pinv, &nowit, w.k, &w.prow, &w.bs, &w.cs, w.sw) {
                    n_ok = n_ok + 1;
                }
            },
            None => {},
        }
        g = g + 1;
    }
    rep.n_wit = n_wit;
    rep.n_ok = n_ok;
    if lift {
        if !gl.all() {
            return (false, rep);
        }
    } else if !gc.all() {
        return (false, rep);
    }
    rep.stage = 4;
    let mut orcs = orcs;
    if orcs.len() == 0 || b.md.r > 32 {
        return (false, rep);
    }
    // the jobs
    let ghost bg = b;
    let md = b.md;
    let d0 = if split <= md.r {
        split
    } else {
        md.r
    };
    let mut o0 = orcs.pop().unwrap();
    let (mut jobs, s0) = split_jobs(&md, &mut o0, d0);
    let mut top_nodes = s0.nodes;
    let mut ncut: usize = 0;
    let mut round: usize = 0;
    while round < rounds
        invariant
            md.model_ok(),
            md.group_ok(),
            covered(&md, jobs@),
            jobs_short(&md, jobs@),
        decreases rounds - round,
    {
        let (j2, nc) = refine(&md, &mut o0, plan, &jobs);
        jobs = j2;
        ncut = ncut.wrapping_add(nc);
        if nc == 0 {
            break;
        }
        round = round + 1;
    }
    orcs.push(o0);
    rep.njobs = jobs.len();
    rep.ncut = ncut;
    rep.top_nodes = top_nodes;
    // the threads
    let ghost jg = jobs@;
    let ghost tq = trows@;
    let ghost iv = ival@;
    let ghost rv = rvec@;
    let ghost fl = full@;
    let li = LiftIn { on: lift, full, v, rvec };
    let sh = KShared { md, trows, xl, ival, opt, maxnodes, hardmax, secondmax, lift: li };
    let ghost shg = sh;
    let (ok, out) = run_threads(sh, jobs, sy, orcs);
    rep.stage = 5;
    rep.ran_all = out.ran_all;
    rep.st = out.st;
    rep.open = out.open;
    rep.okind = out.okind;
    rep.rounds = out.rounds;
    rep.nspill = out.nspill;
    rep.nhard = out.nhard;
    rep.npieces = out.npieces;
    rep.nhard2 = out.nhard2;
    rep.st2 = out.st2;
    proof {
        if ok && !lift {
            assert forall|f: Seq<int>| #[trigger] bg.md.feasible(f) && canonical(&bg.md, f) implies leaf_claim(
                tq,
                qm.lift.len() as int,
                opt.gauge,
                ip.r as int,
                iv,
                f,
            ) by {
                assert(in_jobs(jg, f));
                assert(shg.claim(f));
            }
            assert forall|g2: int| 0 <= g2 < bg.md.ng implies #[trigger] g_good_sel(ip, &bg, tq, iv, Seq::<usize>::empty(), g2) by {
                assert(gc.ok[g2]);
                assert(sel@ =~= Seq::<usize>::empty());
            }
            assert(ip_proved_with(ip, vecs@, e@, opt.gauge, bg, qm, tq, iv));
        }
        if ok && lift {
            assert forall|f: Seq<int>| #[trigger] bg.md.feasible(f) && canonical(&bg.md, f) implies !has_lift_completion(
                tq,
                inst_of(iv, f),
                fl,
                e@[0],
                inst_of(rv, f),
            ) by {
                assert(in_jobs(jg, f));
                assert(shg.claim(f));
            }
            assert forall|g2: int| 0 <= g2 < bg.md.ng implies #[trigger] g_lift(ip, &bg, fl, e@[0], rv, g2) by {
                assert(gl.ok[g2]);
            }
            assert(ip_lift_with(ip, vecs@, e@, bg, qm, tq, iv, rv, fl));
        }
    }
    (ok, rep)
}

} // verus!
