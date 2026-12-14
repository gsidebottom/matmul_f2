//! One verified entry point for the theorem of an IP (2026-12-14, after stage 8 of PLAN_ipenum.md).
//!
//! Before, the driver called the verified steps one by one: `build`, `IpLeaf::new`, `GroupCheck::check` for each
//! group element, then `ip_theorem_run`, `ip_theorem_queue` or `ip_theorem_threads`.  The driver is not verified, so
//! nothing checked that it gave the same IP, model and leaf to the check of the group and to the theorem.
//!
//! `ip_prove` does all of these steps itself.  It has no precondition, so a caller outside the proof cannot break
//! one.  Its inputs are what the driver reads or finds: the IP (`IpFile`), the order of the labels, the vector of
//! each label, vectors that span E, the node limits, the witnesses of the group elements (found by a search that is
//! not verified; `GroupCheck::check` checks them here), and how to run (the split, the heavy jobs, the threads).
//!
//! Its contract is `ip_proved`, which names only the inputs.  There is a model and a layout of the elements that
//! `build_ok` ties to the IP, and a linear map on the first factors that is zero on E, with these properties: for
//! every solution over the labels of the IP, the images of the vectors of its elements have no completion on the
//! quotient of <3,3,3> under the map.  `lemma_ip_proved` gives these witnesses back, in the form that
//! `lemma_ip_refuted` of ip_orbit.rs takes for premise 2 of top.rs.

use vstd::prelude::*;
use crate::ip_build::*;
use crate::ip_leaf::*;
use crate::ip_orbit::*;
use crate::ip_threads::*;
#[cfg(verus_keep_ghost)]
use crate::top::{has_completion, is_mm3};

verus! {

/// The witnesses of one group element of the model, as `GroupCheck::check` takes them: the permutation p of the
/// file with its inverse pinv, a row wit[j] for each row j of the file, and the symmetry (k, prow, bs, cs, sw) of
/// the quotient target.
pub struct GroupWit {
    pub p: usize,
    pub pinv: Vec<u16>,
    pub wit: Vec<usize>,
    pub k: usize,
    pub prow: Vec<u16>,
    pub bs: Vec<u16>,
    pub cs: Vec<u16>,
    pub sw: bool,
}

/// What `ip_prove` did, for the driver's output.  It carries no proof.
pub struct IpReport {
    /// How far the run came: 0 the build refused the file; 1 the leaf setup refused E or a vector; 2 a group
    /// element is without witnesses or failed its check; 3 the theorem ran.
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
    /// The theorem ran on threads (with the jobs of the split), or on one thread.
    pub threaded: bool,
    pub njobs: usize,
    /// The counts of the search and of the completion search.  On one thread the nodes, the leaves and the check
    /// value of the search are not counted, and are 0 here.
    pub st: ThreadStats,
}

/// `ip_proved` with its witnesses: the built model b, the map (its functionals fx and their number k), the quotient
/// target tq, and the value ival of each element.
pub open spec fn ip_proved_with(
    ip: &IpFile,
    vecs: Seq<u32>,
    e: Seq<u16>,
    b: IpBuilt,
    fx: Seq<u16>,
    k: int,
    tq: Seq<u16>,
    ival: Seq<u16>,
) -> bool {
    // the model and the layout of the elements are those of the IP
    &&& build_ok(ip, &b)
    // the map has k functionals and is zero on every vector of e, so on E
    &&& 1 <= k <= 9
    &&& fx.len() == 9
    &&& forall|j: int| 0 <= j < e.len() ==> kills(fx, k, #[trigger] e[j])
    // tq is the quotient of <3,3,3> under the map
    &&& forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> is_quot(ts, fx, k, tq)
    // the value of an element is the image of the vector of its label
    &&& ival.len() == b.md.nx
    &&& forall|x: int|
        0 <= x < b.md.nx ==> (#[trigger] b.lay.elab[x] as int) < vecs.len() && vecs[b.lay.elab[x] as int] < 512
    &&& forall|x: int| 0 <= x < b.md.nx ==> #[trigger] ival[x] == qval(fx, k, vecs[b.lay.elab[x] as int] as u16)
    // no solution over the labels has an instance with a completion
    &&& forall|c: Seq<int>| #[trigger]
        ip.lfeasible(c) ==> !has_completion(tq, inst_of(ival, eseq(&b.md, &b.lay, c)))
}

/// **The theorem of an IP, on its inputs.**  For the IP of the file, the vectors vecs of its labels and the vectors
/// e that span E: no solution over the labels has an instance with a completion on the quotient of <3,3,3> by a
/// linear map that is zero on E.
pub open spec fn ip_proved(ip: &IpFile, vecs: Seq<u32>, e: Seq<u16>) -> bool {
    exists|b: IpBuilt, fx: Seq<u16>, k: int, tq: Seq<u16>, ival: Seq<u16>| #[trigger]
        ip_proved_with(ip, vecs, e, b, fx, k, tq, ival)
}

/// The witnesses of `ip_proved`: the built model, the quotient target and the values of the elements, with the
/// premise of `lemma_ip_refuted` (ip_orbit.rs), which gives premise 2 of top.rs for the instances of the IP.
pub proof fn lemma_ip_proved(ip: &IpFile, vecs: Seq<u32>, e: Seq<u16>) -> (w: (IpBuilt, Seq<u16>, Seq<u16>))
    requires
        ip_proved(ip, vecs, e),
    ensures
        build_ok(ip, &w.0),
        forall|c: Seq<int>| #[trigger]
            ip.lfeasible(c) ==> !has_completion(w.1, inst_of(w.2, eseq(&w.0.md, &w.0.lay, c))),
{
    let (b, fx, k, tq, ival) = choose|b: IpBuilt, fx: Seq<u16>, k: int, tq: Seq<u16>, ival: Seq<u16>| #[trigger]
        ip_proved_with(ip, vecs, e, b, fx, k, tq, ival);
    (b, tq, ival)
}

/// **The entry point.**  Builds the model of the IP in the given order of the labels, sets up the leaf on the
/// quotient of <3,3,3> by E, checks every group element of the model with its witnesses, and runs the theorem: on
/// nt threads when nt >= 2 and the split is inside the search (the jobs from a shared counter, or in fixed shares
/// with round_robin; the jobs marked in heavy are split again at depth split2), else on one thread.  The hard
/// leaves are refuted with the node limit hardmax.  Returns true only when `ip_proved` holds.
pub fn ip_prove(
    ip: &IpFile,
    order: &Vec<usize>,
    vecs: &Vec<u32>,
    e: &Vec<u16>,
    maxnodes: u64,
    wits: &Vec<Option<GroupWit>>,
    split: usize,
    heavy: &Vec<bool>,
    split2: usize,
    nt: usize,
    round_robin: bool,
    hardmax: u64,
) -> (res: (bool, IpReport))
    ensures
        res.0 ==> ip_proved(ip, vecs@, e@),
{
    let zero = ThreadStats { ok: false, nodes: 0, leaves: 0, unsat: 0, sat: 0, abort: 0, kn_nodes: 0, hard: 0, hash: 0 };
    let mut rep = IpReport {
        stage: 0,
        r: 0,
        nx: 0,
        nrows: 0,
        ng: 0,
        xl: 0,
        n_wit: 0,
        n_ok: 0,
        threaded: false,
        njobs: 0,
        st: zero,
    };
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
    // the leaf on the quotient target
    let mut lf = match IpLeaf::new(&b.md, &b.lay.elab, vecs, e, maxnodes) {
        Some(lf) => lf,
        None => {
            return (false, rep);
        },
    };
    rep.stage = 2;
    rep.xl = lf.kern.tg.xl;
    let ghost fx = lf.fx@;
    let ghost k = lf.k@;
    let ghost tq = lf.kern.tg.ts@;
    let ghost ival = lf.ival@;
    proof {
        reveal(IpLeaf::inv);
    }
    if lf.trows.len() != 81 || lf.ival.len() != b.md.nx {
        return (false, rep);
    }
    // the group
    let mut gc = GroupCheck::new(b.md.ng);
    let mut g: usize = 0;
    let mut n_wit: usize = 0;
    let mut n_ok: usize = 0;
    while g < wits.len()
        invariant
            build_ok(ip, &b),
            gc.good(ip, &b, lf.trows@, lf.ival@),
            lf.trows.len() == 81,
            lf.ival.len() == b.md.nx,
            g <= wits.len(),
            n_wit <= g,
            n_ok <= g,
        decreases wits.len() - g,
    {
        match &wits[g] {
            Some(w) => {
                n_wit = n_wit + 1;
                if gc.check(ip, &b, &lf.trows, &lf.ival, g, w.p, &w.pinv, &w.wit, w.k, &w.prow, &w.bs, &w.cs, w.sw) {
                    n_ok = n_ok + 1;
                }
            },
            None => {},
        }
        g = g + 1;
    }
    rep.n_wit = n_wit;
    rep.n_ok = n_ok;
    if !gc.all() {
        return (false, rep);
    }
    rep.stage = 3;
    // the theorem
    if nt >= 2 && split > 0 && split < b.md.r {
        let ghost bg = b;
        let elab = b.lay.elab.clone();
        let (ok, st, njobs) = if round_robin {
            ip_theorem_threads(ip, b, &lf, &gc, &elab, vecs, split, heavy, split2, nt, hardmax)
        } else {
            ip_theorem_queue(ip, b, &lf, &gc, &elab, vecs, split, heavy, split2, nt, hardmax)
        };
        rep.threaded = true;
        rep.njobs = njobs;
        rep.st = st;
        proof {
            if ok {
                assert(ip_proved_with(ip, vecs@, e@, bg, fx, k, tq, ival));
            }
        }
        (ok, rep)
    } else {
        let ok = ip_theorem_run(ip, &b, &mut lf, &gc, &b.lay.elab, vecs, split, hardmax);
        rep.st = ThreadStats {
            ok,
            nodes: 0,
            leaves: 0,
            unsat: lf.n_unsat,
            sat: lf.n_sat,
            abort: lf.n_abort,
            kn_nodes: lf.kn_nodes,
            hard: lf.hard.len() as u64,
            hash: 0,
        };
        proof {
            if ok {
                assert(ip_proved_with(ip, vecs@, e@, b, fx, k, tq, ival));
            }
        }
        (ok, rep)
    }
}

} // verus!
