//! The jobs of a raise on threads, in rounds (2026-12-25; the place of ip_threads.rs of the <3,3,3> crate).
//!
//! The threads are vstd's spawn and join, with the shared data in Arc.  Each thread has its own profile search, its
//! own oracle and its own completion search, and takes the next job from a shared counter until none is left.  The
//! proof does not read the counter: a thread lists the jobs that it ran, and after the joins the main thread checks
//! that every job is in a list.
//!
//! **Rounds and the spill.**  Some jobs are far longer than the others.  When a thread has no job left, its oracle
//! knows it (`IpOracle::idle`), and the oracles of the busy threads then ask their searches to spill
//! (`IpOracle::spill`): from then on the search of the job gives every child that it would go into back as a job of
//! its own (`IpDfs::spilled`), so the job ends soon.  The jobs that come back are the jobs of the next round.  What a
//! round proves: every canonical solution that extends a job of the round has the claim of the raise
//! (`KShared::claim`), or extends a job of the next round.  When a round gives no job back, every canonical solution
//! has the claim.  The oracles decide when to spill; they are not trusted, and no choice of theirs loses a solution.
//!
//! **The hard leaves.**  A leaf that the completion search does not refute within the node limit `maxnodes` is a
//! hard leaf.  A thread gives its hard leaves back as well, as jobs of full length (a sequence extends itself), and
//! keeps working.  The rounds until no job is left are the first pass.  A leaf for which the completion search found
//! a completion (or that is not an instance) ends the run there, and goes to the driver as data (a leaf with a
//! completion shows that the class has no higher bound).  The second pass (2026-12-27; when `secondmax` is greater
//! than `maxnodes`) runs the hard leaves of the first pass as jobs, in rounds as before: each leaf on one thread, all
//! threads at once, with the node limit `secondmax`.  The hard leaves that are left are searched one after the other,
//! each on all threads, cut into pieces of at most `hardmax` nodes (ip_hard.rs).  A leaf that is not refuted there
//! makes the run fail.  So a large leaf holds neither the end of a round nor one thread for hours, and the many
//! leaves of a few million nodes do not each wait for a search on all threads.

use vstd::prelude::*;
use vstd::thread::*;
use vstd::atomic_ghost::*;
use std::sync::Arc;
use crate::ip_bits::*;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_dfs::*;
use crate::kleaf::*;
use crate::ip_hard::*;
use crate::ip_inst::*;
use crate::kstate::Opt;
use crate::ksym::Gl4;

verus! {

/// What the threads of a raise share.
pub struct KShared {
    pub md: IpModel,
    /// The quotient target, the number of its functionals plus 1, and the value of each element.
    pub trows: Vec<u16>,
    pub xl: usize,
    pub ival: Vec<u16>,
    /// The switches and the node limits of the completion search: of the first pass, of a piece of a hard leaf, and
    /// of the second pass (no second pass when it is not greater than maxnodes).
    pub opt: Opt,
    pub maxnodes: u64,
    pub hardmax: u64,
    pub secondmax: u64,
    /// The lift mode (stage S9c): the full target, the point and the representative of each element.
    pub lift: LiftIn,
}

impl KShared {
    pub open spec fn ok(&self) -> bool {
        &&& self.md.model_ok()
        &&& self.md.group_ok()
        &&& self.trows.len() == 108
        &&& forall|i: int| 0 <= i < 108 ==> #[trigger] self.trows[i] < 4096
        &&& 2 <= self.xl <= 512
    }

    /// The claim of the raise for the solution f.
    pub open spec fn claim(&self, f: Seq<int>) -> bool {
        mode_claim(
            self.trows@,
            self.xl as int,
            self.opt.gauge,
            self.md.r as int,
            self.ival@,
            self.lift.on,
            self.lift.full@,
            self.lift.v,
            self.lift.rvec@,
            f,
        )
    }
}

/// Every canonical solution that extends the job has the claim of the raise, or extends a job of sp or of hd.
pub open spec fn job_ok(sh: &KShared, job: Seq<u16>, sp: Seq<Vec<u16>>, hd: Seq<Vec<u16>>) -> bool {
    forall|f: Seq<int>| #[trigger] extends(f, as_ints(job)) && sh.md.feasible(f) && canonical(&sh.md, f) ==> sh.claim(f) || in_jobs(sp, f)
        || in_jobs(hd, f)
}

/// The jobs sp and the hard leaves hd that a thread gave back are short, and every entry of ran is a job of the round
/// that is ok with them.
pub open spec fn ran_good(sh: &KShared, jobs: Seq<Vec<u16>>, ran: Seq<usize>, sp: Seq<Vec<u16>>, hd: Seq<Vec<u16>>) -> bool {
    &&& jobs_short(&sh.md, sp)
    &&& jobs_short(&sh.md, hd)
    &&& forall|k: int| 0 <= k < ran.len() ==> (#[trigger] ran[k] as int) < jobs.len() && job_ok(sh, jobs[ran[k] as int]@, sp, hd)
}

/// A job that is ok with two lists of jobs is ok with every two lists that hold those jobs.
pub proof fn lemma_job_ok_mono(sh: &KShared, job: Seq<u16>, a: Seq<Vec<u16>>, ha: Seq<Vec<u16>>, b: Seq<Vec<u16>>, hb: Seq<Vec<u16>>)
    requires
        job_ok(sh, job, a, ha),
        forall|g: Seq<int>| in_jobs(a, g) ==> #[trigger] in_jobs(b, g),
        forall|g: Seq<int>| in_jobs(ha, g) ==> #[trigger] in_jobs(hb, g),
    ensures
        job_ok(sh, job, b, hb),
{
}

/// Two lists of jobs one after the other.
pub proof fn lemma_jobs_append(md: &IpModel, a: Seq<Vec<u16>>, b: Seq<Vec<u16>>)
    ensures
        forall|g: Seq<int>| in_jobs(a, g) ==> #[trigger] in_jobs(a + b, g),
        forall|g: Seq<int>| in_jobs(b, g) ==> #[trigger] in_jobs(a + b, g),
        jobs_short(md, a) && jobs_short(md, b) ==> jobs_short(md, a + b),
{
    let c = a + b;
    assert forall|g: Seq<int>| in_jobs(a, g) implies #[trigger] in_jobs(c, g) by {
        let i = choose|i: int| 0 <= i < a.len() && #[trigger] extends(g, as_ints(a[i]@));
        assert(c[i] == a[i]);
        assert(extends(g, as_ints(c[i]@)));
    }
    assert forall|g: Seq<int>| in_jobs(b, g) implies #[trigger] in_jobs(c, g) by {
        let i = choose|i: int| 0 <= i < b.len() && #[trigger] extends(g, as_ints(b[i]@));
        assert(c[a.len() + i] == b[i]);
        assert(extends(g, as_ints(c[a.len() + i]@)));
    }
    if jobs_short(md, a) && jobs_short(md, b) {
        assert forall|i: int| 0 <= i < c.len() implies (#[trigger] c[i]).len() <= md.r by {
            if i < a.len() {
                assert(c[i] == a[i]);
            } else {
                assert(c[i] == b[i - a.len()]);
            }
        }
    }
}

/// The predicate of the shared job counter: any value.  The proof does not use the counter.
pub struct AnyCount;

impl AtomicInvariantPredicate<(), usize, ()> for AnyCount {
    open spec fn atomic_inv(k: (), v: usize, g: ()) -> bool {
        true
    }
}

/// The counts of a search: of the profile search (nodes, leaves, sequences dropped for a violated row, cuts used
/// and cuts that failed their check) and of the completion search (leaves refuted, with a completion, over the
/// node limit, not instances; its nodes; the leaves that went to the hard list).
#[derive(Clone, Copy)]
pub struct RunStats {
    pub nodes: u64,
    pub leaves: u64,
    pub drop: u64,
    pub used: u64,
    pub rej: u64,
    pub n_unsat: u64,
    pub n_sat: u64,
    pub n_abort: u64,
    pub n_bad: u64,
    pub kn_nodes: u64,
    pub n_hard: u64,
}

pub fn zero_stats() -> RunStats {
    RunStats { nodes: 0, leaves: 0, drop: 0, used: 0, rej: 0, n_unsat: 0, n_sat: 0, n_abort: 0, n_bad: 0, kn_nodes: 0, n_hard: 0 }
}

pub fn add_stats(a: &RunStats, b: &RunStats) -> RunStats {
    RunStats {
        nodes: a.nodes.wrapping_add(b.nodes),
        leaves: a.leaves.wrapping_add(b.leaves),
        drop: a.drop.wrapping_add(b.drop),
        used: a.used.wrapping_add(b.used),
        rej: a.rej.wrapping_add(b.rej),
        n_unsat: a.n_unsat.wrapping_add(b.n_unsat),
        n_sat: a.n_sat.wrapping_add(b.n_sat),
        n_abort: a.n_abort.wrapping_add(b.n_abort),
        n_bad: a.n_bad.wrapping_add(b.n_bad),
        kn_nodes: a.kn_nodes.wrapping_add(b.kn_nodes),
        n_hard: a.n_hard.wrapping_add(b.n_hard),
    }
}

/// What a thread returns: whether every leaf of its jobs is refuted, the jobs that it ran, the jobs that it gave
/// back, the leaves that stayed open after the second search (with the answer of that search), its counts, and its
/// oracle for the next round.
pub struct ThreadOut<O> {
    pub ok: bool,
    pub ran: Vec<usize>,
    pub spilled: Vec<Vec<u16>>,
    pub hard: Vec<Vec<u16>>,
    pub hkind: Vec<u8>,
    pub st: RunStats,
    pub orc: O,
}

fn no_out<O>(orc: O) -> (out: ThreadOut<O>)
    ensures
        !out.ok,
{
    ThreadOut { ok: false, ran: Vec::new(), spilled: Vec::new(), hard: Vec::new(), hkind: Vec::new(), st: zero_stats(), orc }
}

/// The key of the sinks of a raise.
pub open spec fn shared_key(sh: &KShared) -> SinkKey {
    SinkKey {
        a: sh.trows@,
        b: sh.ival@,
        c: sh.lift.full@,
        d: sh.lift.rvec@,
        n: seq![
            sh.xl as int,
            if sh.opt.gauge { 1int } else { 0int },
            sh.md.r as int,
            if sh.lift.on { 1int } else { 0int },
            sh.lift.v as int,
        ],
    }
}

/// A sink with the key of the raise has the claims of the raise.
pub proof fn lemma_key_claim(sh: &KShared, ks: &KernSink, f: Seq<int>)
    requires
        ks.ckey() == shared_key(sh),
    ensures
        ks.claim(f) == sh.claim(f),
{
    let a = ks.ckey();
    let b = shared_key(sh);
    assert(a.n[0] == b.n[0]);
    assert(a.n[1] == b.n[1]);
    assert(a.n[2] == b.n[2]);
    assert(a.n[3] == b.n[3]);
    assert(a.n[4] == b.n[4]);
    assert(ks.kern.lift.v as int == sh.lift.v as int);
}

/// **The work of a thread in a round**: it takes the next job from the shared counter until none is left.  Its
/// search may spill, and its completion search has the node limit maxnodes; it gives back the spilled jobs and the
/// hard leaves.
#[verifier::loop_isolation(false)]
pub fn worker<O: IpOracle>(
    sh: &KShared,
    jobs: &Vec<Vec<u16>>,
    sy: Arc<Gl4>,
    next: &AtomicUsize<(), (), AnyCount>,
    orc: O,
    round: usize,
    maxnodes: u64,
) -> (out: ThreadOut<O>)
    requires
        sh.ok(),
        jobs_short(&sh.md, jobs@),
        sy.wf(),
        next.well_formed(),
    ensures
        out.ok ==> ran_good(sh, jobs@, out.ran@, out.spilled@, out.hard@),
{
    let md = &sh.md;
    let mut orc = orc;
    orc.begin(round);
    let mut ks = match KernSink::new(&sh.trows, sh.xl, &sh.ival, sy, sh.opt, maxnodes, md.r, &sh.lift) {
        Some(k) => k,
        None => {
            return no_out(orc);
        },
    };
    let mut s = IpDfs::new(md.r);
    s.allow_spill = true;
    let n = jobs.len();
    let mut ran: Vec<usize> = Vec::new();
    proof {
        assert(ks.ckey().n =~= shared_key(sh).n);
        assert(ks.ckey() == shared_key(sh));
    }
    // a thread runs at most n jobs
    let mut fuel = n;
    while fuel > 0
        invariant
            sh.ok(),
            jobs_short(md, jobs@),
            next.well_formed(),
            n == jobs.len(),
            s.set.len() == 0,
            s.stop == md.r,
            s.cb.t.len() == INB,
            jobs_short(md, s.spilled@),
            ks.inv(md),
            ks.key() == shared_key(sh),
            forall|k: int, f: Seq<int>|
                0 <= k < ran.len() && #[trigger] extends(f, as_ints(jobs[ran[k] as int]@)) && md.feasible(f) && canonical(md, f) ==> ks.done(f)
                    || in_jobs(s.spilled@, f),
            forall|k: int| 0 <= k < ran.len() ==> (#[trigger] ran[k] as int) < n,
        decreases fuel,
    {
        fuel = fuel - 1;
        let j = atomic_with_ghost!(next => fetch_add_wrapping(1); ghost g => { });
        if j >= n {
            break;
        }
        let ghost ks0 = ks;
        let ghost sp0 = s.spilled@;
        let ghost ran0 = ran@;
        s.spill = false;
        s.run_job(md, &mut orc, &mut ks, &jobs[j]);
        ran.push(j);
        proof {
            assert forall|k: int, f: Seq<int>|
                0 <= k < ran.len() && #[trigger] extends(f, as_ints(jobs[ran[k] as int]@)) && md.feasible(f) && canonical(md, f) implies ks.done(
                f,
            ) || in_jobs(s.spilled@, f) by {
                if k < ran0.len() {
                    assert(ran[k] == ran0[k]);
                    assert(ks0.done(f) || in_jobs(sp0, f));
                }
            }
            assert forall|k: int| 0 <= k < ran.len() implies (#[trigger] ran[k] as int) < n by {
                if k < ran0.len() {
                    assert(ran[k] == ran0[k]);
                }
            }
        }
    }
    orc.idle();
    let st = RunStats {
        nodes: s.nodes,
        leaves: s.nleaves,
        drop: s.ndrop,
        used: s.used,
        rej: s.rej,
        n_unsat: ks.n_unsat,
        n_sat: ks.n_sat,
        n_abort: ks.n_abort,
        n_bad: ks.n_bad,
        kn_nodes: ks.kn_nodes,
        n_hard: ks.hard.len() as u64,
    };
    let ghost ksf = ks;
    let mut hard: Vec<Vec<u16>> = Vec::new();
    let mut hkind: Vec<u8> = Vec::new();
    std::mem::swap(&mut hard, &mut ks.hard);
    std::mem::swap(&mut hkind, &mut ks.hkind);
    let spilled = s.spilled;
    proof {
        assert(hard@ == ksf.hard@);
        assert forall|i: int| 0 <= i < hard.len() implies (#[trigger] hard@[i]).len() <= md.r by {
            assert(ksf.hard[i].len() == md.r);
        }
        assert(ksf.ckey().n =~= shared_key(sh).n);
        assert forall|k: int| 0 <= k < ran.len() implies (#[trigger] ran[k] as int) < jobs.len() && job_ok(sh, jobs[ran[k] as int]@, spilled@, hard@)
            by {
            let j = ran[k] as int;
            assert forall|f: Seq<int>| #[trigger] extends(f, as_ints(jobs[j]@)) && md.feasible(f) && canonical(md, f) implies sh.claim(f)
                || in_jobs(spilled@, f) || in_jobs(hard@, f) by {
                assert(ksf.done(f) || in_jobs(spilled@, f));
                if ksf.claim(f) {
                    lemma_key_claim(sh, &ksf, f);
                } else if hard_has(ksf.hard@, f) {
                    lemma_hard_in_jobs(hard@, f);
                }
            }
        }
    }
    ThreadOut { ok: true, ran, spilled, hard, hkind, st, orc }
}

/// What the threads did, for the driver.
pub struct ParOut {
    /// Every round ended, and every job of every round is in the list of a thread.
    pub ran_all: bool,
    pub st: RunStats,
    /// The leaves that stayed open in the last round, with the answer of the completion search there.
    pub open: Vec<Vec<u16>>,
    pub okind: Vec<u8>,
    /// The rounds of both passes, the jobs that the threads gave back in the first pass, and its hard leaves.
    pub rounds: usize,
    pub nspill: u64,
    pub nhard: u64,
    /// The pieces of the hard leaves that were searched.
    pub npieces: u64,
    /// The hard leaves that the second pass left for the pieces, and the counts of the second pass.
    pub nhard2: u64,
    pub st2: RunStats,
}

pub fn empty_par() -> ParOut {
    ParOut {
        ran_all: false,
        st: zero_stats(),
        open: Vec::new(),
        okind: Vec::new(),
        rounds: 0,
        nspill: 0,
        nhard: 0,
        npieces: 0,
        nhard2: 0,
        st2: zero_stats(),
    }
}

/// **One round**: the jobs on one thread for each oracle, with the node limit maxnodes in the completion search.  It
/// gives back the jobs that the threads spilled, the hard leaves with the answers of the completion search, and the
/// oracles.  True: every canonical solution that extends a job of the round has the claim of the raise, or extends a
/// spilled job or a hard leaf.
#[verifier::loop_isolation(false)]
pub fn run_round<O: IpOracle + Send + 'static>(
    sh_a: Arc<KShared>,
    Ghost(g_sh): Ghost<KShared>,
    jobs: Vec<Vec<u16>>,
    sy: Arc<Gl4>,
    orcs: Vec<O>,
    round: usize,
    maxnodes: u64,
) -> (res: (bool, Vec<Vec<u16>>, Vec<Vec<u16>>, Vec<u8>, Vec<O>, RunStats))
    requires
        *sh_a == g_sh,
        g_sh.ok(),
        sy.wf(),
        jobs_short(&g_sh.md, jobs@),
    ensures
        jobs_short(&g_sh.md, res.1@),
        jobs_short(&g_sh.md, res.2@),
        res.0 ==> forall|f: Seq<int>| #[trigger] in_jobs(jobs@, f) && g_sh.md.feasible(f) && canonical(&g_sh.md, f) ==> g_sh.claim(f) || in_jobs(
            res.1@,
            f,
        ) || in_jobs(res.2@, f),
{
    let ghost gj = jobs@;
    let njobs = jobs.len();
    let jobs_a = Arc::new(jobs);
    let counter: AtomicUsize<(), (), AnyCount> = AtomicUsize::new(Ghost(()), 0, Tracked(()));
    let next_a = Arc::new(counter);
    let mut orcs = orcs;
    let mut handles: Vec<JoinHandle<ThreadOut<O>>> = Vec::new();
    while orcs.len() > 0
        invariant
            *sh_a == g_sh,
            (*jobs_a)@ == gj,
            (*next_a).well_formed(),
            sy.wf(),
            g_sh.ok(),
            jobs_short(&g_sh.md, gj),
            forall|t2: int, r: ThreadOut<O>|
                0 <= t2 < handles.len() && #[trigger] handles[t2].predicate(r) ==> (r.ok ==> ran_good(&g_sh, gj, r.ran@, r.spilled@, r.hard@)),
        decreases orcs.len(),
    {
        let orc = orcs.pop().unwrap();
        let s2 = sh_a.clone();
        let j2 = jobs_a.clone();
        let n2 = next_a.clone();
        let y2 = sy.clone();
        let gs: Ghost<KShared> = Ghost(g_sh);
        let gjj: Ghost<Seq<Vec<u16>>> = Ghost(gj);
        let h = spawn(
            move || -> (r: ThreadOut<O>)
                requires
                    *s2 == gs@,
                    gs@.ok(),
                    (*j2)@ == gjj@,
                    jobs_short(&gs@.md, gjj@),
                    y2.wf(),
                    (*n2).well_formed(),
                ensures
                    r.ok ==> ran_good(&gs@, gjj@, r.ran@, r.spilled@, r.hard@),
                {
                    let sr: &KShared = &s2;
                    let jr: &Vec<Vec<u16>> = &j2;
                    let nr: &AtomicUsize<(), (), AnyCount> = &n2;
                    worker(sr, jr, y2, nr, orc, round, maxnodes)
                },
        );
        handles.push(h);
    }
    // the joins: mark the jobs that the threads ran, and gather what they gave back and their oracles
    let mut done: Vec<bool> = Vec::new();
    for j in 0..njobs
        invariant
            done.len() == j,
            forall|j2: int| 0 <= j2 < j ==> !#[trigger] done[j2],
    {
        done.push(false);
    }
    let mut nxt: Vec<Vec<u16>> = Vec::new();
    let mut nhard: Vec<Vec<u16>> = Vec::new();
    let mut nkind: Vec<u8> = Vec::new();
    let mut back: Vec<O> = Vec::new();
    let mut st = zero_stats();
    let mut all_ok = true;
    while handles.len() > 0
        invariant
            done.len() == njobs,
            njobs == gj.len(),
            g_sh.ok(),
            jobs_short(&g_sh.md, nxt@),
            jobs_short(&g_sh.md, nhard@),
            forall|t2: int, r: ThreadOut<O>|
                0 <= t2 < handles.len() && #[trigger] handles[t2].predicate(r) ==> (r.ok ==> ran_good(&g_sh, gj, r.ran@, r.spilled@, r.hard@)),
            forall|j: int| 0 <= j < njobs && #[trigger] done[j] ==> job_ok(&g_sh, gj[j]@, nxt@, nhard@),
        decreases handles.len(),
    {
        let ghost hs = handles@;
        let h = handles.pop().unwrap();
        proof {
            assert(h == hs[hs.len() - 1]);
        }
        match h.join() {
            Result::Ok(r) => {
                st = add_stats(&st, &r.st);
                let ThreadOut { ok, ran, spilled, hard, hkind, st: _, orc } = r;
                back.push(orc);
                if ok {
                    let ghost n0 = nxt@;
                    let ghost h0 = nhard@;
                    let ghost sp = spilled@;
                    let ghost hd = hard@;
                    let mut spv = spilled;
                    let mut hdv = hard;
                    let mut hkv = hkind;
                    nxt.append(&mut spv);
                    nhard.append(&mut hdv);
                    nkind.append(&mut hkv);
                    proof {
                        lemma_jobs_append(&g_sh.md, n0, sp);
                        lemma_jobs_append(&g_sh.md, h0, hd);
                        assert(nxt@ == n0 + sp);
                        assert(nhard@ == h0 + hd);
                        assert forall|j: int| 0 <= j < njobs && #[trigger] done[j] implies job_ok(&g_sh, gj[j]@, nxt@, nhard@) by {
                            lemma_job_ok_mono(&g_sh, gj[j]@, n0, h0, nxt@, nhard@);
                        }
                    }
                    for k in 0..ran.len()
                        invariant
                            done.len() == njobs,
                            njobs == gj.len(),
                            ran_good(&g_sh, gj, ran@, sp, hd),
                            forall|g: Seq<int>| in_jobs(sp, g) ==> #[trigger] in_jobs(nxt@, g),
                            forall|g: Seq<int>| in_jobs(hd, g) ==> #[trigger] in_jobs(nhard@, g),
                            forall|j: int| 0 <= j < njobs && #[trigger] done[j] ==> job_ok(&g_sh, gj[j]@, nxt@, nhard@),
                    {
                        let j = ran[k];
                        if j < njobs {
                            proof {
                                lemma_job_ok_mono(&g_sh, gj[j as int]@, sp, hd, nxt@, nhard@);
                            }
                            done.set(j, true);
                        }
                    }
                } else {
                    all_ok = false;
                }
            },
            Result::Err(_) => {
                all_ok = false;
            },
        }
    }
    if !all_ok {
        return (false, nxt, nhard, nkind, back, st);
    }
    // every job must be in a list
    for j in 0..njobs
        invariant
            done.len() == njobs,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] done[j2],
    {
        if !done[j] {
            return (false, nxt, nhard, nkind, back, st);
        }
    }
    proof {
        assert forall|f: Seq<int>| #[trigger] in_jobs(gj, f) && g_sh.md.feasible(f) && canonical(&g_sh.md, f) implies g_sh.claim(f) || in_jobs(
            nxt@,
            f,
        ) || in_jobs(nhard@, f) by {
            let i = choose|i: int| 0 <= i < gj.len() && #[trigger] extends(f, as_ints(gj[i]@));
            assert(done[i]);
            assert(job_ok(&g_sh, gj[i]@, nxt@, nhard@));
        }
    }
    (true, nxt, nhard, nkind, back, st)
}

/// The most rounds of a pass.
pub const MAXROUNDS: usize = 0x10_0000;

/// What a pass gives back: whether a round gave no job back, the hard leaves with the answers of the completion
/// search, the oracles, the number of the next round, the counts, and the jobs that the threads gave back.
pub struct PassOut<O> {
    pub ok: bool,
    pub hard: Vec<Vec<u16>>,
    pub hkind: Vec<u8>,
    pub orcs: Vec<O>,
    pub round: usize,
    pub st: RunStats,
    pub nspill: u64,
}

/// **A pass**: the jobs in rounds, with the node limit lim in the completion search, until a round gives no job
/// back; the jobs that a round gives back are the jobs of the next, and the rounds are numbered from round0.  True:
/// every canonical solution that extends one of the jobs has the claim of the raise, or extends a hard leaf of the
/// pass.
#[verifier::loop_isolation(false)]
pub fn run_pass<O: IpOracle + Send + 'static>(
    sh_a: Arc<KShared>,
    Ghost(g_sh): Ghost<KShared>,
    jobs: Vec<Vec<u16>>,
    sy: Arc<Gl4>,
    orcs: Vec<O>,
    round0: usize,
    lim: u64,
) -> (res: PassOut<O>)
    requires
        *sh_a == g_sh,
        g_sh.ok(),
        sy.wf(),
        jobs_short(&g_sh.md, jobs@),
    ensures
        jobs_short(&g_sh.md, res.hard@),
        res.ok ==> forall|f: Seq<int>| #[trigger] in_jobs(jobs@, f) && g_sh.md.feasible(f) && canonical(&g_sh.md, f) ==> g_sh.claim(f) || in_jobs(
            res.hard@,
            f,
        ),
{
    let ghost j0 = jobs@;
    let mut cur = jobs;
    let mut hard: Vec<Vec<u16>> = Vec::new();
    let mut hkind: Vec<u8> = Vec::new();
    let mut orcs = orcs;
    let mut st = zero_stats();
    let mut nspill: u64 = 0;
    let mut round = round0;
    let mut n: usize = 0;
    while cur.len() > 0 && n < MAXROUNDS
        invariant
            *sh_a == g_sh,
            g_sh.ok(),
            sy.wf(),
            n <= MAXROUNDS,
            jobs_short(&g_sh.md, cur@),
            jobs_short(&g_sh.md, hard@),
            forall|f: Seq<int>| #[trigger] in_jobs(j0, f) && g_sh.md.feasible(f) && canonical(&g_sh.md, f) ==> g_sh.claim(f) || in_jobs(cur@, f)
                || in_jobs(hard@, f),
        decreases MAXROUNDS - n,
    {
        let ghost c0 = cur@;
        let ghost h0 = hard@;
        let (ok, nxt, nh, nk, back, rst) = run_round(sh_a.clone(), Ghost(g_sh), cur, sy.clone(), orcs, round, lim);
        st = add_stats(&st, &rst);
        round = if round < usize::MAX {
            round + 1
        } else {
            round
        };
        n = n + 1;
        nspill = nspill.wrapping_add(nxt.len() as u64);
        if !ok {
            return PassOut { ok: false, hard, hkind, orcs: back, round, st, nspill };
        }
        let ghost hn = nh@;
        let mut nhv = nh;
        let mut nkv = nk;
        hard.append(&mut nhv);
        hkind.append(&mut nkv);
        cur = nxt;
        orcs = back;
        proof {
            lemma_jobs_append(&g_sh.md, h0, hn);
            assert(hard@ == h0 + hn);
            assert forall|f: Seq<int>| #[trigger] in_jobs(j0, f) && g_sh.md.feasible(f) && canonical(&g_sh.md, f) implies g_sh.claim(f) || in_jobs(
                cur@,
                f,
            ) || in_jobs(hard@, f) by {
                if !g_sh.claim(f) && !in_jobs(h0, f) {
                    assert(in_jobs(c0, f));
                }
            }
        }
    }
    let ok = cur.len() == 0;
    proof {
        if ok {
            assert forall|f: Seq<int>| #[trigger] in_jobs(j0, f) && g_sh.md.feasible(f) && canonical(&g_sh.md, f) implies g_sh.claim(f) || in_jobs(
                hard@,
                f,
            ) by {
                assert(!in_jobs(cur@, f));
            }
        }
    }
    PassOut { ok, hard, hkind, orcs, round, st, nspill }
}

/// The hard leaves that are not over the node limit (answer 1: a completion was found; 3: not an instance) go to the
/// open leaves of the driver.  True: there is none.  (Not needed for the proof: a false answer only ends the run.)
fn only_limit(hard: &Vec<Vec<u16>>, kind: &Vec<u8>, out: &mut ParOut) -> (ok: bool) {
    let mut ok = true;
    let mut i: usize = 0;
    while i < hard.len() && i < kind.len()
        invariant
            i <= hard.len(),
        decreases hard.len() - i,
    {
        if kind[i] != 2 {
            out.open.push(copy_set(&hard[i]));
            out.okind.push(kind[i]);
            ok = false;
        }
        i = i + 1;
    }
    ok
}

/// **The jobs on threads.**  One thread for each oracle.  The first pass runs the jobs with the node limit maxnodes;
/// a leaf with a completion found there ends the run.  The second pass, when secondmax is greater than maxnodes,
/// runs the hard leaves of the first pass as jobs, each on one thread, with the node limit secondmax.  The hard
/// leaves that are left are searched one after the other, each on all threads, cut into pieces of at most hardmax
/// nodes.  True: every canonical solution that extends one of the jobs has the claim of the raise.
#[verifier::loop_isolation(false)]
pub fn run_threads<O: IpOracle + Send + 'static>(sh: KShared, jobs: Vec<Vec<u16>>, sy: Arc<Gl4>, orcs: Vec<O>) -> (res: (bool, ParOut))
    requires
        sh.ok(),
        sy.wf(),
        jobs_short(&sh.md, jobs@),
    ensures
        res.0 ==> forall|f: Seq<int>| #[trigger] in_jobs(jobs@, f) && sh.md.feasible(f) && canonical(&sh.md, f) ==> sh.claim(f),
{
    let ghost g_sh = sh;
    let ghost j0 = jobs@;
    let maxnodes = sh.maxnodes;
    let hardmax = sh.hardmax;
    let secondmax = sh.secondmax;
    let sh_a = Arc::new(sh);
    let mut out = empty_par();
    // the first pass
    let p1 = run_pass(sh_a.clone(), Ghost(g_sh), jobs, sy.clone(), orcs, 0, maxnodes);
    let PassOut { ok: ok1, hard: hard1, hkind: kind1, orcs: orcs1, round: round1, st: st1, nspill: nsp1 } = p1;
    out.st = st1;
    out.rounds = round1;
    out.nspill = nsp1;
    out.nhard = hard1.len() as u64;
    if !ok1 {
        return (false, out);
    }
    if !only_limit(&hard1, &kind1, &mut out) {
        return (false, out);
    }
    let ghost h1 = hard1@;
    let mut hard = hard1;
    let mut orcs = orcs1;
    proof {
        assert forall|f: Seq<int>| #[trigger] in_jobs(j0, f) && g_sh.md.feasible(f) && canonical(&g_sh.md, f) implies g_sh.claim(f) || in_jobs(
            hard@,
            f,
        ) by {
            assert(in_jobs(h1, f) || g_sh.claim(f));
        }
    }
    // the second pass: the hard leaves of the first pass as jobs, each on one thread, all threads at once
    if secondmax > maxnodes && hard.len() > 0 {
        let p2 = run_pass(sh_a.clone(), Ghost(g_sh), hard, sy.clone(), orcs, round1, secondmax);
        let PassOut { ok: ok2, hard: hard2, hkind: kind2, orcs: orcs2, round: round2, st: st2, nspill: _ } = p2;
        out.st2 = st2;
        out.rounds = round2;
        if !ok2 {
            return (false, out);
        }
        if !only_limit(&hard2, &kind2, &mut out) {
            return (false, out);
        }
        let ghost h2 = hard2@;
        hard = hard2;
        orcs = orcs2;
        proof {
            assert forall|f: Seq<int>| #[trigger] in_jobs(j0, f) && g_sh.md.feasible(f) && canonical(&g_sh.md, f) implies g_sh.claim(f) || in_jobs(
                hard@,
                f,
            ) by {
                if !g_sh.claim(f) {
                    assert(in_jobs(h1, f));
                    assert(in_jobs(h2, f));
                }
            }
        }
    }
    out.nhard2 = hard.len() as u64;
    // the hard leaves that are left: each on all threads, cut into pieces of at most hardmax nodes (ip_hard.rs)
    let nt = orcs.len();
    let ghost hh = hard@;
    let mut k: usize = 0;
    while k < hard.len()
        invariant
            *sh_a == g_sh,
            g_sh.ok(),
            sy.wf(),
            hard@ == hh,
            forall|k2: int, f: Seq<int>|
                0 <= k2 < k && #[trigger] extends(f, as_ints(hh[k2]@)) && g_sh.md.feasible(f) ==> g_sh.claim(f),
        decreases hard.len() - k,
    {
        let h = &hard[k];
        let ghost gh = h@;
        // the instance of the leaf: the value of each element
        if h.len() != sh_a.md.r {
            return (false, out);
        }
        if sh_a.lift.on {
            // lift mode: the leaf on this thread alone, with the node limit hardmax
            let mut ks = match KernSink::new(&sh_a.trows, sh_a.xl, &sh_a.ival, sy.clone(), sh_a.opt, hardmax, sh_a.md.r, &sh_a.lift) {
                Some(kk) => kk,
                None => {
                    return (false, out);
                },
            };
            proof {
                assert(ks.ckey().n =~= shared_key(&g_sh).n);
                assert(ks.ckey() == shared_key(&g_sh));
            }
            let v = ks.check(h);
            out.st.kn_nodes = out.st.kn_nodes.wrapping_add(ks.kn_nodes);
            if v != 0 {
                out.open.push(copy_set(h));
                out.okind.push(v);
                return (false, out);
            }
            proof {
                assert(ks.claim(as_ints(gh)));
                lemma_key_claim(&g_sh, &ks, as_ints(gh));
                assert(g_sh.claim(as_ints(gh)));
                assert forall|k2: int, f: Seq<int>|
                    0 <= k2 < k + 1 && #[trigger] extends(f, as_ints(hh[k2]@)) && g_sh.md.feasible(f) implies g_sh.claim(f) by {
                    if k2 == k {
                        // f is the leaf itself
                        assert(f.len() == g_sh.md.r);
                        assert(as_ints(gh).len() == f.len());
                        assert(f =~= f.subrange(0, as_ints(gh).len() as int));
                        assert(f =~= as_ints(gh));
                    }
                }
            }
        } else {
            let mut inst: Vec<u16> = Vec::new();
            let mut t: usize = 0;
            while t < h.len()
                invariant
                    t <= h.len(),
                    inst.len() == t,
                    *sh_a == g_sh,
                    forall|j: int| 0 <= j < t ==> (#[trigger] h[j] as int) < g_sh.ival.len() && inst[j] == g_sh.ival[h[j] as int],
                decreases h.len() - t,
            {
                let x = h[t] as usize;
                if x >= sh_a.ival.len() {
                    return (false, out);
                }
                inst.push(sh_a.ival[x]);
                t = t + 1;
            }
            proof {
                assert(inst@ =~= inst_of(g_sh.ival@, as_ints(gh)));
            }
            let (ok, pst) = refute_leaf_par(&sh_a.trows, sh_a.xl, sh_a.opt, hardmax, &inst, sy.clone(), nt, u64::MAX);
            out.st.kn_nodes = out.st.kn_nodes.wrapping_add(pst.nodes);
            out.npieces = out.npieces.wrapping_add(pst.nsearch);
            if !ok {
                out.open.push(copy_set(h));
                out.okind.push(if pst.sat { 1u8 } else { 2u8 });
                return (false, out);
            }
            proof {
                assert forall|k2: int, f: Seq<int>|
                    0 <= k2 < k + 1 && #[trigger] extends(f, as_ints(hh[k2]@)) && g_sh.md.feasible(f) implies g_sh.claim(f) by {
                    if k2 == k {
                        // f is the leaf itself
                        assert(f.len() == g_sh.md.r);
                        assert(as_ints(gh).len() == f.len());
                        assert(f =~= f.subrange(0, as_ints(gh).len() as int));
                        assert(f =~= as_ints(gh));
                        assert(inst_of(g_sh.ival@, f) =~= inst@);
                    }
                }
            }
        }
        k = k + 1;
    }
    proof {
        assert forall|f: Seq<int>| #[trigger] in_jobs(j0, f) && g_sh.md.feasible(f) && canonical(&g_sh.md, f) implies g_sh.claim(f) by {
            if !g_sh.claim(f) {
                assert(in_jobs(hh, f));
                let k2 = choose|k2: int| 0 <= k2 < hh.len() && #[trigger] extends(f, as_ints(hh[k2]@));
            }
        }
    }
    out.ran_all = true;
    (true, out)
}

} // verus!
