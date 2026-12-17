//! A box of the main search proved job by job (stage R5 of PLAN_reduction.md), so that the run of a box can stop
//! and start again.
//!
//! `box_prove` of main_search.rs proves a box in one call: a run that stops before the end of that call loses its
//! work.  Here the same proof is in pieces that a driver calls.
//! - `BoxShared::new` is the setup of the box (`box_setup`) and the list of the jobs (`make_jobs`).  Every
//!   feasible canonical sequence of the model extends a job.  Each job has a flag.
//! - `BoxWorker::run` runs one job on the worker's own search and leaf, as a thread of `ip_canon_queue` does.
//!   When no feasible canonical sequence that extends the job has an instance with a completion, it sets the
//!   flag of the job.  The flag is an atomic of vstd with an invariant: a flag that is set says that its job is
//!   refuted.  So workers on many threads share the box and nothing else.
//! - `BoxShared::finish` reads the flags.  When every job has its flag, `box_ok` holds, as after `box_prove`.
//!
//! **The checkpoint.**  The driver writes the jobs that returned true to a file.  A later process of the same box
//! reads the file and calls `mark` for these jobs before it starts its workers; the workers leave them out.
//! `finish` then returns how many jobs are marked, and what it proves is `claim() ==> statement()`: the box holds
//! if the marked jobs are refuted.  That claim is the record of the earlier process, which proved each of them
//! (`run` returned true there).  It stands for this process when both built the same model and the same jobs:
//! they do when the program and its inputs are the same, and the driver compares a check value of the jobs.
//! Verus does not state this.  With no marked job, `finish` proves the box with no premise from a record.
//!
//! The fields of the two structures are private.  A driver, which is not verified, cannot make a structure or
//! change one, so it cannot break the invariants; it can only call `mark` without a record behind it.

use vstd::prelude::*;
use vstd::iset::*;
use vstd::atomic_ghost::*;
use std::sync::Arc;
use crate::ip_bits::*;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_build::*;
use crate::ip_leaf::*;
use crate::ip_search::IpSearch;
use crate::ip_job::*;
use crate::ip_threads::*;
use crate::ip_entry::IpReport;
use crate::ladder::SymTab;
use crate::main_search::*;
#[cfg(verus_keep_ghost)]
use crate::top::has_completion;
#[cfg(verus_keep_ghost)]
use crate::reduce_run::{rows_view, caps_view};

verus! {

/// The invariant of the flag of a job: a flag that is set says that its constant holds.  The constant of the flag
/// of a job is the statement that the job is refuted.
pub struct FlagPred;

impl AtomicInvariantPredicate<bool, bool, ()> for FlagPred {
    open spec fn atomic_inv(k: bool, v: bool, g: ()) -> bool {
        v ==> k
    }
}

/// With no hard leaf, every leaf that the search reached is refuted.
pub proof fn lemma_no_hard(md: &IpModel, leaves: ISet<Seq<int>>, lf: &IpLeaf)
    requires
        lf.inv(md),
        lf.complete,
        leaves_done(leaves, lf),
        lf.hard@.len() == 0,
    ensures
        forall|f: Seq<int>| #[trigger] leaves.contains(f) ==> !has_completion(lf.kern.tg.ts@, inst_of(lf.ival@, f)),
{
    reveal(IpLeaf::inv);
    reveal(leaves_done);
    assert forall|f: Seq<int>| #[trigger] leaves.contains(f) implies !has_completion(lf.kern.tg.ts@, inst_of(lf.ival@, f)) by {
        assert(lf.done(f));
        if lf.hset@.contains(f) {
            assert(hard_has(lf.hard@, f));
        }
    }
}

/// One step of a check value: the multiplier of the FNV-1a hash on a word of 64 bits.
fn mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x100000001b3)
}

fn mix_set(h: u64, s: &MSet) -> u64 {
    let mut h = h;
    for k in 0..IW {
        h = mix(h, s[k]);
    }
    h
}

/// A box with its jobs: what the workers share.
pub struct BoxShared {
    md: IpModel,
    jobs: Vec<Vec<u16>>,
    parts: LeafParts,
    /// flags[j] is set when job j is refuted in this process.
    flags: Vec<AtomicBool<bool, (), FlagPred>>,
    /// ck[j]: the driver took job j from a checkpoint.
    ck: Vec<bool>,
    /// The nodes of the top search.
    top_nodes: u64,
    /// The box: the target, the rows and capacities of the kept table, and the three numbers.
    ts0: Ghost<Seq<u16>>,
    rows: Ghost<Seq<Seq<u16>>>,
    caps: Ghost<Seq<int>>,
    rr: Ghost<(int, int, int)>,
}

impl BoxShared {
    /// The theorem of the box.
    pub closed spec fn statement(&self) -> bool {
        box_ok(self.ts0@, self.rows@, self.caps@, self.rr@.0, self.rr@.1, self.rr@.2)
    }

    /// The number of jobs.
    pub closed spec fn n(&self) -> int {
        self.jobs@.len() as int
    }

    /// Job j is refuted: no feasible canonical sequence that extends it has an instance with a completion.
    pub closed spec fn job_claim(&self, j: int) -> bool {
        job_refuted(self.md, self.parts.trows@, self.parts.ival@, as_ints(self.jobs@[j]@))
    }

    /// Job j is marked: the driver took it from a checkpoint.
    pub closed spec fn marked(&self, j: int) -> bool {
        0 <= j < self.ck@.len() && self.ck@[j]
    }

    /// What the marks claim: every marked job is refuted.
    pub closed spec fn claim(&self) -> bool {
        forall|j: int| 0 <= j < self.n() && #[trigger] self.marked(j) ==> self.job_claim(j)
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.md.model_ok()
        &&& self.md.group_ok()
        &&& covered_by(self.md, self.jobs@)
        &&& self.flags@.len() == self.jobs@.len()
        &&& self.ck@.len() == self.jobs@.len()
        &&& forall|j: int|
            0 <= j < self.jobs@.len() ==> (#[trigger] self.flags@[j]).well_formed() && (self.flags@[j].constant() <==> self.job_claim(j))
        &&& all_refuted(self.md, self.parts.trows@, self.parts.ival@) ==> self.statement()
    }

    /// The setup of the box (`box_setup` of main_search.rs) and its jobs: the nodes of depth split of the top
    /// search (`make_jobs`).  No job is marked.
    pub fn new(
        trows: &Vec<u16>,
        st: &SymTab,
        rows: &Vec<Vec<u16>>,
        caps: &Vec<u8>,
        r1: u8,
        r2: u8,
        r3: u8,
        order: &Vec<usize>,
        gp: &Vec<usize>,
        maxnodes: u64,
        split: usize,
        heavy: &Vec<bool>,
        split2: usize,
        hardmax: u64,
    ) -> (res: (Option<BoxShared>, IpReport))
        requires
            trows.len() == 81,
            st.ok(trows@),
        ensures
            res.0 matches Some(c) ==> {
                &&& c.inv()
                &&& c.statement() <==> box_ok(trows@, rows_view(rows@), caps_view(caps@), r1 as int, r2 as int, r3 as int)
                &&& forall|j: int| !c.marked(j)
            },
    {
        let (x, rep0) = box_setup(trows, st, rows, caps, r1, r2, r3, order, gp, maxnodes);
        let mut rep = rep0;
        let (ip, b, lf, vecs) = match x {
            Some(x) => x,
            None => {
                return (None, rep);
            },
        };
        if split == 0 || split >= b.md.r {
            return (None, rep);
        }
        let elab = b.lay.elab.clone();
        let (jobs, top_nodes) = make_jobs(&b.md, &elab, &vecs, split, heavy, split2);
        let parts = LeafParts {
            trows: lf.trows.clone(),
            ival: lf.ival.clone(),
            evec: lf.evec.clone(),
            xl: lf.kern.tg.xl,
            maxnodes: lf.kern.maxnodes,
            hardmax,
        };
        let ghost tsv = trows@;
        let ghost iv = lf.ival@;
        let ghost mdg = b.md;
        let n = jobs.len();
        let mut flags: Vec<AtomicBool<bool, (), FlagPred>> = Vec::new();
        let mut ck: Vec<bool> = Vec::new();
        for j in 0..n
            invariant
                n == jobs.len(),
                flags.len() == j,
                ck.len() == j,
                forall|j2: int|
                    0 <= j2 < j ==> (#[trigger] flags@[j2]).well_formed() && (flags@[j2].constant() <==> job_refuted(
                        mdg,
                        tsv,
                        iv,
                        as_ints(jobs@[j2]@),
                    )),
                forall|j2: int| 0 <= j2 < j ==> !#[trigger] ck@[j2],
        {
            let ghost k = job_refuted(mdg, tsv, iv, as_ints(jobs@[j as int]@));
            let fl: AtomicBool<bool, (), FlagPred> = AtomicBool::new(Ghost(k), false, Tracked(()));
            flags.push(fl);
            ck.push(false);
        }
        rep.threaded = true;
        rep.njobs = n;
        let md = b.md;
        let c = BoxShared {
            md,
            jobs,
            parts,
            flags,
            ck,
            top_nodes,
            ts0: Ghost(trows@),
            rows: Ghost(rows_view(rows@)),
            caps: Ghost(caps_view(caps@)),
            rr: Ghost((r1 as int, r2 as int, r3 as int)),
        };
        proof {
            assert(c.md == mdg);
            assert(c.parts.trows@ == tsv);
            assert(c.parts.ival@ == iv);
            assert forall|j: int| 0 <= j < c.jobs@.len() implies (#[trigger] c.flags@[j]).well_formed() && (c.flags@[j].constant()
                <==> c.job_claim(j)) by {
                assert(c.job_claim(j) == job_refuted(mdg, tsv, iv, as_ints(c.jobs@[j]@)));
            }
            assert(c.inv());
        }
        (Some(c), rep)
    }

    /// The number of jobs.
    pub fn njobs(&self) -> (n: usize)
        ensures
            n == self.n(),
    {
        self.jobs.len()
    }

    /// A check value of the model, the target, the values of the elements and the jobs.  The driver writes it into
    /// the first line of a checkpoint, and a process takes jobs from a checkpoint only when its own check value is
    /// the same.  It has no part in the proof.
    pub fn model_check(&self) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        h = mix(h, self.md.r as u64);
        h = mix(h, self.md.nx as u64);
        h = mix(h, self.md.ng as u64);
        h = mix_set(h, &self.md.first);
        let n1 = self.md.next.len();
        for i in 0..n1
            invariant
                n1 == self.md.next.len(),
        {
            h = mix(h, self.md.next[i] as u64);
        }
        let n2 = self.md.rows.len();
        for i in 0..n2
            invariant
                n2 == self.md.rows.len(),
        {
            h = mix_set(h, &self.md.rows[i]);
        }
        let n3 = self.md.cap.len();
        for i in 0..n3
            invariant
                n3 == self.md.cap.len(),
        {
            h = mix(h, self.md.cap[i] as u64);
        }
        let n4 = self.md.gperm.len();
        for i in 0..n4
            invariant
                n4 == self.md.gperm.len(),
        {
            h = mix(h, self.md.gperm[i] as u64);
        }
        let n5 = self.parts.trows.len();
        for i in 0..n5
            invariant
                n5 == self.parts.trows.len(),
        {
            h = mix(h, self.parts.trows[i] as u64);
        }
        let n6 = self.parts.ival.len();
        for i in 0..n6
            invariant
                n6 == self.parts.ival.len(),
        {
            h = mix(h, self.parts.ival[i] as u64);
        }
        let n7 = self.parts.evec.len();
        for i in 0..n7
            invariant
                n7 == self.parts.evec.len(),
        {
            h = mix(h, self.parts.evec[i] as u64);
        }
        h = mix(h, self.parts.xl as u64);
        let n8 = self.jobs.len();
        for j in 0..n8
            invariant
                n8 == self.jobs.len(),
        {
            let q = &self.jobs[j];
            let m = q.len();
            h = mix(h, m as u64);
            for k in 0..m
                invariant
                    m == q.len(),
            {
                h = mix(h, q[k] as u64);
            }
        }
        h
    }

    /// The nodes of the top search (a count for the driver).
    pub fn top_nodes(&self) -> u64 {
        self.top_nodes
    }

    /// Mark job j: the driver read in a checkpoint that an earlier process of this box refuted it.  The workers
    /// leave a marked job out, and `finish` counts it.
    pub fn mark(&mut self, j: usize) -> (ok: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).statement() == old(self).statement(),
    {
        if j < self.ck.len() {
            self.ck.set(j, true);
            true
        } else {
            false
        }
    }

    /// Job j is marked.
    pub fn is_marked(&self, j: usize) -> (m: bool)
        ensures
            m == self.marked(j as int),
    {
        j < self.ck.len() && self.ck[j]
    }

    /// The end of the proof.  Returns true when every job is marked or has its flag, and the number of marked
    /// jobs.  With true, the box holds if the marked jobs are refuted; with true and 0, the box holds.
    pub fn finish(&self) -> (res: (bool, usize))
        requires
            self.inv(),
        ensures
            res.0 ==> (self.claim() ==> self.statement()),
            res.0 && res.1 == 0 ==> self.statement(),
    {
        let n = self.jobs.len();
        let mut nck: usize = 0;
        for j in 0..n
            invariant
                self.inv(),
                n == self.jobs.len(),
                nck <= j,
                forall|j2: int| 0 <= j2 < j ==> #[trigger] self.marked(j2) || self.job_claim(j2),
                nck == 0 ==> forall|j2: int| 0 <= j2 < j ==> !#[trigger] self.marked(j2),
        {
            if self.ck[j] {
                nck = nck + 1;
            } else {
                let fl = &self.flags[j];
                let v = atomic_with_ghost!(fl => load(); returning ret; ghost g => {
                    assert(ret ==> fl.constant());
                });
                if !v {
                    return (false, nck);
                }
                proof {
                    assert(fl.constant());
                    assert(self.job_claim(j as int));
                }
            }
        }
        proof {
            let md = self.md;
            let ts = self.parts.trows@;
            let ival = self.parts.ival@;
            if nck == 0 {
                assert(self.claim());
            }
            if self.claim() {
                assert forall|j: int| 0 <= j < self.jobs@.len() implies job_refuted(md, ts, ival, as_ints(#[trigger] self.jobs@[j]@)) by {
                    assert(self.marked(j) || self.job_claim(j));
                    assert(self.job_claim(j));
                }
                lemma_jobs_refuted(md, ts, ival, self.jobs@);
                assert(all_refuted(md, ts, ival));
            }
        }
        (true, nck)
    }
}

/// A worker of a box: its own search and leaf, as a thread of `ip_canon_queue` has them.  After a job that left
/// hard leaves, the worker refutes them with the larger node limit and is dead: the driver makes a new one.
pub struct BoxWorker {
    sh: Arc<BoxShared>,
    lf: IpLeaf,
    s: IpSearch,
    cn: IpCanon,
    dead: bool,
}

impl BoxWorker {
    pub closed spec fn inv(&self) -> bool {
        &&& (*self.sh).inv()
        &&& !self.dead ==> {
            &&& self.s.ready(&(*self.sh).md, &self.cn)
            &&& self.lf.inv(&(*self.sh).md)
            &&& self.lf.split == 0
            &&& self.lf.complete
            &&& self.lf.kern.tg.ts@ == (*self.sh).parts.trows@
            &&& self.lf.ival@ == (*self.sh).parts.ival@
            &&& leaves_done(self.s.leaves@, &self.lf)
        }
    }

    /// Job j of the worker's box is refuted.
    pub closed spec fn job_claim(&self, j: int) -> bool {
        0 <= j < (*self.sh).n() && (*self.sh).job_claim(j)
    }

    /// A worker on the box sh, with a new search and a new leaf on the target of the box.
    pub fn new(sh: Arc<BoxShared>) -> (res: Option<BoxWorker>)
        requires
            (*sh).inv(),
        ensures
            res matches Some(w) ==> w.inv(),
    {
        let lf = match IpLeaf::from_parts(&sh.md, &sh.parts.trows, &sh.parts.ival, &sh.parts.evec, sh.parts.xl, sh.parts.maxnodes) {
            Some(lf) => lf,
            None => {
                return None;
            },
        };
        let s = IpSearch::new(&sh.md);
        let cn = IpCanon::new(&sh.md);
        proof {
            lemma_done_empty(&lf);
            s.lemma_ready_new(&sh.md, &cn);
        }
        Some(BoxWorker { sh, lf, s, cn, dead: false })
    }

    /// The worker can run no more jobs (it refuted hard leaves): the driver makes a new worker.
    pub fn is_dead(&self) -> bool {
        self.dead
    }

    /// Run job j.  True: no feasible canonical sequence that extends job j has an instance with a completion, and
    /// the flag of the job is set.  Also the counts of the job: nodes, leaves, the kernel's counts, the check value.
    pub fn run(&mut self, j: usize) -> (res: (bool, ThreadStats))
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            res.0 ==> final(self).job_claim(j as int),
    {
        let zero = ThreadStats { ok: false, nodes: 0, leaves: 0, unsat: 0, sat: 0, abort: 0, kn_nodes: 0, hard: 0, hash: 0 };
        if self.dead || j >= self.sh.jobs.len() {
            return (false, zero);
        }
        let sh2 = self.sh.clone();
        let sh: &BoxShared = &sh2;
        let md = &sh.md;
        let n0 = self.s.nodes;
        let l0 = self.s.nleaves;
        let u0 = self.lf.n_unsat;
        let a0 = self.lf.n_sat;
        let b0 = self.lf.n_abort;
        let k0 = self.lf.kn_nodes;
        let h0 = self.lf.hash;
        let ghost lfb = self.lf;
        self.s.run_job(md, &mut self.cn, &mut self.lf, &sh.jobs[j]);
        proof {
            reveal(IpLeaf::same);
            assert(self.lf.same(&lfb));
        }
        let st = ThreadStats {
            ok: true,
            nodes: self.s.nodes.wrapping_sub(n0),
            leaves: self.s.nleaves.wrapping_sub(l0),
            unsat: self.lf.n_unsat.wrapping_sub(u0),
            sat: self.lf.n_sat.wrapping_sub(a0),
            abort: self.lf.n_abort.wrapping_sub(b0),
            kn_nodes: self.lf.kn_nodes.wrapping_sub(k0),
            hard: self.lf.hard.len() as u64,
            hash: self.lf.hash.wrapping_sub(h0),
        };
        let ghost ts = sh.parts.trows@;
        let ghost ival = sh.parts.ival@;
        let ghost q = as_ints(sh.jobs@[j as int]@);
        if self.lf.hard.len() == 0 {
            proof {
                lemma_no_hard(md, self.s.leaves@, &self.lf);
            }
        } else {
            let ok = refute_hard(md, Ghost(self.s.leaves@), &mut self.lf, sh.parts.hardmax);
            self.dead = true;
            if !ok {
                return (false, st);
            }
        }
        proof {
            assert(self.s.covers(md, q));
            assert forall|f: Seq<int>| #[trigger] extends(f, q) && md.feasible(f) && canonical(md, f) implies !has_completion(
                ts,
                inst_of(ival, f),
            ) by {
                assert(self.s.leaves@.contains(f));
            }
            assert(job_refuted(*md, ts, ival, q));
            assert(sh.job_claim(j as int));
        }
        let fl = &sh.flags[j];
        atomic_with_ghost!(fl => store(true); ghost g => {
            assert(fl.constant());
        });
        (true, st)
    }
}

} // verus!
