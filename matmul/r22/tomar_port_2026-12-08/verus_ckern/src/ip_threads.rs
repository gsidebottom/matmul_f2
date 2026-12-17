//! The theorem of an IP on threads (after stage 7 of PLAN_ipenum.md): `ip_theorem_run` of ip_orbit.rs with the
//! search split into jobs and the jobs run on threads, all inside the proof.
//!
//! The top search (`run_split`) lists the jobs.  Thread t of nt takes the jobs t, t + nt, t + 2 nt, ... on its own
//! search, with its own leaf on the target of the main leaf (`IpLeaf::from_parts`), and refutes its own hard list.
//! Its contract (`thread_good`): no feasible canonical sequence that extends one of its jobs has an instance with a
//! completion.  Threads are vstd's spawn and join, with the shared data in Arc.  After the joins every job belongs to
//! a thread, so no feasible canonical sequence has an instance with a completion, and `theorem_ip` applies.
//!
//! `ip_theorem_queue` is the same theorem with the jobs taken from a shared counter, as ipenum's threads take them:
//! a thread that is free takes the next job, so no thread waits behind another thread's heavy jobs.  The proof does
//! not use the counter.  Each thread lists the jobs it ran (`ran_good`), and the main thread checks at run time
//! that every job is in a list.

use vstd::prelude::*;
use vstd::iset::*;
use vstd::thread::*;
use vstd::atomic_ghost::*;
use std::sync::Arc;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_build::*;
use crate::ip_leaf::*;
use crate::ip_search::IpSearch;
use crate::ip_job::*;
use crate::ip_orbit::*;
use crate::top::refute_all;
#[cfg(verus_keep_ghost)]
use crate::top::has_completion;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_pos_bound, lemma_div_pos_is_pos};

verus! {

/// What a thread needs to build its own leaf on the target of the main leaf.
pub struct LeafParts {
    pub trows: Vec<u16>,
    pub ival: Vec<u16>,
    pub evec: Vec<u32>,
    pub xl: usize,
    pub maxnodes: u64,
    pub hardmax: u64,
}

/// No feasible canonical sequence that extends the prefix p has an instance with a completion.
pub open spec fn job_refuted(md: IpModel, ts: Seq<u16>, ival: Seq<u16>, p: Seq<int>) -> bool {
    forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(&md, f) ==> !has_completion(ts, inst_of(ival, f))
}

/// Job m of thread t of nt: job t + m nt.
pub open spec fn job_at(jobs: Seq<Vec<u16>>, t: int, m: int, nt: int) -> Vec<u16> {
    jobs[t + m * nt]
}

/// Thread t of nt refuted its jobs, t + m nt for m >= 0.
pub open spec fn thread_good(md: IpModel, ts: Seq<u16>, ival: Seq<u16>, jobs: Seq<Vec<u16>>, t: int, nt: int) -> bool {
    forall|m: int| 0 <= m && t + m * nt < jobs.len() ==> job_refuted(md, ts, ival, as_ints(#[trigger] job_at(jobs, t, m, nt)@))
}

/// Every feasible canonical sequence extends one of the jobs.
pub open spec fn covered_by(md: IpModel, jobs: Seq<Vec<u16>>) -> bool {
    forall|f: Seq<int>| #[trigger] md.feasible(f) && canonical(&md, f) ==> exists|i: int| 0 <= i < jobs.len() && extends(
        f,
        as_ints(#[trigger] jobs[i]@),
    )
}

/// The jobs refined: each job marked heavy (and shorter than d2 < r) is replaced by the nodes of depth d2 below it,
/// a split of its subtree; the others are kept.  Every feasible canonical sequence that extends a job extends a job
/// of the new list.
#[verifier::loop_isolation(false)]
pub fn refine(md: &IpModel, jobs: &Vec<Vec<u16>>, heavy: &Vec<bool>, d2: usize, elab: &Vec<u16>, vecs: &Vec<u32>) -> (res: (
    Vec<Vec<u16>>,
    u64,
))
    requires
        md.model_ok(),
        md.group_ok(),
        elab.len() == md.nx,
    ensures
        covered_by(*md, jobs@) ==> covered_by(*md, res.0@),
{
    let mut out: Vec<Vec<u16>> = Vec::new();
    // the nodes of the searches below the heavy jobs, their roots left out (a count for the driver)
    let mut extra: u64 = 0;
    for j in 0..jobs.len()
        invariant
            md.model_ok(),
            md.group_ok(),
            elab.len() == md.nx,
            forall|j2: int, f: Seq<int>|
                0 <= j2 < j && #[trigger] extends(f, as_ints(jobs@[j2]@)) && md.feasible(f) && canonical(md, f) ==> exists|i: int|
                    0 <= i < out.len() && extends(f, as_ints(#[trigger] out@[i]@)),
    {
        let p = &jobs[j];
        let ghost out0 = out@;
        if j < heavy.len() && heavy[j] && p.len() < d2 && d2 < md.r {
            let mut s = IpSearch::new(md);
            let mut cn = IpCanon::new(md);
            let mut sl = IpLeaf::splitter(md, elab, vecs, d2);
            proof {
                lemma_done_empty(&sl);
                s.lemma_ready_new(md, &cn);
            }
            s.run_job(md, &mut cn, &mut sl, p);
            extra = extra.wrapping_add(s.nodes.wrapping_sub(1));
            proof {
                reveal(leaves_done);
                reveal(IpLeaf::inv);
            }
            let n0 = out.len();
            let ns = sl.jobs.len();
            for i in 0..ns
                invariant
                    ns == sl.jobs.len(),
                    out.len() == n0 + i,
                    forall|i2: int| 0 <= i2 < n0 ==> #[trigger] out@[i2] == out0[i2],
                    forall|i2: int| 0 <= i2 < i ==> #[trigger] out@[n0 + i2]@ == sl.jobs@[i2]@,
            {
                let v = sl.jobs[i].clone();
                out.push(v);
            }
            proof {
                let q = as_ints(p@);
                assert forall|f: Seq<int>| #[trigger] extends(f, as_ints(jobs@[j as int]@)) && md.feasible(f) && canonical(md, f) implies exists|i: int|
                    0 <= i < out.len() && extends(f, as_ints(#[trigger] out@[i]@)) by {
                    assert(s.covers(md, q));
                    assert(s.leaves@.contains(f));
                    assert(sl.in_job(f));
                    let pf = f.subrange(0, d2 as int);
                    assert(jobs_has(sl.jobs@, pf));
                    let i = choose|i: int| 0 <= i < sl.jobs@.len() && as_ints(#[trigger] sl.jobs@[i]@) == pf;
                    assert(out@[n0 + i]@ == sl.jobs@[i]@);
                    assert(as_ints(out@[n0 + i]@) == pf);
                    assert(extends(f, as_ints(out@[n0 + i]@)));
                }
            }
        } else {
            let v = p.clone();
            out.push(v);
            proof {
                let n0 = out0.len();
                assert forall|f: Seq<int>| #[trigger] extends(f, as_ints(jobs@[j as int]@)) && md.feasible(f) && canonical(md, f) implies exists|i: int|
                    0 <= i < out.len() && extends(f, as_ints(#[trigger] out@[i]@)) by {
                    assert(out@[n0 as int]@ == jobs@[j as int]@);
                    assert(extends(f, as_ints(out@[n0 as int]@)));
                }
            }
        }
        proof {
            assert forall|j2: int, f: Seq<int>|
                0 <= j2 < j && #[trigger] extends(f, as_ints(jobs@[j2]@)) && md.feasible(f) && canonical(md, f) implies exists|i: int|
                    0 <= i < out.len() && extends(f, as_ints(#[trigger] out@[i]@)) by {
                let i = choose|i: int| 0 <= i < out0.len() && extends(f, as_ints(#[trigger] out0[i]@));
                assert(out@[i] == out0[i]);
            }
        }
    }
    proof {
        if covered_by(*md, jobs@) {
            assert forall|f: Seq<int>| #[trigger] md.feasible(f) && canonical(md, f) implies exists|i: int| 0 <= i < out@.len() && extends(
                f,
                as_ints(#[trigger] out@[i]@),
            ) by {
                let j = choose|j: int| 0 <= j < jobs@.len() && extends(f, as_ints(#[trigger] jobs@[j]@));
            }
        }
    }
    (out, extra)
}

/// The counts of a thread, for the driver (they carry no proof).
pub struct ThreadStats {
    pub ok: bool,
    pub nodes: u64,
    pub leaves: u64,
    pub unsat: u64,
    pub sat: u64,
    pub abort: u64,
    pub kn_nodes: u64,
    pub hard: u64,
    /// ipenum's check value of the leaves.
    pub hash: u64,
}

/// The work of thread t of nt: its jobs on its own search and leaf, then its hard list refuted with the node limit
/// hardmax.
#[verifier::loop_isolation(false)]
pub fn thread_work(md: &IpModel, jobs: &Vec<Vec<u16>>, parts: &LeafParts, t: usize, nt: usize) -> (st: ThreadStats)
    requires
        md.model_ok(),
        md.group_ok(),
        1 <= nt,
        t < nt,
    ensures
        st.ok ==> thread_good(*md, parts.trows@, parts.ival@, jobs@, t as int, nt as int),
{
    let none = ThreadStats { ok: false, nodes: 0, leaves: 0, unsat: 0, sat: 0, abort: 0, kn_nodes: 0, hard: 0, hash: 0 };
    let mut lf = match IpLeaf::from_parts(md, &parts.trows, &parts.ival, &parts.evec, parts.xl, parts.maxnodes) {
        Some(lf) => lf,
        None => {
            return none;
        },
    };
    let mut s = IpSearch::new(md);
    let mut cn = IpCanon::new(md);
    proof {
        lemma_done_empty(&lf);
        s.lemma_ready_new(md, &cn);
        lemma_same_refl(&lf);
    }
    let ghost lf0 = lf;
    let n = jobs.len();
    let mut j = t;
    let ghost mut cnt: int = 0;
    while j < n
        invariant
            md.model_ok(),
            md.group_ok(),
            n == jobs.len(),
            1 <= nt,
            t < nt,
            0 <= cnt,
            j == t + cnt * nt,
            s.ready(md, &cn),
            lf.inv(md),
            lf.same(&lf0),
            lf.split == 0,
            leaves_done(s.leaves@, &lf),
            forall|m: int| 0 <= m < cnt ==> s.covers(md, as_ints(#[trigger] job_at(jobs@, t as int, m, nt as int)@)),
        decreases n + 1 - cnt,
    {
        proof {
            assert(cnt <= cnt * nt) by (nonlinear_arith)
                requires
                    cnt >= 0,
                    nt >= 1,
            ;
        }
        let ghost sb = s;
        let ghost lfb = lf;
        proof {
            assert(job_at(jobs@, t as int, cnt, nt as int) == jobs@[j as int]);
        }
        s.run_job(md, &mut cn, &mut lf, &jobs[j]);
        proof {
            lemma_same_trans(&lf0, &lfb, &lf);
            assert forall|m: int| 0 <= m < cnt + 1 implies s.covers(md, as_ints(#[trigger] job_at(jobs@, t as int, m, nt as int)@)) by {
                if m < cnt {
                    let q = as_ints(job_at(jobs@, t as int, m, nt as int)@);
                    assert(sb.covers(md, q));
                    assert forall|f: Seq<int>| #[trigger] extends(f, q) && md.feasible(f) && canonical(md, f) implies s.leaves@.contains(f) by {
                        assert(sb.leaves@.contains(f));
                    }
                }
            }
            assert((cnt + 1) * nt == cnt * nt + nt) by (nonlinear_arith);
            cnt = cnt + 1;
        }
        if j > usize::MAX - nt {
            return none;
        }
        j = j + nt;
    }
    // the hard list, refuted with the node limit hardmax
    let ghost lfs = lf;
    proof {
        reveal(IpLeaf::inv);
        reveal(IpLeaf::same);
        reveal(leaves_done);
        assert(lfs.complete);
        assert(forall|f: Seq<int>| #[trigger] s.leaves@.contains(f) ==> lfs.done(f));
        assert(lfs.kern.tg.ts@ == parts.trows@);
        assert(lfs.ival@ == parts.ival@);
        assert(forall|s2: Seq<int>| #[trigger] lfs.hset@.contains(s2) ==> hard_has(lfs.hard@, s2));
    }
    let nx = md.nx;
    let mut insts: Vec<Vec<u16>> = Vec::new();
    for i in 0..lf.hard.len()
        invariant
            insts.len() == i,
            lf.ival.len() == nx,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] insts[i2]@ == inst_of(lf.ival@, as_ints(lf.hard[i2]@)),
    {
        let h = &lf.hard[i];
        let mut v: Vec<u16> = Vec::new();
        for t2 in 0..h.len()
            invariant
                v.len() == t2,
                lf.ival.len() == nx,
                forall|t3: int| 0 <= t3 < t2 ==> (#[trigger] h[t3] as int) < nx && v[t3] == lf.ival[h[t3] as int],
        {
            if h[t2] as usize >= nx {
                return none;
            }
            v.push(lf.ival[h[t2] as usize]);
        }
        proof {
            assert(v@ =~= inst_of(lf.ival@, as_ints(h@)));
        }
        insts.push(v);
    }
    let st = ThreadStats {
        ok: true,
        nodes: s.nodes,
        leaves: s.nleaves,
        unsat: lf.n_unsat,
        sat: lf.n_sat,
        abort: lf.n_abort,
        kn_nodes: lf.kn_nodes,
        hard: lf.hard.len() as u64,
        hash: lf.hash,
    };
    let ghost kb = lf.kern;
    lf.kern.maxnodes = parts.hardmax;
    proof {
        kb.lemma_cache_same(&lf.kern);
    }
    let ok = refute_all(&mut lf.kern, &insts);
    if !ok {
        return none;
    }
    proof {
        let ts = parts.trows@;
        let ival = parts.ival@;
        assert forall|m: int| 0 <= m && t + m * nt < jobs.len() implies job_refuted(
            *md,
            ts,
            ival,
            as_ints(#[trigger] job_at(jobs@, t as int, m, nt as int)@),
        ) by {
            let q = as_ints(job_at(jobs@, t as int, m, nt as int)@);
            assert(m < cnt) by {
                if m >= cnt {
                    assert(m * nt >= cnt * nt) by (nonlinear_arith)
                        requires
                            m >= cnt,
                            nt >= 1,
                    ;
                }
            }
            assert(s.covers(md, q));
            assert forall|f: Seq<int>| #[trigger] extends(f, q) && md.feasible(f) && canonical(md, f) implies !has_completion(
                ts,
                inst_of(ival, f),
            ) by {
                assert(s.leaves@.contains(f));
                assert(lfs.done(f));
                if has_completion(ts, inst_of(ival, f)) {
                    assert(lfs.hset@.contains(f));
                    assert(hard_has(lfs.hard@, f));
                    let i = choose|i: int| 0 <= i < lfs.hard@.len() && as_ints(#[trigger] lfs.hard@[i]@) == f;
                    assert(insts[i]@ == inst_of(ival, f));
                }
            }
        }
    }
    st
}

/// The search of an IP on threads: the jobs of the split at depth split, nt threads, the hard lists refuted with
/// the node limit hardmax.  ok: no feasible canonical sequence of elements has an instance with a completion on
/// the target of lf.  Also the summed counts of the threads.  `ip_theorem_threads` adds the group argument.
#[verifier::loop_isolation(false)]
pub fn ip_canon_threads(
    ip: &IpFile,
    b: IpBuilt,
    lf: &IpLeaf,
    elab: &Vec<u16>,
    vecs: &Vec<u32>,
    split: usize,
    heavy: &Vec<bool>,
    split2: usize,
    nt: usize,
    hardmax: u64,
) -> (res: (bool, ThreadStats, usize))
    requires
        build_ok(ip, &b),
        lf.inv(&b.md),
        lf.complete,
        elab.len() == b.md.nx,
    ensures
        res.0 ==> forall|f: Seq<int>| #[trigger]
            b.md.feasible(f) && canonical(&b.md, f) ==> !has_completion(lf.kern.tg.ts@, inst_of(lf.ival@, f)),
{
    let zero = ThreadStats { ok: false, nodes: 0, leaves: 0, unsat: 0, sat: 0, abort: 0, kn_nodes: 0, hard: 0, hash: 0 };
    if nt == 0 || split == 0 || split >= b.md.r {
        return (false, zero, 0);
    }
    proof {
        reveal(IpLeaf::inv);
    }
    // the jobs
    let mut tl = IpLeaf::splitter(&b.md, elab, vecs, split);
    let top = run_split(&b.md, &mut tl);
    let ghost jg0 = tl.jobs@;
    let mut jobs0: Vec<Vec<u16>> = Vec::new();
    std::mem::swap(&mut jobs0, &mut tl.jobs);
    proof {
        assert forall|f: Seq<int>| #[trigger] b.md.feasible(f) && canonical(&b.md, f) implies exists|i: int| 0 <= i < jobs0@.len()
            && extends(f, as_ints(#[trigger] jobs0@[i]@)) by {
            let pf = f.subrange(0, split as int);
            assert(jobs_has(jg0, pf));
            let i = choose|i: int| 0 <= i < jg0.len() && as_ints(#[trigger] jg0[i]@) == pf;
            assert(extends(f, as_ints(jobs0@[i]@)));
        }
        assert(covered_by(b.md, jobs0@));
    }
    // the heavy jobs split again at depth split2
    let (jobs, extra) = refine(&b.md, &jobs0, heavy, split2, elab, vecs);
    let ghost jg = jobs@;
    let njobs = jobs.len();
    // what the threads share
    let parts = LeafParts {
        trows: lf.trows.clone(),
        ival: lf.ival.clone(),
        evec: lf.evec.clone(),
        xl: lf.kern.tg.xl,
        maxnodes: lf.kern.maxnodes,
        hardmax,
    };
    let ghost bg = b;
    let md = b.md;
    let md_a = Arc::new(md);
    let jobs_a = Arc::new(jobs);
    let parts_a = Arc::new(parts);
    let g_md: Ghost<IpModel> = Ghost(bg.md);
    let g_jobs: Ghost<Seq<Vec<u16>>> = Ghost(jg);
    let g_ts: Ghost<Seq<u16>> = Ghost(lf.trows@);
    let g_ival: Ghost<Seq<u16>> = Ghost(lf.ival@);
    let mut handles: Vec<JoinHandle<ThreadStats>> = Vec::new();
    for t in 0..nt
        invariant
            handles.len() == t,
            1 <= nt,
            *md_a == g_md@,
            (*jobs_a)@ == g_jobs@,
            (*parts_a).trows@ == g_ts@,
            (*parts_a).ival@ == g_ival@,
            g_md@.model_ok(),
            g_md@.group_ok(),
            forall|t2: int, r: ThreadStats| 0 <= t2 < t && #[trigger] handles[t2].predicate(r) ==> (r.ok ==> thread_good(
                g_md@,
                g_ts@,
                g_ival@,
                g_jobs@,
                t2,
                nt as int,
            )),
    {
        let m2 = md_a.clone();
        let j2 = jobs_a.clone();
        let p2 = parts_a.clone();
        let gm = g_md;
        let gj = g_jobs;
        let gt = g_ts;
        let gi = g_ival;
        let h = spawn(
            move || -> (r: ThreadStats)
                requires
                    *m2 == gm@,
                    (*j2)@ == gj@,
                    (*p2).trows@ == gt@,
                    (*p2).ival@ == gi@,
                    gm@.model_ok(),
                    gm@.group_ok(),
                    1 <= nt,
                    t < nt,
                ensures
                    r.ok ==> thread_good(gm@, gt@, gi@, gj@, t as int, nt as int),
                {
                    let mr: &IpModel = &m2;
                    let jr: &Vec<Vec<u16>> = &j2;
                    let pr: &LeafParts = &p2;
                    thread_work(mr, jr, pr, t, nt)
                },
        );
        handles.push(h);
    }
    // the joins
    let mut sum = ThreadStats {
        ok: true,
        nodes: top.nodes.wrapping_add(extra),
        leaves: 0,
        unsat: 0,
        sat: 0,
        abort: 0,
        kn_nodes: 0,
        hard: 0,
        hash: 0,
    };
    while handles.len() > 0
        invariant
            handles.len() <= nt,
            forall|t2: int, r: ThreadStats| 0 <= t2 < handles.len() && #[trigger] handles[t2].predicate(r) ==> (r.ok
                ==> thread_good(g_md@, g_ts@, g_ival@, g_jobs@, t2, nt as int)),
            forall|t2: int| handles.len() <= t2 < nt ==> #[trigger] thread_good(g_md@, g_ts@, g_ival@, g_jobs@, t2, nt as int),
        decreases handles.len(),
    {
        let ghost hs = handles@;
        let h = handles.pop().unwrap();
        proof {
            assert(h == hs[hs.len() - 1]);
        }
        match h.join() {
            Result::Ok(r) => {
                if !r.ok {
                    return (false, zero, njobs);
                }
                sum.nodes = sum.nodes.wrapping_add(r.nodes);
                sum.leaves = sum.leaves.wrapping_add(r.leaves);
                sum.unsat = sum.unsat.wrapping_add(r.unsat);
                sum.sat = sum.sat.wrapping_add(r.sat);
                sum.abort = sum.abort.wrapping_add(r.abort);
                sum.kn_nodes = sum.kn_nodes.wrapping_add(r.kn_nodes);
                sum.hard = sum.hard.wrapping_add(r.hard);
                sum.hash = sum.hash.wrapping_add(r.hash);
            },
            Result::Err(_) => {
                return (false, zero, njobs);
            },
        }
    }
    proof {
        let mdg = bg.md;
        let ts = g_ts@;
        let ival = g_ival@;
        assert(ts == lf.kern.tg.ts@);
        assert forall|f: Seq<int>| #[trigger] mdg.feasible(f) && canonical(&mdg, f) implies !has_completion(ts, inst_of(ival, f)) by {
            assert(covered_by(mdg, jg));
            let j = choose|j: int| 0 <= j < jg.len() && extends(f, as_ints(#[trigger] jg[j]@));
            let pf = as_ints(jg[j]@);
            let n = nt as int;
            lemma_fundamental_div_mod(j, n);
            let t = j % n;
            let m = j / n;
            lemma_mod_pos_bound(j, n);
            lemma_div_pos_is_pos(j, n);
            assert(t + m * n == j) by (nonlinear_arith)
                requires
                    j == n * (j / n) + j % n,
                    t == j % n,
                    m == j / n,
            ;
            assert(thread_good(mdg, ts, ival, jg, t, n));
            assert(job_at(jg, t, m, n) == jg[j]);
            assert(job_refuted(mdg, ts, ival, as_ints(job_at(jg, t, m, n)@)));
            assert(extends(f, pf));
        }
    }
    (true, sum, njobs)
}

/// `ip_canon_threads` with the group checked (gc): no solution over the labels has an instance with a completion on
/// the target of lf (`theorem_ip`).
pub fn ip_theorem_threads(
    ip: &IpFile,
    b: IpBuilt,
    lf: &IpLeaf,
    gc: &GroupCheck,
    elab: &Vec<u16>,
    vecs: &Vec<u32>,
    split: usize,
    heavy: &Vec<bool>,
    split2: usize,
    nt: usize,
    hardmax: u64,
) -> (res: (bool, ThreadStats, usize))
    requires
        build_ok(ip, &b),
        lf.inv(&b.md),
        lf.complete,
        gc.good(ip, &b, lf.kern.tg.ts@, lf.ival@),
        elab.len() == b.md.nx,
    ensures
        res.0 ==> forall|c: Seq<int>| #[trigger] ip.lfeasible(c) ==> !has_completion(
            lf.kern.tg.ts@,
            inst_of(lf.ival@, eseq(&b.md, &b.lay, c)),
        ),
{
    if !gc.all() {
        let zero = ThreadStats { ok: false, nodes: 0, leaves: 0, unsat: 0, sat: 0, abort: 0, kn_nodes: 0, hard: 0, hash: 0 };
        return (false, zero, 0);
    }
    let ghost bg = b;
    proof {
        reveal(IpLeaf::inv);
    }
    let res = ip_canon_threads(ip, b, lf, elab, vecs, split, heavy, split2, nt, hardmax);
    proof {
        if res.0 {
            let ts = lf.kern.tg.ts@;
            let ival = lf.ival@;
            assert forall|g: int| 0 <= g < bg.md.ng implies #[trigger] g_good(ip, &bg, ts, ival, g) by {
                assert(gc.ok[g]);
            }
            assert forall|c: Seq<int>| #[trigger] ip.lfeasible(c) implies !has_completion(ts, inst_of(ival, eseq(&bg.md, &bg.lay, c))) by {
                theorem_ip(ip, &bg, ts, ival, c);
            }
        }
    }
    res
}

// ---------------------------------------------------------------- the jobs taken from a shared counter

/// The jobs of an IP: the nodes of depth split of the top search, with the jobs marked heavy split again at depth
/// split2.  Every feasible canonical sequence extends one of them.  Also the number of nodes of the top search and of
/// the searches below the heavy jobs (a count for the driver: with the nodes of the jobs, less one for each job, it
/// is the number of nodes of the whole search).
pub fn make_jobs(md: &IpModel, elab: &Vec<u16>, vecs: &Vec<u32>, split: usize, heavy: &Vec<bool>, split2: usize) -> (res: (
    Vec<Vec<u16>>,
    u64,
))
    requires
        md.model_ok(),
        md.group_ok(),
        elab.len() == md.nx,
        0 < split < md.r,
    ensures
        covered_by(*md, res.0@),
{
    let mut tl = IpLeaf::splitter(md, elab, vecs, split);
    let top = run_split(md, &mut tl);
    let ghost jg0 = tl.jobs@;
    let mut jobs0: Vec<Vec<u16>> = Vec::new();
    std::mem::swap(&mut jobs0, &mut tl.jobs);
    proof {
        assert forall|f: Seq<int>| #[trigger] md.feasible(f) && canonical(md, f) implies exists|i: int| 0 <= i < jobs0@.len() && extends(
            f,
            as_ints(#[trigger] jobs0@[i]@),
        ) by {
            let pf = f.subrange(0, split as int);
            assert(jobs_has(jg0, pf));
            let i = choose|i: int| 0 <= i < jg0.len() && as_ints(#[trigger] jg0[i]@) == pf;
            assert(extends(f, as_ints(jobs0@[i]@)));
        }
        assert(covered_by(*md, jobs0@));
    }
    let (jobs, extra) = refine(md, &jobs0, heavy, split2, elab, vecs);
    (jobs, top.nodes.wrapping_add(extra))
}

/// When the jobs cover the search and each job is refuted, no feasible canonical sequence has an instance with a
/// completion.
pub proof fn lemma_jobs_refuted(md: IpModel, ts: Seq<u16>, ival: Seq<u16>, jobs: Seq<Vec<u16>>)
    requires
        covered_by(md, jobs),
        forall|j: int| 0 <= j < jobs.len() ==> job_refuted(md, ts, ival, as_ints(#[trigger] jobs[j]@)),
    ensures
        forall|f: Seq<int>| #[trigger] md.feasible(f) && canonical(&md, f) ==> !has_completion(ts, inst_of(ival, f)),
{
    assert forall|f: Seq<int>| #[trigger] md.feasible(f) && canonical(&md, f) implies !has_completion(ts, inst_of(ival, f)) by {
        let j = choose|j: int| 0 <= j < jobs.len() && extends(f, as_ints(#[trigger] jobs[j]@));
        assert(job_refuted(md, ts, ival, as_ints(jobs[j]@)));
    }
}

/// The predicate of the shared job counter: any value.  The proof does not use the counter.
pub struct AnyCount;

impl AtomicInvariantPredicate<(), usize, ()> for AnyCount {
    open spec fn atomic_inv(k: (), v: usize, g: ()) -> bool {
        true
    }
}

/// What a thread of the queue returns: its counts and the jobs it ran.
pub struct ThreadOut {
    pub st: ThreadStats,
    pub ran: Vec<usize>,
}

/// Every entry of ran is a job, and that job is refuted.
pub open spec fn ran_good(md: IpModel, ts: Seq<u16>, ival: Seq<u16>, jobs: Seq<Vec<u16>>, ran: Seq<usize>) -> bool {
    forall|k: int| 0 <= k < ran.len() ==> (#[trigger] ran[k] as int) < jobs.len() && job_refuted(md, ts, ival, as_ints(jobs[ran[k] as int]@))
}

fn no_out() -> (out: ThreadOut)
    ensures
        !out.st.ok,
{
    ThreadOut { st: ThreadStats { ok: false, nodes: 0, leaves: 0, unsat: 0, sat: 0, abort: 0, kn_nodes: 0, hard: 0, hash: 0 }, ran: Vec::new() }
}

/// The hard list of a leaf refuted by the kernel with the node limit hardmax.  true: no sequence of leaves has an
/// instance with a completion.
#[verifier::loop_isolation(false)]
pub fn refute_hard(md: &IpModel, leaves: Ghost<ISet<Seq<int>>>, lf: &mut IpLeaf, hardmax: u64) -> (ok: bool)
    requires
        old(lf).inv(md),
        old(lf).complete,
        leaves_done(leaves@, old(lf)),
    ensures
        ok ==> forall|f: Seq<int>| #[trigger] leaves@.contains(f) ==> !has_completion(old(lf).kern.tg.ts@, inst_of(old(lf).ival@, f)),
{
    let ghost lfs = *lf;
    proof {
        reveal(IpLeaf::inv);
        reveal(leaves_done);
        assert(forall|f: Seq<int>| #[trigger] leaves@.contains(f) ==> lfs.done(f));
        assert(forall|s2: Seq<int>| #[trigger] lfs.hset@.contains(s2) ==> hard_has(lfs.hard@, s2));
    }
    let nx = md.nx;
    let mut insts: Vec<Vec<u16>> = Vec::new();
    for i in 0..lf.hard.len()
        invariant
            insts.len() == i,
            lf.ival.len() == nx,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] insts[i2]@ == inst_of(lf.ival@, as_ints(lf.hard[i2]@)),
    {
        let h = &lf.hard[i];
        let mut v: Vec<u16> = Vec::new();
        for t2 in 0..h.len()
            invariant
                v.len() == t2,
                lf.ival.len() == nx,
                forall|t3: int| 0 <= t3 < t2 ==> (#[trigger] h[t3] as int) < nx && v[t3] == lf.ival[h[t3] as int],
        {
            if h[t2] as usize >= nx {
                return false;
            }
            v.push(lf.ival[h[t2] as usize]);
        }
        proof {
            assert(v@ =~= inst_of(lf.ival@, as_ints(h@)));
        }
        insts.push(v);
    }
    let ghost kb = lf.kern;
    lf.kern.maxnodes = hardmax;
    proof {
        kb.lemma_cache_same(&lf.kern);
    }
    let ok = refute_all(&mut lf.kern, &insts);
    if !ok {
        return false;
    }
    proof {
        let ts = lfs.kern.tg.ts@;
        let ival = lfs.ival@;
        assert forall|f: Seq<int>| #[trigger] leaves@.contains(f) implies !has_completion(ts, inst_of(ival, f)) by {
            assert(lfs.done(f));
            if has_completion(ts, inst_of(ival, f)) {
                assert(lfs.hset@.contains(f));
                assert(hard_has(lfs.hard@, f));
                let i = choose|i: int| 0 <= i < lfs.hard@.len() && as_ints(#[trigger] lfs.hard@[i]@) == f;
                assert(insts[i]@ == inst_of(ival, f));
            }
        }
    }
    true
}

/// The work of a thread of the queue: it takes the next job from the shared counter until none is left, on its own
/// search and leaf, then refutes its hard list with the node limit hardmax.  It lists the jobs it ran.
#[verifier::loop_isolation(false)]
pub fn thread_work_queue(md: &IpModel, jobs: &Vec<Vec<u16>>, parts: &LeafParts, next: &AtomicUsize<(), (), AnyCount>) -> (out:
    ThreadOut)
    requires
        md.model_ok(),
        md.group_ok(),
        next.well_formed(),
    ensures
        out.st.ok ==> ran_good(*md, parts.trows@, parts.ival@, jobs@, out.ran@),
{
    let mut lf = match IpLeaf::from_parts(md, &parts.trows, &parts.ival, &parts.evec, parts.xl, parts.maxnodes) {
        Some(lf) => lf,
        None => {
            return no_out();
        },
    };
    let mut s = IpSearch::new(md);
    let mut cn = IpCanon::new(md);
    proof {
        lemma_done_empty(&lf);
        s.lemma_ready_new(md, &cn);
        lemma_same_refl(&lf);
    }
    let ghost lf0 = lf;
    let n = jobs.len();
    let mut ran: Vec<usize> = Vec::new();
    // a thread runs at most n jobs
    let mut fuel = n;
    while fuel > 0
        invariant
            md.model_ok(),
            md.group_ok(),
            next.well_formed(),
            n == jobs.len(),
            s.ready(md, &cn),
            lf.inv(md),
            lf.same(&lf0),
            lf.split == 0,
            leaves_done(s.leaves@, &lf),
            forall|k: int| 0 <= k < ran.len() ==> (#[trigger] ran[k] as int) < n && s.covers(md, as_ints(jobs@[ran[k] as int]@)),
        decreases fuel,
    {
        fuel = fuel - 1;
        let j = atomic_with_ghost!(next => fetch_add_wrapping(1); ghost g => { });
        if j >= n {
            break;
        }
        let ghost sb = s;
        let ghost lfb = lf;
        let ghost ran0 = ran@;
        s.run_job(md, &mut cn, &mut lf, &jobs[j]);
        ran.push(j);
        proof {
            lemma_same_trans(&lf0, &lfb, &lf);
            assert forall|k: int| 0 <= k < ran.len() implies (#[trigger] ran[k] as int) < n && s.covers(md, as_ints(jobs@[ran[k] as int]@)) by {
                if k < ran0.len() {
                    assert(ran[k] == ran0[k]);
                    let q = as_ints(jobs@[ran0[k] as int]@);
                    assert(sb.covers(md, q));
                    assert forall|f: Seq<int>| #[trigger] extends(f, q) && md.feasible(f) && canonical(md, f) implies s.leaves@.contains(f) by {
                        assert(sb.leaves@.contains(f));
                    }
                }
            }
        }
    }
    proof {
        reveal(IpLeaf::inv);
        reveal(IpLeaf::same);
        assert(lf.complete);
        assert(lf.kern.tg.ts@ == parts.trows@);
        assert(lf.ival@ == parts.ival@);
    }
    let st = ThreadStats {
        ok: true,
        nodes: s.nodes,
        leaves: s.nleaves,
        unsat: lf.n_unsat,
        sat: lf.n_sat,
        abort: lf.n_abort,
        kn_nodes: lf.kn_nodes,
        hard: lf.hard.len() as u64,
        hash: lf.hash,
    };
    let ok = refute_hard(md, Ghost(s.leaves@), &mut lf, parts.hardmax);
    if !ok {
        return no_out();
    }
    proof {
        let ts = parts.trows@;
        let ival = parts.ival@;
        assert forall|k: int| 0 <= k < ran.len() implies (#[trigger] ran[k] as int) < jobs.len() && job_refuted(
            *md,
            ts,
            ival,
            as_ints(jobs@[ran[k] as int]@),
        ) by {
            let q = as_ints(jobs@[ran[k] as int]@);
            assert(s.covers(md, q));
            assert forall|f: Seq<int>| #[trigger] extends(f, q) && md.feasible(f) && canonical(md, f) implies !has_completion(
                ts,
                inst_of(ival, f),
            ) by {
                assert(s.leaves@.contains(f));
            }
        }
    }
    ThreadOut { st, ran }
}

/// The search of an IP on threads that take the jobs from a shared counter: as `ip_canon_threads`, but a free
/// thread takes the next job.  After the joins, the main thread checks that every job is in the list of a thread.
/// `ip_theorem_queue` adds the group argument.
#[verifier::loop_isolation(false)]
pub fn ip_canon_queue(
    ip: &IpFile,
    b: IpBuilt,
    lf: &IpLeaf,
    elab: &Vec<u16>,
    vecs: &Vec<u32>,
    split: usize,
    heavy: &Vec<bool>,
    split2: usize,
    nt: usize,
    hardmax: u64,
) -> (res: (bool, ThreadStats, usize))
    requires
        build_ok(ip, &b),
        lf.inv(&b.md),
        lf.complete,
        elab.len() == b.md.nx,
    ensures
        res.0 ==> forall|f: Seq<int>| #[trigger]
            b.md.feasible(f) && canonical(&b.md, f) ==> !has_completion(lf.kern.tg.ts@, inst_of(lf.ival@, f)),
{
    let zero = ThreadStats { ok: false, nodes: 0, leaves: 0, unsat: 0, sat: 0, abort: 0, kn_nodes: 0, hard: 0, hash: 0 };
    if nt == 0 || split == 0 || split >= b.md.r {
        return (false, zero, 0);
    }
    proof {
        reveal(IpLeaf::inv);
    }
    let (jobs, top_nodes) = make_jobs(&b.md, elab, vecs, split, heavy, split2);
    let ghost jg = jobs@;
    let njobs = jobs.len();
    let parts = LeafParts {
        trows: lf.trows.clone(),
        ival: lf.ival.clone(),
        evec: lf.evec.clone(),
        xl: lf.kern.tg.xl,
        maxnodes: lf.kern.maxnodes,
        hardmax,
    };
    let ghost bg = b;
    let md = b.md;
    let md_a = Arc::new(md);
    let jobs_a = Arc::new(jobs);
    let parts_a = Arc::new(parts);
    let counter: AtomicUsize<(), (), AnyCount> = AtomicUsize::new(Ghost(()), 0, Tracked(()));
    let next_a = Arc::new(counter);
    let g_md: Ghost<IpModel> = Ghost(bg.md);
    let g_jobs: Ghost<Seq<Vec<u16>>> = Ghost(jg);
    let g_ts: Ghost<Seq<u16>> = Ghost(lf.trows@);
    let g_ival: Ghost<Seq<u16>> = Ghost(lf.ival@);
    let mut handles: Vec<JoinHandle<ThreadOut>> = Vec::new();
    for t in 0..nt
        invariant
            handles.len() == t,
            *md_a == g_md@,
            (*jobs_a)@ == g_jobs@,
            (*parts_a).trows@ == g_ts@,
            (*parts_a).ival@ == g_ival@,
            (*next_a).well_formed(),
            g_md@.model_ok(),
            g_md@.group_ok(),
            forall|t2: int, r: ThreadOut| 0 <= t2 < t && #[trigger] handles[t2].predicate(r) ==> (r.st.ok ==> ran_good(
                g_md@,
                g_ts@,
                g_ival@,
                g_jobs@,
                r.ran@,
            )),
    {
        let m2 = md_a.clone();
        let j2 = jobs_a.clone();
        let p2 = parts_a.clone();
        let n2 = next_a.clone();
        let gm = g_md;
        let gj = g_jobs;
        let gt = g_ts;
        let gi = g_ival;
        let h = spawn(
            move || -> (r: ThreadOut)
                requires
                    *m2 == gm@,
                    (*j2)@ == gj@,
                    (*p2).trows@ == gt@,
                    (*p2).ival@ == gi@,
                    (*n2).well_formed(),
                    gm@.model_ok(),
                    gm@.group_ok(),
                ensures
                    r.st.ok ==> ran_good(gm@, gt@, gi@, gj@, r.ran@),
                {
                    let mr: &IpModel = &m2;
                    let jr: &Vec<Vec<u16>> = &j2;
                    let pr: &LeafParts = &p2;
                    let nr: &AtomicUsize<(), (), AnyCount> = &n2;
                    thread_work_queue(mr, jr, pr, nr)
                },
        );
        handles.push(h);
    }
    // the joins: mark the jobs that the threads ran
    let mut done: Vec<bool> = Vec::new();
    for j in 0..njobs
        invariant
            done.len() == j,
            forall|j2: int| 0 <= j2 < j ==> !#[trigger] done[j2],
    {
        done.push(false);
    }
    let mut sum = ThreadStats { ok: true, nodes: top_nodes, leaves: 0, unsat: 0, sat: 0, abort: 0, kn_nodes: 0, hard: 0, hash: 0 };
    while handles.len() > 0
        invariant
            done.len() == njobs,
            njobs == g_jobs@.len(),
            forall|t2: int, r: ThreadOut| 0 <= t2 < handles.len() && #[trigger] handles[t2].predicate(r) ==> (r.st.ok
                ==> ran_good(g_md@, g_ts@, g_ival@, g_jobs@, r.ran@)),
            forall|j: int| 0 <= j < njobs && #[trigger] done[j] ==> job_refuted(g_md@, g_ts@, g_ival@, as_ints(g_jobs@[j]@)),
        decreases handles.len(),
    {
        let ghost hs = handles@;
        let h = handles.pop().unwrap();
        proof {
            assert(h == hs[hs.len() - 1]);
        }
        match h.join() {
            Result::Ok(r) => {
                if !r.st.ok {
                    return (false, zero, njobs);
                }
                for k in 0..r.ran.len()
                    invariant
                        done.len() == njobs,
                        njobs == g_jobs@.len(),
                        ran_good(g_md@, g_ts@, g_ival@, g_jobs@, r.ran@),
                        forall|j: int| 0 <= j < njobs && #[trigger] done[j] ==> job_refuted(g_md@, g_ts@, g_ival@, as_ints(g_jobs@[j]@)),
                {
                    let j = r.ran[k];
                    if j < njobs {
                        done.set(j, true);
                    }
                }
                sum.nodes = sum.nodes.wrapping_add(r.st.nodes);
                sum.leaves = sum.leaves.wrapping_add(r.st.leaves);
                sum.unsat = sum.unsat.wrapping_add(r.st.unsat);
                sum.sat = sum.sat.wrapping_add(r.st.sat);
                sum.abort = sum.abort.wrapping_add(r.st.abort);
                sum.kn_nodes = sum.kn_nodes.wrapping_add(r.st.kn_nodes);
                sum.hard = sum.hard.wrapping_add(r.st.hard);
                sum.hash = sum.hash.wrapping_add(r.st.hash);
            },
            Result::Err(_) => {
                return (false, zero, njobs);
            },
        }
    }
    // every job must be in a list
    for j in 0..njobs
        invariant
            done.len() == njobs,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] done[j2],
    {
        if !done[j] {
            return (false, zero, njobs);
        }
    }
    proof {
        let mdg = bg.md;
        let ts = g_ts@;
        let ival = g_ival@;
        assert(ts == lf.kern.tg.ts@);
        assert forall|j: int| 0 <= j < jg.len() implies job_refuted(mdg, ts, ival, as_ints(#[trigger] jg[j]@)) by {
            assert(done[j]);
        }
        lemma_jobs_refuted(mdg, ts, ival, jg);
    }
    (true, sum, njobs)
}

/// `ip_canon_queue` with the group checked (gc): no solution over the labels has an instance with a completion on
/// the target of lf (`theorem_ip`).
pub fn ip_theorem_queue(
    ip: &IpFile,
    b: IpBuilt,
    lf: &IpLeaf,
    gc: &GroupCheck,
    elab: &Vec<u16>,
    vecs: &Vec<u32>,
    split: usize,
    heavy: &Vec<bool>,
    split2: usize,
    nt: usize,
    hardmax: u64,
) -> (res: (bool, ThreadStats, usize))
    requires
        build_ok(ip, &b),
        lf.inv(&b.md),
        lf.complete,
        gc.good(ip, &b, lf.kern.tg.ts@, lf.ival@),
        elab.len() == b.md.nx,
    ensures
        res.0 ==> forall|c: Seq<int>| #[trigger] ip.lfeasible(c) ==> !has_completion(
            lf.kern.tg.ts@,
            inst_of(lf.ival@, eseq(&b.md, &b.lay, c)),
        ),
{
    if !gc.all() {
        let zero = ThreadStats { ok: false, nodes: 0, leaves: 0, unsat: 0, sat: 0, abort: 0, kn_nodes: 0, hard: 0, hash: 0 };
        return (false, zero, 0);
    }
    let ghost bg = b;
    proof {
        reveal(IpLeaf::inv);
    }
    let res = ip_canon_queue(ip, b, lf, elab, vecs, split, heavy, split2, nt, hardmax);
    proof {
        if res.0 {
            let ts = lf.kern.tg.ts@;
            let ival = lf.ival@;
            assert forall|g: int| 0 <= g < bg.md.ng implies #[trigger] g_good(ip, &bg, ts, ival, g) by {
                assert(gc.ok[g]);
            }
            assert forall|c: Seq<int>| #[trigger] ip.lfeasible(c) implies !has_completion(ts, inst_of(ival, eseq(&bg.md, &bg.lay, c))) by {
                theorem_ip(ip, &bg, ts, ival, c);
            }
        }
    }
    res
}

} // verus!
