//! Jobs of the profile search (2026-12-25; the place of ip_job.rs of the <3,3,3> crate).
//!
//! A job is a prefix: a node of the search.  `IpDfs::run_job` builds the state of the prefix (the canonicity lists,
//! the open elements) and searches below it; when the prefix is not a node of the search (an element out of range,
//! not increasing, against the first-copy rule, or not canonical), no canonical solution extends it and nothing is
//! searched.  The state of `IpDfs` is small, so a job starts from a new canonicity state and no state is shared
//! between jobs.
//!
//! `JobSink` is the sink that stops the search at one depth and keeps the nodes of that depth: `split_jobs` runs
//! the search from the root with it, and `refine` cuts the jobs again that a plan names (the plan is not trusted:
//! it gives a depth for a job, and a wrong depth only changes how the work is cut).  The statement is the same at
//! every stage: every canonical solution extends one of the jobs (`covered`).

use vstd::prelude::*;
use crate::ip_bits::*;
use crate::ip_seq::*;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_dfs::*;

verus! {

/// Every canonical solution extends one of the jobs.
pub open spec fn covered(md: &IpModel, jobs: Seq<Vec<u16>>) -> bool {
    forall|f: Seq<int>| #[trigger] md.feasible(f) && canonical(md, f) ==> in_jobs(jobs, f)
}

/// The sink that keeps the nodes of the depth d as jobs.
pub struct JobSink {
    pub d: usize,
    pub jobs: Vec<Vec<u16>>,
}

impl LeafSink for JobSink {
    open spec fn inv(&self, md: &IpModel) -> bool {
        jobs_short(md, self.jobs@)
    }

    open spec fn key(&self) -> SinkKey {
        SinkKey { a: Seq::empty(), b: Seq::empty(), c: Seq::empty(), d: Seq::empty(), n: seq![self.d as int] }
    }

    open spec fn depth(&self, md: &IpModel) -> int {
        self.d as int
    }

    open spec fn done(&self, f: Seq<int>) -> bool {
        in_jobs(self.jobs@, f)
    }

    fn leaf(&mut self, md: &IpModel, set: &Vec<u16>) {
        self.add(md, set);
    }
}

impl JobSink {
    /// One more job: every sequence that extends it is in the jobs.
    pub fn add(&mut self, md: &IpModel, set: &Vec<u16>)
        requires
            jobs_short(md, old(self).jobs@),
            set.len() <= md.r,
        ensures
            jobs_short(md, final(self).jobs@),
            final(self).d == old(self).d,
            forall|f: Seq<int>| #[trigger] extends(f, as_ints(set@)) ==> in_jobs(final(self).jobs@, f),
            forall|g: Seq<int>| in_jobs(old(self).jobs@, g) ==> #[trigger] in_jobs(final(self).jobs@, g),
    {
        let ghost j0 = self.jobs@;
        let c = copy_set(set);
        self.jobs.push(c);
        proof {
            let n = j0.len() as int;
            assert(self.jobs@[n]@ == set@);
            assert forall|i: int| 0 <= i < self.jobs.len() implies (#[trigger] self.jobs@[i]).len() <= md.r by {
                if i < n {
                    assert(self.jobs@[i] == j0[i]);
                }
            }
            assert forall|f: Seq<int>| #[trigger] extends(f, as_ints(set@)) implies in_jobs(self.jobs@, f) by {
                assert(extends(f, as_ints(self.jobs@[n]@)));
            }
            assert forall|g: Seq<int>| in_jobs(j0, g) implies #[trigger] in_jobs(self.jobs@, g) by {
                let i = choose|i: int| 0 <= i < j0.len() && #[trigger] extends(g, as_ints(j0[i]@));
                assert(self.jobs@[i] == j0[i]);
                assert(extends(g, as_ints(self.jobs@[i]@)));
            }
        }
    }
}

impl IpDfs {
    /// **One job.**  The search below the prefix `job`, from a state without a prefix.  Every canonical solution
    /// that extends the job is accounted for by the sink.
    #[verifier::loop_isolation(false)]
    pub fn run_job<O: IpOracle, L: LeafSink>(&mut self, md: &IpModel, orc: &mut O, lf: &mut L, job: &Vec<u16>)
        requires
            md.model_ok(),
            md.group_ok(),
            old(self).set.len() == 0,
            job.len() <= old(self).stop <= md.r,
            old(self).stop == old(lf).depth(md),
            old(self).cb.t.len() == INB,
            old(lf).inv(md),
            jobs_short(md, old(self).spilled@),
        ensures
            final(self).set.len() == 0,
            final(self).stop == old(self).stop,
            final(self).allow_spill == old(self).allow_spill,
            final(self).no_spill(old(self)),
            jobs_short(md, final(self).spilled@),
            forall|g: Seq<int>| in_jobs(old(self).spilled@, g) ==> #[trigger] in_jobs(final(self).spilled@, g),
            final(self).cb.t.len() == INB,
            final(lf).inv(md),
            final(lf).key() == old(lf).key(),
            final(lf).depth(md) == old(lf).depth(md),
            forall|f: Seq<int>| #[trigger] extends(f, as_ints(job@)) && md.feasible(f) && canonical(md, f) ==> final(lf).done(f) || in_jobs(
                final(self).spilled@,
                f,
            ),
            forall|g: Seq<int>| old(lf).done(g) ==> #[trigger] final(lf).done(g),
    {
        let n = job.len();
        let nx = md.nx;
        let ghost jb = as_ints(job@);
        let ghost lf0 = *lf;
        let mut cn = IpCanon::new(md);
        let mut pool: MSet = md.pool0;
        proof {
            assert(self.prefix() =~= Seq::<int>::empty());
            assert(self.set@ =~= job@.subrange(0, 0));
            assert forall|f: Seq<int>| #[trigger] extends(f, self.prefix()) && md.feasible(f) implies (forall|t: int|
                self.prefix().len() <= t < f.len() ==> #[trigger] ibit(pool, f[t])) by {
                assert forall|t: int| 0 <= t < f.len() implies #[trigger] ibit(pool, f[t]) by {
                    assert(0 <= f[t] < md.nx);
                }
            }
        }
        // the replay of the prefix
        let mut d: usize = 0;
        let mut node = true;
        while d < n
            invariant
                d <= n,
                n == job.len(),
                n <= self.stop,
                self.stop == old(self).stop,
                self.stop <= md.r,
                self.allow_spill == old(self).allow_spill,
                self.spill == old(self).spill,
                self.spilled@ == old(self).spilled@,
                self.set@ == job@.subrange(0, d as int),
                self.cb.t.len() == INB,
                md.elems_ok(self.prefix()),
                cn.sizes_ok(md),
                cn.fm_ok(self.prefix()),
                d < md.r ==> cn.canon_ok(md, d as int, self.prefix()),
                tail_in(md, self.prefix(), pool),
                after(md, self.prefix(), pool),
                node,
            decreases n - d,
        {
            let u = job[d] as usize;
            let ghost p = self.prefix();
            let ghost di = d as int;
            proof {
                assert(p =~= jb.subrange(0, di));
                assert forall|f: Seq<int>| #[trigger] extends(f, jb) implies f.len() > di && f[di] == u as int && (forall|t: int|
                    0 <= t <= di ==> f[t] == #[trigger] jb[t]) by {
                    assert(f.subrange(0, n as int) == jb);
                    assert forall|t: int| 0 <= t <= di implies f[t] == #[trigger] jb[t] by {
                        assert(f.subrange(0, n as int)[t] == f[t]);
                    }
                    assert(jb[di] == job@[di] as int);
                }
            }
            let in_range = u < nx;
            let above_last = d == 0 || (job[d - 1] as usize) < u;
            let first_ok = in_range && (i_get(&md.first, u) || (d > 0 && job[d - 1] as usize + 1 == u));
            if !(in_range && above_last && first_ok) {
                proof {
                    assert forall|f: Seq<int>| #[trigger] extends(f, jb) && md.feasible(f) && canonical(md, f) implies lf.done(f) by {
                        assert(f[di] == u as int);
                        assert(0 <= f[di] < md.nx);
                        if di > 0 {
                            assert(f[di - 1] == jb[di - 1]);
                            assert(jb[di - 1] == job@[di - 1] as int);
                            assert(f[di - 1] < f[di]);
                        }
                        assert(ibit(md.first, f[di]) || (di >= 1 && f[di - 1] == f[di] - 1));
                    }
                }
                node = false;
                break;
            }
            proof {
                if d > 0 {
                    assert(p[di - 1] == job@[di - 1] as int);
                    assert(p.last() < u as int);
                }
                lemma_incr_push(p, u as int);
                assert forall|t: int| 0 <= t < p.push(u as int).len() implies 0 <= #[trigger] p.push(u as int)[t] < md.nx by {
                    if t < di {
                        assert(p.push(u as int)[t] == p[t]);
                        assert(0 <= p[t] < md.nx);
                    }
                }
                assert(as_ints(self.set@) == p);
            }
            let ghost ca = cn;
            let okc = cn.canon_child(md, &self.set, d, u);
            if !okc {
                proof {
                    assert forall|f: Seq<int>| #[trigger] extends(f, jb) && md.feasible(f) && canonical(md, f) implies lf.done(f) by {
                        assert(f.subrange(0, di + 1) =~= p.push(u as int)) by {
                            assert forall|t: int| 0 <= t < di + 1 implies #[trigger] f.subrange(0, di + 1)[t] == p.push(u as int)[t] by {
                                assert(f[t] == jb[t]);
                                if t < di {
                                    assert(p[t] == jb.subrange(0, di)[t]);
                                }
                            }
                        }
                        assert(extends(f, p.push(u as int)));
                    }
                }
                node = false;
                break;
            }
            let cu = i_and(&pool, &md.above[u]);
            let ghost cc = cn;
            self.set.push(u as u16);
            i_set(&mut cn.fm, u);
            orc.enter(d, u, &cu);
            proof {
                let pu = p.push(u as int);
                assert(self.prefix() =~= pu);
                assert(self.set@ =~= job@.subrange(0, d + 1));
                assert(!mem(p, u as int)) by {
                    if mem(p, u as int) {
                        let t = choose|t: int| 0 <= t < p.len() && p[t] == u as int;
                        assert(pu[t] == p[t]);
                        assert(pu[t] < pu[p.len() as int]);
                    }
                }
                assert forall|x: int| #[trigger] ibit(cn.fm, x) <==> mem(pu, x) by {
                    lemma_push_mem(md, 0, p, u as int, x);
                    assert(ibit(ca.fm, x) <==> mem(p, x));
                }
                if d + 1 < md.r {
                    IpCanon::lemma_same_live(&cc, &cn, md, di + 1, pu);
                }
                assert forall|x: int| #[trigger] ibit(cu, x) implies x < md.nx && (pu.len() == 0 || pu[pu.len() - 1] < x) by {
                    assert(ibit(md.above[u as int], x));
                }
                assert forall|f: Seq<int>| #[trigger] extends(f, pu) && md.feasible(f) implies (forall|t: int|
                    pu.len() <= t < f.len() ==> #[trigger] ibit(cu, f[t])) by {
                    assert(f.subrange(0, di + 1) == pu);
                    assert(f.subrange(0, di + 1)[di] == f[di]);
                    assert(f.subrange(0, di) =~= p);
                    assert(extends(f, p));
                    assert forall|t: int| pu.len() <= t < f.len() implies #[trigger] ibit(cu, f[t]) by {
                        assert(ibit(pool, f[t]));
                        assert(f[di] < f[t]);
                        assert(0 <= f[t] < md.nx);
                        assert(ibit(md.above[u as int], f[t]));
                    }
                }
            }
            pool = cu;
            d = d + 1;
        }
        if node {
            proof {
                assert(self.set@ =~= job@);
                assert(self.prefix() == jb);
            }
            orc.start(&self.set, &pool);
            self.dfs(md, &mut cn, orc, lf, &pool);
        }
        // the oracle leaves the prefix
        let mut k = self.set.len();
        while k > 0
            invariant
                k <= self.set.len(),
            decreases k,
        {
            k = k - 1;
            orc.leave(k, self.set[k] as usize);
        }
        self.set.clear();
    }
}

/// The plan of the jobs: for a job, the depth at which it is cut again (any depth that is not greater than the
/// length of the job: the job stays).  Not trusted.
pub trait JobPlan {
    fn depth_for(&mut self, job: &Vec<u16>) -> usize;
}

/// **The jobs of a split**: the nodes of the search at the depth d.
pub fn split_jobs<O: IpOracle>(md: &IpModel, orc: &mut O, d: usize) -> (res: (Vec<Vec<u16>>, IpDfs))
    requires
        md.model_ok(),
        md.group_ok(),
        d <= md.r,
    ensures
        covered(md, res.0@),
        jobs_short(md, res.0@),
{
    let mut s = IpDfs::new(d);
    let mut js = JobSink { d, jobs: Vec::new() };
    let root: Vec<u16> = Vec::new();
    s.run_job(md, orc, &mut js, &root);
    proof {
        assert(s.spilled@.len() == 0);
        assert forall|f: Seq<int>| #[trigger] md.feasible(f) && canonical(md, f) implies in_jobs(js.jobs@, f) by {
            assert(f.subrange(0, 0) =~= as_ints(root@));
            assert(extends(f, as_ints(root@)));
        }
    }
    (js.jobs, s)
}

/// **The jobs cut again**: each job for which the plan gives a greater depth is replaced by the nodes of the search
/// at that depth below it.  The second value counts the jobs that were cut.
#[verifier::loop_isolation(false)]
pub fn refine<O: IpOracle, P: JobPlan>(md: &IpModel, orc: &mut O, plan: &mut P, jobs: &Vec<Vec<u16>>) -> (res: (Vec<Vec<u16>>, usize))
    requires
        md.model_ok(),
        md.group_ok(),
        covered(md, jobs@),
        jobs_short(md, jobs@),
    ensures
        covered(md, res.0@),
        jobs_short(md, res.0@),
{
    let mut js = JobSink { d: 0, jobs: Vec::new() };
    let mut ncut: usize = 0;
    let mut i: usize = 0;
    while i < jobs.len()
        invariant
            i <= jobs.len(),
            js.inv(md),
            forall|f: Seq<int>, i2: int|
                0 <= i2 < i && #[trigger] extends(f, as_ints(jobs@[i2]@)) && md.feasible(f) && canonical(md, f) ==> js.done(f),
        decreases jobs.len() - i,
    {
        let job = &jobs[i];
        let d2 = plan.depth_for(job);
        let ghost js0 = js;
        if d2 > job.len() && d2 <= md.r {
            js.d = d2;
            let mut s = IpDfs::new(d2);
            s.run_job(md, orc, &mut js, job);
            assert(s.spilled@.len() == 0);
            ncut = ncut.wrapping_add(1);
        } else {
            js.add(md, job);
        }
        proof {
            assert forall|f: Seq<int>, i2: int|
                0 <= i2 < i + 1 && #[trigger] extends(f, as_ints(jobs@[i2]@)) && md.feasible(f) && canonical(md, f) implies js.done(f) by {
                if i2 < i {
                    assert(js0.done(f));
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|f: Seq<int>| #[trigger] md.feasible(f) && canonical(md, f) implies in_jobs(js.jobs@, f) by {
            assert(in_jobs(jobs@, f));
            let i2 = choose|i2: int| 0 <= i2 < jobs.len() && #[trigger] extends(f, as_ints(jobs@[i2]@));
            assert(js.done(f));
        }
    }
    (js.jobs, ncut)
}

/// **The jobs on one thread**: every canonical solution that extends one of the jobs is accounted for by the sink.
#[verifier::loop_isolation(false)]
pub fn run_jobs<O: IpOracle, L: LeafSink>(md: &IpModel, orc: &mut O, lf: &mut L, jobs: &Vec<Vec<u16>>) -> (s: IpDfs)
    requires
        md.model_ok(),
        md.group_ok(),
        jobs_short(md, jobs@),
        old(lf).inv(md),
        old(lf).depth(md) == md.r,
    ensures
        final(lf).inv(md),
        final(lf).key() == old(lf).key(),
        final(lf).depth(md) == md.r,
        forall|f: Seq<int>| #[trigger] in_jobs(jobs@, f) && md.feasible(f) && canonical(md, f) ==> final(lf).done(f),
        forall|g: Seq<int>| old(lf).done(g) ==> #[trigger] final(lf).done(g),
{
    let mut s = IpDfs::new(md.r);
    let mut i: usize = 0;
    while i < jobs.len()
        invariant
            i <= jobs.len(),
            s.set.len() == 0,
            s.stop == md.r,
            !s.allow_spill,
            !s.spill,
            s.spilled@.len() == 0,
            s.cb.t.len() == INB,
            lf.inv(md),
            lf.key() == old(lf).key(),
            lf.depth(md) == md.r,
            forall|f: Seq<int>, i2: int|
                0 <= i2 < i && #[trigger] extends(f, as_ints(jobs@[i2]@)) && md.feasible(f) && canonical(md, f) ==> lf.done(f),
            forall|g: Seq<int>| old(lf).done(g) ==> #[trigger] lf.done(g),
        decreases jobs.len() - i,
    {
        let ghost lf0 = *lf;
        s.run_job(md, orc, lf, &jobs[i]);
        proof {
            assert forall|f: Seq<int>, i2: int|
                0 <= i2 < i + 1 && #[trigger] extends(f, as_ints(jobs@[i2]@)) && md.feasible(f) && canonical(md, f) implies lf.done(f) by {
                if i2 < i {
                    assert(lf0.done(f));
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|f: Seq<int>| #[trigger] in_jobs(jobs@, f) && md.feasible(f) && canonical(md, f) implies lf.done(f) by {
            let i2 = choose|i2: int| 0 <= i2 < jobs.len() && #[trigger] extends(f, as_ints(jobs@[i2]@));
        }
    }
    s
}

} // verus!
