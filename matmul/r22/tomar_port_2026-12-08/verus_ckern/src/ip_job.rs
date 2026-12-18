//! ipenum's jobs (stage 6 of PLAN_ipenum.md): the split at depth D and the replay of a prefix (`run_job`).
//!
//! With --split D, ipenum's top search stops at the nodes of depth D and lists them as jobs (`IpSearch::dfs` calls
//! `IpLeaf::job` there).  Threads then take the jobs one at a time, each with its own search.  `run_job` rebuilds the
//! state of a job's prefix, keeps the depths that the prefix shares with the thread's previous job, and searches
//! below the prefix.  Here:
//! - `run_split`: the top search; every feasible canonical sequence extends one of its jobs;
//! - `IpSearch::ready`: the state of a search between jobs: each depth up to the prefix holds the state of that part
//!   of the prefix;
//! - `IpSearch::run_job`: every feasible canonical sequence that extends the job is a leaf, and the state is ready
//!   for the next job.  When the prefix is not a node of the search, no feasible canonical sequence extends it;
//! - `run_jobs` and `run_split_search`: the jobs in turn on one search, and the whole split search on one thread.
//!   With the completion search, every feasible canonical sequence is refuted or in the hard list, as `run_search`
//!   proves without the split.
//!
//! The driver's threads, the order in which they take the jobs and the job files stay outside the proof.

use vstd::prelude::*;
use crate::ip_bits::*;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_search::*;
use crate::ip_leaf::*;
use crate::ip_seq::*;

verus! {

impl IpSearch {
    /// Depth j holds the state of the first j elements of the prefix: the rows that can still bind, the pool, and
    /// the live list of the canonicity test.
    pub open spec fn lvl_ok(&self, md: &IpModel, cn: &IpCanon, j: int) -> bool {
        &&& self.act_ok(md, j, self.prefix().subrange(0, j))
        &&& self.actw_ok(md, j)
        &&& self.rows_ok(md, j, self.prefix().subrange(0, j))
        &&& self.pool_ok(md, j, self.prefix().subrange(0, j))
        &&& cn.live_ok(md, j, self.prefix().subrange(0, j))
    }

    /// The state of a search between jobs: every depth up to the prefix (below r) holds its state.
    pub open spec fn ready(&self, md: &IpModel, cn: &IpCanon) -> bool {
        &&& self.sizes_ok(md)
        &&& cn.sizes_ok(md)
        &&& self.set.len() <= md.r
        &&& md.elems_ok(self.prefix())
        &&& cn.fm_ok(self.prefix())
        &&& forall|j: int| 0 <= j <= self.set.len() && j < md.r ==> #[trigger] self.lvl_ok(md, cn, j)
    }

    /// A new search with a new live list is ready.
    pub proof fn lemma_ready_new(&self, md: &IpModel, cn: &IpCanon)
        requires
            md.model_ok(),
            self.set.len() == 0,
            self.node_ok(md, 0),
            cn.canon_ok(md, 0, Seq::<int>::empty()),
        ensures
            self.ready(md, cn),
    {
        assert(self.prefix() =~= Seq::<int>::empty());
        assert(self.prefix().subrange(0, 0) =~= Seq::<int>::empty());
        assert(self.lvl_ok(md, cn, 0));
    }

    /// At the depth of the prefix, a ready search has the state that dfs needs.
    pub proof fn lemma_ready_node(&self, md: &IpModel, cn: &IpCanon)
        requires
            self.ready(md, cn),
            self.set.len() < md.r,
        ensures
            self.node_ok(md, self.set.len() as int),
            cn.canon_ok(md, self.set.len() as int, self.prefix()),
    {
        let d = self.set.len() as int;
        assert(self.lvl_ok(md, cn, d));
        assert(self.prefix().subrange(0, d) =~= self.prefix());
    }

    /// Depth j keeps its state when the first j elements and the tables of depth j are kept.
    pub proof fn lemma_lvl_same(s0: &IpSearch, c0: &IpCanon, s1: &IpSearch, c1: &IpCanon, md: &IpModel, j: int)
        requires
            md.model_ok(),
            0 <= j < md.r,
            j <= s0.set.len(),
            j <= s1.set.len(),
            s0.sizes_ok(md),
            s1.sizes_ok(md),
            c0.sizes_ok(md),
            c1.sizes_ok(md),
            s0.lvl_ok(md, c0, j),
            s1.set@.subrange(0, j) == s0.set@.subrange(0, j),
            s1.act_len[j] == s0.act_len[j],
            forall|i: int| j * md.rows.len() <= i < (j + 1) * md.rows.len() ==> #[trigger] s1.act[i] == s0.act[i],
            forall|i: int| j * WS <= i < (j + 1) * WS ==> #[trigger] s1.actw[i] == s0.actw[i],
            s1.actw_on[j] == s0.actw_on[j],
            s1.pool_at[j] == s0.pool_at[j],
            c1.live_len[j] == c0.live_len[j],
            forall|i: int| j * md.ng <= i < (j + 1) * md.ng ==> #[trigger] c1.live[i] == c0.live[i],
        ensures
            s1.lvl_ok(md, c1, j),
    {
        let q = s0.prefix().subrange(0, j);
        assert(s1.prefix().subrange(0, j) =~= q) by {
            assert forall|t: int| 0 <= t < j implies #[trigger] s1.prefix().subrange(0, j)[t] == q[t] by {
                assert(s1.prefix().subrange(0, j)[t] == s1.prefix()[t]);
                assert(s1.prefix()[t] == s1.set@[t] as int);
                assert(s1.set@.subrange(0, j)[t] == s1.set@[t]);
                assert(s0.set@.subrange(0, j)[t] == s0.set@[t]);
                assert(s1.set@.subrange(0, j)[t] == s0.set@.subrange(0, j)[t]);
                assert(q[t] == s0.prefix()[t]);
                assert(s0.prefix()[t] == s0.set@[t] as int);
            }
        }
        let nr = md.rows.len() as int;
        let ng = md.ng as int;
        assert forall|k: int| 0 <= k < s1.act_len[j] implies #[trigger] s1.act_entry_ok(md, j, k, q) by {
            lemma_flat(j, nr, k, md.r + 1);
            assert(s1.act_at(md, j, k) == s0.act_at(md, j, k));
            assert(s0.act_entry_ok(md, j, k, q));
        }
        if s1.actw_on[j] {
            assert forall|k: int| 0 <= k < s1.act_len[j] implies #[trigger] s1.actw_at(j, k) == win_of(
                md.nx as int,
                md.rows[s1.act_at(md, j, k).0 as int],
            ) by {
                lemma_flat(j, nr, k, md.r + 1);
                lemma_flat(j, WS as int, k, md.r + 1);
                assert(s1.act_at(md, j, k) == s0.act_at(md, j, k));
                assert(s1.actw_at(j, k) == s0.actw_at(j, k));
            }
        }
        assert forall|i: int| 0 <= i < md.rows.len() implies #[trigger] s1.in_act(md, j, i) || IpSearch::row_safe(
            md,
            q,
            s1.pool_at[j],
            i,
            md.r - j,
        ) by {
            if s0.in_act(md, j, i) {
                let k = choose|k: int| 0 <= k < s0.act_len[j] && #[trigger] s0.act_at(md, j, k).0 as int == i;
                lemma_flat(j, nr, k, md.r + 1);
                assert(s1.act_at(md, j, k) == s0.act_at(md, j, k));
            }
        }
        assert forall|k: int| 0 <= k < c1.live_len[j] implies #[trigger] c1.live_entry(md, j, k, q) by {
            lemma_flat(j, ng, k, md.r + 1);
            assert(c1.live_at(md, j, k) == c0.live_at(md, j, k));
            assert(c0.live_entry(md, j, k, q));
        }
        assert forall|g: int| 0 <= g < md.ng implies #[trigger] c1.in_live(md, j, g) || harmless(md, q, g) by {
            if c0.in_live(md, j, g) {
                let k = choose|k: int| 0 <= k < c0.live_len[j] && #[trigger] c0.live_at(md, j, k).0 as int == g;
                lemma_flat(j, ng, k, md.r + 1);
                assert(c1.live_at(md, j, k) == c0.live_at(md, j, k));
            }
        }
    }

    /// A ready search stays ready when its prefix is cut to its first l elements and the tables of the depths up to
    /// l are kept.
    pub proof fn lemma_ready_keep(s0: &IpSearch, c0: &IpCanon, s1: &IpSearch, c1: &IpCanon, md: &IpModel, l: int)
        requires
            md.model_ok(),
            s0.ready(md, c0),
            0 <= l <= s0.set.len(),
            s1.set@ == s0.set@.subrange(0, l),
            s1.sizes_ok(md),
            c1.sizes_ok(md),
            forall|j: int| 0 <= j <= l ==> #[trigger] s1.act_len[j] == s0.act_len[j],
            forall|i: int| 0 <= i < (l + 1) * md.rows.len() ==> #[trigger] s1.act[i] == s0.act[i],
            forall|i: int| 0 <= i < (l + 1) * WS ==> #[trigger] s1.actw[i] == s0.actw[i],
            forall|j: int| 0 <= j <= l ==> #[trigger] s1.actw_on[j] == s0.actw_on[j],
            forall|j: int| 0 <= j <= l ==> #[trigger] s1.pool_at[j] == s0.pool_at[j],
            forall|j: int| 0 <= j <= l ==> #[trigger] c1.live_len[j] == c0.live_len[j],
            forall|i: int| 0 <= i < (l + 1) * md.ng ==> #[trigger] c1.live[i] == c0.live[i],
            c1.fm_ok(s1.prefix()),
        ensures
            s1.ready(md, c1),
    {
        assert(s1.prefix() =~= s0.prefix().subrange(0, l));
        lemma_incr_sub(s0.prefix(), 0, l);
        assert forall|t: int| 0 <= t < s1.prefix().len() implies 0 <= #[trigger] s1.prefix()[t] < md.nx by {
            assert(s1.prefix()[t] == s0.prefix()[t]);
        }
        let nr = md.rows.len() as int;
        let ng = md.ng as int;
        assert forall|j: int| 0 <= j <= s1.set.len() && j < md.r implies #[trigger] s1.lvl_ok(md, c1, j) by {
            assert(s0.lvl_ok(md, c0, j));
            assert(s1.set@.subrange(0, j) =~= s0.set@.subrange(0, j));
            lemma_mul_le(j + 1, l + 1, nr);
            lemma_mul_le(j + 1, l + 1, ng);
            lemma_mul_le(j + 1, l + 1, WS as int);
            lemma_mul_le(j, j + 1, nr);
            lemma_mul_le(j, j + 1, ng);
            lemma_mul_le(j, j + 1, WS as int);
            IpSearch::lemma_lvl_same(s0, c0, s1, c1, md, j);
        }
    }

    /// One step of the replay (ipenum's run_job at depth d): the element u after the prefix, its tests (an element,
    /// in the pool, a first copy or the next copy of the last element, canonical), and the state of depth d + 1.  As
    /// ipenum's run_job, the step makes neither the count test nor the look-ahead.  false: no feasible canonical
    /// sequence extends the prefix and u.
    #[verifier::loop_isolation(false)]
    #[verifier::rlimit(40)]
    fn replay_step(&mut self, md: &IpModel, cn: &mut IpCanon, d: usize, u: u16) -> (ok: bool)
        requires
            md.model_ok(),
            md.group_ok(),
            old(self).ready(md, old(cn)),
            old(self).set.len() == d,
            d < md.r,
        ensures
            final(self).ready(md, final(cn)),
            final(self).leaves@ == old(self).leaves@,
            final(self).nodes == old(self).nodes,
            final(self).nleaves == old(self).nleaves,
            ok ==> final(self).set@ == old(self).set@.push(u),
            !ok ==> final(self).set@ == old(self).set@,
            !ok ==> forall|f: Seq<int>|
                #[trigger] extends(f, old(self).prefix().push(u as int)) && md.feasible(f) ==> !canonical(md, f),
    {
        let ghost p = self.prefix();
        let ghost di = d as int;
        let ghost pu = p.push(u as int);
        let ghost s0 = *self;
        let ghost c0 = *cn;
        proof {
            self.lemma_ready_node(md, cn);
            assert(self.set@.subrange(0, di) =~= self.set@);
        }
        let nx = md.nx;
        let nr = md.rows.len();
        let ux = u as usize;
        if ux >= nx {
            proof {
                assert forall|f: Seq<int>| #[trigger] extends(f, pu) && md.feasible(f) implies !canonical(md, f) by {
                    assert(f.subrange(0, di + 1)[di] == pu[di]);
                }
            }
            return false;
        }
        let pool = self.pool_at[d];
        let mut legal = i_get(&pool, ux);
        if legal && !i_get(&md.first, ux) {
            legal = d > 0 && md.next[self.set[d - 1] as usize] as usize == ux;
        }
        if !legal {
            proof {
                assert forall|f: Seq<int>| #[trigger] extends(f, pu) && md.feasible(f) implies !canonical(md, f) by {
                    assert(f.subrange(0, di + 1)[di] == pu[di]);
                    assert(f[di] == u as int);
                    assert(f.subrange(0, di) =~= p) by {
                        assert forall|t: int| 0 <= t < di implies #[trigger] f.subrange(0, di)[t] == p[t] by {
                            assert(f.subrange(0, di + 1)[t] == pu[t]);
                        }
                    }
                    assert(extends(f, p));
                    assert(ibit(self.pool_at[di], f[di]));
                    if !ibit(md.first, f[di]) {
                        assert(di >= 1 && f[di - 1] == f[di] - 1);
                        assert(f[di - 1] == p[di - 1]);
                        assert(p[di - 1] == self.set[d - 1] as int);
                        assert(md.next[f[di] - 1] as int == f[di]);
                    }
                }
            }
            return false;
        }
        // the canonicity test (ipenum's canon_child)
        proof {
            lemma_incr_push(p, u as int);
            assert(md.elems_ok(pu)) by {
                assert forall|t: int| 0 <= t < pu.len() implies 0 <= #[trigger] pu[t] < md.nx by {
                    if t < p.len() {
                        assert(pu[t] == p[t]);
                    }
                }
            }
            assert(as_ints(self.set@) == p);
        }
        let okc = cn.canon_child(md, &self.set, d, ux);
        if !okc {
            proof {
                IpSearch::lemma_ready_keep(&s0, &c0, self, cn, md, di);
            }
            return false;
        }
        let ghost cc = *cn;
        let r = md.r;
        let need2 = r - d - 1;
        let mut cu = i_zero();
        if need2 > 0 {
            let mut cand = i_zero();
            i_set(&mut cand, ux);
            proof {
                assert forall|x: int| #[trigger] ibit(cand, x) implies x < md.nx by {
                }
            }
            self.fill_forb(md, d, &cand);
            proof {
                IpSearch::lemma_same_node(&s0, self, md, di);
                lemma_flat(di, nx as int, ux as int, md.r + 1);
                assert(ibit(cand, ux as int));
            }
            let fu = self.forb[d * nx + ux];
            cu = i_and_andn(&pool, &md.above[ux], &fu);
            let cnt = i_pop(&cu);
            let ghost sl = *self;
            let dead = self.child_rows(md, d, ux, &cu, cnt, false);
            proof {
                assert(!dead);
                // the state of depth d + 1
                assert(self.act_ok(md, di + 1, pu));
                assert forall|i: int| 0 <= i < md.rows.len() implies #[trigger] self.in_act(md, di + 1, i)
                    || IpSearch::row_safe(md, pu, cu, i, md.r - (di + 1)) by {
                    if s0.in_act(md, di, i) {
                        let k = choose|k: int| 0 <= k < s0.act_len[di] && #[trigger] s0.act_at(md, di, k).0 as int == i;
                        lemma_flat(di, nr as int, k, md.r + 1);
                        assert(sl.act_at(md, di, k) == s0.act_at(md, di, k));
                    } else {
                        assert(IpSearch::row_safe(md, p, s0.pool_at[di], i, md.r - di));
                        assert forall|x: int| #[trigger] ibit(cu, x) implies ibit(s0.pool_at[di], x) && x != u as int by {
                        }
                        IpSearch::lemma_safe_step(md, p, s0.pool_at[di], i, md.r - di, u as int, cu);
                    }
                }
                assert forall|f: Seq<int>| #[trigger] extends(f, pu) && md.feasible(f) implies (forall|t: int|
                    di + 1 <= t < md.r ==> #[trigger] ibit(cu, f[t])) by {
                    assert(f.subrange(0, di + 1)[di] == pu[di]);
                    assert(f.subrange(0, di) =~= p) by {
                        assert forall|t: int| 0 <= t < di implies #[trigger] f.subrange(0, di)[t] == p[t] by {
                            assert(f.subrange(0, di + 1)[t] == pu[t]);
                        }
                    }
                    assert(extends(f, p));
                    sl.lemma_in_cu(md, di, u as int, cu, f);
                }
            }
        }
        let ghost sc = *self;
        self.set.push(u);
        self.pool_at.set(d + 1, cu);
        i_set(&mut cn.fm, ux);
        proof {
            assert(self.prefix() =~= pu);
            // fm is the new prefix as a set
            assert(!mem(p, u as int)) by {
                if mem(p, u as int) {
                    let t = choose|t: int| 0 <= t < p.len() && p[t] == u as int;
                    assert(pu[t] == p[t]);
                    assert(pu[t] < pu[p.len() as int]);
                }
            }
            assert forall|x: int| #[trigger] ibit(cn.fm, x) <==> mem(self.prefix(), x) by {
                lemma_push_mem(md, 0, p, u as int, x);
                assert(ibit(c0.fm, x) <==> mem(p, x));
            }
            assert(cn.fm_ok(self.prefix()));
            // every depth up to d + 1
            lemma_mul_le(di + 1, di + 2, nr as int);
            lemma_mul_le(di + 1, di + 2, md.ng as int);
            assert forall|j: int| 0 <= j <= self.set.len() && j < md.r implies #[trigger] self.lvl_ok(md, cn, j) by {
                if j <= di {
                    assert(s0.lvl_ok(md, &c0, j));
                    assert(self.set@.subrange(0, j) =~= s0.set@.subrange(0, j));
                    lemma_mul_le(j + 1, di + 1, nr as int);
                    lemma_mul_le(j + 1, di + 1, md.ng as int);
                    lemma_mul_le(j + 1, di + 1, WS as int);
                    lemma_mul_le(j, j + 1, nr as int);
                    lemma_mul_le(j, j + 1, md.ng as int);
                    lemma_mul_le(j, j + 1, WS as int);
                    IpSearch::lemma_lvl_same(&s0, &c0, self, cn, md, j);
                } else {
                    assert(j == di + 1);
                    assert(need2 > 0);
                    assert(self.prefix().subrange(0, j) =~= pu);
                    assert forall|k: int| 0 <= k < self.act_len[j] implies #[trigger] self.act_entry_ok(md, j, k, pu) by {
                        assert(sc.act_entry_ok(md, j, k, pu));
                    }
                    assert forall|i: int| 0 <= i < md.rows.len() implies #[trigger] self.in_act(md, j, i)
                        || IpSearch::row_safe(md, pu, self.pool_at[j], i, md.r - j) by {
                        if sc.in_act(md, j, i) {
                            let k = choose|k: int| 0 <= k < sc.act_len[j] && #[trigger] sc.act_at(md, j, k).0 as int == i;
                            assert(self.act_at(md, j, k) == sc.act_at(md, j, k));
                        }
                    }
                    assert(self.pool_ok(md, j, pu));
                    assert(sc.actw_ok(md, j));
                    assert(self.actw_ok(md, j)) by {
                        if self.actw_on[j] {
                            assert forall|k: int| 0 <= k < self.act_len[j] implies #[trigger] self.actw_at(j, k) == win_of(
                                md.nx as int,
                                md.rows[self.act_at(md, j, k).0 as int],
                            ) by {
                                assert(self.actw_at(j, k) == sc.actw_at(j, k));
                                assert(self.act_at(md, j, k) == sc.act_at(md, j, k));
                            }
                        }
                    }
                    IpCanon::lemma_same_live(&cc, cn, md, j, pu);
                }
            }
        }
        true
    }

    /// ipenum's run_job: rebuild the state of a prefix (a job), then search below it.  The depths that the prefix
    /// shares with the prefix of the previous job on this search are kept.  Returns false when the prefix is not a
    /// node of the search (longer than r, an element out of range, not in the pool, neither a first copy nor the
    /// next copy, or not canonical); then no feasible canonical sequence extends it.
    #[verifier::loop_isolation(false)]
    pub fn run_job(&mut self, md: &IpModel, cn: &mut IpCanon, lf: &mut IpLeaf, prefix: &Vec<u16>) -> (is_node: bool)
        requires
            md.model_ok(),
            md.group_ok(),
            old(self).ready(md, old(cn)),
            old(lf).inv(md),
            old(lf).split > 0 ==> prefix.len() <= old(lf).split < md.r,
            leaves_done(old(self).leaves@, old(lf)),
        ensures
            final(self).ready(md, final(cn)),
            final(self).covers(md, as_ints(prefix@)),
            old(self).leaves@.subset_of(final(self).leaves@),
            final(lf).inv(md),
            final(lf).same(old(lf)),
            final(lf).split == old(lf).split,
            leaves_done(final(self).leaves@, final(lf)),
            !is_node ==> forall|f: Seq<int>| #[trigger] extends(f, as_ints(prefix@)) && md.feasible(f) ==> !canonical(md, f),
    {
        let ghost q = as_ints(prefix@);
        proof {
            lemma_same_refl(lf);
        }
        let plen = prefix.len();
        if plen > md.r {
            return false;
        }
        // the depths shared with the previous prefix
        let mut lcp: usize = 0;
        while lcp < plen && lcp < self.set.len() && self.set[lcp] == prefix[lcp]
            invariant
                lcp <= plen,
                lcp <= self.set.len(),
                self.set@.subrange(0, lcp as int) == prefix@.subrange(0, lcp as int),
            decreases plen - lcp,
        {
            proof {
                assert(self.set@.subrange(0, lcp + 1) =~= prefix@.subrange(0, lcp + 1)) by {
                    assert forall|t: int| 0 <= t < lcp + 1 implies #[trigger] self.set@.subrange(0, lcp + 1)[t]
                        == prefix@.subrange(0, lcp + 1)[t] by {
                        if t < lcp {
                            assert(self.set@.subrange(0, lcp as int)[t] == prefix@.subrange(0, lcp as int)[t]);
                        }
                    }
                }
            }
            lcp = lcp + 1;
        }
        let ghost s0 = *self;
        let ghost c0 = *cn;
        while self.set.len() > lcp
            invariant
                lcp <= self.set.len() <= s0.set.len(),
                self.set@ == s0.set@.subrange(0, self.set.len() as int),
                self.act@ == s0.act@,
                self.act_len@ == s0.act_len@,
                self.actw@ == s0.actw@,
                self.actw_on@ == s0.actw_on@,
                self.forb@ == s0.forb@,
                self.pool_at@ == s0.pool_at@,
                self.leaves@ == s0.leaves@,
            decreases self.set.len(),
        {
            let ghost n = self.set.len() as int;
            self.set.pop();
            proof {
                assert(self.set@ =~= s0.set@.subrange(0, n - 1));
            }
        }
        // fm: the kept prefix as a set (ipenum rebuilds it)
        proof {
            assert(md.elems_ok(s0.prefix()));
            assert forall|t: int| 0 <= t < self.set.len() implies (#[trigger] self.set[t] as int) < md.nx by {
                assert(self.set[t] == s0.set[t]);
                assert(s0.prefix()[t] == s0.set[t] as int);
            }
        }
        let mut fm = i_zero();
        let mut t: usize = 0;
        while t < lcp
            invariant
                t <= lcp,
                lcp == self.set.len(),
                md.nx <= INB,
                forall|t2: int| 0 <= t2 < self.set.len() ==> (#[trigger] self.set[t2] as int) < md.nx,
                forall|x: int| #[trigger] ibit(fm, x) <==> mem(self.prefix().subrange(0, t as int), x),
            decreases lcp - t,
        {
            let ghost fm0 = fm;
            let ghost pt = self.prefix().subrange(0, t as int);
            i_set(&mut fm, self.set[t] as usize);
            proof {
                assert(self.prefix().subrange(0, t + 1) =~= pt.push(self.set[t as int] as int));
                assert forall|x: int| #[trigger] ibit(fm, x) <==> mem(self.prefix().subrange(0, t + 1), x) by {
                    lemma_push_mem(md, 0, pt, self.set[t as int] as int, x);
                }
            }
            t = t + 1;
        }
        cn.fm = fm;
        proof {
            assert(self.prefix().subrange(0, lcp as int) =~= self.prefix());
            assert(cn.fm_ok(self.prefix()));
            IpSearch::lemma_ready_keep(&s0, &c0, self, cn, md, lcp as int);
        }
        // the replay
        let mut d = lcp;
        while d < plen
            invariant
                md.model_ok(),
                md.group_ok(),
                self.ready(md, cn),
                lcp <= d <= plen,
                plen == prefix.len(),
                plen <= md.r,
                self.set@ == prefix@.subrange(0, d as int),
                self.leaves@ == old(self).leaves@,
            decreases plen - d,
        {
            let ghost sb = *self;
            let ok = self.replay_step(md, cn, d, prefix[d]);
            if !ok {
                let ghost s1 = *self;
                let ghost c1 = *cn;
                self.set.clear();
                cn.fm = i_zero();
                proof {
                    assert(self.set@ =~= s1.set@.subrange(0, 0));
                    assert(self.prefix() =~= Seq::<int>::empty());
                    assert forall|x: int| #[trigger] ibit(cn.fm, x) <==> mem(self.prefix(), x) by {
                    }
                    IpSearch::lemma_ready_keep(&s1, &c1, self, cn, md, 0);
                    assert(sb.prefix().push(prefix[d as int] as int) =~= q.subrange(0, d + 1));
                    assert forall|f: Seq<int>| #[trigger] extends(f, q) && md.feasible(f) implies !canonical(md, f) by {
                        assert(f.subrange(0, d + 1) =~= q.subrange(0, d + 1)) by {
                            assert forall|t2: int| 0 <= t2 < d + 1 implies #[trigger] f.subrange(0, d + 1)[t2]
                                == q.subrange(0, d + 1)[t2] by {
                                assert(f.subrange(0, q.len() as int)[t2] == q[t2]);
                            }
                        }
                        assert(extends(f, sb.prefix().push(prefix[d as int] as int)));
                    }
                }
                return false;
            }
            proof {
                assert(self.set@ =~= prefix@.subrange(0, d + 1));
            }
            d = d + 1;
        }
        // the search below the prefix
        proof {
            assert(self.set@ =~= prefix@);
            assert(self.prefix() == q);
            if plen < md.r {
                self.lemma_ready_node(md, cn);
            }
        }
        let ghost s2 = *self;
        let ghost c2 = *cn;
        self.dfs(md, cn, lf, plen);
        proof {
            assert(self.set@ =~= s2.set@.subrange(0, plen as int));
            assert forall|x: int| #[trigger] ibit(cn.fm, x) <==> mem(self.prefix(), x) by {
                assert(ibit(c2.fm, x) <==> mem(s2.prefix(), x));
            }
            IpSearch::lemma_ready_keep(&s2, &c2, self, cn, md, plen as int);
        }
        true
    }
}

/// ipenum's top search with --split D (0 < D < r): the nodes of depth D, in the order of the search, are the jobs,
/// and every feasible canonical sequence extends one of them.  The search counts the root of each job; ipenum's
/// count of its top search leaves them out, as each job counts its root when it runs.
pub fn run_split(md: &IpModel, lf: &mut IpLeaf) -> (s: IpSearch)
    requires
        md.model_ok(),
        md.group_ok(),
        old(lf).inv(md),
        0 < old(lf).split < md.r,
    ensures
        final(lf).inv(md),
        final(lf).same(old(lf)),
        final(lf).split == old(lf).split,
        forall|f: Seq<int>| md.feasible(f) && canonical(md, f) ==> #[trigger] final(lf).in_job(f),
        forall|f: Seq<int>|
            md.feasible(f) && canonical(md, f) ==> jobs_has(final(lf).jobs@, #[trigger] f.subrange(0, final(lf).split as int)),
{
    let mut s = IpSearch::new(md);
    let mut cn = IpCanon::new(md);
    proof {
        assert(s.prefix() =~= Seq::<int>::empty());
        lemma_done_empty(lf);
    }
    s.dfs(md, &mut cn, lf, 0);
    proof {
        reveal(leaves_done);
        reveal(IpLeaf::inv);
        assert forall|f: Seq<int>| md.feasible(f) && canonical(md, f) implies #[trigger] lf.in_job(f) by {
            assert(f.subrange(0, 0) =~= Seq::<int>::empty());
            assert(extends(f, Seq::<int>::empty()));
            assert(s.leaves@.contains(f));
        }
        assert forall|f: Seq<int>| md.feasible(f) && canonical(md, f) implies jobs_has(
            lf.jobs@,
            #[trigger] f.subrange(0, lf.split as int),
        ) by {
            assert(lf.in_job(f));
        }
    }
    s
}

/// Jobs one after another on one search, as one thread of ipenum takes them: every feasible canonical sequence that
/// extends one of them is a leaf.
#[verifier::loop_isolation(false)]
pub fn run_jobs(md: &IpModel, lf: &mut IpLeaf, jobs: &Vec<Vec<u16>>) -> (s: IpSearch)
    requires
        md.model_ok(),
        md.group_ok(),
        old(lf).inv(md),
        old(lf).split == 0,
    ensures
        final(lf).inv(md),
        final(lf).same(old(lf)),
        final(lf).split == 0,
        forall|j: int| 0 <= j < jobs.len() ==> s.covers(md, as_ints(#[trigger] jobs[j]@)),
        leaves_done(s.leaves@, final(lf)),
{
    let mut s = IpSearch::new(md);
    let mut cn = IpCanon::new(md);
    proof {
        lemma_done_empty(lf);
        s.lemma_ready_new(md, &cn);
        lemma_same_refl(lf);
    }
    let ghost lf0 = *lf;
    let n = jobs.len();
    for j in 0..n
        invariant
            md.model_ok(),
            md.group_ok(),
            n == jobs.len(),
            s.ready(md, &cn),
            lf.inv(md),
            lf.same(&lf0),
            lf.split == 0,
            leaves_done(s.leaves@, lf),
            forall|j2: int| 0 <= j2 < j ==> s.covers(md, as_ints(#[trigger] jobs[j2]@)),
    {
        let ghost sb = s;
        let ghost lfb = *lf;
        s.run_job(md, &mut cn, lf, &jobs[j]);
        proof {
            lemma_same_trans(&lf0, &lfb, lf);
            assert forall|j2: int| 0 <= j2 < j + 1 implies s.covers(md, as_ints(#[trigger] jobs[j2]@)) by {
                if j2 < j {
                    let q = as_ints(jobs[j2]@);
                    assert(sb.covers(md, q));
                    assert forall|f: Seq<int>| #[trigger] extends(f, q) && md.feasible(f) && canonical(md, f) implies s.leaves@.contains(f) by {
                        assert(sb.leaves@.contains(f));
                    }
                }
            }
        }
    }
    s
}

/// The split search on one thread: the top search with --split D, then every job in its order.  With the completion
/// search, every feasible canonical sequence is refuted or in the hard list, as `run_search` proves without the
/// split.  Returns the top search, the search of the jobs and the number of jobs.
pub fn run_split_search(md: &IpModel, elab: &Vec<u16>, vecs: &Vec<u32>, lf: &mut IpLeaf, split: usize) -> (res: (
    IpSearch,
    IpSearch,
    usize,
))
    requires
        md.model_ok(),
        md.group_ok(),
        old(lf).inv(md),
        old(lf).split == 0,
        elab.len() == md.nx,
        0 < split < md.r,
    ensures
        final(lf).inv(md),
        final(lf).same(old(lf)),
        final(lf).complete ==> forall|f: Seq<int>| md.feasible(f) && canonical(md, f) ==> #[trigger] final(lf).done(f),
{
    let mut top = IpLeaf::splitter(md, elab, vecs, split);
    let st = run_split(md, &mut top);
    let s = run_jobs(md, lf, &top.jobs);
    proof {
        reveal(leaves_done);
        if lf.complete {
            assert forall|f: Seq<int>| md.feasible(f) && canonical(md, f) implies #[trigger] lf.done(f) by {
                let pf = f.subrange(0, split as int);
                assert(jobs_has(top.jobs@, pf));
                let j = choose|j: int| 0 <= j < top.jobs@.len() && as_ints(#[trigger] top.jobs@[j]@) == pf;
                assert(s.covers(md, as_ints(top.jobs[j]@)));
                assert(extends(f, pf));
                assert(s.leaves@.contains(f));
            }
        }
    }
    (st, s, top.jobs.len())
}

} // verus!
