//! The profile search (stage S3 of PLAN_334.md): the solutions of an occupation IP, one for each orbit of the
//! group, with every bound taken from an oracle and checked.
//!
//! The search holds a prefix p of a solution and, at each node, a set q of open elements that holds the later
//! elements of every solution that extends p (`tail_in`).  It has no bound of its own.  At a node it asks the oracle
//! (`IpOracle`: not verified, no contract) for cuts, one at a time, and checks each with the lemmas of ip_cert.rs
//! before it uses it:
//! - kind 1, one row: the node has no solution (the lookahead of `lp/lineenum9vrf.cc` at a child);
//! - kind 2, one row and an element u: every solution takes an element up to u next (his lookahead cut);
//! - kind 3, a row that the prefix fills: its elements leave q;
//! - kind 4, a dual: the node has no solution (his LP bound), or the listed elements leave q (his fixing step), or
//!   every solution has a given element, so its next element is at most that one (his required label);
//! - kind 5, a dual and an element u: every solution takes an element up to u next (his skip test).
//! A cut that fails its check changes nothing (`rej` counts them).  The children of the node are the elements of q
//! below the bound that the first-copy rule allows and that the canonicity test of ip_canon.rs keeps.  A full
//! sequence is a leaf unless the oracle names a row that it violates.
//!
//! **What `dfs` proves**: every solution that extends the prefix and is canonical was given to the leaf sink
//! (`LeafSink::done`).  Nothing is assumed about the oracle: with an oracle that gives no cut, the search visits
//! every strictly increasing sequence.

use vstd::prelude::*;
use crate::ip_bits::*;
use crate::ip_seq::*;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_cert::*;
#[cfg(verus_keep_ghost)]
use crate::kterm::ccount;

verus! {

/// What the oracle fills for a cut: a dual (rows and weights), and the elements of the fixing step.  `t` is the
/// scratch of the evaluation.
pub struct CutBuf {
    pub dr: Vec<u32>,
    pub dy: Vec<u64>,
    pub fx: Vec<u16>,
    pub t: Vec<u64>,
}

/// The oracle of the search.  It is told every step of the search and may answer with cuts.  No property of its
/// answers is assumed.
pub trait IpOracle {
    /// The search goes from a prefix of length d to its child with the element u; `pool` is the set of open
    /// elements of the child.
    fn enter(&mut self, d: usize, u: usize, pool: &MSet);

    /// The search comes back from that child.
    fn leave(&mut self, d: usize, u: usize);

    /// A cut for the node of the prefix `set`, with the open elements `pool` and the next element below `hi`; `round`
    /// counts the calls at this node.  The answer: the kind (0: no cut), a row, an element; a dual in `cb`.
    fn cut(&mut self, set: &Vec<u16>, pool: &MSet, hi: usize, round: usize, cb: &mut CutBuf) -> (u8, u32, u32);

    /// A row that the full sequence `set` violates (any other number: none known).
    fn violated(&mut self, set: &Vec<u16>) -> u32;

    /// A job starts: the search below the node of the prefix `set`, with the open elements `pool`.  The oracle was
    /// told the steps to that node with `enter`.
    fn start(&mut self, set: &Vec<u16>, pool: &MSet);

    /// Asked before a child of a node of depth d, in a job that may spill: true says that the search of the job
    /// shall from now on not go into a child, and give the child back as a job of its own (when another thread has
    /// no work).
    fn spill(&mut self, d: usize) -> bool;

    /// The thread of this oracle has no job left in this round.
    fn idle(&mut self);

    /// A round of jobs starts on the thread of this oracle.
    fn begin(&mut self, round: usize);
}

/// f extends one of the jobs.
pub open spec fn in_jobs(jobs: Seq<Vec<u16>>, f: Seq<int>) -> bool {
    exists|i: int| 0 <= i < jobs.len() && #[trigger] extends(f, as_ints(jobs[i]@))
}

/// No job is longer than a solution.
pub open spec fn jobs_short(md: &IpModel, jobs: Seq<Vec<u16>>) -> bool {
    forall|i: int| 0 <= i < jobs.len() ==> (#[trigger] jobs[i]).len() <= md.r
}

/// One more job at the end of a list: the jobs of the list stay, and a short job keeps the list short.
pub proof fn lemma_jobs_push(md: &IpModel, j0: Seq<Vec<u16>>, j1: Seq<Vec<u16>>)
    requires
        j1.len() == j0.len() + 1,
        forall|i: int| 0 <= i < j0.len() ==> #[trigger] j1[i] == j0[i],
    ensures
        forall|g: Seq<int>| in_jobs(j0, g) ==> #[trigger] in_jobs(j1, g),
        jobs_short(md, j0) && j1[j0.len() as int].len() <= md.r ==> jobs_short(md, j1),
{
    assert forall|g: Seq<int>| in_jobs(j0, g) implies #[trigger] in_jobs(j1, g) by {
        let i = choose|i: int| 0 <= i < j0.len() && #[trigger] extends(g, as_ints(j0[i]@));
        assert(j1[i] == j0[i]);
        assert(extends(g, as_ints(j1[i]@)));
    }
    if jobs_short(md, j0) && j1[j0.len() as int].len() <= md.r {
        assert forall|i: int| 0 <= i < j1.len() implies (#[trigger] j1[i]).len() <= md.r by {
            if i < j0.len() {
                assert(j1[i] == j0[i]);
            }
        }
    }
}

/// A copy of a prefix.
pub fn copy_set(set: &Vec<u16>) -> (c: Vec<u16>)
    ensures
        c@ == set@,
{
    let mut c: Vec<u16> = Vec::new();
    let mut t: usize = 0;
    while t < set.len()
        invariant
            t <= set.len(),
            c@ == set@.subrange(0, t as int),
        decreases set.len() - t,
    {
        c.push(set[t]);
        proof {
            assert(c@ =~= set@.subrange(0, t + 1));
        }
        t = t + 1;
    }
    proof {
        assert(set@.subrange(0, set.len() as int) =~= set@);
    }
    c
}


/// What a sink keeps for all its life (the target and the values of a raise, the depth of a split), as plain
/// data: the search does not read it and proves that `leaf` does not change it.
pub struct SinkKey {
    pub a: Seq<u16>,
    pub b: Seq<u16>,
    pub c: Seq<u16>,
    pub d: Seq<u16>,
    pub n: Seq<int>,
}

/// Where the search stops.  The sink takes the nodes of the depth `depth` (the leaves: r; a sink that lists jobs: the
/// depth of the split).  `done(f)` says that the solution f is accounted for: after `leaf` every canonical solution
/// that extends the given node is.  What a sink does with a node (count it, write it, search its completion, keep
/// it as a job) is its own contract.  `inv` is what the sink needs between two calls.
pub trait LeafSink {
    spec fn inv(&self, md: &IpModel) -> bool;

    spec fn key(&self) -> SinkKey;

    spec fn depth(&self, md: &IpModel) -> int;

    spec fn done(&self, f: Seq<int>) -> bool;

    fn leaf(&mut self, md: &IpModel, set: &Vec<u16>)
        requires
            old(self).inv(md),
            md.model_ok(),
            set.len() == old(self).depth(md),
            set.len() <= md.r,
            md.elems_ok(as_ints(set@)),
        ensures
            final(self).inv(md),
            final(self).key() == old(self).key(),
            final(self).depth(md) == old(self).depth(md),
            forall|f: Seq<int>| #[trigger] extends(f, as_ints(set@)) && md.feasible(f) && canonical(md, f) ==> final(self).done(f),
            forall|g: Seq<int>| old(self).done(g) ==> #[trigger] final(self).done(g),
    ;
}

/// Every solution that extends p has its later elements in q.
pub open spec fn tail_in(md: &IpModel, p: Seq<int>, q: MSet) -> bool {
    forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) ==> (forall|t: int| p.len() <= t < f.len() ==> #[trigger] ibit(q, f[t]))
}

/// Every solution that extends p has its next element below hi.
pub open spec fn next_below(md: &IpModel, p: Seq<int>, hi: int) -> bool {
    forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) ==> f[p.len() as int] < hi
}

/// No solution extends p.
pub open spec fn no_ext(md: &IpModel, p: Seq<int>) -> bool {
    forall|f: Seq<int>| #[trigger] extends(f, p) ==> !md.feasible(f)
}

/// The elements of q are elements of the model after the last element of p.
pub open spec fn after(md: &IpModel, p: Seq<int>, q: MSet) -> bool {
    forall|x: int| #[trigger] ibit(q, x) ==> x < md.nx && (p.len() == 0 || p[p.len() - 1] < x)
}

/// The greatest number of cuts that the search asks for at one node.
pub const MAXROUND: usize = 4096;

/// Kind 1: does row i leave no solution at the node?
pub fn cut_row_prune(md: &IpModel, fm: &MSet, q: &MSet, i: usize, rem: u64, Ghost(p): Ghost<Seq<int>>) -> (dead: bool)
    requires
        md.model_ok(),
        pset_of(*fm, p),
        md.elems_ok(p),
        p.len() + rem == md.r,
        tail_in(md, p, *q),
    ensures
        dead ==> no_ext(md, p),
{
    if i >= md.rows.len() {
        return false;
    }
    let c = row_count(md, fm, i, Ghost(p));
    let o = out_count(md, q, i);
    let cap = md.cap[i] as u32;
    if c > cap || ((cap - c) as u64 + o as u64) < rem {
        proof {
            assert forall|f: Seq<int>| #[trigger] extends(f, p) implies !md.feasible(f) by {
                if md.feasible(f) {
                    assert forall|t: int| p.len() <= t < f.len() implies mpred(*q)(#[trigger] f[t]) by {
                        assert(ibit(*q, f[t]));
                    }
                    lemma_row_bound(md, i as int, p, f, mpred(*q));
                }
            }
        }
        return true;
    }
    false
}

/// Kind 2: does row i leave no solution whose next element is above u?
pub fn cut_row_upper(md: &IpModel, fm: &MSet, q: &MSet, i: usize, u: usize, rem: u64, Ghost(p): Ghost<Seq<int>>) -> (ok: bool)
    requires
        md.model_ok(),
        pset_of(*fm, p),
        md.elems_ok(p),
        p.len() + rem == md.r,
        rem >= 1,
        tail_in(md, p, *q),
    ensures
        ok ==> next_below(md, p, u + 1),
{
    if i >= md.rows.len() || u >= md.nx {
        return false;
    }
    let q2 = i_and(q, &md.above[u]);
    let c = row_count(md, fm, i, Ghost(p));
    let o = out_count(md, &q2, i);
    let cap = md.cap[i] as u32;
    if c <= cap && ((cap - c) as u64 + o as u64) < rem {
        proof {
            let d = p.len() as int;
            assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) implies f[d] < u + 1 by {
                if f[d] > u {
                    assert forall|t: int| d <= t < f.len() implies mpred(q2)(#[trigger] f[t]) by {
                        assert(ibit(*q, f[t]));
                        if t > d {
                            assert(f[d] < f[t]);
                        }
                        assert(0 <= f[t] < md.nx);
                        assert(ibit(md.above[u as int], f[t]));
                    }
                    lemma_row_bound(md, i as int, p, f, mpred(q2));
                }
            }
        }
        return true;
    }
    false
}

/// Kind 3: when the prefix fills row i, the elements of the row leave q.
pub fn cut_row_full(md: &IpModel, fm: &MSet, q: &mut MSet, i: usize, Ghost(p): Ghost<Seq<int>>) -> (done: bool)
    requires
        md.model_ok(),
        pset_of(*fm, p),
        md.elems_ok(p),
        tail_in(md, p, *old(q)),
    ensures
        tail_in(md, p, *final(q)),
        forall|x: int| #[trigger] ibit(*final(q), x) ==> ibit(*old(q), x),
{
    if i >= md.rows.len() {
        return false;
    }
    let c = row_count(md, fm, i, Ghost(p));
    if c >= md.cap[i] as u32 {
        let q2 = i_and_andn(q, q, &md.rows[i]);
        proof {
            assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) implies (forall|t: int|
                p.len() <= t < f.len() ==> #[trigger] ibit(q2, f[t])) by {
                assert forall|t: int| p.len() <= t < f.len() implies #[trigger] ibit(q2, f[t]) by {
                    assert(ibit(*q, f[t]));
                    lemma_row_full(md, i as int, p, f, t);
                }
            }
        }
        *q = q2;
        return true;
    }
    false
}

impl CutBuf {
    pub fn new() -> (cb: CutBuf)
        ensures
            cb.t.len() == INB,
    {
        let mut t: Vec<u64> = Vec::new();
        let mut e: usize = 0;
        while e < INB
            invariant
                e <= INB,
                t.len() == e,
            decreases INB - e,
        {
            t.push(0);
            e = e + 1;
        }
        CutBuf { dr: Vec::new(), dy: Vec::new(), fx: Vec::new(), t }
    }

    /// Kind 4: the dual of the buffer at the node.  True: the node has no solution.  Otherwise the elements of the
    /// fixing step that the dual excludes leave q (an element e leaves when the copies of its label that a solution
    /// with e must also have, the run below e, cost more than the gap), and when the dual shows that every solution has the element
    /// `req`, the bound hi of the next element falls to req + 1.  The second value: the dual gave something.
    #[verifier::loop_isolation(false)]
    pub fn cut_dual(
        &mut self,
        md: &IpModel,
        fm: &MSet,
        q: &mut MSet,
        hi: &mut usize,
        req: usize,
        rem: u64,
        has_last: bool,
        last: usize,
        Ghost(p): Ghost<Seq<int>>,
    ) -> (res: (bool, bool))
        requires
            md.model_ok(),
            has_last == (p.len() > 0),
            has_last ==> last as int == p[p.len() - 1],
            pset_of(*fm, p),
            md.elems_ok(p),
            p.len() + rem == md.r,
            1 <= rem <= 64,
            tail_in(md, p, *old(q)),
            next_below(md, p, *old(hi) as int),
            forall|x: int| #[trigger] ibit(*old(q), x) ==> x < md.nx,
            old(self).t.len() == INB,
        ensures
            final(self).t.len() == INB,
            res.0 ==> no_ext(md, p),
            tail_in(md, p, *final(q)),
            forall|x: int| #[trigger] ibit(*final(q), x) ==> ibit(*old(q), x),
            next_below(md, p, *final(hi) as int),
            *final(hi) <= *old(hi),
    {
        let ghost q0 = *q;
        let ghost dr = self.dr@;
        let ghost dy = self.dy@;
        let ghost m = dr.len() as int;
        let (st, bv, qv) = dual_eval(md, fm, q, &self.dr, &self.dy, &mut self.t, Ghost(p));
        if st == 1 {
            proof {
                let i = choose|i: int| 0 <= i < md.rows.len() && #[trigger] md.rcount(p, i) > md.cap[i] as int;
                assert forall|f: Seq<int>| #[trigger] extends(f, p) implies !md.feasible(f) by {
                    if md.feasible(f) {
                        assert forall|t: int| p.len() <= t < f.len() implies mpred(*q)(#[trigger] f[t]) by {
                            assert(ibit(*q, f[t]));
                        }
                        lemma_row_bound(md, i, p, f, mpred(*q));
                    }
                }
            }
            return (true, false);
        }
        if st != 0 || bv > 0x7fff_ffff_ffff_ffff || qv > 0x7fff_ffff_ffff_ffff {
            return (false, false);
        }
        let b = bv + qv;
        let need = rem * SC;
        let ghost gp = posf(md, dr, dy);
        if b < need {
            proof {
                assert forall|f: Seq<int>| #[trigger] extends(f, p) implies !md.feasible(f) by {
                    if md.feasible(f) {
                        assert forall|t: int| p.len() <= t < f.len() implies mpred(*q)(#[trigger] f[t]) by {
                            assert(ibit(*q, f[t]));
                        }
                        lemma_weak(md, dr, dy, p, f, mpred(*q));
                        assert((SC as int) * (f.len() - p.len()) == rem * SC) by (nonlinear_arith)
                            requires
                                f.len() - p.len() == rem,
                        ;
                    }
                }
            }
            return (true, true);
        }
        let gap = b - need;
        let mut got = false;
        // the fixing step: an element e of q with T(e) - SC above the gap is in no solution
        let nf = self.fx.len();
        let mut k: usize = 0;
        while k < nf
            invariant
                k <= nf,
                nf == self.fx.len(),
                self.t.len() == INB,
                tail_in(md, p, *q),
                forall|x: int| #[trigger] ibit(*q, x) ==> ibit(q0, x),
                qv as int >= esum(mpred(*q), gp, INB as int),
                forall|e: int| 0 <= e < INB ==> #[trigger] self.t[e] as int == tval(md, dr, dy, m, e),
            decreases nf - k,
        {
            let e = self.fx[k] as usize;
            if e < INB && i_get(q, e) {
                let te = self.t[e];
                // the cost of e and of the run of copies below it that a solution with e must have
                let ghost gn = negf(md, dr, dy);
                let mut cost: u64 = if te > SC { te - SC } else { 0 };
                let mut x: usize = e;
                let ghost mut kk: int = 0;
                proof {
                    assert(self.t[e as int] as int == tval(md, dr, dy, m, e as int));
                    assert(rsum(gn, e as int, -1) == 0);
                    assert(rsum(gn, e as int, 0) == rsum(gn, e as int, -1) + gn(e as int - 0));
                }
                let mut go = true;
                while go && cost <= gap && x >= 1 && !i_get(&md.first, x) && (!has_last || last + 1 < x)
                    invariant
                        x <= e,
                        x as int == e - kk,
                        kk >= 0,
                        self.t.len() == INB,
                        cost as int == rsum(gn, e as int, kk),
                        run_ok(md, p, e as int, kk),
                        forall|e2: int| 0 <= e2 < INB ==> #[trigger] self.t[e2] as int == tval(md, dr, dy, m, e2),
                    decreases x + (if go { 1int } else { 0int }),
                {
                    let tx = self.t[x - 1];
                    let add: u64 = if tx > SC { tx - SC } else { 0 };
                    if add > 0xffff_ffff_ffff_ffff - cost {
                        // beyond the range of the arithmetic: the run ends here
                        go = false;
                    } else {
                        proof {
                            assert(self.t[x as int - 1] as int == tval(md, dr, dy, m, x as int - 1));
                            assert(gn(x as int - 1) == negv(tval(md, dr, dy, m, x as int - 1)));
                            assert(rsum(gn, e as int, kk + 1) == rsum(gn, e as int, kk) + gn(e as int - (kk + 1)));
                            assert forall|i: int| 0 <= i < kk + 1 implies !#[trigger] ibit(md.first, e as int - i) && (p.len() == 0 || p[p.len()
                                - 1] < e as int - i - 1) by {
                                if i == kk {
                                    assert(e as int - i == x as int);
                                }
                            }
                            kk = kk + 1;
                        }
                        x = x - 1;
                        cost = cost + add;
                    }
                }
                if cost > gap {
                    let ghost q1 = *q;
                    i_unset(q, e);
                    got = true;
                    proof {
                        assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) implies (forall|t: int|
                            p.len() <= t < f.len() ==> #[trigger] ibit(*q, f[t])) by {
                            assert forall|t: int| p.len() <= t < f.len() implies #[trigger] ibit(*q, f[t]) by {
                                assert(ibit(q1, f[t]));
                                if f[t] == e as int {
                                    assert forall|t2: int| p.len() <= t2 < f.len() implies mpred(q1)(#[trigger] f[t2]) by {
                                        assert(ibit(q1, f[t2]));
                                    }
                                    lemma_cert_run(md, dr, dy, p, f, mpred(q1), t, kk);
                                    assert((SC as int) * (f.len() - p.len()) == rem * SC) by (nonlinear_arith)
                                        requires
                                            f.len() - p.len() == rem,
                                    ;
                                }
                            }
                        }
                        // the sum over q does not grow when an element leaves
                        assert forall|x: int| 0 <= x < INB implies #[trigger] mpred(*q)(x) == (mpred(q1)(x) && x != e as int) by {
                        }
                        lemma_esum_remove(mpred(q1), mpred(*q), gp, INB as int, e as int);
                        assert(gp(e as int) == posv(tval(md, dr, dy, m, e as int)));
                        assert(gp(e as int) >= 0);
                    }
                }
            }
            k = k + 1;
        }
        // the required element: a solution without req has none of the further copies of its label, and when their
        // cost is above the gap no solution lacks req: the next element is at most req
        if req < INB && req < *hi && i_get(q, req) && (!has_last || last < req) {
            let te = self.t[req];
            let ghost qp = mpred(*q);
            let mut cost: u64 = if te < SC { SC - te } else { 0 };
            let mut x: usize = req;
            let ghost mut kk: int = 0;
            proof {
                assert(self.t[req as int] as int == tval(md, dr, dy, m, req as int));
                assert(rqsum(qp, gp, req as int, -1) == 0);
                assert(rqsum(qp, gp, req as int, 0) == rqsum(qp, gp, req as int, -1) + (if qp(req as int + 0) {
                    gp(req as int + 0)
                } else {
                    0
                }));
                assert(qp(req as int) == ibit(*q, req as int));
            }
            while cost <= gap && x + 1 < INB && !i_get(&md.first, x + 1)
                invariant
                    req <= x < INB,
                    x as int == req + kk,
                    kk >= 0,
                    self.t.len() == INB,
                    cost as int == rqsum(qp, gp, req as int, kk),
                    cost <= (kk + 1) * SC,
                    forall|i: int| 1 <= i <= kk ==> !#[trigger] ibit(md.first, req as int + i),
                    forall|e2: int| 0 <= e2 < INB ==> #[trigger] self.t[e2] as int == tval(md, dr, dy, m, e2),
                decreases INB - x,
            {
                x = x + 1;
                let tx = self.t[x];
                proof {
                    assert(self.t[x as int] as int == tval(md, dr, dy, m, x as int));
                    assert(gp(x as int) == posv(tval(md, dr, dy, m, x as int)));
                    assert(qp(x as int) == ibit(*q, x as int));
                    assert(rqsum(qp, gp, req as int, kk + 1) == rqsum(qp, gp, req as int, kk) + (if qp(req as int + (kk + 1)) {
                        gp(req as int + (kk + 1))
                    } else {
                        0
                    }));
                    assert((kk + 1) * SC + SC == (kk + 2) * SC) by (nonlinear_arith);
                    assert((kk + 1) * SC <= 576 * SC) by (nonlinear_arith)
                        requires
                            kk + 1 <= 576,
                    ;
                    kk = kk + 1;
                }
                if i_get(q, x) && tx < SC {
                    cost = cost + (SC - tx);
                }
            }
            if cost > gap {
                proof {
                    let d = p.len() as int;
                    assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) implies f[d] < req + 1 by {
                        assert forall|t: int| p.len() <= t < f.len() implies qp(#[trigger] f[t]) by {
                            assert(ibit(*q, f[t]));
                        }
                        if forall|t: int| p.len() <= t < f.len() ==> #[trigger] f[t] != req as int {
                            lemma_cert_lacks_run(md, dr, dy, p, f, qp, req as int, kk);
                            assert((SC as int) * (f.len() - p.len()) == rem * SC) by (nonlinear_arith)
                                requires
                                    f.len() - p.len() == rem,
                            ;
                        } else {
                            let t = choose|t: int| p.len() <= t < f.len() && #[trigger] f[t] == req as int;
                            if t > d {
                                assert(f[d] < f[t]);
                            }
                        }
                    }
                }
                *hi = req + 1;
                got = true;
            }
        }
        (false, got)
    }

    /// Kind 5: does the dual of the buffer leave no solution whose next element is above u?  The first value: the
    /// node has no solution at all (a row of the dual is over its capacity).
    pub fn cut_dual_upper(&mut self, md: &IpModel, fm: &MSet, q: &MSet, u: usize, rem: u64, Ghost(p): Ghost<Seq<int>>) -> (res: (bool, bool))
        requires
            md.model_ok(),
            pset_of(*fm, p),
            md.elems_ok(p),
            p.len() + rem == md.r,
            1 <= rem <= 64,
            tail_in(md, p, *q),
            forall|x: int| #[trigger] ibit(*q, x) ==> x < md.nx,
            old(self).t.len() == INB,
        ensures
            final(self).t.len() == INB,
            res.0 ==> no_ext(md, p),
            res.1 ==> next_below(md, p, u + 1),
    {
        if u >= md.nx {
            return (false, false);
        }
        let ghost dr = self.dr@;
        let ghost dy = self.dy@;
        let q2 = i_and(q, &md.above[u]);
        let (st, bv, qv) = dual_eval(md, fm, &q2, &self.dr, &self.dy, &mut self.t, Ghost(p));
        if st == 1 {
            proof {
                let i = choose|i: int| 0 <= i < md.rows.len() && #[trigger] md.rcount(p, i) > md.cap[i] as int;
                assert forall|f: Seq<int>| #[trigger] extends(f, p) implies !md.feasible(f) by {
                    if md.feasible(f) {
                        assert forall|t: int| p.len() <= t < f.len() implies mpred(*q)(#[trigger] f[t]) by {
                            assert(ibit(*q, f[t]));
                        }
                        lemma_row_bound(md, i, p, f, mpred(*q));
                    }
                }
            }
            return (true, false);
        }
        if st != 0 || bv > 0x7fff_ffff_ffff_ffff || qv > 0x7fff_ffff_ffff_ffff {
            return (false, false);
        }
        if bv + qv < rem * SC {
            proof {
                let d = p.len() as int;
                assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) implies f[d] < u + 1 by {
                    if f[d] > u {
                        assert forall|t: int| d <= t < f.len() implies mpred(q2)(#[trigger] f[t]) by {
                            assert(ibit(*q, f[t]));
                            if t > d {
                                assert(f[d] < f[t]);
                            }
                            assert(0 <= f[t] < md.nx);
                            assert(ibit(md.above[u as int], f[t]));
                        }
                        lemma_weak(md, dr, dy, p, f, mpred(q2));
                        assert((SC as int) * (f.len() - p.len()) == rem * SC) by (nonlinear_arith)
                            requires
                                f.len() - p.len() == rem,
                        ;
                    }
                }
            }
            return (false, true);
        }
        (false, false)
    }
}

/// The search.
pub struct IpDfs {
    /// The prefix: a strictly increasing sequence of elements.
    pub set: Vec<u16>,
    /// The depth of the nodes that go to the sink.
    pub stop: usize,
    /// The spill: with `allow_spill` the oracle may ask for it at a node; from then on (`spill`) the search of the
    /// job gives every child that it would go into to `spilled`, as a job of its own.
    pub allow_spill: bool,
    pub spill: bool,
    pub spilled: Vec<Vec<u16>>,
    pub cb: CutBuf,
    /// Nodes, leaves given to the sink, full sequences dropped for a violated row, cuts used and cuts that failed
    /// their check.
    pub nodes: u64,
    pub nleaves: u64,
    pub ndrop: u64,
    pub used: u64,
    pub rej: u64,
}

impl IpDfs {
    pub open spec fn prefix(&self) -> Seq<int> {
        as_ints(self.set@)
    }

    pub fn new(stop: usize) -> (s: IpDfs)
        ensures
            s.set.len() == 0,
            s.stop == stop,
            !s.allow_spill,
            !s.spill,
            s.spilled.len() == 0,
            s.cb.t.len() == INB,
    {
        IpDfs {
            set: Vec::new(),
            stop,
            allow_spill: false,
            spill: false,
            spilled: Vec::new(),
            cb: CutBuf::new(),
            nodes: 0,
            nleaves: 0,
            ndrop: 0,
            used: 0,
            rej: 0,
        }
    }

    /// What the search does not do when it may not spill.
    pub open spec fn no_spill(&self, o: &IpDfs) -> bool {
        !o.spill && !o.allow_spill ==> !self.spill && self.spilled@ == o.spilled@
    }

    /// The cuts of a node: the oracle is asked until it has no cut left.  True: the node has no solution.  Otherwise
    /// q and hi are the open elements and the bound of the next element after the cuts.
    #[verifier::loop_isolation(false)]
    pub fn cuts<O: IpOracle>(&mut self, md: &IpModel, fm: &MSet, orc: &mut O, q: &mut MSet, hi: &mut usize, Ghost(p): Ghost<Seq<int>>) -> (dead: bool)
        requires
            md.model_ok(),
            pset_of(*fm, p),
            md.elems_ok(p),
            p == old(self).prefix(),
            p.len() < md.r,
            tail_in(md, p, *old(q)),
            next_below(md, p, *old(hi) as int),
            forall|x: int| #[trigger] ibit(*old(q), x) ==> x < md.nx,
            old(self).cb.t.len() == INB,
        ensures
            final(self).set@ == old(self).set@,
            final(self).stop == old(self).stop,
            final(self).allow_spill == old(self).allow_spill,
            final(self).spill == old(self).spill,
            final(self).spilled@ == old(self).spilled@,
            final(self).cb.t.len() == INB,
            dead ==> no_ext(md, p),
            tail_in(md, p, *final(q)),
            forall|x: int| #[trigger] ibit(*final(q), x) ==> ibit(*old(q), x),
            next_below(md, p, *final(hi) as int),
            *final(hi) <= *old(hi),
    {
        let ghost q0 = *q;
        let rem = (md.r - self.set.len()) as u64;
        let mut round: usize = 0;
        while round < MAXROUND
            invariant
                self.set@ == old(self).set@,
                self.stop == old(self).stop,
                self.allow_spill == old(self).allow_spill,
                self.spill == old(self).spill,
                self.spilled@ == old(self).spilled@,
                self.cb.t.len() == INB,
                tail_in(md, p, *q),
                forall|x: int| #[trigger] ibit(*q, x) ==> ibit(q0, x),
                next_below(md, p, *hi as int),
                *hi <= *old(hi),
            decreases MAXROUND - round,
        {
            let (kind, row, el) = orc.cut(&self.set, q, *hi, round, &mut self.cb);
            round = round + 1;
            let i = row as usize;
            let u = el as usize;
            if self.cb.t.len() != INB {
                // an oracle that spoils the scratch: stop asking it
                self.cb = CutBuf::new();
                break;
            }
            if kind == 1 {
                if cut_row_prune(md, fm, q, i, rem, Ghost(p)) {
                    self.used = self.used.wrapping_add(1);
                    return true;
                }
                self.rej = self.rej.wrapping_add(1);
            } else if kind == 2 {
                if u < *hi && cut_row_upper(md, fm, q, i, u, rem, Ghost(p)) {
                    *hi = u + 1;
                    self.used = self.used.wrapping_add(1);
                } else {
                    self.rej = self.rej.wrapping_add(1);
                }
            } else if kind == 3 {
                if cut_row_full(md, fm, q, i, Ghost(p)) {
                    self.used = self.used.wrapping_add(1);
                } else {
                    self.rej = self.rej.wrapping_add(1);
                }
            } else if kind == 4 {
                let d = self.set.len();
                let has_last = d > 0;
                let last = if d > 0 { self.set[d - 1] as usize } else { 0 };
                proof {
                    if d > 0 {
                        assert(p[p.len() - 1] == self.set@[d - 1] as int);
                    }
                }
                let (dd, got) = self.cb.cut_dual(md, fm, q, hi, u, rem, has_last, last, Ghost(p));
                if dd {
                    self.used = self.used.wrapping_add(1);
                    return true;
                }
                if got {
                    self.used = self.used.wrapping_add(1);
                } else {
                    self.rej = self.rej.wrapping_add(1);
                }
            } else if kind == 5 {
                let (dd, ok) = self.cb.cut_dual_upper(md, fm, q, u, rem, Ghost(p));
                if dd {
                    self.used = self.used.wrapping_add(1);
                    return true;
                }
                if ok && u < *hi {
                    *hi = u + 1;
                    self.used = self.used.wrapping_add(1);
                } else {
                    self.rej = self.rej.wrapping_add(1);
                }
            } else {
                break;
            }
        }
        false
    }

    /// **The search below the prefix.**  Every solution that extends the prefix and is canonical is accounted for by
    /// the sink, which takes the nodes of the depth `stop`, or extends a job of `spilled`.
    #[verifier::loop_isolation(false)]
    pub fn dfs<O: IpOracle, L: LeafSink>(&mut self, md: &IpModel, cn: &mut IpCanon, orc: &mut O, lf: &mut L, pool: &MSet)
        requires
            md.model_ok(),
            md.group_ok(),
            old(self).set.len() <= old(self).stop <= md.r,
            old(self).stop == old(lf).depth(md),
            old(self).cb.t.len() == INB,
            md.elems_ok(old(self).prefix()),
            old(cn).sizes_ok(md),
            old(cn).fm_ok(old(self).prefix()),
            old(self).set.len() < md.r ==> old(cn).canon_ok(md, old(self).set.len() as int, old(self).prefix()),
            tail_in(md, old(self).prefix(), *pool),
            after(md, old(self).prefix(), *pool),
            old(lf).inv(md),
            jobs_short(md, old(self).spilled@),
        ensures
            final(self).set@ == old(self).set@,
            final(self).stop == old(self).stop,
            final(self).allow_spill == old(self).allow_spill,
            final(self).no_spill(old(self)),
            jobs_short(md, final(self).spilled@),
            forall|g: Seq<int>| in_jobs(old(self).spilled@, g) ==> #[trigger] in_jobs(final(self).spilled@, g),
            final(self).cb.t.len() == INB,
            final(lf).inv(md),
            final(lf).key() == old(lf).key(),
            final(lf).depth(md) == old(lf).depth(md),
            final(cn).sizes_ok(md),
            forall|i: int| 0 <= i < (old(self).set.len() + 1) * md.ng ==> #[trigger] final(cn).live[i] == old(cn).live[i],
            forall|j: int| 0 <= j <= old(self).set.len() ==> #[trigger] final(cn).live_len[j] == old(cn).live_len[j],
            forall|x: int| #[trigger] ibit(final(cn).fm, x) <==> ibit(old(cn).fm, x),
            forall|f: Seq<int>| #[trigger] extends(f, old(self).prefix()) && md.feasible(f) && canonical(md, f) ==> final(lf).done(f) || in_jobs(
                final(self).spilled@,
                f,
            ),
            forall|g: Seq<int>| old(lf).done(g) ==> #[trigger] final(lf).done(g),
        decreases old(self).stop - old(self).set.len(),
    {
        let d = self.set.len();
        let r = md.r;
        let stop = self.stop;
        let nx = md.nx;
        let ng = md.ng;
        let ghost p = self.prefix();
        let ghost di = d as int;
        let ghost cs0 = *cn;
        let ghost lf0 = *lf;
        self.nodes = self.nodes.wrapping_add(1);
        if d == stop {
            // a node for the sink; a full sequence is a leaf, unless the oracle names a row that it violates
            let i = if d == r {
                orc.violated(&self.set) as usize
            } else {
                usize::MAX
            };
            if i < md.rows.len() {
                let c = row_count(md, &cn.fm, i, Ghost(p));
                if c > md.cap[i] as u32 {
                    self.ndrop = self.ndrop.wrapping_add(1);
                    proof {
                        assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) implies lf.done(f) by {
                            assert(f =~= f.subrange(0, p.len() as int));
                            assert(md.rcount(f, i as int) <= md.cap[i as int] as nat);
                        }
                    }
                    return;
                }
            }
            self.nleaves = self.nleaves.wrapping_add(1);
            lf.leaf(md, &self.set);
            return;
        }
        let mut q: MSet = *pool;
        let mut hi: usize = nx;
        proof {
            assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) implies f[di] < nx by {
                assert(0 <= f[di] < md.nx);
            }
        }
        let dead = self.cuts(md, &cn.fm, orc, &mut q, &mut hi, Ghost(p));
        if dead {
            return;
        }
        // the children: the elements of q below hi that the first-copy rule allows, in increasing order
        let mut u: usize = i_next(&q, 0);
        proof {
            assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] < u implies lf.done(f) by {
                assert(ibit(q, f[di]));
            }
            lemma_mul_le(di + 1, md.r + 1, ng as int);
        }
        while u < hi
            invariant
                u <= INB,
                hi <= nx,
                self.set@ == old(self).set@,
                self.allow_spill == old(self).allow_spill,
                !old(self).spill && !old(self).allow_spill ==> !self.spill && self.spilled@ == old(self).spilled@,
                jobs_short(md, self.spilled@),
                forall|g: Seq<int>| in_jobs(old(self).spilled@, g) ==> #[trigger] in_jobs(self.spilled@, g),
                self.stop == stop,
                lf.depth(md) == stop,
                lf.key() == lf0.key(),
                self.cb.t.len() == INB,
                tail_in(md, p, q),
                forall|x: int| #[trigger] ibit(q, x) ==> ibit(*pool, x),
                next_below(md, p, hi as int),
                u < INB ==> ibit(q, u as int),
                cn.sizes_ok(md),
                cn.canon_ok(md, di, p),
                cn.fm_ok(p),
                forall|i: int| 0 <= i < (d + 1) * md.ng ==> #[trigger] cn.live[i] == cs0.live[i],
                forall|j: int| 0 <= j <= d ==> #[trigger] cn.live_len[j] == cs0.live_len[j],
                forall|x: int| #[trigger] ibit(cn.fm, x) <==> ibit(cs0.fm, x),
                forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] < u ==> lf.done(f) || in_jobs(
                    self.spilled@,
                    f,
                ),
                forall|g: Seq<int>| lf0.done(g) ==> #[trigger] lf.done(g),
                lf.inv(md),
            decreases INB - u,
        {
            let ghost lfa = *lf;
            let ghost ca = *cn;
            let ghost spa = self.spilled@;
            proof {
                assert(ibit(*pool, u as int));
                assert(u < md.nx);
            }
            // the oracle may ask for the spill: from here on the children of the job go back as jobs
            if self.allow_spill && !self.spill {
                if orc.spill(d) {
                    self.spill = true;
                }
            }
            let follows = d > 0 && self.set[d - 1] as usize + 1 == u;
            if (i_get(&md.first, u) || follows) && self.spill {
                // the spill: the child goes back as a job
                let mut c = copy_set(&self.set);
                c.push(u as u16);
                self.spilled.push(c);
                proof {
                    let n = spa.len() as int;
                    assert(self.spilled@[n]@ =~= self.set@.push(u as u16));
                    assert(as_ints(self.spilled@[n]@) =~= p.push(u as int));
                    lemma_jobs_push(md, spa, self.spilled@);
                    assert forall|f: Seq<int>|
                        #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] == u as int implies in_jobs(self.spilled@, f) by {
                        assert(f.subrange(0, di + 1) =~= p.push(u as int));
                        assert(extends(f, as_ints(self.spilled@[n]@)));
                    }
                }
            } else if i_get(&md.first, u) || follows {
                proof {
                    // p + u is a strictly increasing sequence of elements
                    if d > 0 {
                        assert(p[di - 1] < u as int);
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
                let okc = cn.canon_child(md, &self.set, d, u);
                if okc {
                    let cu = i_and(&q, &md.above[u]);
                    let ghost cc = *cn;
                    self.set.push(u as u16);
                    i_set(&mut cn.fm, u);
                    orc.enter(d, u, &cu);
                    proof {
                        let pu = p.push(u as int);
                        assert(self.prefix() =~= pu);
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
                        if d + 1 < r {
                            IpCanon::lemma_same_live(&cc, cn, md, di + 1, pu);
                        }
                        // the open elements of the child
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
                                assert(ibit(q, f[t]));
                                assert(f[di] < f[t]);
                                assert(0 <= f[t] < md.nx);
                                assert(ibit(md.above[u as int], f[t]));
                            }
                        }
                    }
                    let ghost cb0 = *cn;
                    self.dfs(md, cn, orc, lf, &cu);
                    orc.leave(d, u);
                    self.set.pop();
                    i_unset(&mut cn.fm, u);
                    proof {
                        lemma_mul_le(di + 1, di + 2, ng as int);
                        assert(self.set@ =~= old(self).set@);
                        assert(!ibit(ca.fm, u as int)) by {
                            assert(ibit(ca.fm, u as int) <==> mem(p, u as int));
                            if mem(p, u as int) {
                                let t = choose|t: int| 0 <= t < p.len() && p[t] == u as int;
                                assert(p.push(u as int)[t] == p[t]);
                                assert(p.push(u as int)[t] < p.push(u as int)[p.len() as int]);
                            }
                        }
                        assert forall|x: int| #[trigger] ibit(cn.fm, x) <==> ibit(ca.fm, x) by {
                            assert(ibit(cb0.fm, x) <==> (ibit(ca.fm, x) || x == u as int));
                        }
                        IpCanon::lemma_same_canon(&ca, cn, md, di, p);
                        // the solutions that take u
                        assert forall|f: Seq<int>|
                            #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] == u as int implies lf.done(f) || in_jobs(
                            self.spilled@,
                            f,
                        ) by {
                            assert(f.subrange(0, di + 1) =~= p.push(u as int));
                            assert(extends(f, p.push(u as int)));
                        }
                    }
                    // The oracle again, at this node: what ended the child may bound the later children (the skip
                    // test of ../lp/lineenum9vrf.cc: the dual that ended a child, tried for the elements above it).
                    // Every answer is checked as at the entry of the node.
                    let dead2 = self.cuts(md, &cn.fm, orc, &mut q, &mut hi, Ghost(p));
                    if dead2 {
                        // no solution extends the prefix: no child is left
                        hi = 0;
                    }
                } else {
                    proof {
                        lemma_mul_le(di + 1, di + 2, ng as int);
                        IpCanon::lemma_same_canon(&ca, cn, md, di, p);
                        assert forall|f: Seq<int>|
                            #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] == u as int implies lf.done(f) by {
                            assert(f.subrange(0, di + 1) =~= p.push(u as int));
                            assert(extends(f, p.push(u as int)));
                        }
                    }
                }
            } else {
                proof {
                    // the first-copy rule: u is not a first copy and does not follow the last element of the prefix
                    assert forall|f: Seq<int>|
                        #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] == u as int implies lf.done(f) by {
                        assert(ibit(md.first, f[di]) || (di >= 1 && f[di - 1] == f[di] - 1));
                        if di >= 1 {
                            assert(f.subrange(0, di)[di - 1] == f[di - 1]);
                            assert(p[di - 1] == self.set@[di - 1] as int);
                        }
                    }
                }
            }
            let u0 = u;
            u = i_next(&q, u + 1);
            proof {
                assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] < u implies lf.done(f) || in_jobs(
                    self.spilled@,
                    f,
                ) by {
                    assert(ibit(q, f[di]));
                    if f[di] < u0 {
                        assert(lfa.done(f) || in_jobs(spa, f));
                    }
                }
            }
        }
        proof {
            assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) implies lf.done(f) || in_jobs(self.spilled@, f) by {
                assert(f[di] < hi);
            }
        }
    }
}

/// A writer of leaves outside the proof (no contract).
pub trait LeafOut {
    fn out(&mut self, set: &Vec<u16>);
}

/// A sink that counts the leaves and gives each to a writer.  It is the sink of the gates of the search alone; the
/// sink of a raise gives each leaf to the completion search.
pub struct OutSink<W: LeafOut> {
    pub w: W,
    pub n: u64,
    pub seen: Ghost<ISet<Seq<int>>>,
}

impl<W: LeafOut> LeafSink for OutSink<W> {
    open spec fn inv(&self, md: &IpModel) -> bool {
        true
    }

    open spec fn key(&self) -> SinkKey {
        SinkKey { a: Seq::empty(), b: Seq::empty(), c: Seq::empty(), d: Seq::empty(), n: Seq::empty() }
    }

    open spec fn depth(&self, md: &IpModel) -> int {
        md.r as int
    }

    open spec fn done(&self, f: Seq<int>) -> bool {
        self.seen@.contains(f)
    }

    fn leaf(&mut self, md: &IpModel, set: &Vec<u16>) {
        self.n = self.n.wrapping_add(1);
        self.w.out(set);
        self.seen = Ghost(self.seen@.insert(as_ints(set@)));
        proof {
            assert forall|f: Seq<int>| #[trigger] extends(f, as_ints(set@)) && md.feasible(f) implies self.done(f) by {
                assert(f =~= f.subrange(0, set.len() as int));
            }
        }
    }
}

} // verus!
