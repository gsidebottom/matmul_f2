//! ipenum's search without the group (stage 2 of PLAN_ipenum.md): `Search::dfs` of ../classes/ipenum.rs with its
//! candidates, `forb`, the pool, the count test, the rows that can still bind and the look-ahead.  The canonicity
//! test comes in stage 3; `--dual` is left out (the route never used it).
//!
//! `dfs` is proved complete: every solution (`IpModel::feasible`) that extends the prefix is recorded as a leaf.
//! The tables by depth are flat, as the kernel's: the rows of depth d at `act[d * nrows + k]`, what taking
//! candidate u forbids at `forb[d * nx + u]`.

use vstd::prelude::*;
use vstd::iset::*;
#[cfg(verus_keep_ghost)]
use crate::bits::{wbit, passed, lemma_passed_step, lemma_split64, lemma_wbit_and};
use crate::ip_bits::*;
use crate::ip_spec::*;
use crate::ip_seq::*;
use crate::ip_canon::*;
use crate::ip_leaf::IpLeaf;
#[cfg(verus_keep_ghost)]
use crate::ip_leaf::{leaves_done, lemma_done_mono, lemma_done_insert, lemma_done_job, ext, lemma_same_refl, lemma_same_trans};
#[cfg(verus_keep_ghost)]
use crate::kterm::ccount;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::u64_trailing_zeros;

verus! {

pub open spec fn imin(a: int, b: int) -> int {
    if a <= b {
        a
    } else {
        b
    }
}

/// Index arithmetic of the tables by depth.
pub proof fn lemma_flat(d: int, n: int, k: int, m: int)
    requires
        0 <= d < m,
        0 <= k < n,
    ensures
        0 <= d * n + k < m * n,
        d * n <= d * n + k < (d + 1) * n,
        (d + 1) * n <= m * n,
        0 <= d * n,
{
    assert(0 <= d * n + k < m * n && d * n <= d * n + k < (d + 1) * n && (d + 1) * n <= m * n && 0 <= d * n)
        by (nonlinear_arith)
        requires
            0 <= d < m,
            0 <= k < n,
    ;
}

/// d n <= m n for d <= m.
pub proof fn lemma_mul_le(d: int, m: int, n: int)
    requires
        0 <= d <= m,
        0 <= n,
    ensures
        d * n <= m * n,
        0 <= d * n,
{
    assert(d * n <= m * n && 0 <= d * n) by (nonlinear_arith)
        requires
            0 <= d <= m,
            0 <= n,
    ;
}

/// At the start of word w the elements of m that are passed are those of earlier words; at its end, those up to w.
pub proof fn lemma_passed_word256(m: MSet, w: int, v: int)
    requires
        0 <= w < IW,
        ibit(m, v),
    ensures
        passed(v, w, m[w]) == (v / 64 < w),
        passed(v, w, 0u64) == (v / 64 < w + 1),
{
    assert(wbit(0u64, v % 64) == false) by {
        let s = (v % 64) as u64;
        assert((0u64 >> s) & 1u64 == 0u64) by (bit_vector);
    }
}

/// The search (ipenum's Search without the group, the kernel and the statistics).
pub struct IpSearch {
    /// The prefix: a strictly increasing sequence of elements.
    pub set: Vec<u16>,
    /// The rows of depth d that can still bind, with what is left of their capacity: entry k at d * nrows + k.
    pub act: Vec<(u32, u8)>,
    pub act_len: Vec<usize>,
    /// What taking candidate u at depth d forbids: at d * nx + u.
    pub forb: Vec<MSet>,
    /// The pool of depth d.
    pub pool_at: Vec<MSet>,
    pub nodes: u64,
    pub nleaves: u64,
    /// The leaves reached (with a split, also every sequence that extends a job).
    pub leaves: Ghost<ISet<Seq<int>>>,
}

impl IpSearch {
    pub open spec fn prefix(&self) -> Seq<int> {
        as_ints(self.set@)
    }

    pub open spec fn sizes_ok(&self, md: &IpModel) -> bool {
        &&& self.act.len() == (md.r + 1) * md.rows.len()
        &&& self.act_len.len() == md.r + 1
        &&& self.forb.len() == (md.r + 1) * md.nx
        &&& self.pool_at.len() == md.r + 2
    }

    pub open spec fn act_at(&self, md: &IpModel, d: int, k: int) -> (u32, u8) {
        self.act[d * md.rows.len() + k]
    }

    pub open spec fn forb_at(&self, md: &IpModel, d: int, u: int) -> MSet {
        self.forb[d * md.nx + u]
    }

    /// Entry k of the rows of depth d, after the prefix p: a row with what is left of its capacity, at least 1.
    pub open spec fn act_entry_ok(&self, md: &IpModel, d: int, k: int, p: Seq<int>) -> bool {
        let e = self.act_at(md, d, k);
        &&& (e.0 as int) < md.rows.len()
        &&& e.1 >= 1
        &&& e.1 as int + md.rcount(p, e.0 as int) == md.cap[e.0 as int] as int
    }

    pub open spec fn act_ok(&self, md: &IpModel, d: int, p: Seq<int>) -> bool {
        &&& self.act_len[d] <= md.rows.len()
        &&& forall|k: int| 0 <= k < self.act_len[d] ==> #[trigger] self.act_entry_ok(md, d, k, p)
    }

    /// Row i is among the rows of depth d.
    pub open spec fn in_act(&self, md: &IpModel, d: int, i: int) -> bool {
        exists|k: int| 0 <= k < self.act_len[d] && #[trigger] self.act_at(md, d, k).0 as int == i
    }

    /// No completion from the pool can break row i: what is left of its capacity covers the elements of the pool in
    /// it, or the elements still needed.
    pub open spec fn row_safe(md: &IpModel, p: Seq<int>, pool: MSet, i: int, need: int) -> bool {
        md.rcount(p, i) + imin(need, ccount(andp(mpred(pool), md.rowp(i)), INB as int) as int) <= md.cap[i] as int
    }

    pub open spec fn rows_ok(&self, md: &IpModel, d: int, p: Seq<int>) -> bool {
        forall|i: int|
            0 <= i < md.rows.len() ==> #[trigger] self.in_act(md, d, i) || Self::row_safe(md, p, self.pool_at[d], i, md.r - d)
    }

    /// The pool of depth d: after the last element of p, and holding the later elements of every solution that
    /// extends p.
    pub open spec fn pool_ok(&self, md: &IpModel, d: int, p: Seq<int>) -> bool {
        &&& forall|x: int| #[trigger] ibit(self.pool_at[d], x) ==> x < md.nx && (d == 0 || p[d - 1] < x)
        &&& forall|f: Seq<int>|
            #[trigger] extends(f, p) && md.feasible(f) ==> (forall|t: int| d <= t < md.r ==> #[trigger] ibit(self.pool_at[d], f[t]))
    }

    /// The state of a node of depth d < r.
    pub open spec fn node_ok(&self, md: &IpModel, d: int) -> bool {
        let p = self.prefix();
        &&& self.sizes_ok(md)
        &&& p.len() == d
        &&& 0 <= d < md.r
        &&& md.elems_ok(p)
        &&& self.act_ok(md, d, p)
        &&& self.rows_ok(md, d, p)
        &&& self.pool_ok(md, d, p)
    }

    /// Every solution that extends p is a leaf.
    pub open spec fn covers(&self, md: &IpModel, p: Seq<int>) -> bool {
        forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) ==> self.leaves@.contains(f)
    }

    /// The tables of the depths up to d (forb: below d) are unchanged.
    pub open spec fn frame(&self, o: &IpSearch, md: &IpModel, d: int) -> bool {
        &&& forall|j: int| 0 <= j <= d ==> #[trigger] self.act_len[j] == o.act_len[j]
        &&& forall|i: int| 0 <= i < (d + 1) * md.rows.len() ==> #[trigger] self.act[i] == o.act[i]
        &&& forall|j: int| 0 <= j <= d ==> #[trigger] self.pool_at[j] == o.pool_at[j]
        &&& forall|i: int| 0 <= i < d * md.nx ==> #[trigger] self.forb[i] == o.forb[i]
    }

    /// Entry k of the rows of depth d has one place left and holds u and x.
    pub open spec fn forb_reason(&self, md: &IpModel, d: int, k: int, u: int, x: int) -> bool {
        let e = self.act_at(md, d, k);
        &&& e.1 == 1
        &&& ibit(md.rows[e.0 as int], u)
        &&& ibit(md.rows[e.0 as int], x)
    }

    /// forb[d][u] holds exactly the elements of the rows of depth d with one place left that hold u.
    pub open spec fn forb_ok(&self, md: &IpModel, d: int, u: int) -> bool {
        &&& forall|x: int|
            #[trigger] ibit(self.forb_at(md, d, u), x) ==> exists|k: int| 0 <= k < self.act_len[d] && #[trigger] self.forb_reason(md, d, k, u, x)
        &&& forall|k: int, x: int|
            0 <= k < self.act_len[d] && #[trigger] self.forb_reason(md, d, k, u, x) ==> ibit(self.forb_at(md, d, u), x)
    }

    // ------------------------------------------------------------ the candidates

    /// What can be taken now: a first copy from the pool, or the next copy of the element taken last.
    fn candidates(&self, md: &IpModel, d: usize) -> (cand: MSet)
        requires
            md.model_ok(),
            self.node_ok(md, d as int),
        ensures
            forall|x: int| #[trigger] ibit(cand, x) <==> (ibit(self.pool_at[d as int], x) && (ibit(md.first, x) || (d > 0
                && md.next[self.set[d - 1] as int] != NONE && x == md.next[self.set[d - 1] as int] as int))),
    {
        let pool = self.pool_at[d];
        let mut cand = i_and(&pool, &md.first);
        if d > 0 {
            let last = self.set[d - 1];
            proof {
                assert(self.prefix()[d - 1] == last as int);
            }
            let nxt = md.next[last as usize];
            if nxt != NONE {
                if i_get(&pool, nxt as usize) {
                    i_set(&mut cand, nxt as usize);
                }
            }
        }
        cand
    }

    // ------------------------------------------------------------ forb

    /// forb[d][u] for every candidate u: the union of the rows of depth d with one place left that hold u.
    #[verifier::loop_isolation(false)]
    pub(crate) fn fill_forb(&mut self, md: &IpModel, d: usize, cand: &MSet)
        requires
            md.model_ok(),
            old(self).node_ok(md, d as int),
            forall|x: int| #[trigger] ibit(*cand, x) ==> x < md.nx,
        ensures
            final(self).sizes_ok(md),
            final(self).set@ == old(self).set@,
            final(self).act@ == old(self).act@,
            final(self).act_len@ == old(self).act_len@,
            final(self).pool_at@ == old(self).pool_at@,
            final(self).leaves@ == old(self).leaves@,
            final(self).nodes == old(self).nodes,
            final(self).nleaves == old(self).nleaves,
            forall|i: int|
                0 <= i < final(self).forb.len() && !(d * md.nx <= i < (d + 1) * md.nx) ==> #[trigger] final(self).forb[i]
                    == old(self).forb[i],
            forall|u: int| #[trigger] ibit(*cand, u) ==> final(self).forb_ok(md, d as int, u),
    {
        let nx = md.nx;
        let nr = md.rows.len();
        let ghost s0 = *self;
        let ghost di = d as int;
        // clear the entries of the candidates
        for w in 0..IW
            invariant
                md.model_ok(),
                self.sizes_ok(md),
                nx == md.nx,
                nr == md.rows.len(),
                d < md.r,
                self.set@ == s0.set@,
                self.act@ == s0.act@,
                self.act_len@ == s0.act_len@,
                self.pool_at@ == s0.pool_at@,
                self.leaves@ == s0.leaves@,
                self.nodes == s0.nodes,
                self.nleaves == s0.nleaves,
                forall|x: int| #[trigger] ibit(*cand, x) ==> x < md.nx,
                forall|i: int|
                    0 <= i < self.forb.len() && !(d * md.nx <= i < (d + 1) * md.nx) ==> #[trigger] self.forb[i] == s0.forb[i],
                forall|u: int, x: int| #[trigger] ibit(*cand, u) && u / 64 < w ==> !#[trigger] ibit(self.forb_at(md, di, u), x),
        {
            let mut bits = cand[w];
            while bits != 0
                invariant
                    md.model_ok(),
                    self.sizes_ok(md),
                    nx == md.nx,
                    nr == md.rows.len(),
                    d < md.r,
                    w < IW,
                    self.set@ == s0.set@,
                    self.act@ == s0.act@,
                    self.act_len@ == s0.act_len@,
                    self.pool_at@ == s0.pool_at@,
                    self.leaves@ == s0.leaves@,
                    self.nodes == s0.nodes,
                    self.nleaves == s0.nleaves,
                    forall|x: int| #[trigger] ibit(*cand, x) ==> x < md.nx,
                    forall|i: int|
                        0 <= i < self.forb.len() && !(d * md.nx <= i < (d + 1) * md.nx) ==> #[trigger] self.forb[i]
                            == s0.forb[i],
                    forall|j: int| #[trigger] wbit(bits, j) ==> wbit(cand[w as int], j),
                    forall|u: int, x: int|
                        #[trigger] ibit(*cand, u) && passed(u, w as int, bits) ==> !#[trigger] ibit(self.forb_at(md, di, u), x),
                decreases bits,
            {
                proof {
                    lemma_passed_step(w as int, bits);
                }
                let t = bits.trailing_zeros() as usize;
                let ghost bits0 = bits;
                bits = bits & (bits - 1);
                let u = 64 * w + t;
                proof {
                    crate::bits::lemma_lowest(bits0);
                    lemma_split64(w as int, t as int);
                    assert(wbit(cand[w as int], t as int));
                    assert(ibit(*cand, u as int));
                    lemma_flat(di, nx as int, u as int, md.r + 1);
                }
                let z = i_zero();
                let ghost sb = *self;
                self.forb.set(d * nx + u, z);
                proof {
                    assert forall|u2: int, x: int|
                        #[trigger] ibit(*cand, u2) && passed(u2, w as int, bits) implies !#[trigger] ibit(self.forb_at(md, di, u2), x) by {
                        if u2 != u as int {
                            assert(u2 < md.nx);
                            lemma_flat(di, nx as int, u2, md.r + 1);
                            assert(passed(u2, w as int, bits0));
                            assert(!ibit(sb.forb_at(md, di, u2), x));
                        } else {
                            assert(!ibit(z, x));
                        }
                    }
                }
            }
            proof {
                assert forall|u: int, x: int| #[trigger] ibit(*cand, u) && u / 64 < w + 1 implies !#[trigger] ibit(self.forb_at(md, di, u), x) by {
                    lemma_passed_word256(*cand, w as int, u);
                }
            }
        }
        // the rows with one place left
        let alen = self.act_len[d];
        proof {
            assert forall|u: int, x: int| #[trigger] ibit(*cand, u) implies !#[trigger] ibit(self.forb_at(md, di, u), x) by {
                assert(u / 64 < IW);
            }
        }
        for k in 0..alen
            invariant
                md.model_ok(),
                self.sizes_ok(md),
                nx == md.nx,
                nr == md.rows.len(),
                d < md.r,
                alen == self.act_len[di],
                self.set@ == s0.set@,
                self.act@ == s0.act@,
                self.act_len@ == s0.act_len@,
                self.pool_at@ == s0.pool_at@,
                self.leaves@ == s0.leaves@,
                self.nodes == s0.nodes,
                self.nleaves == s0.nleaves,
                s0.node_ok(md, di),
                forall|x: int| #[trigger] ibit(*cand, x) ==> x < md.nx,
                forall|i: int|
                    0 <= i < self.forb.len() && !(d * md.nx <= i < (d + 1) * md.nx) ==> #[trigger] self.forb[i] == s0.forb[i],
                forall|u: int, x: int|
                    #[trigger] ibit(*cand, u) && #[trigger] ibit(self.forb_at(md, di, u), x) ==> exists|k2: int|
                        0 <= k2 < k && #[trigger] self.forb_reason(md, di, k2, u, x),
                forall|u: int, k2: int, x: int|
                    #[trigger] ibit(*cand, u) && 0 <= k2 < k && #[trigger] self.forb_reason(md, di, k2, u, x) ==> ibit(
                        self.forb_at(md, di, u),
                        x,
                    ),
        {
            proof {
                lemma_flat(di, nr as int, k as int, md.r + 1);
                assert(s0.act_entry_ok(md, di, k as int, s0.prefix()));
            }
            let (ri, res) = self.act[d * nr + k];
            if res == 1 {
                let row = md.rows[ri as usize];
                let ghost fk = self.forb;
                for w in 0..IW
                    invariant
                        md.model_ok(),
                        self.sizes_ok(md),
                        nx == md.nx,
                        nr == md.rows.len(),
                        d < md.r,
                        alen == self.act_len[di],
                        k < alen,
                        self.set@ == s0.set@,
                        self.act@ == s0.act@,
                        self.act_len@ == s0.act_len@,
                        self.pool_at@ == s0.pool_at@,
                        self.leaves@ == s0.leaves@,
                        self.nodes == s0.nodes,
                        self.nleaves == s0.nleaves,
                        (ri, res) == self.act_at(md, di, k as int),
                        res == 1,
                        (ri as int) < md.rows.len(),
                        row == md.rows[ri as int],
                        forall|x: int| #[trigger] ibit(*cand, x) ==> x < md.nx,
                        forall|i: int|
                            0 <= i < self.forb.len() && !(d * md.nx <= i < (d + 1) * md.nx) ==> #[trigger] self.forb[i]
                                == s0.forb[i],
                        forall|u: int, x: int|
                            #[trigger] ibit(*cand, u) && #[trigger] ibit(self.forb_at(md, di, u), x) ==> exists|k2: int|
                                0 <= k2 < k + 1 && #[trigger] self.forb_reason(md, di, k2, u, x),
                        forall|u: int, k2: int, x: int|
                            #[trigger] ibit(*cand, u) && 0 <= k2 < k && #[trigger] self.forb_reason(md, di, k2, u, x) ==> ibit(
                                self.forb_at(md, di, u),
                                x,
                            ),
                        forall|u: int, x: int|
                            ibit(*cand, u) && ibit(row, u) && u / 64 < w && ibit(row, x) ==> #[trigger] ibit(
                                self.forb_at(md, di, u),
                                x,
                            ),
                {
                    let mut bits = row[w] & cand[w];
                    proof {
                        lemma_wbit_and(row[w as int], cand[w as int]);
                    }
                    let ghost bits_w = bits;
                    while bits != 0
                        invariant
                            md.model_ok(),
                            self.sizes_ok(md),
                            nx == md.nx,
                            nr == md.rows.len(),
                            d < md.r,
                            alen == self.act_len[di],
                            k < alen,
                            w < IW,
                            self.set@ == s0.set@,
                            self.act@ == s0.act@,
                            self.act_len@ == s0.act_len@,
                            self.pool_at@ == s0.pool_at@,
                            self.leaves@ == s0.leaves@,
                            self.nodes == s0.nodes,
                            self.nleaves == s0.nleaves,
                            (ri, res) == self.act_at(md, di, k as int),
                            res == 1,
                            (ri as int) < md.rows.len(),
                            row == md.rows[ri as int],
                            forall|x: int| #[trigger] ibit(*cand, x) ==> x < md.nx,
                            forall|i: int|
                                0 <= i < self.forb.len() && !(d * md.nx <= i < (d + 1) * md.nx) ==> #[trigger] self.forb[i]
                                    == s0.forb[i],
                            forall|j: int| #[trigger] wbit(bits, j) ==> wbit(row[w as int], j) && wbit(cand[w as int], j),
                            forall|u: int, x: int|
                                #[trigger] ibit(*cand, u) && #[trigger] ibit(self.forb_at(md, di, u), x) ==> exists|k2: int|
                                    0 <= k2 < k + 1 && #[trigger] self.forb_reason(md, di, k2, u, x),
                            forall|u: int, k2: int, x: int|
                                #[trigger] ibit(*cand, u) && 0 <= k2 < k && #[trigger] self.forb_reason(md, di, k2, u, x) ==> ibit(
                                    self.forb_at(md, di, u),
                                    x,
                                ),
                            forall|u: int, x: int|
                                ibit(*cand, u) && ibit(row, u) && passed(u, w as int, bits) && ibit(row, x) ==> #[trigger] ibit(
                                    self.forb_at(md, di, u),
                                    x,
                                ),
                        decreases bits,
                    {
                        proof {
                            lemma_passed_step(w as int, bits);
                        }
                        let t = bits.trailing_zeros() as usize;
                        let ghost bits0 = bits;
                        bits = bits & (bits - 1);
                        let u = 64 * w + t;
                        proof {
                            crate::bits::lemma_lowest(bits0);
                            lemma_split64(w as int, t as int);
                            assert(wbit(row[w as int], t as int) && wbit(cand[w as int], t as int));
                            assert(ibit(*cand, u as int) && ibit(row, u as int));
                            lemma_flat(di, nx as int, u as int, md.r + 1);
                        }
                        let ghost sb = *self;
                        let mut f = self.forb[d * nx + u];
                        let ghost f0 = f;
                        i_or_into(&mut f, &row);
                        self.forb.set(d * nx + u, f);
                        proof {
                            assert(sb.forb_at(md, di, u as int) == f0);
                            assert forall|u2: int, x: int|
                                #[trigger] ibit(*cand, u2) && #[trigger] ibit(self.forb_at(md, di, u2), x) implies exists|k2: int|
                                0 <= k2 < k + 1 && #[trigger] self.forb_reason(md, di, k2, u2, x) by {
                                assert(u2 < md.nx);
                                lemma_flat(di, nx as int, u2, md.r + 1);
                                if u2 == u as int && !ibit(f0, x) {
                                    assert(ibit(row, x));
                                    assert(self.forb_reason(md, di, k as int, u2, x));
                                } else {
                                    assert(ibit(sb.forb_at(md, di, u2), x));
                                    let k2 = choose|k2: int| 0 <= k2 < k + 1 && #[trigger] sb.forb_reason(md, di, k2, u2, x);
                                    assert(self.forb_reason(md, di, k2, u2, x));
                                }
                            }
                            assert forall|u2: int, k2: int, x: int|
                                #[trigger] ibit(*cand, u2) && 0 <= k2 < k && #[trigger] self.forb_reason(md, di, k2, u2, x) implies ibit(
                                self.forb_at(md, di, u2),
                                x,
                            ) by {
                                assert(u2 < md.nx);
                                lemma_flat(di, nx as int, u2, md.r + 1);
                                assert(sb.forb_reason(md, di, k2, u2, x));
                                assert(ibit(sb.forb_at(md, di, u2), x));
                            }
                            assert forall|u2: int, x: int|
                                ibit(*cand, u2) && ibit(row, u2) && passed(u2, w as int, bits) && ibit(row, x) implies #[trigger] ibit(
                                self.forb_at(md, di, u2),
                                x,
                            ) by {
                                assert(u2 < md.nx);
                                lemma_flat(di, nx as int, u2, md.r + 1);
                                if u2 != u as int {
                                    assert(passed(u2, w as int, bits0));
                                    assert(ibit(sb.forb_at(md, di, u2), x));
                                }
                            }
                        }
                    }
                    proof {
                        assert forall|u2: int, x: int|
                            ibit(*cand, u2) && ibit(row, u2) && u2 / 64 < w + 1 && ibit(row, x) implies #[trigger] ibit(
                            self.forb_at(md, di, u2),
                            x,
                        ) by {
                            lemma_passed_word256(*cand, w as int, u2);
                        }
                    }
                }
                proof {
                    assert forall|u2: int, k2: int, x: int|
                        #[trigger] ibit(*cand, u2) && 0 <= k2 < k + 1 && #[trigger] self.forb_reason(md, di, k2, u2, x) implies ibit(
                        self.forb_at(md, di, u2),
                        x,
                    ) by {
                        if k2 == k as int {
                            assert(ibit(row, u2) && ibit(row, x));
                            assert(u2 / 64 < IW);
                        }
                    }
                }
            } else {
                proof {
                    assert forall|u2: int, k2: int, x: int|
                        #[trigger] ibit(*cand, u2) && 0 <= k2 < k + 1 && #[trigger] self.forb_reason(md, di, k2, u2, x) implies ibit(
                        self.forb_at(md, di, u2),
                        x,
                    ) by {
                        if k2 == k as int {
                            assert(self.act_at(md, di, k2).1 == res);
                        }
                    }
                }
            }
        }
    }

    // ------------------------------------------------------------ the state of depth d depends on its tables

    /// node_ok of depth d holds for a state with the same prefix and the same tables of depth d.
    pub proof fn lemma_same_node(s0: &IpSearch, s1: &IpSearch, md: &IpModel, d: int)
        requires
            md.model_ok(),
            s0.node_ok(md, d),
            s1.sizes_ok(md),
            s1.set@ == s0.set@,
            s1.act_len[d] == s0.act_len[d],
            forall|i: int| 0 <= i < (d + 1) * md.rows.len() ==> #[trigger] s1.act[i] == s0.act[i],
            s1.pool_at[d] == s0.pool_at[d],
        ensures
            s1.node_ok(md, d),
    {
        let p = s0.prefix();
        assert(s1.prefix() == p);
        let nr = md.rows.len() as int;
        assert forall|k: int| 0 <= k < s1.act_len[d] implies #[trigger] s1.act_entry_ok(md, d, k, p) by {
            lemma_flat(d, nr, k, md.r + 1);
            assert(s1.act_at(md, d, k) == s0.act_at(md, d, k));
            assert(s0.act_entry_ok(md, d, k, p));
        }
        assert forall|i: int| 0 <= i < md.rows.len() implies #[trigger] s1.in_act(md, d, i) || Self::row_safe(
            md,
            p,
            s1.pool_at[d],
            i,
            md.r - d,
        ) by {
            if s0.in_act(md, d, i) {
                let k = choose|k: int| 0 <= k < s0.act_len[d] && #[trigger] s0.act_at(md, d, k).0 as int == i;
                lemma_flat(d, nr, k, md.r + 1);
                assert(s1.act_at(md, d, k) == s0.act_at(md, d, k));
            }
        }
        assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) implies (forall|t: int|
            d <= t < md.r ==> #[trigger] ibit(s1.pool_at[d], f[t])) by {
            assert(forall|t: int| d <= t < md.r ==> #[trigger] ibit(s0.pool_at[d], f[t]));
        }
    }

    /// forb_ok of depth d holds for a state with the same tables of depth d.
    pub proof fn lemma_same_forb(s0: &IpSearch, s1: &IpSearch, md: &IpModel, d: int, u: int)
        requires
            md.model_ok(),
            0 <= d < md.r,
            0 <= u < md.nx,
            s0.sizes_ok(md),
            s1.sizes_ok(md),
            s0.act_len[d] <= md.rows.len(),
            s0.forb_ok(md, d, u),
            s1.act_len[d] == s0.act_len[d],
            forall|i: int| 0 <= i < (d + 1) * md.rows.len() ==> #[trigger] s1.act[i] == s0.act[i],
            s1.forb_at(md, d, u) == s0.forb_at(md, d, u),
        ensures
            s1.forb_ok(md, d, u),
    {
        let nr = md.rows.len() as int;
        assert forall|x: int| #[trigger] ibit(s1.forb_at(md, d, u), x) implies exists|k: int|
            0 <= k < s1.act_len[d] && #[trigger] s1.forb_reason(md, d, k, u, x) by {
            let k = choose|k: int| 0 <= k < s0.act_len[d] && #[trigger] s0.forb_reason(md, d, k, u, x);
            lemma_flat(d, nr, k, md.r + 1);
            assert(s1.act_at(md, d, k) == s0.act_at(md, d, k));
            assert(s1.forb_reason(md, d, k, u, x));
        }
        assert forall|k: int, x: int| 0 <= k < s1.act_len[d] && #[trigger] s1.forb_reason(md, d, k, u, x) implies ibit(
            s1.forb_at(md, d, u),
            x,
        ) by {
            lemma_flat(d, nr, k, md.r + 1);
            assert(s1.act_at(md, d, k) == s0.act_at(md, d, k));
            assert(s0.forb_reason(md, d, k, u, x));
        }
    }

    // ------------------------------------------------------------ the tests, proved

    /// The later elements of a solution that takes u after the prefix lie in cu = pool & above[u] & !forb[u].
    pub proof fn lemma_in_cu(&self, md: &IpModel, d: int, u: int, cu: MSet, f: Seq<int>)
        requires
            md.model_ok(),
            self.node_ok(md, d),
            self.forb_ok(md, d, u),
            0 <= u < md.nx,
            forall|x: int| #[trigger] ibit(cu, x) <==> (ibit(self.pool_at[d], x) && ibit(md.above[u], x) && !ibit(
                self.forb_at(md, d, u),
                x,
            )),
            extends(f, self.prefix()),
            md.feasible(f),
            f[d] == u,
        ensures
            forall|t: int| d < t < md.r ==> #[trigger] ibit(cu, f[t]),
    {
        let p = self.prefix();
        assert forall|t: int| d < t < md.r implies #[trigger] ibit(cu, f[t]) by {
            assert(ibit(self.pool_at[d], f[t]));
            assert(f[d] < f[t]);
            assert(ibit(md.above[u], f[t]));
            if ibit(self.forb_at(md, d, u), f[t]) {
                let k = choose|k: int| 0 <= k < self.act_len[d] && #[trigger] self.forb_reason(md, d, k, u, f[t]);
                assert(self.act_entry_ok(md, d, k, p));
                let ri = self.act_at(md, d, k).0 as int;
                lemma_scount_split_at(f, d, md.rowp(ri));
                assert(f.subrange(0, d) == p);
                let rest = f.subrange(d, md.r as int);
                assert(rest[0] == u && rest[t - d] == f[t]);
                lemma_scount_ge2(rest, md.rowp(ri), 0, t - d);
                assert(md.rcount(f, ri) <= md.cap[ri] as nat);
            }
        }
    }

    /// Too few elements left: cnt < need2 leaves no solution that takes u.
    pub proof fn lemma_count_prune(md: &IpModel, d: int, f: Seq<int>, cu: MSet)
        requires
            md.model_ok(),
            md.feasible(f),
            0 <= d < md.r,
            (mcount(cu, INB as int) as int) < md.r - d - 1,
            forall|t: int| d < t < md.r ==> #[trigger] ibit(cu, f[t]),
        ensures
            false,
    {
        let x = f.subrange(d + 1, md.r as int);
        lemma_incr_sub(f, d + 1, md.r as int);
        assert forall|t: int| 0 <= t < x.len() implies 0 <= #[trigger] x[t] < INB by {
            assert(x[t] == f[d + 1 + t]);
        }
        assert forall|t: int| 0 <= t < x.len() && #[trigger] truep()(x[t]) implies mpred(cu)(x[t]) by {
            assert(x[t] == f[d + 1 + t]);
        }
        lemma_scount_le(x, truep(), mpred(cu), INB as int);
        assert forall|t: int| 0 <= t < x.len() implies #[trigger] truep()(x[t]) by {
        }
        lemma_scount_all(x, truep());
    }

    /// A row that cannot take what cannot go outside it: no solution takes u.
    pub proof fn lemma_dead(md: &IpModel, p: Seq<int>, d: int, u: int, f: Seq<int>, cu: MSet, ri: int, res: int)
        requires
            md.model_ok(),
            md.feasible(f),
            extends(f, p),
            p.len() == d,
            0 <= d < md.r,
            f[d] == u,
            0 <= ri < md.rows.len(),
            res + md.rcount(p, ri) == md.cap[ri] as int,
            forall|t: int| d < t < md.r ==> #[trigger] ibit(cu, f[t]),
            md.r - d - 1 > (mcount(cu, INB as int) as int) - ccount(andp(mpred(cu), md.rowp(ri)), INB as int) + (res - if ibit(
                md.rows[ri],
                u,
            ) {
                1int
            } else {
                0int
            }),
        ensures
            false,
    {
        let rp = md.rowp(ri);
        let x = f.subrange(d + 1, md.r as int);
        lemma_incr_sub(f, d + 1, md.r as int);
        lemma_scount_parts(f, d, rp);
        assert(f.subrange(0, d) == p);
        assert forall|t: int| 0 <= t < x.len() implies 0 <= #[trigger] x[t] < INB by {
            assert(x[t] == f[d + 1 + t]);
        }
        assert forall|t: int| 0 <= t < x.len() && #[trigger] notp(rp)(x[t]) implies andnp(mpred(cu), rp)(x[t]) by {
            assert(x[t] == f[d + 1 + t]);
        }
        lemma_scount_le(x, notp(rp), andnp(mpred(cu), rp), INB as int);
        lemma_ccount_split(mpred(cu), rp, INB as int);
        lemma_scount_compl(x, rp);
        assert(md.rcount(f, ri) <= md.cap[ri] as nat);
    }

    /// A row that is safe stays safe in the child that takes u from the pool.
    pub proof fn lemma_safe_step(md: &IpModel, p: Seq<int>, pool: MSet, i: int, need: int, u: int, cu: MSet)
        requires
            0 <= i < md.rows.len(),
            need >= 1,
            Self::row_safe(md, p, pool, i, need),
            ibit(pool, u),
            forall|x: int| #[trigger] ibit(cu, x) ==> ibit(pool, x) && x != u,
        ensures
            Self::row_safe(md, p.push(u), cu, i, need - 1),
    {
        lemma_scount_push(p, u, md.rowp(i));
        let qc = andp(mpred(cu), md.rowp(i));
        let qp = andp(mpred(pool), md.rowp(i));
        assert forall|x: int| 0 <= x < INB && #[trigger] qc(x) implies qp(x) by {
        }
        if ibit(md.rows[i], u) {
            lemma_ccount_sub_strict(qc, qp, INB as int, u);
        } else {
            lemma_ccount_sub(qc, qp, INB as int);
        }
    }

    // ------------------------------------------------------------ the rows of the child

    /// The rows of depth d + 1 after taking u (ipenum's loop over act[d]): a full row, a row with room for all that
    /// can still come, and a row that cannot take more than its room are left out; with check_dead, a row that cannot
    /// take what cannot go outside it makes the child dead (the look-ahead of dfs; ipenum's run_job does not test it).
    #[verifier::loop_isolation(false)]
    pub(crate) fn child_rows(&mut self, md: &IpModel, d: usize, u: usize, cu: &MSet, cnt: u32, check_dead: bool) -> (dead: bool)
        requires
            md.model_ok(),
            old(self).node_ok(md, d as int),
            d + 2 <= md.r,
            u < md.nx,
            cnt as nat == mcount(*cu, INB as int),
            forall|x: int| #[trigger] ibit(*cu, x) ==> !ibit(old(self).forb_at(md, d as int, u as int), x),
            old(self).forb_ok(md, d as int, u as int),
        ensures
            final(self).sizes_ok(md),
            final(self).set@ == old(self).set@,
            final(self).forb@ == old(self).forb@,
            final(self).pool_at@ == old(self).pool_at@,
            final(self).leaves@ == old(self).leaves@,
            final(self).nodes == old(self).nodes,
            final(self).nleaves == old(self).nleaves,
            forall|j: int| 0 <= j < final(self).act_len.len() && j != d + 1 ==> #[trigger] final(self).act_len[j] == old(self).act_len[j],
            forall|i: int| 0 <= i < (d + 1) * md.rows.len() ==> #[trigger] final(self).act[i] == old(self).act[i],
            !dead ==> final(self).act_ok(md, d + 1, old(self).prefix().push(u as int)),
            !dead ==> forall|k: int|
                0 <= k < old(self).act_len[d as int] ==> final(self).in_act(md, d + 1, #[trigger] old(self).act_at(md, d as int, k).0 as int)
                    || Self::row_safe(md, old(self).prefix().push(u as int), *cu, old(self).act_at(md, d as int, k).0 as int, md.r - d - 1),
            dead ==> check_dead,
            dead ==> forall|f: Seq<int>|
                #[trigger] extends(f, old(self).prefix()) && md.feasible(f) && f[d as int] == u as int && (forall|t: int|
                    d < t < md.r ==> #[trigger] ibit(*cu, f[t])) ==> false,
    {
        let nr = md.rows.len();
        let r = md.r;
        let need2 = r - d - 1;
        let alen = self.act_len[d];
        let ghost di = d as int;
        let ghost p = self.prefix();
        let ghost pu = p.push(u as int);
        let ghost s0 = *self;
        let mut n_out: usize = 0;
        let mut dead = false;
        let mut k: usize = 0;
        while k < alen && !dead
            invariant
                md.model_ok(),
                s0.node_ok(md, di),
                self.sizes_ok(md),
                nr == md.rows.len(),
                r == md.r,
                need2 == r - d - 1,
                need2 >= 1,
                alen == s0.act_len[di],
                alen <= nr,
                self.set@ == s0.set@,
                self.forb@ == s0.forb@,
                self.pool_at@ == s0.pool_at@,
                self.leaves@ == s0.leaves@,
                self.nodes == s0.nodes,
                self.nleaves == s0.nleaves,
                self.act_len@ == s0.act_len@,
                forall|i: int| 0 <= i < (d + 1) * md.rows.len() ==> #[trigger] self.act[i] == s0.act[i],
                k <= alen,
                n_out <= k,
                dead ==> check_dead,
                !dead ==> forall|k2: int| 0 <= k2 < n_out ==> #[trigger] self.act_entry_ok(md, di + 1, k2, pu),
                !dead ==> forall|k1: int|
                    0 <= k1 < k ==> (exists|k2: int|
                        0 <= k2 < n_out && #[trigger] self.act_at(md, di + 1, k2).0 == s0.act_at(md, di, k1).0) || Self::row_safe(
                        md,
                        pu,
                        *cu,
                        #[trigger] s0.act_at(md, di, k1).0 as int,
                        need2 as int,
                    ),
                dead ==> forall|f: Seq<int>|
                    #[trigger] extends(f, p) && md.feasible(f) && f[di] == u as int && (forall|t: int|
                        d < t < md.r ==> #[trigger] ibit(*cu, f[t])) ==> false,
            decreases alen - k,
        {
            proof {
                lemma_flat(di, nr as int, k as int, md.r + 1);
                assert(s0.act_entry_ok(md, di, k as int, p));
            }
            let (ri, res) = self.act[d * nr + k];
            let row = md.rows[ri as usize];
            let in_row = i_get(&row, u);
            let has: u8 = if in_row { 1 } else { 0 };
            let res2 = res - has;
            proof {
                lemma_scount_push(p, u as int, md.rowp(ri as int));
                assert(md.rcount(pu, ri as int) == md.rcount(p, ri as int) + has as nat);
            }
            if res2 == 0 || res2 as usize >= need2 {
                proof {
                    if res2 == 0 {
                        // a full row: its elements are forbidden, so cu holds none of them
                        assert forall|x: int| 0 <= x < INB implies !#[trigger] andp(mpred(*cu), md.rowp(ri as int))(x) by {
                            if ibit(*cu, x) && ibit(row, x) {
                                assert(s0.forb_reason(md, di, k as int, u as int, x));
                            }
                        }
                        lemma_ccount_none(andp(mpred(*cu), md.rowp(ri as int)), INB as int);
                    }
                    assert(Self::row_safe(md, pu, *cu, ri as int, need2 as int));
                }
                k = k + 1;
            } else {
                let c = i_and(&row, cu);
                let inc = i_pop(&c);
                proof {
                    assert forall|x: int| 0 <= x < INB implies #[trigger] mpred(c)(x) == andp(mpred(*cu), md.rowp(ri as int))(x) by {
                    }
                    lemma_ccount_agree(mpred(c), andp(mpred(*cu), md.rowp(ri as int)), INB as int);
                    lemma_ccount_split(mpred(*cu), md.rowp(ri as int), INB as int);
                }
                if inc <= res2 as u32 {
                    proof {
                        assert(Self::row_safe(md, pu, *cu, ri as int, need2 as int));
                    }
                    k = k + 1;
                } else if check_dead && need2 > (cnt - inc + res2 as u32) as usize {
                    proof {
                        assert forall|f: Seq<int>|
                            #[trigger] extends(f, p) && md.feasible(f) && f[di] == u as int && (forall|t: int|
                                d < t < md.r ==> #[trigger] ibit(*cu, f[t])) implies false by {
                            Self::lemma_dead(md, p, di, u as int, f, *cu, ri as int, res as int);
                        }
                    }
                    dead = true;
                    k = k + 1;
                } else {
                    proof {
                        lemma_flat(di + 1, nr as int, n_out as int, md.r + 1);
                    }
                    let ghost sb = *self;
                    self.act.set((d + 1) * nr + n_out, (ri, res2));
                    proof {
                        assert forall|k2: int| 0 <= k2 < n_out + 1 implies #[trigger] self.act_entry_ok(md, di + 1, k2, pu) by {
                            lemma_flat(di + 1, nr as int, k2, md.r + 1);
                            if k2 < n_out as int {
                                assert(sb.act_entry_ok(md, di + 1, k2, pu));
                                assert(self.act_at(md, di + 1, k2) == sb.act_at(md, di + 1, k2));
                            }
                        }
                        assert forall|k1: int|
                            0 <= k1 < k + 1 implies (exists|k2: int|
                            0 <= k2 < n_out + 1 && #[trigger] self.act_at(md, di + 1, k2).0 == s0.act_at(md, di, k1).0) || Self::row_safe(
                            md,
                            pu,
                            *cu,
                            #[trigger] s0.act_at(md, di, k1).0 as int,
                            need2 as int,
                        ) by {
                            if k1 == k as int {
                                assert(self.act_at(md, di + 1, n_out as int).0 == s0.act_at(md, di, k1).0);
                            } else if !Self::row_safe(md, pu, *cu, s0.act_at(md, di, k1).0 as int, need2 as int) {
                                let k2 = choose|k2: int|
                                    0 <= k2 < n_out && #[trigger] sb.act_at(md, di + 1, k2).0 == s0.act_at(md, di, k1).0;
                                lemma_flat(di + 1, nr as int, k2, md.r + 1);
                                assert(self.act_at(md, di + 1, k2) == sb.act_at(md, di + 1, k2));
                            }
                        }
                    }
                    n_out = n_out + 1;
                    k = k + 1;
                }
            }
        }
        if !dead {
            let ghost sx = *self;
            self.act_len.set(d + 1, n_out);
            proof {
                assert forall|k2: int| 0 <= k2 < n_out implies #[trigger] self.act_entry_ok(md, di + 1, k2, pu) by {
                    assert(sx.act_entry_ok(md, di + 1, k2, pu));
                }
                assert forall|k1: int|
                    0 <= k1 < s0.act_len[di] implies self.in_act(md, di + 1, #[trigger] s0.act_at(md, di, k1).0 as int) || Self::row_safe(
                    md,
                    pu,
                    *cu,
                    s0.act_at(md, di, k1).0 as int,
                    md.r - d - 1,
                ) by {
                    if !Self::row_safe(md, pu, *cu, s0.act_at(md, di, k1).0 as int, md.r - d - 1) {
                        let k2 = choose|k2: int|
                            0 <= k2 < n_out && #[trigger] sx.act_at(md, di + 1, k2).0 == s0.act_at(md, di, k1).0;
                        assert(self.act_at(md, di + 1, k2) == sx.act_at(md, di + 1, k2));
                    }
                }
            }
        }
        dead
    }

    // ------------------------------------------------------------ the search

    /// ipenum's dfs: every canonical solution that extends the prefix is recorded as a leaf.  At each leaf,
    /// `IpLeaf::leaf` runs the completion search (stage 5): with it, every leaf is refuted or in the hard list.
    #[verifier::loop_isolation(false)]
    #[verifier::rlimit(40)]
    pub fn dfs(&mut self, md: &IpModel, cn: &mut IpCanon, lf: &mut IpLeaf, d: usize)
        requires
            md.model_ok(),
            md.group_ok(),
            d <= md.r,
            old(self).sizes_ok(md),
            old(self).set.len() == d,
            md.elems_ok(old(self).prefix()),
            d < md.r ==> old(self).node_ok(md, d as int),
            old(cn).sizes_ok(md),
            d < md.r ==> old(cn).canon_ok(md, d as int, old(self).prefix()),
            old(lf).inv(md),
            old(lf).split > 0 ==> d <= old(lf).split < md.r,
            leaves_done(old(self).leaves@, old(lf)),
        ensures
            final(self).sizes_ok(md),
            final(self).set@ == old(self).set@,
            final(self).covers(md, old(self).prefix()),
            old(self).leaves@.subset_of(final(self).leaves@),
            final(self).frame(old(self), md, d as int),
            final(cn).sizes_ok(md),
            forall|i: int| 0 <= i < (d + 1) * md.ng ==> #[trigger] final(cn).live[i] == old(cn).live[i],
            forall|j: int| 0 <= j <= d ==> #[trigger] final(cn).live_len[j] == old(cn).live_len[j],
            forall|x: int| #[trigger] ibit(final(cn).fm, x) <==> ibit(old(cn).fm, x),
            final(lf).inv(md),
            final(lf).same(old(lf)),
            final(lf).split == old(lf).split,
            leaves_done(final(self).leaves@, final(lf)),
        decreases md.r - d,
    {
        self.nodes = self.nodes.wrapping_add(1);
        let ghost lf0 = *lf;
        proof {
            lemma_same_refl(&lf0);
        }
        let ghost p = self.prefix();
        let ghost di = d as int;
        proof {
            if d < md.r {
                Self::lemma_same_node(&old(self), self, md, di);
            }
        }
        if d == md.r {
            self.nleaves = self.nleaves.wrapping_add(1);
            proof {
                assert forall|t: int| 0 <= t < self.set.len() implies (#[trigger] self.set[t] as int) < md.nx by {
                    assert(p[t] == self.set[t] as int);
                }
            }
            lf.leaf(md, &self.set);
            proof {
                let l0 = self.leaves@;
                lemma_done_mono(l0, &lf0, lf);
                assert(as_ints(self.set@) == p);
                lemma_done_insert(l0, p, lf);
                self.leaves = Ghost(l0.insert(p));
                assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) implies self.leaves@.contains(f) by {
                    assert(f =~= f.subrange(0, p.len() as int));
                }
            }
            return;
        }
        if lf.split > 0 && d == lf.split {
            // a node of depth D (ipenum's --split): a job; every sequence that extends it counts as reached
            let ghost l0 = self.leaves@;
            lf.job(md, &self.set);
            proof {
                lemma_done_job(l0, p, &lf0, lf);
                self.leaves = Ghost(l0.union(ext(p)));
                assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) implies self.leaves@.contains(f) by {
                    assert(ext(p).contains(f));
                }
            }
            return;
        }
        let r = md.r;
        let nx = md.nx;
        let nr = md.rows.len();
        let need2 = r - d - 1;
        let pool = self.pool_at[d];
        let cand = self.candidates(md, d);
        proof {
            assert forall|x: int| #[trigger] ibit(cand, x) implies x < md.nx by {
            }
        }
        if need2 > 0 {
            self.fill_forb(md, d, &cand);
            proof {
                Self::lemma_same_node(&old(self), self, md, di);
            }
        }
        let ghost s0 = *self;
        let ghost cs0 = *cn;
        let ng = md.ng;
        proof {
            lemma_mul_le(di + 1, md.r + 1, ng as int);
            lemma_mul_le(di, md.r + 1, nx as int);
            lemma_mul_le(di + 1, md.r + 1, nx as int);
            lemma_mul_le(di + 1, md.r + 1, nr as int);
            assert forall|i: int| 0 <= i < di * md.nx implies #[trigger] s0.forb[i] == old(self).forb[i] by {
            }
            assert(s0.frame(&old(self), md, di));
            // every solution that extends p takes a candidate at depth d
            assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) implies ibit(cand, f[di]) by {
                assert(ibit(self.pool_at[di], f[di]));
                assert(f.subrange(0, di) == p);
                if !ibit(md.first, f[di]) {
                    assert(di >= 1 && f[di - 1] == f[di] - 1);
                    assert(f[di - 1] == p[di - 1]);
                    assert(p[di - 1] == self.set[d - 1] as int);
                    assert(md.next[f[di] - 1] as int == f[di]);
                }
            }
        }
        for w in 0..IW
            invariant
                md.model_ok(),
                s0.node_ok(md, di),
                self.sizes_ok(md),
                r == md.r,
                nx == md.nx,
                nr == md.rows.len(),
                d < md.r,
                need2 == r - d - 1,
                pool == s0.pool_at[di],
                self.set@ == s0.set@,
                self.act_len[di] == s0.act_len[di],
                forall|i: int| 0 <= i < (d + 1) * md.rows.len() ==> #[trigger] self.act[i] == s0.act[i],
                self.pool_at[di] == s0.pool_at[di],
                forall|i: int| 0 <= i < (d + 1) * md.nx ==> #[trigger] self.forb[i] == s0.forb[i],
                s0.frame(&old(self), md, di),
                s0.set@ == old(self).set@,
                ng == md.ng,
                md.group_ok(),
                cn.sizes_ok(md),
                cs0 == *old(cn),
                cs0.canon_ok(md, di, p),
                forall|j: int| 0 <= j <= di ==> #[trigger] cn.live_len[j] == cs0.live_len[j],
                forall|i: int| 0 <= i < (d + 1) * md.ng ==> #[trigger] cn.live[i] == cs0.live[i],
                forall|x: int| #[trigger] ibit(cn.fm, x) <==> ibit(cs0.fm, x),
                forall|j: int| 0 <= j <= di ==> #[trigger] self.act_len[j] == s0.act_len[j],
                forall|j: int| 0 <= j <= di ==> #[trigger] self.pool_at[j] == s0.pool_at[j],
                need2 > 0 ==> forall|u: int| #[trigger] ibit(cand, u) ==> s0.forb_ok(md, di, u),
                forall|x: int| #[trigger] ibit(cand, x) ==> ibit(s0.pool_at[di], x) && x < md.nx,
                forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) ==> ibit(cand, f[di]),
                old(self).leaves@.subset_of(self.leaves@),
                lf.inv(md),
                lf.same(&lf0),
                lf.split == old(lf).split,
                leaves_done(self.leaves@, lf),
                forall|f: Seq<int>|
                    #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] / 64 < w ==> self.leaves@.contains(f),
        {
            let mut bits = cand[w];
            while bits != 0
                invariant
                    md.model_ok(),
                    s0.node_ok(md, di),
                    self.sizes_ok(md),
                    r == md.r,
                    nx == md.nx,
                    nr == md.rows.len(),
                    d < md.r,
                    w < IW,
                    need2 == r - d - 1,
                    pool == s0.pool_at[di],
                    self.set@ == s0.set@,
                    self.act_len[di] == s0.act_len[di],
                    forall|i: int| 0 <= i < (d + 1) * md.rows.len() ==> #[trigger] self.act[i] == s0.act[i],
                    self.pool_at[di] == s0.pool_at[di],
                    forall|i: int| 0 <= i < (d + 1) * md.nx ==> #[trigger] self.forb[i] == s0.forb[i],
                    s0.frame(&old(self), md, di),
                    s0.set@ == old(self).set@,
                    ng == md.ng,
                    md.group_ok(),
                    cn.sizes_ok(md),
                    cs0 == *old(cn),
                    cs0.canon_ok(md, di, p),
                    forall|j: int| 0 <= j <= di ==> #[trigger] cn.live_len[j] == cs0.live_len[j],
                    forall|i: int| 0 <= i < (d + 1) * md.ng ==> #[trigger] cn.live[i] == cs0.live[i],
                    forall|x: int| #[trigger] ibit(cn.fm, x) <==> ibit(cs0.fm, x),
                    forall|j: int| 0 <= j <= di ==> #[trigger] self.act_len[j] == s0.act_len[j],
                    forall|j: int| 0 <= j <= di ==> #[trigger] self.pool_at[j] == s0.pool_at[j],
                    need2 > 0 ==> forall|u: int| #[trigger] ibit(cand, u) ==> s0.forb_ok(md, di, u),
                    forall|x: int| #[trigger] ibit(cand, x) ==> ibit(s0.pool_at[di], x) && x < md.nx,
                    forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) ==> ibit(cand, f[di]),
                    forall|j: int| #[trigger] wbit(bits, j) ==> wbit(cand[w as int], j),
                    old(self).leaves@.subset_of(self.leaves@),
                    lf.inv(md),
                    lf.same(&lf0),
                    lf.split == old(lf).split,
                    leaves_done(self.leaves@, lf),
                    forall|f: Seq<int>|
                        #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && passed(f[di], w as int, bits) ==> self.leaves@.contains(f),
                decreases bits,
            {
                proof {
                    lemma_passed_step(w as int, bits);
                    crate::bits::lemma_lowest(bits);
                }
                let t = bits.trailing_zeros() as usize;
                let ghost bits0 = bits;
                bits = bits & (bits - 1);
                let u = 64 * w + t;
                proof {
                    lemma_split64(w as int, t as int);
                    assert(wbit(cand[w as int], t as int));
                    assert(ibit(cand, u as int));
                }
                let ghost sl = *self;
                let mut cu = i_zero();
                let mut cnt: u32 = 0;
                let mut ok = true;
                proof {
                    Self::lemma_same_node(&s0, self, md, di);
                }
                if need2 > 0 {
                    proof {
                        lemma_flat(di, nx as int, u as int, md.r + 1);
                        Self::lemma_same_forb(&s0, self, md, di, u as int);
                    }
                    let fu = self.forb[d * nx + u];
                    cu = i_and_andn(&pool, &md.above[u], &fu);
                    cnt = i_pop(&cu);
                    if (cnt as usize) < need2 {
                        proof {
                            assert forall|f: Seq<int>|
                                #[trigger] extends(f, p) && md.feasible(f) && f[di] == u as int implies false by {
                                self.lemma_in_cu(md, di, u as int, cu, f);
                                Self::lemma_count_prune(md, di, f, cu);
                            }
                        }
                        ok = false;
                    }
                }
                if ok {
                    // the canonicity test (ipenum's canon_child)
                    proof {
                        IpCanon::lemma_same_canon(&cs0, cn, md, di, p);
                        lemma_incr_push(p, u as int);
                        assert(md.elems_ok(p.push(u as int))) by {
                            assert forall|t: int| 0 <= t < p.push(u as int).len() implies 0 <= #[trigger] p.push(u as int)[t] < md.nx by {
                                if t < p.len() {
                                    assert(p.push(u as int)[t] == p[t]);
                                }
                            }
                        }
                        assert(self.set@ == s0.set@);
                    }
                    let okc = cn.canon_child(md, &self.set, d, u);
                    if !okc {
                        proof {
                            assert forall|f: Seq<int>|
                                #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] == u as int implies false by {
                                assert(f.subrange(0, di + 1) =~= p.push(u as int)) by {
                                    assert(f.subrange(0, di) == p);
                                }
                                assert(extends(f, p.push(u as int)));
                            }
                        }
                        ok = false;
                    }
                }
                if ok && need2 > 0 {
                    let dead = self.child_rows(md, d, u, &cu, cnt, true);
                    if dead {
                        proof {
                            assert forall|f: Seq<int>|
                                #[trigger] extends(f, p) && md.feasible(f) && f[di] == u as int implies false by {
                                sl.lemma_in_cu(md, di, u as int, cu, f);
                            }
                        }
                        ok = false;
                    }
                }
                if ok {
                    let ghost sc = *self;
                    self.set.push(u as u16);
                    self.pool_at.set(d + 1, cu);
                    let ghost cc = *cn;
                    i_set(&mut cn.fm, u);
                    proof {
                        assert(self.prefix() =~= p.push(u as int));
                        // the live list of the child
                        assert(!mem(p, u as int)) by {
                            if mem(p, u as int) {
                                let t = choose|t: int| 0 <= t < p.len() && p[t] == u as int;
                                assert(p.push(u as int)[t] == p[t]);
                                assert(p.push(u as int)[t] < p.push(u as int)[p.len() as int]);
                            }
                        }
                        assert forall|x: int| #[trigger] ibit(cn.fm, x) <==> mem(self.prefix(), x) by {
                            lemma_push_mem(md, 0, p, u as int, x);
                            assert(ibit(cs0.fm, x) <==> mem(p, x));
                        }
                        if d + 1 < md.r {
                            assert(cc.live_ok(md, di + 1, p.push(u as int)));
                            IpCanon::lemma_same_live(&cc, cn, md, di + 1, p.push(u as int));
                            assert(cn.live_ok(md, di + 1, self.prefix()));
                            assert(cn.canon_ok(md, di + 1, self.prefix()));
                        }
                        lemma_incr_push(p, u as int);
                        if need2 > 0 {
                            // the state of the child
                            assert(sc.act_ok(md, di + 1, p.push(u as int)));
                            assert forall|k: int| 0 <= k < self.act_len[di + 1] implies #[trigger] self.act_entry_ok(
                                md,
                                di + 1,
                                k,
                                self.prefix(),
                            ) by {
                                assert(sc.act_entry_ok(md, di + 1, k, p.push(u as int)));
                            }
                            assert forall|i: int| 0 <= i < md.rows.len() implies #[trigger] self.in_act(md, di + 1, i)
                                || Self::row_safe(md, self.prefix(), self.pool_at[di + 1], i, md.r - (di + 1)) by {
                                if s0.in_act(md, di, i) {
                                    let k = choose|k: int| 0 <= k < s0.act_len[di] && #[trigger] s0.act_at(md, di, k).0 as int == i;
                                    lemma_flat(di, nr as int, k, md.r + 1);
                                    assert(sl.act_at(md, di, k) == s0.act_at(md, di, k));
                                    if sc.in_act(md, di + 1, i) {
                                        let k2 = choose|k2: int| 0 <= k2 < sc.act_len[di + 1] && #[trigger] sc.act_at(md, di + 1, k2).0 as int == i;
                                        assert(self.act_at(md, di + 1, k2) == sc.act_at(md, di + 1, k2));
                                    }
                                } else {
                                    assert(Self::row_safe(md, p, s0.pool_at[di], i, md.r - di));
                                    assert forall|x: int| #[trigger] ibit(cu, x) implies ibit(s0.pool_at[di], x) && x != u as int by {
                                    }
                                    Self::lemma_safe_step(md, p, s0.pool_at[di], i, md.r - di, u as int, cu);
                                }
                            }
                            assert forall|f: Seq<int>| #[trigger] extends(f, self.prefix()) && md.feasible(f) implies (forall|t: int|
                                di + 1 <= t < md.r ==> #[trigger] ibit(self.pool_at[di + 1], f[t])) by {
                                assert(f.subrange(0, di + 1) == self.prefix());
                                assert(f.subrange(0, di + 1)[di] == f[di]);
                                assert(self.prefix()[di] == u as int);
                                assert(f.subrange(0, di) =~= p);
                                assert(extends(f, p));
                                assert(f[di] == u as int);
                                sl.lemma_in_cu(md, di, u as int, cu, f);
                            }
                            assert(self.node_ok(md, di + 1));
                        }
                    }
                    let ghost cb = *cn;
                    let ghost lfb = *lf;
                    self.dfs(md, cn, lf, d + 1);
                    proof {
                        lemma_same_trans(&lf0, &lfb, lf);
                    }
                    let ghost sd = *self;
                    self.set.pop();
                    i_unset(&mut cn.fm, u);
                    proof {
                        lemma_mul_le(di + 1, di + 2, nr as int);
                        lemma_mul_le(di + 1, di + 2, ng as int);
                        assert(self.set@ =~= s0.set@);
                        assert(!ibit(cs0.fm, u as int)) by {
                            assert(ibit(cs0.fm, u as int) <==> mem(p, u as int));
                            if mem(p, u as int) {
                                let t = choose|t: int| 0 <= t < p.len() && p[t] == u as int;
                                assert(p.push(u as int)[t] == p[t]);
                                assert(p.push(u as int)[t] < p.push(u as int)[p.len() as int]);
                            }
                        }
                        assert forall|x: int| #[trigger] ibit(cn.fm, x) <==> ibit(cs0.fm, x) by {
                            assert(ibit(cb.fm, x) <==> (ibit(cs0.fm, x) || x == u as int));
                        }
                        // the solutions that take u
                        assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] == u as int implies self.leaves@.contains(f) by {
                            assert(f.subrange(0, di + 1) =~= p.push(u as int));
                            assert(extends(f, p.push(u as int)));
                        }
                    }
                }
                proof {
                    assert forall|f: Seq<int>|
                        #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && passed(f[di], w as int, bits) implies self.leaves@.contains(f) by {
                        if f[di] != u as int {
                            assert(passed(f[di], w as int, bits0));
                            assert(sl.leaves@.contains(f));
                        }
                    }
                }
            }
            proof {
                assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) && f[di] / 64 < w + 1 implies self.leaves@.contains(f) by {
                    lemma_passed_word256(cand, w as int, f[di]);
                }
            }
        }
        proof {
            assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) && canonical(md, f) implies self.leaves@.contains(f) by {
                assert(f[di] / 64 < IW);
            }
            lemma_mul_le(di, di + 1, nx as int);
        }
    }

    // ------------------------------------------------------------ the root

    /// The search at its root: every row with its capacity, the pool of all elements.
    pub fn new(md: &IpModel) -> (s: IpSearch)
        requires
            md.model_ok(),
        ensures
            s.sizes_ok(md),
            s.set.len() == 0,
            s.node_ok(md, 0),
            s.leaves@ == ISet::<Seq<int>>::empty(),
    {
        let r = md.r;
        let nr = md.rows.len();
        let nx = md.nx;
        proof {
            assert((r + 1) * nr < 0x1_0000_0000 && (r + 1) * nx < 0x1_0000_0000 && nr <= (r + 1) * nr) by (nonlinear_arith)
                requires
                    r <= 64,
                    nr < 0x100_0000,
                    nx <= INB,
            ;
        }
        let r1 = r + 1;
        let r2 = r + 2;
        let n_act = r1 * nr;
        let n_forb = r1 * nx;
        let mut act: Vec<(u32, u8)> = Vec::new();
        let mut i: usize = 0;
        while i < n_act
            invariant
                act.len() == i,
                i <= n_act,
                n_act == (r + 1) * nr,
                nr <= n_act,
                nr == md.rows.len(),
                r == md.r,
                md.model_ok(),
                forall|j: int| 0 <= j < i && j < nr ==> #[trigger] act[j] == (j as u32, md.cap[j]),
            decreases n_act - i,
        {
            if i < nr {
                act.push((i as u32, md.cap[i]));
            } else {
                act.push((0u32, 0u8));
            }
            i = i + 1;
        }
        let mut act_len: Vec<usize> = Vec::new();
        let mut j: usize = 0;
        while j < r1
            invariant
                act_len.len() == j,
                j <= r1,
                r1 == r + 1,
                r == md.r,
                nr == md.rows.len(),
                forall|q: int| 0 <= q < j ==> #[trigger] act_len[q] == if q == 0 { nr } else { 0 },
            decreases r1 - j,
        {
            act_len.push(if j == 0 { nr } else { 0 });
            j = j + 1;
        }
        let mut forb: Vec<MSet> = Vec::new();
        let mut i2: usize = 0;
        while i2 < n_forb
            invariant
                forb.len() == i2,
                i2 <= n_forb,
            decreases n_forb - i2,
        {
            forb.push([0u64; IW]);
            i2 = i2 + 1;
        }
        let mut pool_at: Vec<MSet> = Vec::new();
        pool_at.push(md.pool0);
        let mut j2: usize = 1;
        while j2 < r2
            invariant
                pool_at.len() == j2,
                1 <= j2 <= r2,
                pool_at[0] == md.pool0,
            decreases r2 - j2,
        {
            pool_at.push([0u64; IW]);
            j2 = j2 + 1;
        }
        let s = IpSearch {
            set: Vec::new(),
            act,
            act_len,
            forb,
            pool_at,
            nodes: 0,
            nleaves: 0,
            leaves: Ghost(ISet::empty()),
        };
        proof {
            let p = s.prefix();
            assert(p =~= Seq::<int>::empty());
            assert forall|k: int| 0 <= k < s.act_len[0] implies #[trigger] s.act_entry_ok(md, 0, k, p) by {
                assert(s.act_at(md, 0, k) == (k as u32, md.cap[k]));
                assert(md.rcount(p, k) == 0);
            }
            assert forall|i3: int| 0 <= i3 < md.rows.len() implies #[trigger] s.in_act(md, 0, i3) || Self::row_safe(
                md,
                p,
                s.pool_at[0],
                i3,
                md.r - 0,
            ) by {
                assert(s.act_at(md, 0, i3).0 as int == i3);
            }
            assert forall|f: Seq<int>| #[trigger] extends(f, p) && md.feasible(f) implies (forall|t: int|
                0 <= t < md.r ==> #[trigger] ibit(s.pool_at[0], f[t])) by {
            }
        }
        s
    }
}

} // verus!
