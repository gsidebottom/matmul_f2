//! The kernel on one instance (full ckern, stage 7): the kernel from a target (ckern's Solver::new), load with its
//! hyperplane count, root_alive, and solve, whose postcondition is the theorem of the kernel without the symmetry.

use vstd::prelude::*;
use crate::bits::*;
use crate::linalg::*;
use crate::info::*;
use crate::kern::*;
use crate::cands::*;
use crate::ksearch::*;
use crate::target::*;
use crate::order::*;
#[cfg(verus_keep_ghost)]
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use crate::filters::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, tx};

verus! {

/// No set bit in the empty set of terms.
proof fn lemma_abit0(t: int)
    ensures
        !abit(0u32, t),
{
    let tt = t as u32;
    assert((0u32 >> tt) & 1u32 == 0u32) by (bit_vector);
}

/// With no term assigned, every term below n is free.
proof fn lemma_nfree0(n: int)
    requires
        0 <= n,
    ensures
        nfree(0u32, n) == n,
    decreases n,
{
    if n > 0 {
        lemma_nfree0(n - 1);
        lemma_abit0(n - 1);
    }
}

/// With no term assigned, the residual is the target.
proof fn lemma_resid0(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, xx: u16, y: int, r: int)
    requires
        0 <= r,
    ensures
        resid32(ts, a, b, c, 0u32, xx, y, r) == tx(ts, xx, y),
{
    let f = aterm(a, b, c, 0u32, true, xx, y);
    assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == 0u16 by {
        lemma_abit0(t);
    }
    lemma_tsum_zero(f, 0, r);
    let v = tx(ts, xx, y);
    assert(v ^ 0u16 == v) by (bit_vector);
}

impl Kern {
    /// The caches at the root: depth 0, the snapshot of level 0 is the target.
    pub open spec fn cache_root(&self) -> bool {
        &&& self.cache_ok()
        &&& self.dep@ == 0
        &&& self.hres@[0] == self.tg.tx@
        &&& self.hrest@[0] == self.tg.txt@
    }

    /// ckern's Solver::new: the kernel takes the target (ckern keeps a reference); level 0 of the caches holds the
    /// target's ranks, Infos and masks.
    pub fn new(t: Target) -> (k: Kern)
        requires
            t.target_ok(),
        ensures
            k.tg == t,
            k.res@ == t.tx@,
            k.rest@ == t.txt@,
            k.u.len() == t.xl,
            k.killer.len() == 33,
            k.maxnodes == u64::MAX,
            k.fast_dead,
            k.cache_root(),
    {
        let xl = t.xl;
        let mut res: Vec<[u16; 9]> = Vec::new();
        let mut rest: Vec<[u16; 9]> = Vec::new();
        let mut u: Vec<i16> = Vec::new();
        let mut lvl: Vec<u8> = Vec::new();
        for x in 0..xl
            invariant
                res.len() == x,
                rest.len() == x,
                u.len() == x,
                lvl.len() == x,
                xl == t.xl,
                t.tx.len() == xl,
                t.txt.len() == xl,
                forall|x2: int| 0 <= x2 < x ==> #[trigger] res[x2] == t.tx[x2],
                forall|x2: int| 0 <= x2 < x ==> #[trigger] rest[x2] == t.txt[x2],
                forall|x2: int| 0 <= x2 < x ==> #[trigger] lvl[x2] == 0,
        {
            res.push(t.tx[x]);
            rest.push(t.txt[x]);
            u.push(0);
            lvl.push(0);
        }
        proof {
            assert(res@ =~= t.tx@);
            assert(rest@ =~= t.txt@);
        }
        let mut killer: Vec<u8> = Vec::new();
        for i in 0..33usize
            invariant
                killer.len() == i,
        {
            killer.push(255u8);
        }
        let nw = (xl + 63) / 64;
        let n = 33 * xl;
        let mut prev: Vec<u8> = Vec::new();
        let mut rk_c: Vec<u8> = Vec::new();
        let mut info_c: Vec<Info> = Vec::new();
        let mut col_c: Vec<M512> = Vec::new();
        let mut row_c: Vec<M512> = Vec::new();
        let iz = info_zero();
        for i in 0..n
            invariant
                prev.len() == i,
                rk_c.len() == i,
                info_c.len() == i,
                col_c.len() == i,
                row_c.len() == i,
        {
            prev.push(0);
            rk_c.push(0);
            info_c.push(iz);
            col_c.push(m_all());
            row_c.push(m_all());
        }
        let mut rk_valid: Vec<u64> = Vec::new();
        let mut info_valid: Vec<u64> = Vec::new();
        let nv = 33 * nw;
        for i in 0..nv
            invariant
                rk_valid.len() == i,
                info_valid.len() == i,
                forall|j: int| 0 <= j < i ==> #[trigger] rk_valid[j] == 0,
                forall|j: int| 0 <= j < i ==> #[trigger] info_valid[j] == 0,
        {
            rk_valid.push(0);
            info_valid.push(0);
        }
        // level 0 belongs to the target
        proof {
            assert(1 <= nw <= 8 && xl <= 64 * nw);
            assert forall|x2: int| 1 <= x2 < xl implies !vbit(rk_valid@, nw as int, 0, x2) && !vbit(
                info_valid@,
                nw as int,
                0,
                x2,
            ) by {
                let s = (x2 % 64) as u64;
                assert(rk_valid[x2 / 64] == 0 && info_valid[x2 / 64] == 0);
                assert((0u64 >> s) & 1u64 == 0u64) by (bit_vector);
            }
        }
        for x in 1..xl
            invariant
                xl == t.xl,
                t.target_ok(),
                1 <= nw <= 8,
                xl <= 64 * nw,
                n == 33 * xl,
                rk_c.len() == n,
                info_c.len() == n,
                col_c.len() == n,
                row_c.len() == n,
                rk_valid.len() == 33 * nw,
                info_valid.len() == 33 * nw,
                forall|x2: int| 1 <= x2 < xl && vbit(rk_valid@, nw as int, 0, x2) ==> x2 < x,
                forall|x2: int| 1 <= x2 < xl && vbit(info_valid@, nw as int, 0, x2) ==> x2 < x,
                forall|x2: int| 1 <= x2 < x ==> vbit(rk_valid@, nw as int, 0, x2) && vbit(info_valid@, nw as int, 0, x2),
                forall|x2: int| 1 <= x2 < x ==> #[trigger] rk_c[x2] == t.info0[x2].rk,
                forall|x2: int| 1 <= x2 < x ==> #[trigger] info_c[x2] == t.info0[x2],
                forall|x2: int| 1 <= x2 < x ==> #[trigger] col_c[x2] == t.col0[x2],
                forall|x2: int| 1 <= x2 < x ==> #[trigger] row_c[x2] == t.row0[x2],
        {
            rk_c.set(x, t.info0[x].rk);
            info_c.set(x, t.info0[x]);
            col_c.set(x, t.col0[x]);
            row_c.set(x, t.row0[x]);
            proof {
                assert(x < 512 ==> (x >> 6usize) == x / 64 && (x & 63usize) == x % 64) by (bit_vector);
                lemma_set_vbit(rk_valid@, nw as int, 0, x as int);
                lemma_set_vbit(info_valid@, nw as int, 0, x as int);
            }
            let w = x >> 6;
            let bit = 1u64 << ((x & 63) as u64);
            let rv = rk_valid[w];
            rk_valid.set(w, rv | bit);
            let iv = info_valid[w];
            info_valid.set(w, iv | bit);
        }
        let k = Kern {
            tg: t,
            r: 0,
            a: Vec::with_capacity(32),
            res,
            rest,
            u,
            assigned: 0,
            bsel: Vec::with_capacity(32),
            csel: Vec::with_capacity(32),
            nodes: 0,
            maxnodes: u64::MAX,
            aborted: false,
            found: false,
            sol_b: Vec::with_capacity(32),
            sol_c: Vec::with_capacity(32),
            grp: Vec::with_capacity(32),
            gsz: Vec::with_capacity(32),
            killer,
            fast_dead: true,
            lvl,
            prev,
            nw,
            rk_valid,
            info_valid,
            rk_c,
            info_c,
            col_c,
            row_c,
            tl: Vec::with_capacity(256),
            sl: Vec::with_capacity(256),
            dep: Ghost(0),
            hres: Ghost(Seq::empty().push(t.tx@)),
            hrest: Ghost(Seq::empty().push(t.txt@)),
        };
        proof {
            assert(k.dep@ == 0);
            assert forall|lv: int, x: int| 0 <= lv <= k.dep@ && 1 <= x < k.tg.xl implies #[trigger] k.rk_ok(lv, x) by {
                assert(k.tg.x0_ok(x));
                assert(lv == 0);
                assert(lv * k.tg.xl == 0) by (nonlinear_arith)
                    requires
                        lv == 0,
                ;
                assert(k.slot(lv, x) == x);
                assert(k.hres@[lv] == k.tg.tx@);
                assert(k.rk_c[x] == k.tg.info0[x].rk);
                let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                    k.tg.tx[x]@,
                    bas,
                    gk,
                    gr,
                    k.tg.info0[x].rk as nat,
                );
                assert(rank_witness(k.hres@[lv][x]@, bas, gk, gr, k.rk_c[k.slot(lv, x)] as nat));
            }
            assert forall|lv: int, x: int| 0 <= lv <= k.dep@ && 1 <= x < k.tg.xl implies #[trigger] k.inf_ok(lv, x) by {
                assert(k.info_c[x] == k.tg.info0[x] && k.col_c[x] == k.tg.col0[x] && k.row_c[x] == k.tg.row0[x]);
                assert(k.tg.x0_ok(x));
                assert(lv == 0);
                assert(lv * k.tg.xl == 0) by (nonlinear_arith)
                    requires
                        lv == 0,
                ;
                assert(k.slot(lv, x) == x);
                assert(k.hres@[lv] == k.tg.tx@);
                assert(k.hrest@[lv] == k.tg.txt@);
            }
        }
        k
    }

    /// ckern's load: the instance's first factors, the counts u, the groups of equal first factors, and the
    /// hyperplane count (false: some T(X) has rank above the number of terms that reach X, so no completion).
    pub fn load(&mut self, inst: &Vec<u16>) -> (ok: bool)
        requires
            old(self).tg.target_ok(),
            old(self).res.len() == old(self).tg.xl,
            old(self).rest.len() == old(self).tg.xl,
            old(self).u.len() == old(self).tg.xl,
            old(self).killer.len() == 33,
            old(self).cache_root(),
            inst.len() <= 32,
            forall|l: int| 0 <= l < inst.len() ==> 1 <= #[trigger] inst[l] < old(self).tg.xl,
        ensures
            final(self).tg == old(self).tg,
            final(self).state_ok(),
            final(self).cache_root(),
            final(self).r == inst.len(),
            final(self).a@ == inst@,
            final(self).assigned == 0,
            final(self).res@ == final(self).tg.tx@,
            final(self).rest@ == final(self).tg.txt@,
            !final(self).found,
            !final(self).aborted,
            final(self).maxnodes == old(self).maxnodes,
            final(self).fast_dead == old(self).fast_dead,
            forall|l: int| 0 <= l < inst.len() ==> #[trigger] grp_ok(inst@, final(self).grp@, l),
            !ok ==> final(self).no_completion(),
    {
        let ghost s_old = *self;
        reset_store(&mut self.res, &mut self.rest, &mut self.u, &mut self.lvl, &self.tg.tx, &self.tg.txt);
        let r = inst.len();
        self.r = r;
        terms_of(inst, &mut self.u, &self.tg, &mut self.a, &mut self.grp);
        zeros16(&mut self.bsel, r);
        zeros16(&mut self.csel, r);
        proof {
            assert forall|l: int| 0 <= l < self.grp.len() implies #[trigger] self.grp[l] <= l by {
                assert(grp_ok(inst@, self.grp@, l));
            }
        }
        group_sizes(&self.grp, &mut self.gsz);
        self.assigned = 0;
        self.nodes = 0;
        self.aborted = false;
        self.found = false;
        self.sol_b.clear();
        self.sol_c.clear();
        proof {
            assert forall|t: int| self.r <= t < 32 implies !#[trigger] abit(self.assigned, t) by {
                lemma_abit0(t);
            }
            assert forall|t: int| 0 <= t < self.r && #[trigger] abit(self.assigned, t) implies 1 <= self.bsel[t] < 512 && 1
                <= self.csel[t] < 512 by {
                lemma_abit0(t);
            }
            assert forall|x: int| 1 <= x < self.tg.xl implies #[trigger] self.x_ok(x) by {
                assert(self.tg.x0_ok(x));
                assert(self.res[x] == self.tg.tx[x]);
                assert(self.rest[x] == self.tg.txt[x]);
                assert forall|y: int| 0 <= y < 9 implies #[trigger] self.res[x]@[y] == resid32(self.tg.ts@, self.a@,
                    self.bsel@, self.csel@, self.assigned, x as u16, y, self.r as int) by {
                    lemma_resid0(self.tg.ts@, self.a@, self.bsel@, self.csel@, x as u16, y, self.r as int);
                }
            }
            assert forall|l: int| 0 <= l < self.r implies #[trigger] self.grp[l] < 32 by {
                assert(grp_ok(inst@, self.grp@, l));
            }
            s_old.lemma_entries_same(self, 0);
            assert forall|x: int| 1 <= x < self.tg.xl implies #[trigger] self.res[x]@ == self.hres@[self.lvl[x] as int][x]@ by {
            }
            assert forall|x: int| 1 <= x < self.tg.xl implies #[trigger] self.rest[x]@ == self.hrest@[self.lvl[x] as int][x]@ by {
            }
        }
        self.hyper_ok()
    }

    /// The hyperplane count: false when some T(X) has rank above the number of terms that reach X.
    fn hyper_ok(&self) -> (ok: bool)
        requires
            self.state_ok(),
            self.assigned == 0,
            self.res@ == self.tg.tx@,
        ensures
            !ok ==> self.no_completion(),
    {
        let xl = self.tg.xl;
        for x in 1..xl
            invariant
                self.state_ok(),
                xl == self.tg.xl,
                self.assigned == 0,
                self.res@ == self.tg.tx@,
        {
            if self.tg.info0[x].rk as i16 > self.u[x] {
                proof {
                    assert(self.tg.x0_ok(x as int));
                    assert(self.x_ok(x as int));
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                        self.tg.tx[x as int]@,
                        bas,
                        gk,
                        gr,
                        self.tg.info0[x as int].rk as nat,
                    );
                    assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                        completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) implies !is_decomp32(
                        self.tg.ts@,
                        self.a@,
                        b2,
                        c2,
                        self.r as int,
                    ) by {
                        if is_decomp32(self.tg.ts@, self.a@, b2, c2, self.r as int) {
                            lemma_count_sound32(self.tg.ts@, self.a@, self.bsel@, self.csel@, self.assigned, b2, c2,
                                self.r as int, x as u16, self.res[x as int]@, bas, gk, gr, self.tg.info0[x as int].rk as nat);
                        }
                    }
                }
                return false;
            }
        }
        true
    }
}

impl Kern {
    /// The functionals lst, with their Infos and masks at the root, are fs.
    pub open spec fn idx_ok(&self, lst: Seq<u32>, fs: Seq<Fun>) -> bool {
        &&& lst.len() == fs.len()
        &&& forall|i: int| 0 <= i < lst.len() ==> (#[trigger] lst[i] as int) < self.tg.xl && fs[i].x as int == lst[i]
            as int && fs[i].inf == self.tg.info0[lst[i] as int] && fs[i].col == self.tg.col0[lst[i] as int] && fs[i].row
            == self.tg.row0[lst[i] as int]
    }

    /// The functionals in sel that the first factor of term l reaches, in increasing order, into lst: the tight or the
    /// slack-1 functionals of term l at the root (ckern's extraction loops in root_alive), with ghost copies of their
    /// Infos and masks.
    fn root_funs(&self, l: usize, sel: &M512, tight: bool, lst: &mut Vec<u32>) -> (fs: Ghost<Seq<Fun>>)
        requires
            self.state_ok(),
            self.assigned == 0,
            self.res@ == self.tg.tx@,
            self.rest@ == self.tg.txt@,
            l < self.r,
            forall|v: int| #[trigger] mbit(*sel, v) ==> 1 <= v < self.tg.xl && (if tight {
                self.u[v] - self.tg.info0[v].rk == 0
            } else {
                self.u[v] - self.tg.info0[v].rk == 1
            }),
        ensures
            self.idx_ok(final(lst)@, fs@),
            forall|i: int| 0 <= i < fs@.len() ==> #[trigger] self.fun_ok(fs@[i], l as int, tight),
    {
        let xm = &self.tg.xs_mask[self.a[l] as usize];
        proof {
            assert(1 <= self.a[l as int] < self.tg.xl);
        }
        lst.clear();
        let ghost mut fs: Seq<Fun> = Seq::empty();
        let mut w: usize = 0;
        while w < 8
            invariant
                w <= 8,
                self.state_ok(),
                self.assigned == 0,
                self.res@ == self.tg.tx@,
                self.rest@ == self.tg.txt@,
                l < self.r,
                1 <= self.a[l as int] < self.tg.xl,
                *xm == self.tg.xs_mask[self.a[l as int] as int],
                forall|v: int| #[trigger] mbit(*sel, v) ==> 1 <= v < self.tg.xl && (if tight {
                    self.u[v] - self.tg.info0[v].rk == 0
                } else {
                    self.u[v] - self.tg.info0[v].rk == 1
                }),
                self.idx_ok(lst@, fs),
                forall|i: int| 0 <= i < fs.len() ==> #[trigger] self.fun_ok(fs[i], l as int, tight),
            decreases 8 - w,
        {
            let both = sel[w] & xm[w];
            proof {
                lemma_wbit_and(sel[w as int], xm[w as int]);
            }
            let mut bits = both;
            while bits != 0
                invariant
                    w < 8,
                    self.state_ok(),
                    self.assigned == 0,
                    self.res@ == self.tg.tx@,
                    self.rest@ == self.tg.txt@,
                    l < self.r,
                    1 <= self.a[l as int] < self.tg.xl,
                    *xm == self.tg.xs_mask[self.a[l as int] as int],
                    forall|v: int| #[trigger] mbit(*sel, v) ==> 1 <= v < self.tg.xl && (if tight {
                        self.u[v] - self.tg.info0[v].rk == 0
                    } else {
                        self.u[v] - self.tg.info0[v].rk == 1
                    }),
                    forall|i: int| #[trigger] wbit(bits, i) ==> wbit(both, i),
                    forall|i: int| #[trigger] wbit(both, i) == (wbit(sel[w as int], i) && wbit(xm[w as int], i)),
                    self.idx_ok(lst@, fs),
                    forall|i: int| 0 <= i < fs.len() ==> #[trigger] self.fun_ok(fs[i], l as int, tight),
                decreases bits,
            {
                proof {
                    lemma_lowest(bits);
                    lemma_split64(w as int, vstd::std_specs::bits::u64_trailing_zeros(bits) as int);
                }
                let t = bits.trailing_zeros();
                let x = 64 * w + t as usize;
                proof {
                    assert(wbit(both, t as int));
                    assert(mbit(*sel, x as int) && mbit(*xm, x as int));
                    assert(1 <= x < self.tg.xl && dot(self.a[l as int], x as u16));
                    assert(self.tg.x0_ok(x as int));
                    assert(self.res[x as int] == self.tg.tx[x as int]);
                    assert(self.rest[x as int] == self.tg.txt[x as int]);
                }
                bits = bits & (bits - 1);
                let ghost f = Fun {
                    x: x as u16,
                    inf: self.tg.info0[x as int],
                    col: self.tg.col0[x as int],
                    row: self.tg.row0[x as int],
                };
                proof {
                    assert(self.x_ok(x as int));
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                        self.tg.tx[x as int]@,
                        bas,
                        gk,
                        gr,
                        self.tg.info0[x as int].rk as nat,
                    );
                    if tight {
                        assert(rank_witness(self.res[x as int]@, bas, gk, gr, self.u[x as int] as nat));
                    } else {
                        assert(rank_witness(self.res[x as int]@, bas, gk, gr, (self.u[x as int] - 1) as nat));
                    }
                    assert(self.fun_ok(f, l as int, tight));
                }
                let ghost lst0 = lst@;
                let ghost fs0 = fs;
                lst.push(x as u32);
                proof {
                    fs = fs.push(f);
                    assert forall|i: int| 0 <= i < lst@.len() implies (#[trigger] lst@[i] as int) < self.tg.xl && fs[i].x
                        as int == lst@[i] as int && fs[i].inf == self.tg.info0[lst@[i] as int] && fs[i].col
                        == self.tg.col0[lst@[i] as int] && fs[i].row == self.tg.row0[lst@[i] as int] by {
                        if i < lst0.len() {
                            assert(lst@[i] == lst0[i] && fs[i] == fs0[i]);
                        }
                    }
                    assert forall|i: int| 0 <= i < fs.len() implies #[trigger] self.fun_ok(fs[i], l as int, tight) by {
                        if i < fs0.len() {
                            assert(fs[i] == fs0[i]);
                        }
                    }
                }
            }
            w = w + 1;
        }
        Ghost(fs)
    }

    /// The root test of term l: is there a pair (b, c), both nonzero, that passes the filters of the tight functionals
    /// tm and the slack-1 functionals sm that its first factor reaches?
    #[verifier::loop_isolation(false)]
    fn root_term(&self, l: usize, tm: &M512, sm: &M512, tl: &mut Vec<u32>, sl: &mut Vec<u32>) -> (found: bool)
        requires
            self.state_ok(),
            self.assigned == 0,
            self.res@ == self.tg.tx@,
            self.rest@ == self.tg.txt@,
            l < self.r,
            forall|v: int| #[trigger] mbit(*tm, v) ==> 1 <= v < self.tg.xl && self.u[v] - self.tg.info0[v].rk == 0,
            forall|v: int| #[trigger] mbit(*sm, v) ==> 1 <= v < self.tg.xl && self.u[v] - self.tg.info0[v].rk == 1,
        ensures
            !found ==> self.no_completion(),
    {
        let gt = self.root_funs(l, tm, true, tl);
        let gs = self.root_funs(l, sm, false, sl);
        let ghost tls = gt@;
        let ghost sls = gs@;
        proof {
            lemma_abit0(l as int);
            assert(self.funs_ok(tls, sls, l as int));
        }
        let mut c0 = m_all();
        let mut bl = m_all();
        for i in 0..tl.len()
            invariant
                self.idx_ok(tl@, tls),
                forall|b: u16, c: u16| #[trigger] self.pair_ok(tls, sls, b, c) ==> mbit(c0, c as int) && mbit(
                    bl,
                    b as int,
                ),
        {
            proof {
                assert(self.tg.row0[tl[i as int] as int] == tls[i as int].row && self.tg.col0[tl[i as int] as int]
                    == tls[i as int].col);
                assert forall|b: u16, c: u16| #[trigger] self.pair_ok(tls, sls, b, c) implies mbit(
                    tls[i as int].row,
                    c as int,
                ) && mbit(tls[i as int].col, b as int) by {
                    assert(self.tight_ok(tls[i as int], b, c));
                }
            }
            m_and(&mut c0, &self.tg.row0[tl[i] as usize]);
            m_and(&mut bl, &self.tg.col0[tl[i] as usize]);
        }
        m_clear0(&mut bl);
        m_clear0(&mut c0);
        let mut found = false;
        let mut w: usize = 0;
        while w < 8 && !found
            invariant
                w <= 8,
                !found ==> forall|b: u16, c: u16| #[trigger] self.pair_ok(tls, sls, b, c) ==> b as int / 64 >= w,
            decreases 8 - w,
        {
            let mut bits = bl[w];
            proof {
                assert forall|b: u16, c: u16| #[trigger] self.pair_ok(tls, sls, b, c) implies passed(
                    b as int,
                    w as int,
                    bits,
                ) == (b as int / 64 < w) by {
                    lemma_passed_word(bl, w as int, b as int);
                }
            }
            while bits != 0 && !found
                invariant
                    w < 8,
                    !found ==> forall|b: u16, c: u16| #[trigger] self.pair_ok(tls, sls, b, c) ==> !passed(
                        b as int,
                        w as int,
                        bits,
                    ),
                decreases bits,
            {
                proof {
                    lemma_passed_step(w as int, bits);
                }
                let t = bits.trailing_zeros();
                let b = 64 * w + t as usize;
                bits = bits & (bits - 1);
                let mut cb = c0;
                for i in 0..tl.len()
                    invariant
                        self.idx_ok(tl@, tls),
                        b < 512,
                        forall|c: u16| #[trigger] self.pair_ok(tls, sls, b as u16, c) ==> mbit(cb, c as int),
                {
                    proof {
                        assert(self.fun_ok(tls[i as int], l as int, true));
                        assert(self.tg.info0[tl[i as int] as int] == tls[i as int].inf);
                    }
                    let x = info_pre_x(
                        &self.tg.info0[tl[i] as usize],
                        b as u16,
                        Ghost(self.res[tls[i as int].x as int]@),
                        Ghost(self.rest[tls[i as int].x as int]@),
                    );
                    proof {
                        assert forall|c: u16| #[trigger] self.pair_ok(tls, sls, b as u16, c) implies !mbit(
                            self.tg.hyp0[x as int],
                            c as int,
                        ) by {
                            assert(self.tight_ok(tls[i as int], b as u16, c));
                            assert(dotn(c, x, 9));
                        }
                    }
                    m_andn(&mut cb, &self.tg.hyp0[x as usize]);
                }
                if !m_is_zero(&cb) {
                    for i in 0..sl.len()
                        invariant
                            self.idx_ok(sl@, sls),
                            b < 512,
                            forall|c: u16| #[trigger] self.pair_ok(tls, sls, b as u16, c) ==> mbit(cb, c as int),
                    {
                        proof {
                            assert(self.tg.row0[sl[i as int] as int] == sls[i as int].row
                                && self.tg.col0[sl[i as int] as int] == sls[i as int].col);
                        }
                        if !m_tst(&self.tg.col0[sl[i] as usize], b) {
                            proof {
                                assert forall|c: u16| #[trigger] self.pair_ok(tls, sls, b as u16, c) implies mbit(
                                    sls[i as int].row,
                                    c as int,
                                ) by {
                                    assert(slack_ok(sls[i as int], b as u16, c));
                                }
                            }
                            m_and(&mut cb, &self.tg.row0[sl[i] as usize]);
                        }
                    }
                    if !m_is_zero(&cb) {
                        found = true;
                    }
                }
                proof {
                    assert forall|b2: u16, c: u16| #[trigger] self.pair_ok(tls, sls, b2, c) && !found implies !passed(
                        b2 as int,
                        w as int,
                        bits,
                    ) by {
                        if b2 as int == b as int {
                            assert(b2 == b as u16);
                            assert(self.pair_ok(tls, sls, b as u16, c));
                            assert(mbit(cb, c as int));
                        }
                    }
                }
            }
            proof {
                assert forall|b: u16, c: u16| #[trigger] self.pair_ok(tls, sls, b, c) && !found implies b as int / 64 >= w
                    + 1 by {
                    lemma_passed_word(bl, w as int, b as int);
                }
            }
            w = w + 1;
        }
        proof {
            if !found {
                assert forall|b: u16, c: u16| !#[trigger] self.pair_ok(tls, sls, b, c) by {
                }
                self.lemma_no_pair(l as int, tls, sls);
            }
        }
        found
    }

    /// ckern's root_alive: after load, does every term have a pair (b, c), both nonzero, that passes the filters of the
    /// tight and slack-1 functionals through its first factor?  false only when no completion is a decomposition.
    /// Changes: the two lists of functionals come from the caller (solve lends the kernel's tl and sl); the search for
    /// a pair stops with a flag; the term test is a function of its own.
    pub fn root_alive(&self, tl: &mut Vec<u32>, sl: &mut Vec<u32>) -> (alive: bool)
        requires
            self.state_ok(),
            self.assigned == 0,
            self.res@ == self.tg.tx@,
            self.rest@ == self.tg.txt@,
        ensures
            !alive ==> self.no_completion(),
    {
        let xl = self.tg.xl;
        let mut tm = m_none();
        let mut sm = m_none();
        for x in 1..xl
            invariant
                xl == self.tg.xl,
                self.state_ok(),
                forall|v: int| #[trigger] mbit(tm, v) ==> 1 <= v < xl && self.u[v] - self.tg.info0[v].rk == 0,
                forall|v: int| #[trigger] mbit(sm, v) ==> 1 <= v < xl && self.u[v] - self.tg.info0[v].rk == 1,
        {
            proof {
                assert(self.x_ok(x as int));
                lemma_ccount_bound(reaches(self.a@, self.assigned, x as u16), self.r as int);
                assert(self.tg.x0_ok(x as int));
                assert(self.tg.info0[x as int].rk <= 9) by {
                    assert(info_ok(self.tg.info0[x as int], self.tg.tx[x as int]@, self.tg.txt[x as int]@));
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                        self.tg.tx[x as int]@,
                        bas,
                        gk,
                        gr,
                        self.tg.info0[x as int].rk as nat,
                    );
                    lemma_count_nz_bound(bas, 9);
                }
            }
            let s = self.u[x] - self.tg.info0[x].rk as i16;
            if s == 0 {
                m_set(&mut tm, x);
            } else if s == 1 {
                m_set(&mut sm, x);
            }
        }
        let mut l: usize = 0;
        while l < self.r
            invariant
                l <= self.r,
                self.state_ok(),
                self.assigned == 0,
                self.res@ == self.tg.tx@,
                self.rest@ == self.tg.txt@,
                xl == self.tg.xl,
                forall|v: int| #[trigger] mbit(tm, v) ==> 1 <= v < xl && self.u[v] - self.tg.info0[v].rk == 0,
                forall|v: int| #[trigger] mbit(sm, v) ==> 1 <= v < xl && self.u[v] - self.tg.info0[v].rk == 1,
            decreases self.r - l,
        {
            if self.grp[l] as usize == l {
                if !self.root_term(l, &tm, &sm, tl, sl) {
                    return false;
                }
            }
            l = l + 1;
        }
        true
    }
}

impl Kern {
    /// The verified kernel on one instance, without the symmetry and the order of equal first factors: load with the
    /// hyperplane count, the root test, the search.  The result: 0 (hyperplane count), 1 (root test), 2 (search): no
    /// decomposition of the target has the first factors inst; 3: a decomposition was found; 4: the search was aborted
    /// at maxnodes nodes.
    pub fn solve(&mut self, inst: &Vec<u16>) -> (v: u8)
        requires
            old(self).tg.target_ok(),
            old(self).res.len() == old(self).tg.xl,
            old(self).rest.len() == old(self).tg.xl,
            old(self).u.len() == old(self).tg.xl,
            old(self).killer.len() == 33,
            old(self).cache_root(),
            inst.len() <= 32,
            forall|l: int| 0 <= l < inst.len() ==> 1 <= #[trigger] inst[l] < old(self).tg.xl,
        ensures
            v <= 4,
            final(self).cache_root(),
            final(self).tg == old(self).tg,
            final(self).res.len() == final(self).tg.xl,
            final(self).rest.len() == final(self).tg.xl,
            final(self).u.len() == final(self).tg.xl,
            final(self).killer.len() == 33,
            final(self).maxnodes == old(self).maxnodes,
            v <= 2 ==> forall|b2: Seq<u16>, c2: Seq<u16>|
                b2.len() == inst.len() && c2.len() == inst.len() && (forall|t: int| 0 <= t < inst.len() ==> 1
                    <= #[trigger] b2[t] < 512 && 1 <= c2[t] < 512) ==> !#[trigger] is_decomp32(
                    old(self).tg.ts@,
                    inst@,
                    b2,
                    c2,
                    inst.len() as int,
                ),
            v == 3 ==> final(self).sol_valid(),
            v == 3 ==> decomp_on(
                old(self).tg.ts@,
                inst@,
                final(self).sol_b@,
                final(self).sol_c@,
                inst.len() as int,
                old(self).tg.xl as int,
            ),
            v == 3 && outer_slices_zero(old(self).tg.ts@, old(self).tg.xl as int) ==> is_decomp32(
                old(self).tg.ts@,
                inst@,
                final(self).sol_b@,
                final(self).sol_c@,
                inst.len() as int,
            ),
    {
        let ghost t0 = self.tg;
        if !self.load(inst) {
            proof {
                self.lemma_root_theorem(inst@);
            }
            return 0;
        }
        // the root test borrows the kernel's lists tl and sl (ckern's root_alive uses them too)
        let ghost s_load = *self;
        let mut tl: Vec<u32> = Vec::new();
        let mut sl: Vec<u32> = Vec::new();
        std::mem::swap(&mut tl, &mut self.tl);
        std::mem::swap(&mut sl, &mut self.sl);
        proof {
            s_load.lemma_same_data(self);
        }
        let alive = self.root_alive(&mut tl, &mut sl);
        let ghost s_root = *self;
        std::mem::swap(&mut tl, &mut self.tl);
        std::mem::swap(&mut sl, &mut self.sl);
        proof {
            s_load.lemma_same_data(self);
            s_load.lemma_cache_same(self);
        }
        if !alive {
            proof {
                assert(s_root.no_completion());
                assert(self.no_completion());
                self.lemma_root_theorem(inst@);
            }
            return 1;
        }
        let ghost s0 = *self;
        proof {
            lemma_nfree0(self.r as int);
        }
        self.dfs(0);
        if self.found {
            proof {
                if outer_slices_zero(self.tg.ts@, self.tg.xl as int) {
                    lemma_decomp_on_full(
                        self.tg.ts@,
                        self.a@,
                        self.sol_b@,
                        self.sol_c@,
                        self.r as int,
                        self.tg.xl as int,
                    );
                }
            }
            3
        } else if self.aborted {
            4
        } else {
            proof {
                s0.lemma_root_theorem_sorted(inst@);
            }
            2
        }
    }

    /// The kernel as ipenum calls ckern at a leaf (classes/ipenum.rs, Search::leaf): load with the hyperplane count,
    /// then the search, without the root test.  The results and their claims are those of `solve`; 1 does not occur.
    pub fn solve_noroot(&mut self, inst: &Vec<u16>) -> (v: u8)
        requires
            old(self).tg.target_ok(),
            old(self).res.len() == old(self).tg.xl,
            old(self).rest.len() == old(self).tg.xl,
            old(self).u.len() == old(self).tg.xl,
            old(self).killer.len() == 33,
            old(self).cache_root(),
            inst.len() <= 32,
            forall|l: int| 0 <= l < inst.len() ==> 1 <= #[trigger] inst[l] < old(self).tg.xl,
        ensures
            v <= 4,
            v != 1,
            final(self).cache_root(),
            final(self).tg == old(self).tg,
            final(self).res.len() == final(self).tg.xl,
            final(self).rest.len() == final(self).tg.xl,
            final(self).u.len() == final(self).tg.xl,
            final(self).killer.len() == 33,
            final(self).maxnodes == old(self).maxnodes,
            v <= 2 ==> forall|b2: Seq<u16>, c2: Seq<u16>|
                b2.len() == inst.len() && c2.len() == inst.len() && (forall|t: int| 0 <= t < inst.len() ==> 1
                    <= #[trigger] b2[t] < 512 && 1 <= c2[t] < 512) ==> !#[trigger] is_decomp32(
                    old(self).tg.ts@,
                    inst@,
                    b2,
                    c2,
                    inst.len() as int,
                ),
            v == 3 ==> final(self).sol_valid(),
            v == 3 ==> decomp_on(
                old(self).tg.ts@,
                inst@,
                final(self).sol_b@,
                final(self).sol_c@,
                inst.len() as int,
                old(self).tg.xl as int,
            ),
            v == 3 && outer_slices_zero(old(self).tg.ts@, old(self).tg.xl as int) ==> is_decomp32(
                old(self).tg.ts@,
                inst@,
                final(self).sol_b@,
                final(self).sol_c@,
                inst.len() as int,
            ),
    {
        if !self.load(inst) {
            proof {
                self.lemma_root_theorem(inst@);
            }
            return 0;
        }
        let ghost s0 = *self;
        proof {
            lemma_nfree0(self.r as int);
        }
        self.dfs(0);
        if self.found {
            proof {
                if outer_slices_zero(self.tg.ts@, self.tg.xl as int) {
                    lemma_decomp_on_full(
                        self.tg.ts@,
                        self.a@,
                        self.sol_b@,
                        self.sol_c@,
                        self.r as int,
                        self.tg.xl as int,
                    );
                }
            }
            3
        } else if self.aborted {
            4
        } else {
            proof {
                s0.lemma_root_theorem_sorted(inst@);
            }
            2
        }
    }

    /// At the root (no term assigned), no sorted completion means no decomposition with nonzero b and c: a
    /// decomposition can be sorted (lemma_sort).
    proof fn lemma_root_theorem_sorted(&self, inst: Seq<u16>)
        requires
            self.state_ok(),
            self.assigned == 0,
            self.a@ == inst,
            self.r == inst.len(),
            self.no_sorted_completion(),
        ensures
            forall|b2: Seq<u16>, c2: Seq<u16>|
                b2.len() == inst.len() && c2.len() == inst.len() && (forall|t: int| 0 <= t < inst.len() ==> 1
                    <= #[trigger] b2[t] < 512 && 1 <= c2[t] < 512) ==> !#[trigger] is_decomp32(
                    self.tg.ts@,
                    inst,
                    b2,
                    c2,
                    inst.len() as int,
                ),
    {
        assert forall|b2: Seq<u16>, c2: Seq<u16>|
            b2.len() == inst.len() && c2.len() == inst.len() && (forall|t: int| 0 <= t < inst.len() ==> 1
                <= #[trigger] b2[t] < 512 && 1 <= c2[t] < 512) implies !#[trigger] is_decomp32(
            self.tg.ts@,
            inst,
            b2,
            c2,
            inst.len() as int,
        ) by {
            if is_decomp32(self.tg.ts@, inst, b2, c2, inst.len() as int) {
                let r = self.r as int;
                assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] b2[t] < 512 && 1 <= c2[t] < 512 by {
                    assert(1 <= b2[t] < 512 && 1 <= c2[t] < 512);
                }
                let (b3, c3) = lemma_sort(self.tg.ts@, inst, b2, c2, r);
                assert forall|t: int| 0 <= t < self.r && abit(0u32, t) implies #[trigger] b3[t] == self.bsel@[t] by {
                    lemma_abit0(t);
                }
                assert forall|t: int| 0 <= t < self.r && abit(0u32, t) implies #[trigger] c3[t] == self.csel@[t] by {
                    lemma_abit0(t);
                }
                assert forall|t: int| 0 <= t < self.r implies 1 <= #[trigger] c3[t] < 512 by {
                    assert(1 <= b3[t] < 512 && 1 <= c3[t] < 512);
                }
                assert(completes32(self.bsel@, self.csel@, self.assigned, b3, c3, self.r as int));
            }
        }
    }

    /// At the root (no term assigned), no completion means no decomposition with nonzero b and c.
    proof fn lemma_root_theorem(&self, inst: Seq<u16>)
        requires
            self.state_ok(),
            self.assigned == 0,
            self.a@ == inst,
            self.r == inst.len(),
            self.no_completion(),
        ensures
            forall|b2: Seq<u16>, c2: Seq<u16>|
                b2.len() == inst.len() && c2.len() == inst.len() && (forall|t: int| 0 <= t < inst.len() ==> 1
                    <= #[trigger] b2[t] < 512 && 1 <= c2[t] < 512) ==> !#[trigger] is_decomp32(
                    self.tg.ts@,
                    inst,
                    b2,
                    c2,
                    inst.len() as int,
                ),
    {
        assert forall|b2: Seq<u16>, c2: Seq<u16>|
            b2.len() == inst.len() && c2.len() == inst.len() && (forall|t: int| 0 <= t < inst.len() ==> 1
                <= #[trigger] b2[t] < 512 && 1 <= c2[t] < 512) implies !#[trigger] is_decomp32(
            self.tg.ts@,
            inst,
            b2,
            c2,
            inst.len() as int,
        ) by {
            assert forall|t: int| 0 <= t < self.r && abit(0u32, t) implies #[trigger] b2[t] == self.bsel@[t] by {
                lemma_abit0(t);
            }
            assert forall|t: int| 0 <= t < self.r && abit(0u32, t) implies #[trigger] c2[t] == self.csel@[t] by {
                lemma_abit0(t);
            }
            assert forall|t: int| 0 <= t < self.r implies 1 <= #[trigger] c2[t] < 512 by {
                assert(1 <= b2[t] < 512 && 1 <= c2[t] < 512);
            }
            assert(completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int));
        }
    }
}

/// ckern's Info::zero.
fn info_zero() -> Info {
    Info {
        rk: 0,
        ncb: 0,
        nrb: 0,
        nlk: 0,
        nrk: 0,
        cb: [0u16; 9],
        cc: [0u16; 9],
        ch: [0u8; 9],
        rb: [0u16; 9],
        rc: [0u16; 9],
        rh: [0u8; 9],
        lker: [0u16; 9],
        rker: [0u16; 9],
    }
}

/// Setting the bit of (lv, x) in a valid set sets that bit and keeps the others.
pub proof fn lemma_set_vbit(v: Seq<u64>, nw: int, lv: int, x: int)
    requires
        1 <= nw <= 8,
        0 <= lv < 33,
        0 <= x < 64 * nw,
        v.len() == 33 * nw,
    ensures
        ({
            let w = lv * nw + x / 64;
            let v2 = v.update(w, v[w] | (1u64 << ((x % 64) as u64)));
            &&& 0 <= w < v.len()
            &&& vbit(v2, nw, lv, x)
            &&& forall|lv2: int, x2: int| 0 <= lv2 < 33 && 0 <= x2 < 64 * nw && (lv2 != lv || x2 != x) ==> #[trigger] vbit(
                v2,
                nw,
                lv2,
                x2,
            ) == vbit(v, nw, lv2, x2)
        }),
{
    let w = lv * nw + x / 64;
    let s = (x % 64) as u64;
    lemma_slot_div(lv, x / 64, nw, 33);
    let v2 = v.update(w, v[w] | (1u64 << s));
    let y = v[w];
    assert(s < 64 ==> (((y | (1u64 << s)) >> s) & 1u64) == 1u64) by (bit_vector);
    assert forall|lv2: int, x2: int| 0 <= lv2 < 33 && 0 <= x2 < 64 * nw && (lv2 != lv || x2 != x) implies #[trigger] vbit(
        v2,
        nw,
        lv2,
        x2,
    ) == vbit(v, nw, lv2, x2) by {
        let w2 = lv2 * nw + x2 / 64;
        lemma_slot_div(lv2, x2 / 64, nw, 33);
        if w2 == w {
            lemma_slot_eq(lv, x / 64, lv2, x2 / 64, nw);
            let s2 = (x2 % 64) as u64;
            assert(x2 == 64 * (x2 / 64) + x2 % 64);
            assert(x == 64 * (x / 64) + x % 64);
            assert(s2 != s);
            assert(s < 64 && s2 < 64 && s2 != s ==> ((((y | (1u64 << s)) >> s2) & 1u64) == ((y >> s2) & 1u64))) by (bit_vector);
        }
    }
}

/// Slots: lv * n + q with q < n lies in [0, L n).
pub proof fn lemma_slot_div(lv: int, q: int, n: int, big: int)
    requires
        0 <= lv < big,
        0 <= q < n,
    ensures
        0 <= lv * n + q < big * n,
{
    assert(0 <= lv * n + q < big * n) by (nonlinear_arith)
        requires
            0 <= lv < big,
            0 <= q < n,
    ;
}

/// Slots are distinct: lv n + q = lv2 n + q2 with q, q2 < n gives lv = lv2 and q = q2.
pub proof fn lemma_slot_eq(lv: int, q: int, lv2: int, q2: int, n: int)
    requires
        0 <= lv,
        0 <= lv2,
        0 <= q < n,
        0 <= q2 < n,
        lv * n + q == lv2 * n + q2,
    ensures
        lv == lv2,
        q == q2,
{
    if lv < lv2 {
        assert(lv * n + q < lv2 * n) by (nonlinear_arith)
            requires
                lv < lv2,
                0 <= q < n,
        ;
    } else if lv2 < lv {
        assert(lv2 * n + q2 < lv * n) by (nonlinear_arith)
            requires
                lv2 < lv,
                0 <= q2 < n,
        ;
    }
}

/// v to r zeros, in its own memory (ckern's bsel and csel are arrays of fixed size).
fn zeros16(v: &mut Vec<u16>, r: usize)
    ensures
        final(v).len() == r,
        forall|i: int| 0 <= i < r ==> #[trigger] final(v)[i] == 0,
{
    v.clear();
    for l in 0..r
        invariant
            v.len() == l,
            forall|i: int| 0 <= i < l ==> #[trigger] v[i] == 0,
    {
        v.push(0);
    }
}

/// The number of terms in each group (ckern's gsz), into gsz.
fn group_sizes(grp: &Vec<u8>, gsz: &mut Vec<u8>)
    requires
        grp.len() <= 32,
        forall|l: int| 0 <= l < grp.len() ==> #[trigger] grp[l] <= l,
    ensures
        final(gsz).len() == grp.len(),
        forall|g: int| 0 <= g < grp.len() ==> #[trigger] final(gsz)[g] as int == ccount(grpf(grp@, g), grp.len()
            as int),
{
    let r = grp.len();
    gsz.clear();
    for l in 0..r
        invariant
            gsz.len() == l,
            forall|g: int| 0 <= g < l ==> #[trigger] gsz[g] == 0,
    {
        gsz.push(0);
    }
    for l in 0..r
        invariant
            r == grp.len(),
            r <= 32,
            gsz.len() == r,
            forall|l1: int| 0 <= l1 < grp.len() ==> #[trigger] grp[l1] <= l1,
            forall|g: int| 0 <= g < r ==> #[trigger] gsz[g] as int == ccount(grpf(grp@, g), l as int),
    {
        let g = grp[l] as usize;
        proof {
            assert(grp[l as int] <= l);
            assert forall|g2: int| 0 <= g2 < r implies #[trigger] gsz[g2] <= l by {
                lemma_ccount_bound(grpf(grp@, g2), l as int);
            }
        }
        let v = gsz[g];
        gsz.set(g, v + 1);
    }
}

/// res and rest to T(X), u to 0 (ckern's copy_from_slice and its loop over u).
fn reset_store(res: &mut Vec<[u16; 9]>, rest: &mut Vec<[u16; 9]>, u: &mut Vec<i16>, lvl: &mut Vec<u8>, tx: &Vec<
    [u16; 9]>, txt: &Vec<[u16; 9]>)
    requires
        old(res).len() == tx.len(),
        old(rest).len() == tx.len(),
        old(u).len() == tx.len(),
        old(lvl).len() == tx.len(),
        txt.len() == tx.len(),
    ensures
        final(res)@ == tx@,
        final(rest)@ == txt@,
        final(u).len() == tx.len(),
        forall|x: int| 0 <= x < tx.len() ==> #[trigger] final(u)[x] == 0,
        final(lvl).len() == tx.len(),
        forall|x: int| 0 <= x < tx.len() ==> #[trigger] final(lvl)[x] == 0,
{
    let xl = tx.len();
    for x in 0..xl
        invariant
            xl == tx.len(),
            txt.len() == xl,
            res.len() == xl,
            rest.len() == xl,
            u.len() == xl,
            lvl.len() == xl,
            forall|x2: int| 0 <= x2 < x ==> #[trigger] res[x2] == tx[x2],
            forall|x2: int| 0 <= x2 < x ==> #[trigger] rest[x2] == txt[x2],
            forall|x2: int| 0 <= x2 < x ==> #[trigger] u[x2] == 0,
            forall|x2: int| 0 <= x2 < x ==> #[trigger] lvl[x2] == 0,
    {
        res.set(x, tx[x]);
        rest.set(x, txt[x]);
        u.set(x, 0);
        lvl.set(x, 0);
    }
    proof {
        assert(res@ =~= tx@);
        assert(rest@ =~= txt@);
    }
}

/// The group of term l: the first term with its first factor (ckern's loop over l2 < l).
fn group_of(inst: &Vec<u16>, grp: &Vec<u8>, l: usize) -> (g: u8)
    requires
        l < inst.len() <= 32,
        grp.len() == l,
        forall|l1: int| 0 <= l1 < l ==> #[trigger] grp_ok(inst@, grp@, l1),
    ensures
        grp_ok(inst@, grp@.push(g), l as int),
{
    let al = inst[l];
    let mut g = l as u8;
    let mut l2: usize = 0;
    let mut done = false;
    while l2 < l && !done
        invariant
            l2 <= l,
            l < inst.len() <= 32,
            grp.len() == l,
            al == inst[l as int],
            forall|l1: int| 0 <= l1 < l ==> #[trigger] grp_ok(inst@, grp@, l1),
            done ==> (g as int) < l && inst[g as int] == al && forall|l3: int| 0 <= l3 < g ==> inst[l3] != al,
            !done ==> g == l && forall|l3: int| 0 <= l3 < l2 ==> inst[l3] != al,
        decreases l - l2,
    {
        if inst[l2] == al {
            g = grp[l2];
            proof {
                assert(grp_ok(inst@, grp@, l2 as int));
                if (grp[l2 as int] as int) < (l2 as int) {
                    assert(inst[grp[l2 as int] as int] != al);
                }
            }
            done = true;
        }
        l2 = l2 + 1;
    }
    proof {
        let gs = grp@.push(g);
        assert(gs[l as int] == g);
    }
    g
}

/// One more term with first factor v: u[x] + 1 for every x it reaches (ckern's loop over xs_of[v]).
fn add_term(u: &mut Vec<i16>, xs: &Vec<u16>, xl: usize)
    requires
        old(u).len() == xl,
        forall|i: int| 0 <= i < xs.len() ==> 1 <= #[trigger] xs[i] < xl,
        forall|i: int, j: int| 0 <= i < j < xs.len() ==> #[trigger] xs[i] < #[trigger] xs[j],
        forall|x: int| 0 <= x < xl ==> 0 <= #[trigger] old(u)[x] <= 31,
    ensures
        final(u).len() == xl,
        forall|x: int| 0 <= x < xl ==> #[trigger] final(u)[x] == (if crate::resid::among(xs@, xs.len() as int, x) {
            old(u)[x] + 1
        } else {
            old(u)[x] as int
        }),
{
    let ghost u0 = u@;
    let n = xs.len();
    for i in 0..n
        invariant
            n == xs.len(),
            u.len() == xl,
            u0.len() == xl,
            forall|i2: int| 0 <= i2 < xs.len() ==> 1 <= #[trigger] xs[i2] < xl,
            forall|i2: int, j: int| 0 <= i2 < j < xs.len() ==> #[trigger] xs[i2] < #[trigger] xs[j],
            forall|x: int| 0 <= x < xl ==> 0 <= #[trigger] u0[x] <= 31,
            forall|x: int| 0 <= x < xl ==> #[trigger] u[x] == (if crate::resid::among(xs@, i as int, x) {
                u0[x] + 1
            } else {
                u0[x] as int
            }),
    {
        let x = xs[i] as usize;
        proof {
            assert(1 <= xs[i as int] < xl);
            assert(!crate::resid::among(xs@, i as int, x as int)) by {
                if crate::resid::among(xs@, i as int, x as int) {
                    let j = choose|j: int| 0 <= j < i && xs@[j] as int == x as int;
                    assert(xs[j] < xs[i as int]);
                }
            }
        }
        let ux = u[x];
        u.set(x, ux + 1);
        proof {
            assert forall|y: int| 0 <= y < xl implies #[trigger] u[y] == (if crate::resid::among(xs@, (i + 1) as int, y) {
                u0[y] + 1
            } else {
                u0[y] as int
            }) by {
                if y != x as int {
                    if crate::resid::among(xs@, (i + 1) as int, y) {
                        let j = choose|j: int| 0 <= j < i + 1 && xs@[j] as int == y;
                        assert(j != i);
                    }
                } else {
                    assert(xs@[i as int] as int == y);
                }
            }
        }
    }
}

/// The first factors, their groups, and the counts u (ckern's loop over the terms in load), into a and grp.
fn terms_of(inst: &Vec<u16>, u: &mut Vec<i16>, t: &Target, a: &mut Vec<u16>, grp: &mut Vec<u8>)
    requires
        t.target_ok(),
        old(u).len() == t.xl,
        forall|x: int| 0 <= x < t.xl ==> #[trigger] old(u)[x] == 0,
        inst.len() <= 32,
        forall|l: int| 0 <= l < inst.len() ==> 1 <= #[trigger] inst[l] < t.xl,
    ensures
        final(a)@ == inst@,
        final(grp).len() == inst.len(),
        forall|l: int| 0 <= l < inst.len() ==> #[trigger] grp_ok(inst@, final(grp)@, l),
        final(u).len() == t.xl,
        forall|x: int| 1 <= x < t.xl ==> #[trigger] final(u)[x] as int == ccount(reaches(inst@, 0u32, x as u16),
            inst.len() as int),
{
    let xl = t.xl;
    let r = inst.len();
    a.clear();
    grp.clear();
    for l in 0..r
        invariant
            xl == t.xl,
            r == inst.len(),
            r <= 32,
            t.target_ok(),
            u.len() == xl,
            a@ == inst@.subrange(0, l as int),
            grp.len() == l,
            forall|l3: int| 0 <= l3 < inst.len() ==> 1 <= #[trigger] inst[l3] < xl,
            forall|x: int| 0 <= x < xl ==> 0 <= #[trigger] u[x] <= l,
            forall|x: int| 1 <= x < xl ==> #[trigger] u[x] as int == ccount(reaches(inst@, 0u32, x as u16), l as int),
            forall|l1: int| 0 <= l1 < l ==> #[trigger] grp_ok(inst@, grp@, l1),
    {
        let al = inst[l];
        a.push(al);
        let g = group_of(inst, grp, l);
        let ghost grp0 = grp@;
        grp.push(g);
        proof {
            assert forall|l1: int| 0 <= l1 < l + 1 implies #[trigger] grp_ok(inst@, grp@, l1) by {
                if l1 < l {
                    assert(grp_ok(inst@, grp0, l1));
                    assert(grp@[l1] == grp0[l1]);
                }
            }
        }
        let v = al as usize;
        proof {
            assert(1 <= inst[l as int] < xl);
            assert forall|i: int| 0 <= i < t.xs_of[v as int].len() implies 1 <= #[trigger] t.xs_of[v as int][i] < xl by {
            }
            assert forall|i: int, j: int| 0 <= i < j < t.xs_of[v as int].len() implies #[trigger] t.xs_of[v as int][i]
                < #[trigger] t.xs_of[v as int][j] by {
            }
        }
        let ghost u0 = u@;
        add_term(u, &t.xs_of[v], xl);
        proof {
            assert forall|x: int| 1 <= x < xl implies #[trigger] u[x] as int == ccount(reaches(inst@, 0u32, x as u16), (l
                + 1) as int) by {
                lemma_abit0(l as int);
                let n = t.xs_of[v as int].len();
                assert(crate::resid::among(t.xs_of[v as int]@, n as int, x) == dot(v as u16, x as u16)) by {
                    if crate::resid::among(t.xs_of[v as int]@, n as int, x) {
                        let j = choose|j: int| 0 <= j < n && t.xs_of[v as int]@[j] as int == x;
                        assert(dot(v as u16, t.xs_of[v as int][j]));
                    }
                }
                assert(u0[x] as int == ccount(reaches(inst@, 0u32, x as u16), l as int));
            }
            assert forall|x: int| 0 <= x < xl implies 0 <= #[trigger] u[x] <= l + 1 by {
                assert(0 <= u0[x] <= l);
            }
            assert(a@ =~= inst@.subrange(0, (l + 1) as int));
        }
    }
    proof {
        assert(a@ =~= inst@);
    }
}

} // verus!
