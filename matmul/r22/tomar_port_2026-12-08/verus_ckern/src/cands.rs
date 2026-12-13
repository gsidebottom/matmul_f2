//! The kernel (full ckern, stage 4), part B: the tight and slack-1 functionals of a term (ckern's classify), and
//! the count and the list of the term's candidate pairs (ckern's count and list, without the symmetry).

use vstd::prelude::*;
use crate::bits::*;
use crate::linalg::*;
use crate::info::*;
use crate::kern::*;
#[cfg(verus_keep_ghost)]
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use crate::filters::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn};

verus! {

/// A tight or slack-1 functional X of a term: X, its Info and its two masks (a slot of ckern's level store).
pub struct Fun {
    pub x: u16,
    pub inf: Info,
    pub col: M512,
    pub row: M512,
}

/// The slack-1 filters: b outside the column mask needs c in the row mask, and c outside the row mask needs b in
/// the column mask.
pub open spec fn slack_ok(f: Fun, b: u16, c: u16) -> bool {
    &&& !mbit(f.col, b as int) ==> mbit(f.row, c as int)
    &&& !mbit(f.row, c as int) ==> mbit(f.col, b as int)
}

impl Kern {
    /// f is a tight (rank = count) or a slack-1 (rank = count - 1) functional through the first factor of term l.
    pub open spec fn fun_ok(&self, f: Fun, l: int, tight: bool) -> bool {
        let x = f.x as int;
        &&& 1 <= x < self.tg.xl
        &&& dot(self.a[l], f.x)
        &&& info_ok(f.inf, self.res[x]@, self.rest[x]@)
        &&& masks_ok(f.inf, f.col, f.row)
        &&& if tight {
            exists|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                self.res[x]@,
                bas,
                gk,
                gr,
                self.u[x] as nat,
            )
        } else {
            &&& self.u[x] >= 1
            &&& exists|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                self.res[x]@,
                bas,
                gk,
                gr,
                (self.u[x] - 1) as nat,
            )
        }
    }

    pub open spec fn funs_ok(&self, tl: Seq<Fun>, sl: Seq<Fun>, l: int) -> bool {
        &&& forall|i: int| 0 <= i < tl.len() ==> #[trigger] self.fun_ok(tl[i], l, true)
        &&& forall|i: int| 0 <= i < sl.len() ==> #[trigger] self.fun_ok(sl[i], l, false)
    }

    /// The tight filters on (b, c).
    pub open spec fn tight_ok(&self, f: Fun, b: u16, c: u16) -> bool {
        let x = f.x as int;
        &&& mbit(f.col, b as int)
        &&& mbit(f.row, c as int)
        &&& in_span(f.inf.cb@, f.inf.ncb as int, b)
        &&& in_span(f.inf.rb@, f.inf.nrb as int, c)
        &&& forall|w: u16| comb(self.rest[x]@, w, 9) == b ==> #[trigger] dotn(c, w, 9)
        &&& forall|w: u16| comb(self.res[x]@, w, 9) == c ==> #[trigger] dotn(b, w, 9)
    }

    /// (b, c), both nonzero, passes the filters of the tight functionals tl and of the slack-1 functionals sl.
    pub open spec fn pair_ok(&self, tl: Seq<Fun>, sl: Seq<Fun>, b: u16, c: u16) -> bool {
        &&& 1 <= b < 512
        &&& 1 <= c < 512
        &&& forall|i: int| 0 <= i < tl.len() ==> #[trigger] self.tight_ok(tl[i], b, c)
        &&& forall|i: int| 0 <= i < sl.len() ==> #[trigger] slack_ok(sl[i], b, c)
    }

    /// No completion of the assigned terms is a decomposition of the target.
    pub open spec fn no_completion(&self) -> bool {
        forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) ==> !is_decomp32(
                self.tg.ts@,
                self.a@,
                b2,
                c2,
                self.r as int,
            )
    }

    /// The pair of an unassigned term in a decomposition that completes the assigned terms passes the filters.
    pub proof fn lemma_pair_ok(&self, l: int, tl: Seq<Fun>, sl: Seq<Fun>, b2: Seq<u16>, c2: Seq<u16>)
        requires
            self.state_ok(),
            0 <= l < self.r,
            !abit(self.assigned, l),
            self.funs_ok(tl, sl, l),
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int),
            is_decomp32(self.tg.ts@, self.a@, b2, c2, self.r as int),
        ensures
            self.pair_ok(tl, sl, b2[l], c2[l]),
    {
        let r = self.r as int;
        assert forall|i: int| 0 <= i < tl.len() implies #[trigger] self.tight_ok(tl[i], b2[l], c2[l]) by {
            let f = tl[i];
            assert(self.fun_ok(f, l, true));
            let x = f.x as int;
            assert(self.x_ok(x));
            let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                self.res[x]@,
                bas,
                gk,
                gr,
                self.u[x] as nat,
            );
            lemma_filter_tight(self.tg.ts@, self.a@, self.bsel@, self.csel@, self.assigned, b2, c2, r, f.x, self.res[x]@,
                self.rest[x]@, f.inf, f.col, f.row, bas, gk, gr, l);
        }
        assert forall|i: int| 0 <= i < sl.len() implies #[trigger] slack_ok(sl[i], b2[l], c2[l]) by {
            let f = sl[i];
            assert(self.fun_ok(f, l, false));
            let x = f.x as int;
            assert(self.x_ok(x));
            let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                self.res[x]@,
                bas,
                gk,
                gr,
                (self.u[x] - 1) as nat,
            );
            lemma_filter_slack(self.tg.ts@, self.a@, self.bsel@, self.csel@, self.assigned, b2, c2, r, f.x, self.res[x]@,
                self.rest[x]@, f.inf, f.col, f.row, bas, gk, gr, l);
        }
    }

    /// When no pair passes the filters, no completion is a decomposition.
    pub proof fn lemma_no_pair(&self, l: int, tl: Seq<Fun>, sl: Seq<Fun>)
        requires
            self.state_ok(),
            0 <= l < self.r,
            !abit(self.assigned, l),
            self.funs_ok(tl, sl, l),
            forall|b: u16, c: u16| !#[trigger] self.pair_ok(tl, sl, b, c),
        ensures
            self.no_completion(),
    {
        assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) implies !is_decomp32(
            self.tg.ts@,
            self.a@,
            b2,
            c2,
            self.r as int,
        ) by {
            if is_decomp32(self.tg.ts@, self.a@, b2, c2, self.r as int) {
                self.lemma_pair_ok(l, tl, sl, b2, c2);
                assert(self.pair_ok(tl, sl, b2[l], c2[l]));
            }
        }
    }

    /// pair_ok, and with the symmetry b in orbit_min.
    pub open spec fn pok(&self, tl: Seq<Fun>, sl: Seq<Fun>, sym: bool, b: u16, c: u16) -> bool {
        &&& self.pair_ok(tl, sl, b, c)
        &&& sym ==> mbit(self.tg.orbit_min, b as int)
    }

    /// No completion (with b_l in orbit_min when sym) is a decomposition.
    pub open spec fn no_completion_if(&self, l: int, sym: bool) -> bool {
        forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) && (sym ==> mbit(
                self.tg.orbit_min,
                b2[l] as int,
            )) ==> !is_decomp32(self.tg.ts@, self.a@, b2, c2, self.r as int)
    }

    /// When no pair passes the filters (and orbit_min when sym), no such completion is a decomposition.
    pub proof fn lemma_no_pok(&self, l: int, tl: Seq<Fun>, sl: Seq<Fun>, sym: bool)
        requires
            self.state_ok(),
            0 <= l < self.r,
            !abit(self.assigned, l),
            self.funs_ok(tl, sl, l),
            forall|b: u16, c: u16| !#[trigger] self.pok(tl, sl, sym, b, c),
        ensures
            self.no_completion_if(l, sym),
    {
        assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) && (sym ==> mbit(
                self.tg.orbit_min,
                b2[l] as int,
            )) implies !is_decomp32(self.tg.ts@, self.a@, b2, c2, self.r as int) by {
            if is_decomp32(self.tg.ts@, self.a@, b2, c2, self.r as int) {
                self.lemma_pair_ok(l, tl, sl, b2, c2);
                assert(self.pok(tl, sl, sym, b2[l], c2[l]));
            }
        }
    }

    /// Everything but the cache contents is equal.
    pub open spec fn same_but_cache(&self, other: &Kern) -> bool {
        &&& self.same_core(other)
        &&& self.nodes == other.nodes
        &&& self.maxnodes == other.maxnodes
        &&& self.aborted == other.aborted
        &&& self.found == other.found
        &&& self.sol_b@ == other.sol_b@
        &&& self.sol_c@ == other.sol_c@
        &&& self.killer@ == other.killer@
        &&& self.fast_dead == other.fast_dead
    }

    /// The slots tl hold the Infos and masks of the functionals fs.
    pub open spec fn slots_ok(&self, tl: Seq<u32>, fs: Seq<Fun>) -> bool {
        &&& tl.len() == fs.len()
        &&& forall|i: int| 0 <= i < tl.len() ==> (#[trigger] tl[i] as int) < 33 * self.tg.xl && self.info_c[tl[i] as int]
            == fs[i].inf && self.col_c[tl[i] as int] == fs[i].col && self.row_c[tl[i] as int] == fs[i].row
    }

    /// The slots of earlier (smaller) functionals keep their entries when the caches change only at the slot of x.
    pub proof fn lemma_keep_slots(s1: Kern, s2: Kern, s3: Kern, lst: Seq<u32>, fs: Seq<Fun>, l: int, tight: bool, put: bool,
        slot: int, x: int)
        requires
            s1.cache_ok(),
            s1.slots_ok(lst, fs),
            forall|j: int| 0 <= j < fs.len() ==> #[trigger] s1.fun_ok(fs[j], l, tight),
            forall|j: int| 0 <= j < fs.len() ==> (#[trigger] fs[j]).x < x && lst[j] as int == s1.slot(
                s1.lvl[fs[j].x as int] as int,
                fs[j].x as int,
            ),
            s2.info_c@ == s1.info_c@,
            s2.col_c@ == s1.col_c@,
            s2.row_c@ == s1.row_c@,
            s3.tg == s1.tg,
            s3.lvl@ == s1.lvl@,
            1 <= x < s1.tg.xl,
            put ==> slot == s3.slot(s3.lvl[x] as int, x),
            put ==> forall|j: int| 0 <= j < 33 * s3.tg.xl && j != slot ==> #[trigger] s3.info_c[j] == s2.info_c[j]
                && s3.col_c[j] == s2.col_c[j] && s3.row_c[j] == s2.row_c[j],
            !put ==> s3.info_c@ == s2.info_c@ && s3.col_c@ == s2.col_c@ && s3.row_c@ == s2.row_c@,
        ensures
            s3.slots_ok(lst, fs),
    {
        assert forall|j: int| 0 <= j < lst.len() implies (#[trigger] lst[j] as int) < 33 * s3.tg.xl && s3.info_c[lst[j] as int]
            == fs[j].inf && s3.col_c[lst[j] as int] == fs[j].col && s3.row_c[lst[j] as int] == fs[j].row by {
            let sj = lst[j] as int;
            assert(sj < 33 * s1.tg.xl);
            assert(s1.info_c[sj] == fs[j].inf && s1.col_c[sj] == fs[j].col && s1.row_c[sj] == fs[j].row);
            assert(fs[j].x < x);
            if put {
                assert(s1.fun_ok(fs[j], l, tight));
                assert(s1.lvl[fs[j].x as int] <= s1.dep@);
                crate::kload::lemma_slot_div(s1.lvl[fs[j].x as int] as int, fs[j].x as int, s1.tg.xl as int, 33);
                if sj == slot {
                    crate::kload::lemma_slot_eq(s1.lvl[fs[j].x as int] as int, fs[j].x as int, s3.lvl[x] as int, x,
                        s1.tg.xl as int);
                }
                assert(s3.info_c[sj] == s2.info_c[sj]);
            }
        }
    }

    /// ckern's rank_of: the rank of the residual of x, from the cache of its level when valid.
    #[inline(always)]
    pub fn rank_of(&mut self, x: usize) -> (rk: u8)
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            1 <= x < old(self).tg.xl,
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).same_but_cache(old(self)),
            final(self).info_valid@ == old(self).info_valid@,
            final(self).info_c@ == old(self).info_c@,
            final(self).col_c@ == old(self).col_c@,
            final(self).row_c@ == old(self).row_c@,
            exists|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(final(self).res[x as int]@, bas, gk, gr, rk as nat),
    {
        let ghost s0 = *self;
        let xl = self.tg.xl;
        let nw = self.nw;
        let lv = self.lvl[x] as usize;
        proof {
            assert(self.lvl[x as int] <= self.dep@);
            crate::kload::lemma_slot_div(lv as int, x as int, xl as int, 33);
            crate::kload::lemma_slot_div(lv as int, x as int / 64, nw as int, 33);
            assert(x < 512 ==> (x >> 6usize) == x / 64 && (x & 63usize) == x % 64) by (bit_vector);
        }
        let slot = lv * xl + x;
        let w = lv * nw + (x >> 6);
        let bit = 1u64 << ((x & 63) as u64);
        let cur = self.rk_valid[w];
        proof {
            let s = (x % 64) as u64;
            assert(s < 64 ==> ((cur & (1u64 << s)) == 0u64) == !(((cur >> s) & 1u64) == 1u64)) by (bit_vector);
            assert(vbit(self.rk_valid@, nw as int, lv as int, x as int) == ((cur & bit) != 0));
            assert(self.slot(lv as int, x as int) == slot);
            assert(self.res[x as int]@ == self.hres@[lv as int][x as int]@);
            assert(self.x_ok(x as int));
        }
        if cur & bit == 0 {
            let rr = rank9(&self.res[x]);
            let ghost wit = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(s0.res[x as int]@, bas, gk, gr, rr as nat);
            self.rk_c.set(slot, rr);
            self.rk_valid.set(w, cur | bit);
            proof {
                crate::kload::lemma_set_vbit(s0.rk_valid@, nw as int, lv as int, x as int);
                s0.lemma_same_data(self);
                assert forall|lv2: int, x2: int| 0 <= lv2 <= self.dep@ && 1 <= x2 < xl implies #[trigger] self.rk_ok(lv2, x2) by {
                    crate::kload::lemma_slot_div(lv2, x2, xl as int, 33);
                    assert(self.slot(lv2, x2) == s0.slot(lv2, x2));
                    if lv2 == lv && x2 == x {
                        let (bas, gk, gr) = wit;
                        assert(rank_witness(self.hres@[lv2][x2]@, bas, gk, gr, self.rk_c[self.slot(lv2, x2)] as nat));
                    } else {
                        if self.slot(lv2, x2) == slot {
                            crate::kload::lemma_slot_eq(lv2, x2, lv as int, x as int, xl as int);
                        }
                        assert(s0.rk_ok(lv2, x2));
                        if vbit(self.rk_valid@, nw as int, lv2, x2) {
                            let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                                s0.hres@[lv2][x2]@,
                                bas,
                                gk,
                                gr,
                                s0.rk_c[s0.slot(lv2, x2)] as nat,
                            );
                            assert(rank_witness(self.hres@[lv2][x2]@, bas, gk, gr, self.rk_c[self.slot(lv2, x2)] as nat));
                        }
                    }
                }
                assert forall|lv2: int, x2: int| 0 <= lv2 <= self.dep@ && 1 <= x2 < xl implies #[trigger] self.inf_ok(lv2, x2) by {
                    assert(s0.inf_ok(lv2, x2));
                    assert(self.slot(lv2, x2) == s0.slot(lv2, x2));
                }
                assert forall|x2: int| 1 <= x2 < xl implies #[trigger] self.res[x2]@ == self.hres@[self.lvl[x2] as int][x2]@ by {
                    assert(s0.res[x2]@ == s0.hres@[s0.lvl[x2] as int][x2]@);
                }
                assert forall|x2: int| 1 <= x2 < xl implies #[trigger] self.rest[x2]@ == self.hrest@[self.lvl[x2] as int][x2]@ by {
                    assert(s0.rest[x2]@ == s0.hrest@[s0.lvl[x2] as int][x2]@);
                }
            }
        } else {
            proof {
                assert(s0.rk_ok(lv as int, x as int));
            }
        }
        self.rk_c[slot]
    }

    /// ckern's ensure_info: the slot of the Info and masks of the residual of x, computed when not valid.
    #[inline(always)]
    pub fn ensure_info(&mut self, x: usize) -> (slot: u32)
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            1 <= x < old(self).tg.xl,
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).same_but_cache(old(self)),
            final(self).rk_valid@ == old(self).rk_valid@,
            final(self).rk_c@ == old(self).rk_c@,
            slot as int == final(self).slot(final(self).lvl[x as int] as int, x as int),
            (slot as int) < 33 * final(self).tg.xl,
            info_ok(final(self).info_c[slot as int], final(self).res[x as int]@, final(self).rest[x as int]@),
            masks_ok(final(self).info_c[slot as int], final(self).col_c[slot as int], final(self).row_c[slot as int]),
            forall|j: int| 0 <= j < 33 * final(self).tg.xl && j != slot ==> #[trigger] final(self).info_c[j] == old(self).info_c[j]
                && final(self).col_c[j] == old(self).col_c[j] && final(self).row_c[j] == old(self).row_c[j],
    {
        let ghost s0 = *self;
        let xl = self.tg.xl;
        let nw = self.nw;
        let lv = self.lvl[x] as usize;
        proof {
            assert(self.lvl[x as int] <= self.dep@);
            crate::kload::lemma_slot_div(lv as int, x as int, xl as int, 33);
            crate::kload::lemma_slot_div(lv as int, x as int / 64, nw as int, 33);
            assert(x < 512 ==> (x >> 6usize) == x / 64 && (x & 63usize) == x % 64) by (bit_vector);
        }
        let slot = lv * xl + x;
        let w = lv * nw + (x >> 6);
        let bit = 1u64 << ((x & 63) as u64);
        let cur = self.info_valid[w];
        proof {
            let s = (x % 64) as u64;
            assert(s < 64 ==> ((cur & (1u64 << s)) == 0u64) == !(((cur >> s) & 1u64) == 1u64)) by (bit_vector);
            assert(vbit(self.info_valid@, nw as int, lv as int, x as int) == ((cur & bit) != 0));
            assert(self.slot(lv as int, x as int) == slot);
            assert(self.res[x as int]@ == self.hres@[lv as int][x as int]@);
            assert(self.rest[x as int]@ == self.hrest@[lv as int][x as int]@);
            assert(self.x_ok(x as int));
        }
        if cur & bit == 0 {
            let inf = info_compute(&self.res[x], &self.rest[x]);
            let (c, r) = masks_of(&inf, &self.tg.hyp0);
            self.info_c.set(slot, inf);
            self.col_c.set(slot, c);
            self.row_c.set(slot, r);
            self.info_valid.set(w, cur | bit);
            proof {
                crate::kload::lemma_set_vbit(s0.info_valid@, nw as int, lv as int, x as int);
                s0.lemma_same_data(self);
                assert forall|lv2: int, x2: int| 0 <= lv2 <= self.dep@ && 1 <= x2 < xl implies #[trigger] self.inf_ok(lv2, x2) by {
                    crate::kload::lemma_slot_div(lv2, x2, xl as int, 33);
                    assert(self.slot(lv2, x2) == s0.slot(lv2, x2));
                    if lv2 == lv && x2 == x {
                    } else {
                        if self.slot(lv2, x2) == slot {
                            crate::kload::lemma_slot_eq(lv2, x2, lv as int, x as int, xl as int);
                        }
                        assert(s0.inf_ok(lv2, x2));
                    }
                }
                assert forall|lv2: int, x2: int| 0 <= lv2 <= self.dep@ && 1 <= x2 < xl implies #[trigger] self.rk_ok(lv2, x2) by {
                    assert(s0.rk_ok(lv2, x2));
                    assert(self.slot(lv2, x2) == s0.slot(lv2, x2));
                    if vbit(self.rk_valid@, nw as int, lv2, x2) {
                        let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                            s0.hres@[lv2][x2]@,
                            bas,
                            gk,
                            gr,
                            s0.rk_c[s0.slot(lv2, x2)] as nat,
                        );
                        assert(rank_witness(self.hres@[lv2][x2]@, bas, gk, gr, self.rk_c[self.slot(lv2, x2)] as nat));
                    }
                }
                assert forall|x2: int| 1 <= x2 < xl implies #[trigger] self.res[x2]@ == self.hres@[self.lvl[x2] as int][x2]@ by {
                    assert(s0.res[x2]@ == s0.hres@[s0.lvl[x2] as int][x2]@);
                }
                assert forall|x2: int| 1 <= x2 < xl implies #[trigger] self.rest[x2]@ == self.hrest@[self.lvl[x2] as int][x2]@ by {
                    assert(s0.rest[x2]@ == s0.hrest@[s0.lvl[x2] as int][x2]@);
                }
            }
        } else {
            proof {
                assert(s0.inf_ok(lv as int, x as int));
            }
        }
        slot as u32
    }

    /// ckern's classify: the slots of the tight and the slack-1 functionals through the first factor of term l, into
    /// tl and sl, with ghost copies of their Infos and masks.  Change: the lists come from the caller (ckern keeps
    /// them in the solver).
    pub fn classify(&mut self, l: usize, tl: &mut Vec<u32>, sl: &mut Vec<u32>) -> (out: (Ghost<Seq<Fun>>,
        Ghost<Seq<Fun>>))
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            l < old(self).r,
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).same_but_cache(old(self)),
            final(self).funs_ok(out.0@, out.1@, l as int),
            final(self).slots_ok(final(tl)@, out.0@),
            final(self).slots_ok(final(sl)@, out.1@),
    {
        tl.clear();
        sl.clear();
        let ghost mut tls: Seq<Fun> = Seq::empty();
        let ghost mut sls: Seq<Fun> = Seq::empty();
        let ghost s0 = *self;
        let v = self.a[l] as usize;
        proof {
            assert(1 <= self.a[l as int] < self.tg.xl);
        }
        let n = self.tg.xs_of[v].len();
        for i in 0..n
            invariant
                self.state_ok(),
                self.cache_ok(),
                self.same_but_cache(&s0),
                l < self.r,
                v < self.tg.xl,
                v as u16 == self.a[l as int],
                n == self.tg.xs_of[v as int].len(),
                self.funs_ok(tls, sls, l as int),
                self.slots_ok(tl@, tls),
                self.slots_ok(sl@, sls),
                forall|j: int| 0 <= j < tls.len() ==> #[trigger] tls[j].x < (if i < n { self.tg.xs_of[v as int][i as int]
                    as int } else { self.tg.xl as int }) && tl@[j] as int == self.slot(self.lvl[tls[j].x as int] as int,
                    tls[j].x as int),
                forall|j: int| 0 <= j < sls.len() ==> #[trigger] sls[j].x < (if i < n { self.tg.xs_of[v as int][i as int]
                    as int } else { self.tg.xl as int }) && sl@[j] as int == self.slot(self.lvl[sls[j].x as int] as int,
                    sls[j].x as int),
        {
            let x = self.tg.xs_of[v][i] as usize;
            proof {
                assert(1 <= self.tg.xs_of[v as int][i as int] < self.tg.xl);
                assert(dot(v as u16, self.tg.xs_of[v as int][i as int]));
                assert(self.x_ok(x as int));
                if i + 1 < n {
                    assert(self.tg.xs_of[v as int][i as int] < self.tg.xs_of[v as int][i + 1]);
                }
            }
            let ghost s1 = *self;
            let ghost tl1 = tl@;
            let ghost sl1 = sl@;
            let ghost tls1 = tls;
            let ghost sls1 = sls;
            let rk = self.rank_of(x);
            let s = self.u[x] as i32 - rk as i32;
            let ghost s2 = *self;
            let mut put = false;
            let mut slot: u32 = 0;
            if s == 0 || s == 1 {
                slot = self.ensure_info(x);
                put = true;
            }
            let ghost f = Fun {
                x: x as u16,
                inf: self.info_c[slot as int],
                col: self.col_c[slot as int],
                row: self.row_c[slot as int],
            };
            proof {
                let xi = x as int;
                assert(self.x_ok(xi));
                if put {
                    if s == 0 {
                        assert(self.fun_ok(f, l as int, true));
                    } else {
                        let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(
                            self.res[xi]@,
                            bas,
                            gk,
                            gr,
                            rk as nat,
                        );
                        assert(rk as nat == (self.u[xi] - 1) as nat);
                        assert(rank_witness(self.res[xi]@, bas, gk, gr, (self.u[xi] - 1) as nat));
                        assert(self.fun_ok(f, l as int, false));
                    }
                }
                // the cache writes of this step are at the slot of x; the slots of the lists belong to smaller
                // functionals, so their entries are those of s1
                Kern::lemma_keep_slots(s1, s2, *self, tl1, tls1, l as int, true, put, slot as int, x as int);
                Kern::lemma_keep_slots(s1, s2, *self, sl1, sls1, l as int, false, put, slot as int, x as int);
                assert forall|j: int| 0 <= j < tls1.len() implies #[trigger] self.fun_ok(tls1[j], l as int, true) by {
                    assert(s1.fun_ok(tls1[j], l as int, true));
                }
                assert forall|j: int| 0 <= j < sls1.len() implies #[trigger] self.fun_ok(sls1[j], l as int, false) by {
                    assert(s1.fun_ok(sls1[j], l as int, false));
                }
            }
            if put && s == 0 {
                tl.push(slot);
                proof {
                    tls = tls.push(f);
                }
            } else if put {
                sl.push(slot);
                proof {
                    sls = sls.push(f);
                }
            }
            proof {
                let nx = if i + 1 < n { self.tg.xs_of[v as int][i + 1] as int } else { self.tg.xl as int };
                assert(x < nx);
                assert forall|j: int| 0 <= j < tls.len() implies #[trigger] self.fun_ok(tls[j], l as int, true) by {
                    if j < tls1.len() {
                        assert(tls[j] == tls1[j]);
                    }
                }
                assert forall|j: int| 0 <= j < sls.len() implies #[trigger] self.fun_ok(sls[j], l as int, false) by {
                    if j < sls1.len() {
                        assert(sls[j] == sls1[j]);
                    }
                }
                assert forall|j: int| 0 <= j < tl@.len() implies (#[trigger] tl@[j] as int) < 33 * self.tg.xl
                    && self.info_c[tl@[j] as int] == tls[j].inf && self.col_c[tl@[j] as int] == tls[j].col
                    && self.row_c[tl@[j] as int] == tls[j].row by {
                    if j < tl1.len() {
                        assert(tl@[j] == tl1[j] && tls[j] == tls1[j]);
                    }
                }
                assert forall|j: int| 0 <= j < sl@.len() implies (#[trigger] sl@[j] as int) < 33 * self.tg.xl
                    && self.info_c[sl@[j] as int] == sls[j].inf && self.col_c[sl@[j] as int] == sls[j].col
                    && self.row_c[sl@[j] as int] == sls[j].row by {
                    if j < sl1.len() {
                        assert(sl@[j] == sl1[j] && sls[j] == sls1[j]);
                    }
                }
                assert forall|j: int| 0 <= j < tls.len() implies #[trigger] tls[j].x < nx && tl@[j] as int == self.slot(
                    self.lvl[tls[j].x as int] as int,
                    tls[j].x as int,
                ) by {
                    if j < tls1.len() {
                        assert(tl@[j] == tl1[j] && tls[j] == tls1[j]);
                    }
                }
                assert forall|j: int| 0 <= j < sls.len() implies #[trigger] sls[j].x < nx && sl@[j] as int == self.slot(
                    self.lvl[sls[j].x as int] as int,
                    sls[j].x as int,
                ) by {
                    if j < sls1.len() {
                        assert(sl@[j] == sl1[j] && sls[j] == sls1[j]);
                    }
                }
            }
        }
        (Ghost(tls), Ghost(sls))
    }

    /// ckern's count without the symmetry: the number of candidate pairs of the unassigned term l (c = 0 is counted
    /// when no functional is tight), exact up to cap, some number above cap otherwise.  It is 0 only when no
    /// completion is a decomposition.  Changes from ckern: the cap is clamped at 2^40 (the count is below 2^18, so
    /// the result is the same), and "tight functionals and one c" is tested as "no c but 0" (0 is in every row mask).
    pub fn count(&mut self, l: usize, cap: u64, sym: bool) -> (n: u64)
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            l < old(self).r,
            !abit(old(self).assigned, l as int),
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).same_but_cache(old(self)),
            n <= 0x100_0000_0200u64,
            n == 0 ==> final(self).no_completion_if(l as int, sym),
    {
        let ghost s_entry = *self;
        let mut tl: Vec<u32> = Vec::new();
        let mut sl: Vec<u32> = Vec::new();
        std::mem::swap(&mut tl, &mut self.tl);
        std::mem::swap(&mut sl, &mut self.sl);
        proof {
            s_entry.lemma_same_data(self);
            s_entry.lemma_cache_same(self);
        }
        let n = self.count_with(l, cap, sym, &mut tl, &mut sl);
        let ghost s_end = *self;
        std::mem::swap(&mut tl, &mut self.tl);
        std::mem::swap(&mut sl, &mut self.sl);
        proof {
            s_end.lemma_same_data(self);
            s_end.lemma_cache_same(self);
        }
        n
    }

    /// count with the lists tl and sl of classify given (the body of ckern's count).
    #[verifier::loop_isolation(false)]
    pub fn count_with(&mut self, l: usize, cap: u64, sym: bool, tl: &mut Vec<u32>, sl: &mut Vec<u32>) -> (n: u64)
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            l < old(self).r,
            !abit(old(self).assigned, l as int),
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).same_but_cache(old(self)),
            n <= 0x100_0000_0200u64,
            n == 0 ==> final(self).no_completion_if(l as int, sym),
    {
        let cap = if cap > 0x100_0000_0000u64 {
            0x100_0000_0000u64
        } else {
            cap
        };
        let (gt, gs) = self.classify(l, tl, sl);
        let ghost tls = gt@;
        let ghost sls = gs@;
        let mut c0 = m_all();
        let mut bl = m_all();
        for i in 0..tl.len()
            invariant
                tls.len() == tl.len(),
                forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) ==> mbit(c0, c as int) && mbit(
                    bl,
                    b as int,
                ),
        {
            proof {
                assert forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) implies mbit(
                    tls[i as int].row,
                    c as int,
                ) && mbit(tls[i as int].col, b as int) by {
                    assert(self.tight_ok(tls[i as int], b, c));
                }
            }
            m_and(&mut c0, &self.row_c[tl[i] as usize]);
            m_and(&mut bl, &self.col_c[tl[i] as usize]);
        }
        m_clear0(&mut bl);
        if sym {
            m_and(&mut bl, &self.tg.orbit_min);
        }
        let nb = m_pop(&bl);
        if nb == 0 {
            proof {
                assert forall|b: u16, c: u16| !#[trigger] self.pok(tls, sls, sym, b, c) by {
                    if self.pok(tls, sls, sym, b, c) {
                        assert(mbit(bl, b as int));
                    }
                }
                self.lemma_no_pok(l as int, tls, sls, sym);
            }
            return 0;
        }
        let nc = m_pop(&c0);
        let mut c0n = c0;
        m_clear0(&mut c0n);
        if m_is_zero(&c0n) {
            proof {
                assert forall|b: u16, c: u16| !#[trigger] self.pok(tls, sls, sym, b, c) by {
                    if self.pok(tls, sls, sym, b, c) {
                        assert(mbit(c0n, c as int));
                    }
                }
                self.lemma_no_pok(l as int, tls, sls, sym);
            }
            return 0;
        }
        let mut tot: u64 = 0;
        if nb <= nc {
            let mut w: usize = 0;
            while w < 8
                invariant
                    w <= 8,
                    tot <= cap,
                    cap <= 0x100_0000_0000u64,
                    tot == 0 ==> forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) ==> b as int / 64 >= w,
                decreases 8 - w,
            {
                let mut bits = bl[w];
                proof {
                    assert forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) implies passed(
                        b as int,
                        w as int,
                        bits,
                    ) == (b as int / 64 < w) by {
                        lemma_passed_word(bl, w as int, b as int);
                    }
                }
                while bits != 0
                    invariant
                        w < 8,
                        tot <= cap,
                        cap <= 0x100_0000_0000u64,
                        tot == 0 ==> forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) ==> !passed(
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
                    let ghost bits0 = bits;
                    bits = bits & (bits - 1);
                    let mut cb = c0;
                    for i in 0..tl.len()
                        invariant
                            tls.len() == tl.len(),
                            b < 512,
                            forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) ==> mbit(cb, c as int),
                    {
                        proof {
                            assert(self.fun_ok(tls[i as int], l as int, true));
                        }
                        let x = info_pre_x(
                            &self.info_c[tl[i] as usize],
                            b as u16,
                            Ghost(self.res[tls[i as int].x as int]@),
                            Ghost(self.rest[tls[i as int].x as int]@),
                        );
                        proof {
                            assert forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) implies !mbit(
                                self.tg.hyp0[x as int],
                                c as int,
                            ) by {
                                assert(self.tight_ok(tls[i as int], b as u16, c));
                                assert(dotn(c, x, 9));
                            }
                        }
                        m_andn(&mut cb, &self.tg.hyp0[x as usize]);
                    }
                    if m_is_zero(&cb) {
                        proof {
                            assert forall|b2: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b2, c) && tot == 0 implies !passed(
                                b2 as int,
                                w as int,
                                bits,
                            ) by {
                                if b2 as int == b as int {
                                    assert(mbit(cb, c as int));
                                }
                            }
                        }
                        continue;
                    }
                    for i in 0..sl.len()
                        invariant
                            sls.len() == sl.len(),
                            b < 512,
                            forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) ==> mbit(cb, c as int),
                    {
                        if !m_tst(&self.col_c[sl[i] as usize], b) {
                            proof {
                                assert forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) implies mbit(
                                    sls[i as int].row,
                                    c as int,
                                ) by {
                                    assert(slack_ok(sls[i as int], b as u16, c));
                                }
                            }
                            m_and(&mut cb, &self.row_c[sl[i] as usize]);
                        }
                    }
                    let p = m_pop(&cb);
                    let ghost tot0 = tot;
                    tot = tot + p as u64;
                    proof {
                        assert forall|b2: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b2, c) && tot == 0 implies !passed(
                            b2 as int,
                            w as int,
                            bits,
                        ) by {
                            if b2 as int == b as int {
                                assert(mbit(cb, c as int));
                            }
                        }
                    }
                    if tot > cap {
                        return tot;
                    }
                }
                proof {
                    assert forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) && tot == 0 implies b as int / 64
                        >= w + 1 by {
                        lemma_passed_word(bl, w as int, b as int);
                    }
                }
                w = w + 1;
            }
        } else {
            let mut w: usize = 0;
            while w < 8
                invariant
                    w <= 8,
                    tot <= cap,
                    cap <= 0x100_0000_0000u64,
                    tot == 0 ==> forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) ==> c as int / 64 >= w,
                decreases 8 - w,
            {
                let mut bits = c0[w];
                proof {
                    assert forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) implies passed(
                        c as int,
                        w as int,
                        bits,
                    ) == (c as int / 64 < w) by {
                        lemma_passed_word(c0, w as int, c as int);
                    }
                }
                while bits != 0
                    invariant
                        w < 8,
                        tot <= cap,
                        cap <= 0x100_0000_0000u64,
                        tot == 0 ==> forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) ==> !passed(
                            c as int,
                            w as int,
                            bits,
                        ),
                    decreases bits,
                {
                    proof {
                        lemma_passed_step(w as int, bits);
                    }
                    let t = bits.trailing_zeros();
                    let c = 64 * w + t as usize;
                    bits = bits & (bits - 1);
                    let mut bc = bl;
                    for i in 0..tl.len()
                        invariant
                            tls.len() == tl.len(),
                            c < 512,
                            forall|b: u16| #[trigger] self.pok(tls, sls, sym, b, c as u16) ==> mbit(bc, b as int),
                    {
                        proof {
                            assert(self.fun_ok(tls[i as int], l as int, true));
                        }
                        let y = info_pre_y(
                            &self.info_c[tl[i] as usize],
                            c as u16,
                            Ghost(self.res[tls[i as int].x as int]@),
                            Ghost(self.rest[tls[i as int].x as int]@),
                        );
                        proof {
                            assert forall|b: u16| #[trigger] self.pok(tls, sls, sym, b, c as u16) implies !mbit(
                                self.tg.hyp0[y as int],
                                b as int,
                            ) by {
                                assert(self.tight_ok(tls[i as int], b, c as u16));
                                assert(dotn(b, y, 9));
                            }
                        }
                        m_andn(&mut bc, &self.tg.hyp0[y as usize]);
                    }
                    if m_is_zero(&bc) {
                        proof {
                            assert forall|b: u16, c2: u16| #[trigger] self.pok(tls, sls, sym, b, c2) && tot == 0 implies !passed(
                                c2 as int,
                                w as int,
                                bits,
                            ) by {
                                if c2 as int == c as int {
                                    assert(mbit(bc, b as int));
                                }
                            }
                        }
                        continue;
                    }
                    for i in 0..sl.len()
                        invariant
                            sls.len() == sl.len(),
                            c < 512,
                            forall|b: u16| #[trigger] self.pok(tls, sls, sym, b, c as u16) ==> mbit(bc, b as int),
                    {
                        if !m_tst(&self.row_c[sl[i] as usize], c) {
                            proof {
                                assert forall|b: u16| #[trigger] self.pok(tls, sls, sym, b, c as u16) implies mbit(
                                    sls[i as int].col,
                                    b as int,
                                ) by {
                                    assert(slack_ok(sls[i as int], b, c as u16));
                                }
                            }
                            m_and(&mut bc, &self.col_c[sl[i] as usize]);
                        }
                    }
                    let p = m_pop(&bc);
                    tot = tot + p as u64;
                    proof {
                        assert forall|b: u16, c2: u16| #[trigger] self.pok(tls, sls, sym, b, c2) && tot == 0 implies !passed(
                            c2 as int,
                            w as int,
                            bits,
                        ) by {
                            if c2 as int == c as int {
                                assert(mbit(bc, b as int));
                            }
                        }
                    }
                    if tot > cap {
                        return tot;
                    }
                }
                proof {
                    assert forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) && tot == 0 implies c as int / 64
                        >= w + 1 by {
                        lemma_passed_word(c0, w as int, c as int);
                    }
                }
                w = w + 1;
            }
        }
        proof {
            if tot == 0 {
                assert forall|b: u16, c: u16| !#[trigger] self.pok(tls, sls, sym, b, c) by {
                }
                self.lemma_no_pok(l as int, tls, sls, sym);
            }
        }
        tot
    }
}

/// (b, c) is among the pairs of the list s.
pub open spec fn has_pair(s: Seq<(u16, u16)>, b: u16, c: u16) -> bool {
    exists|j: int| 0 <= j < s.len() && s[j] == (b, c)
}

/// A push keeps the pairs of the list and adds its own.
pub proof fn lemma_has_pair_push(s: Seq<(u16, u16)>, p: (u16, u16))
    ensures
        forall|b: u16, c: u16| has_pair(s, b, c) ==> #[trigger] has_pair(s.push(p), b, c),
        has_pair(s.push(p), p.0, p.1),
{
    assert forall|b: u16, c: u16| has_pair(s, b, c) implies #[trigger] has_pair(s.push(p), b, c) by {
        let j = choose|j: int| 0 <= j < s.len() && s[j] == (b, c);
        assert(s.push(p)[j] == s[j]);
    }
    assert(s.push(p)[s.len() as int] == p);
}

impl Kern {
    /// ckern's list without the symmetry: the candidate pairs (b, c), both nonzero, of the unassigned term l.  The
    /// pair of term l of every completion that is a decomposition is in the list.
    pub fn list(&mut self, l: usize, sym: bool) -> (out: Vec<(u16, u16)>)
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            l < old(self).r,
            !abit(old(self).assigned, l as int),
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).same_but_cache(old(self)),
            forall|j: int| 0 <= j < out.len() ==> 1 <= (#[trigger] out[j]).0 < 512 && 1 <= out[j].1 < 512,
            forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                completes32(final(self).bsel@, final(self).csel@, final(self).assigned, b2, c2, final(self).r as int) && is_decomp32(
                    final(self).tg.ts@,
                    final(self).a@,
                    b2,
                    c2,
                    final(self).r as int,
                ) && (sym ==> mbit(final(self).tg.orbit_min, b2[l as int] as int)) ==> has_pair(out@, b2[l as int], c2[l as int]),
    {
        let ghost s_entry = *self;
        let mut tl: Vec<u32> = Vec::new();
        let mut sl: Vec<u32> = Vec::new();
        std::mem::swap(&mut tl, &mut self.tl);
        std::mem::swap(&mut sl, &mut self.sl);
        proof {
            s_entry.lemma_same_data(self);
            s_entry.lemma_cache_same(self);
        }
        let out = self.list_with(l, sym, &mut tl, &mut sl);
        let ghost s_end = *self;
        std::mem::swap(&mut tl, &mut self.tl);
        std::mem::swap(&mut sl, &mut self.sl);
        proof {
            s_end.lemma_same_data(self);
            s_end.lemma_cache_same(self);
        }
        out
    }

    /// list with the lists tl and sl of classify given (the body of ckern's list).
    #[verifier::loop_isolation(false)]
    pub fn list_with(&mut self, l: usize, sym: bool, tl: &mut Vec<u32>, sl: &mut Vec<u32>) -> (out: Vec<(u16, u16)>)
        requires
            old(self).state_ok(),
            old(self).cache_ok(),
            l < old(self).r,
            !abit(old(self).assigned, l as int),
        ensures
            final(self).state_ok(),
            final(self).cache_ok(),
            final(self).same_but_cache(old(self)),
            forall|j: int| 0 <= j < out.len() ==> 1 <= (#[trigger] out[j]).0 < 512 && 1 <= out[j].1 < 512,
            forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                completes32(final(self).bsel@, final(self).csel@, final(self).assigned, b2, c2, final(self).r as int) && is_decomp32(
                    final(self).tg.ts@,
                    final(self).a@,
                    b2,
                    c2,
                    final(self).r as int,
                ) && (sym ==> mbit(final(self).tg.orbit_min, b2[l as int] as int)) ==> has_pair(out@, b2[l as int], c2[l as int]),
    {
        let (gt, gs) = self.classify(l, tl, sl);
        let ghost tls = gt@;
        let ghost sls = gs@;
        let mut c0 = m_all();
        let mut bl = m_all();
        for i in 0..tl.len()
            invariant
                tls.len() == tl.len(),
                forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) ==> mbit(c0, c as int) && mbit(
                    bl,
                    b as int,
                ),
        {
            proof {
                assert forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) implies mbit(
                    tls[i as int].row,
                    c as int,
                ) && mbit(tls[i as int].col, b as int) by {
                    assert(self.tight_ok(tls[i as int], b, c));
                }
            }
            m_and(&mut c0, &self.row_c[tl[i] as usize]);
            m_and(&mut bl, &self.col_c[tl[i] as usize]);
        }
        m_clear0(&mut bl);
        if sym {
            m_and(&mut bl, &self.tg.orbit_min);
        }
        m_clear0(&mut c0);
        let mut out: Vec<(u16, u16)> = Vec::with_capacity(256);
        let mut w: usize = 0;
        while w < 8
            invariant
                w <= 8,
                forall|j: int| 0 <= j < out.len() ==> 1 <= (#[trigger] out[j]).0 < 512 && 1 <= out[j].1 < 512,
                forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) && b as int / 64 < w ==> has_pair(
                    out@,
                    b,
                    c,
                ),
            decreases 8 - w,
        {
            let mut bits = bl[w];
            proof {
                assert forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) implies passed(
                    b as int,
                    w as int,
                    bits,
                ) == (b as int / 64 < w) by {
                    lemma_passed_word(bl, w as int, b as int);
                }
            }
            while bits != 0
                invariant
                    w < 8,
                    forall|i: int| #[trigger] wbit(bits, i) ==> wbit(bl[w as int], i),
                    forall|j: int| 0 <= j < out.len() ==> 1 <= (#[trigger] out[j]).0 < 512 && 1 <= out[j].1 < 512,
                    forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) && passed(b as int, w as int, bits)
                        ==> has_pair(out@, b, c),
                decreases bits,
            {
                proof {
                    lemma_passed_step(w as int, bits);
                    lemma_lowest(bits);
                }
                let t = bits.trailing_zeros();
                let b = 64 * w + t as usize;
                proof {
                    assert(wbit(bl[w as int], t as int));
                    assert(mbit(bl, b as int));
                }
                let ghost bits0 = bits;
                bits = bits & (bits - 1);
                let mut cb = c0;
                for i in 0..tl.len()
                    invariant
                        tls.len() == tl.len(),
                        b < 512,
                        forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) ==> mbit(cb, c as int),
                        forall|v: int| 0 <= v < 512 && #[trigger] mbit(cb, v) ==> mbit(c0, v),
                {
                    proof {
                        assert(self.fun_ok(tls[i as int], l as int, true));
                    }
                    let x = info_pre_x(
                        &self.info_c[tl[i] as usize],
                        b as u16,
                        Ghost(self.res[tls[i as int].x as int]@),
                        Ghost(self.rest[tls[i as int].x as int]@),
                    );
                    proof {
                        assert forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) implies !mbit(
                            self.tg.hyp0[x as int],
                            c as int,
                        ) by {
                            assert(self.tight_ok(tls[i as int], b as u16, c));
                            assert(dotn(c, x, 9));
                        }
                    }
                    m_andn(&mut cb, &self.tg.hyp0[x as usize]);
                }
                for i in 0..sl.len()
                    invariant
                        sls.len() == sl.len(),
                        b < 512,
                        forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) ==> mbit(cb, c as int),
                        forall|v: int| 0 <= v < 512 && #[trigger] mbit(cb, v) ==> mbit(c0, v),
                {
                    if !m_tst(&self.col_c[sl[i] as usize], b) {
                        proof {
                            assert forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) implies mbit(
                                sls[i as int].row,
                                c as int,
                            ) by {
                                assert(slack_ok(sls[i as int], b as u16, c));
                            }
                        }
                        m_and(&mut cb, &self.row_c[sl[i] as usize]);
                    }
                }
                let mut w2: usize = 0;
                while w2 < 8
                    invariant
                        w < 8,
                        w2 <= 8,
                        1 <= b < 512,
                        forall|i: int| #[trigger] wbit(bits, i) ==> wbit(bl[w as int], i),
                        forall|j: int| 0 <= j < out.len() ==> 1 <= (#[trigger] out[j]).0 < 512 && 1 <= out[j].1 < 512,
                        forall|b1: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b1, c) && passed(
                            b1 as int,
                            w as int,
                            bits0,
                        ) ==> has_pair(out@, b1, c),
                        forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) && c as int / 64 < w2 ==> has_pair(
                            out@,
                            b as u16,
                            c,
                        ),
                    decreases 8 - w2,
                {
                    let mut cbits = cb[w2];
                    proof {
                        assert forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) implies passed(
                            c as int,
                            w2 as int,
                            cbits,
                        ) == (c as int / 64 < w2) by {
                            lemma_passed_word(cb, w2 as int, c as int);
                        }
                    }
                    while cbits != 0
                        invariant
                            w < 8,
                            w2 < 8,
                            1 <= b < 512,
                            forall|i: int| #[trigger] wbit(cbits, i) ==> wbit(cb[w2 as int], i),
                            forall|j: int| 0 <= j < out.len() ==> 1 <= (#[trigger] out[j]).0 < 512 && 1 <= out[j].1 < 512,
                            forall|b1: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b1, c) && passed(
                                b1 as int,
                                w as int,
                                bits0,
                            ) ==> has_pair(out@, b1, c),
                            forall|c: u16| #[trigger] self.pok(tls, sls, sym, b as u16, c) && passed(
                                c as int,
                                w2 as int,
                                cbits,
                            ) ==> has_pair(out@, b as u16, c),
                        decreases cbits,
                    {
                        proof {
                            lemma_passed_step(w2 as int, cbits);
                            lemma_lowest(cbits);
                        }
                        let t2 = cbits.trailing_zeros();
                        let c = 64 * w2 + t2 as usize;
                        proof {
                            assert(wbit(cb[w2 as int], t2 as int));
                            assert(mbit(cb, c as int));
                            assert(mbit(c0, c as int));
                        }
                        cbits = cbits & (cbits - 1);
                        let ghost out0 = out@;
                        out.push((b as u16, c as u16));
                        proof {
                            lemma_has_pair_push(out0, (b as u16, c as u16));
                        }
                    }
                    w2 = w2 + 1;
                }
                proof {
                    assert forall|b1: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b1, c) && passed(
                        b1 as int,
                        w as int,
                        bits,
                    ) implies has_pair(out@, b1, c) by {
                        if b1 as int == b as int {
                            assert(b1 == b as u16);
                            assert(self.pok(tls, sls, sym, b as u16, c));
                            assert(c as int / 64 < 8);
                        } else {
                            assert(passed(b1 as int, w as int, bits0));
                        }
                    }
                }
            }
            proof {
                assert forall|b: u16, c: u16| #[trigger] self.pok(tls, sls, sym, b, c) && b as int / 64 < w + 1 implies has_pair(
                    out@,
                    b,
                    c,
                ) by {
                    lemma_passed_word(bl, w as int, b as int);
                }
            }
            w = w + 1;
        }
        proof {
            assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) && is_decomp32(
                    self.tg.ts@,
                    self.a@,
                    b2,
                    c2,
                    self.r as int,
                ) && (sym ==> mbit(self.tg.orbit_min, b2[l as int] as int)) implies has_pair(out@, b2[l as int], c2[
                l as int]) by {
                self.lemma_pair_ok(l as int, tls, sls, b2, c2);
                assert(self.pok(tls, sls, sym, b2[l as int], c2[l as int]));
            }
        }
        out
    }
}

} // verus!
