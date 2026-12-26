//! The information of the functionals during the search (stage S2 of PLAN_334.md): `update_info` of ../ccore.rs and
//! the stack `saved` that puts the old information back when a node is left.
//!
//! After a term is assigned, only the residuals of its functionals changed.  For each of them the node pushes the
//! old information on the stack and computes the new one: the rank always, the families and the kernels only when
//! the functional is tight or has slack 1 (`Kern::inf_ok` says exactly this).  `undo` is the information after the
//! entries of the stack from a base on are put back, the last one first; `Kern::restore` does it.

use vstd::prelude::*;
use crate::linalg::*;
use crate::resid::*;
use crate::kterm::*;
use crate::filters::*;
use crate::info::*;
use crate::kvirt::{derive_info, find_case};
#[cfg(verus_keep_ghost)]
use crate::rank1::{lemma_rank_one, lemma_transposed_outer, lemma_outer_lt4096, case_rank, case_ok};
#[cfg(verus_keep_ghost)]
use crate::ksearch::lemma_add_outer_twice;
use crate::ktab::*;
use crate::kstate::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::dot;
#[cfg(verus_keep_ghost)]
use crate::rank2::lemma_rank_theorem;

verus! {

/// The information after the saved entries from sbase on are put back, the last one first.
pub open spec fn undo(inf: Seq<Info>, saved: Seq<(u16, Info)>, sbase: int) -> Seq<Info>
    decreases saved.len(),
{
    if saved.len() <= sbase || saved.len() == 0 {
        inf
    } else {
        undo(inf.update(saved.last().0 as int, saved.last().1), saved.drop_last(), sbase)
    }
}

/// Pushing the old information of x and writing a new one changes nothing that `undo` gives.
pub proof fn lemma_undo_push(inf: Seq<Info>, saved: Seq<(u16, Info)>, sbase: int, x: int, new: Info)
    requires
        0 <= sbase <= saved.len(),
        0 <= x < inf.len(),
        x < 65536,
    ensures
        undo(inf.update(x, new), saved.push((x as u16, inf[x])), sbase) == undo(inf, saved, sbase),
{
    let s2 = saved.push((x as u16, inf[x]));
    assert(s2.drop_last() =~= saved);
    assert(inf.update(x, new).update(x, inf[x]) =~= inf);
}

/// A term that satisfies p below n makes the count at least 1.
pub proof fn lemma_ccount_pos(p: spec_fn(int) -> bool, n: int, l: int)
    requires
        0 <= l < n,
        p(l),
    ensures
        ccount(p, n) >= 1,
    decreases n,
{
    if n - 1 != l {
        lemma_ccount_pos(p, n - 1, l);
    }
}

impl Kern {
    /// The fields that the residuals, the counts and the assignment are made of.
    pub open spec fn same_core(&self, other: &Kern) -> bool {
        &&& self.tb == other.tb
        &&& self.r == other.r
        &&& self.a@ == other.a@
        &&& self.lift == other.lift
        &&& self.grp@ == other.grp@
        &&& self.gsz@ == other.gsz@
        &&& self.res@ == other.res@
        &&& self.rest@ == other.rest@
        &&& self.u@ == other.u@
        &&& self.assigned == other.assigned
        &&& self.bsel@ == other.bsel@
        &&& self.csel@ == other.csel@
        &&& self.nodes == other.nodes
        &&& self.maxnodes == other.maxnodes
        &&& self.aborted == other.aborted
        &&& self.found == other.found
        &&& self.sol_b@ == other.sol_b@
        &&& self.sol_c@ == other.sol_c@
        &&& self.opt == other.opt
    }

    /// state_ok reads the core fields and the length of the information only.
    pub proof fn lemma_same_core(&self, other: &Kern)
        requires
            self.state_ok(),
            self.same_core(other),
            other.inf.len() == self.inf.len(),
        ensures
            other.state_ok(),
    {
        assert forall|x: int| 1 <= x < other.tb.xl implies #[trigger] other.x_ok(x) by {
            assert(self.x_ok(x));
        }
    }

    /// The entries of the stack from sbase on name functionals.
    pub open spec fn saved_ok(&self, sbase: int) -> bool {
        forall|i: int| sbase <= i < self.saved.len() ==> ((#[trigger] self.saved[i]).0 as int) < self.tb.xl
    }

    /// An unassigned term that reaches X makes the count of X at least 1.
    pub proof fn lemma_u_pos(&self, l: int, x: int)
        requires
            self.state_ok(),
            0 <= l < self.r,
            !abit(self.assigned, l),
            1 <= x < self.tb.xl,
            dot(self.a[l], x as u16),
        ensures
            self.u[x] >= 1,
    {
        assert(self.x_ok(x));
        lemma_ccount_pos(reaches(self.a@, self.assigned, x as u16), self.r as int, l);
    }

    /// ccore's update_info for a functional whose residual changed: the old information goes on the stack; the new
    /// one has the rank of the residual and, when X is tight or has slack 1 (or less) or `full` asks it (ccore's
    /// materialize and the information of the functionals of a node's branching term), its families and kernels.
    pub fn update_info(&mut self, x: usize, full: bool)
        requires
            old(self).state_ok(),
            1 <= x < old(self).tb.xl,
        ensures
            final(self).state_ok(),
            final(self).same_core(old(self)),
            final(self).inf_ok(x as int),
            final(self).inf@ == old(self).inf@.update(x as int, final(self).inf[x as int]),
            final(self).saved@ == old(self).saved@.push((x as u16, old(self).inf[x as int])),
    {
        let ghost s0 = *self;
        let old_i = self.inf[x];
        self.saved.push((x as u16, old_i));
        let ux = self.u[x];
        proof {
            assert(s0.x_ok(x as int));
        }
        if ux < 1 {
            let mut i = old_i;
            i.rk = 0;
            i.vcase = 0;
            i.kf = 0;
            self.inf.set(x, i);
            proof {
                assert(self.u[x as int] == ux);
                assert(self.inf_ok(x as int));
            }
        } else {
            let row = self.res[x];
            let rk = rank12(&row);
            if (ux as i32) <= (rk as i32) + 1 || full {
                let col = self.rest[x];
                let i = info_compute(&row, &col);
                proof {
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(row@, bas, gk, gr, rk as nat);
                    let (cbas, cgk, cgr) = choose|cbas: Seq<u16>, cgk: Seq<u16>, cgr: Seq<u16>| #[trigger]
                        rank_witness(col@, cbas, cgk, cgr, i.rk as nat);
                    lemma_rank_theorem(row@, col@, bas, gk, gr, rk as nat, cbas, cgk, cgr, i.rk as nat);
                    assert(rank_witness(row@, bas, gk, gr, i.rk as nat));
                }
                self.inf.set(x, i);
                proof {
                    assert(self.inf[x as int] == i);
                    assert(self.res[x as int]@ == row@);
                    assert(self.rest[x as int]@ == col@);
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(row@, bas, gk, gr, i.rk as nat);
                    assert(rank_witness(self.res[x as int]@, bas, gk, gr, self.inf[x as int].rk as nat));
                    assert(self.inf_ok(x as int));
                }
            } else {
                let mut i = old_i;
                i.rk = rk;
                i.vcase = 0;
                i.kf = 0;
                self.inf.set(x, i);
                proof {
                    assert(self.inf[x as int].rk == rk);
                    assert(self.res[x as int]@ == row@);
                    assert(self.u[x as int] == ux);
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(row@, bas, gk, gr, rk as nat);
                    assert(rank_witness(self.res[x as int]@, bas, gk, gr, self.inf[x as int].rk as nat));
                    assert(self.inf_ok(x as int));
                }
            }
        }
        proof {
            s0.lemma_same_core(self);
        }
    }

    /// As `update_info`, for a functional whose stored information is that of the parent's residual M = R + b c^T
    /// (stage S7): the case of the rank-one rule comes from it with its certificates, each one checked against M
    /// (kvirt.rs, `find_case`); with pv (the stored rank is that of M, `pinf_ok`) the rank of R is the rank of M
    /// plus 1, minus 1 or the same as the case says (rank1.rs), else that of `rank12` on R; at slack 0 or 1 the
    /// kernels come from those of M by the case, each one checked, with no elimination of the information.
    pub fn update_virtual(&mut self, x: usize, b: u16, c: u16, pv: bool)
        requires
            old(self).state_ok(),
            1 <= x < old(self).tb.xl,
            pv ==> old(self).pinf_ok(x as int, b, c),
        ensures
            final(self).state_ok(),
            final(self).same_core(old(self)),
            final(self).inf_ok(x as int),
            final(self).inf@ == old(self).inf@.update(x as int, final(self).inf[x as int]),
            final(self).saved@ == old(self).saved@.push((x as u16, old(self).inf[x as int])),
    {
        let ghost s0 = *self;
        let old_i = self.inf[x];
        self.saved.push((x as u16, old_i));
        let ux = self.u[x];
        proof {
            assert(s0.x_ok(x as int));
        }
        if ux < 1 {
            let mut i = old_i;
            i.rk = 0;
            i.vcase = 0;
            i.kf = 0;
            self.inf.set(x, i);
            proof {
                assert(self.u[x as int] == ux);
                assert(self.inf_ok(x as int));
            }
        } else {
            let row = self.res[x];
            let col = self.rest[x];
            let mut cs: (u8, u16, u16, u16, u16) = (0, 0, 0, 0, 0);
            if b < 4096 && c < 4096 {
                cs = find_case(&old_i, &row, &col, b, c);
            }
            let r0 = old_i.rk;
            let ruled = pv && cs.0 != 0 && ((ux as i32) <= (r0 as i32) || (old_i.kf != 0 && (ux as i32) <= (r0 as i32) + 2))
                && r0 <= 12 && (cs.0 != 1 || r0 < 12) && (cs.0 != 5
                || r0 >= 1);
            let rk: u8 = if ruled {
                if cs.0 == 1 {
                    r0 + 1
                } else if cs.0 == 5 {
                    r0 - 1
                } else {
                    r0
                }
            } else {
                rank12(&row)
            };
            proof {
                if ruled {
                    // the rank-one rule from the rank of the parent's residual M = R + b c^T
                    assert(s0.pinf_ok(x as int, b, c));
                    assert(s0.u[x as int] as int <= s0.inf[x as int].rk as int || (s0.inf[x as int].kf != 0
                        && s0.u[x as int] as int <= s0.inf[x as int].rk as int + 2));
                    let m = add_outer(row@, b, c);
                    let mt = add_outer(col@, c, b);
                    assert(transposed(row@, col@));
                    lemma_transposed_outer(row@, col@, b, c);
                    lemma_outer_lt4096(row@, b, c);
                    lemma_outer_lt4096(col@, c, b);
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger]
                        rank_witness(m, bas, gk, gr, r0 as nat);
                    assert(case_ok(m, mt, b, c, cs.0, cs.1, cs.2, cs.3, cs.4));
                    lemma_rank_one(m, mt, b, c, bas, gk, gr, r0 as nat, cs.0, cs.1, cs.2, cs.3, cs.4);
                    lemma_add_outer_twice(row@, b, c);
                    assert(add_outer(m, b, c) =~= row@);
                    assert(case_rank(cs.0, r0 as nat) == rk as nat);
                    let (b2, k2, g2) = choose|b2: Seq<u16>, k2: Seq<u16>, g2: Seq<u16>| #[trigger]
                        rank_witness(add_outer(m, b, c), b2, k2, g2, case_rank(cs.0, r0 as nat));
                    assert(rank_witness(row@, b2, k2, g2, rk as nat));
                }
            }
            if (ux as i32) <= (rk as i32) + 1 {
                let i = derive_info(&old_i, &row, &col, b, c, rk, cs.0, cs.1, cs.2, cs.3, cs.4);
                self.inf.set(x, i);
                proof {
                    assert(self.inf[x as int] == i);
                    assert(self.res[x as int]@ == row@);
                    assert(self.rest[x as int]@ == col@);
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(row@, bas, gk, gr, i.rk as nat);
                    assert(rank_witness(self.res[x as int]@, bas, gk, gr, self.inf[x as int].rk as nat));
                    assert(self.inf_ok(x as int));
                }
            } else {
                let mut i = old_i;
                i.rk = rk;
                i.vcase = 0;
                i.kf = 0;
                self.inf.set(x, i);
                proof {
                    assert(self.inf[x as int].rk == rk);
                    assert(self.res[x as int]@ == row@);
                    assert(self.u[x as int] == ux);
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(row@, bas, gk, gr, rk as nat);
                    assert(rank_witness(self.res[x as int]@, bas, gk, gr, self.inf[x as int].rk as nat));
                    assert(self.inf_ok(x as int));
                }
            }
        }
        proof {
            s0.lemma_same_core(self);
        }
    }

    /// The saved information from sbase on goes back, the last entry first (the loop at the end of ccore's dfs_from).
    pub fn restore(&mut self, sbase: usize)
        requires
            old(self).saved.len() >= sbase,
            old(self).saved_ok(sbase as int),
            old(self).inf.len() == old(self).tb.xl,
        ensures
            final(self).same_core(old(self)),
            final(self).inf@ == undo(old(self).inf@, old(self).saved@, sbase as int),
            final(self).inf.len() == old(self).inf.len(),
            final(self).saved@ == old(self).saved@.subrange(0, sbase as int),
    {
        let ghost s0 = *self;
        while self.saved.len() > sbase
            invariant
                self.same_core(&s0),
                self.inf.len() == self.tb.xl,
                self.saved.len() >= sbase,
                self.saved.len() <= s0.saved.len(),
                self.saved@ == s0.saved@.subrange(0, self.saved.len() as int),
                self.saved_ok(sbase as int),
                undo(self.inf@, self.saved@, sbase as int) == undo(s0.inf@, s0.saved@, sbase as int),
            decreases self.saved.len(),
        {
            let ghost sv = self.saved@;
            let ghost iv = self.inf@;
            proof {
                assert((self.saved[self.saved.len() - 1]).0 < self.tb.xl);
            }
            match self.saved.pop() {
                Some(e) => {
                    self.inf.set(e.0 as usize, e.1);
                    proof {
                        assert(e == sv.last());
                        assert(self.saved@ =~= sv.drop_last());
                        assert(self.inf@ == iv.update(e.0 as int, e.1));
                        assert(self.saved@ =~= s0.saved@.subrange(0, self.saved.len() as int));
                    }
                },
                None => {},
            }
        }
        proof {
            assert(self.saved@ =~= s0.saved@.subrange(0, sbase as int));
        }
    }

    /// The information of a functional whose residual, count and information did not change is still that of its
    /// residual.
    pub proof fn lemma_inf_keep(&self, other: &Kern, x: int)
        requires
            self.inf_ok(x),
            0 <= x < self.res.len(),
            0 <= x < self.inf.len(),
            other.res.len() == self.res.len(),
            other.rest.len() == self.rest.len(),
            other.u.len() == self.u.len(),
            other.inf.len() == self.inf.len(),
            0 <= x < self.rest.len(),
            0 <= x < self.u.len(),
            other.res[x]@ == self.res[x]@,
            other.rest[x]@ == self.rest[x]@,
            other.u[x] == self.u[x],
            other.inf[x] == self.inf[x],
        ensures
            other.inf_ok(x),
    {
    }

    /// The same for the rank of the parent's residual (stage S7, part b).
    pub proof fn lemma_pinf_keep(&self, other: &Kern, x: int, b: u16, c: u16)
        requires
            self.pinf_ok(x, b, c),
            0 <= x < self.res.len(),
            0 <= x < self.inf.len(),
            0 <= x < self.u.len(),
            other.res.len() == self.res.len(),
            other.u.len() == self.u.len(),
            other.inf.len() == self.inf.len(),
            other.res[x]@ == self.res[x]@,
            other.u[x] == self.u[x],
            other.inf[x] == self.inf[x],
        ensures
            other.pinf_ok(x, b, c),
    {
        if other.u[x] as int <= other.inf[x].rk as int {
            let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger]
                rank_witness(add_outer(self.res[x]@, b, c), bas, gk, gr, self.inf[x].rk as nat);
            assert(rank_witness(add_outer(other.res[x]@, b, c), bas, gk, gr, other.inf[x].rk as nat));
        }
    }

    /// After apply or unapply of term l, the functionals that l does not reach keep their residuals and counts, so
    /// their information is still that of their residuals.
    pub proof fn lemma_off_keeps(&self, post: &Kern, l: int, bb: u16, cc: u16, d: int)
        requires
            self.state_ok(),
            0 <= l < self.r,
            self.infs_ok_off(l),
            post.same_fixed(self),
            post.res.len() == self.res.len(),
            post.rest.len() == self.rest.len(),
            post.u.len() == self.u.len(),
            flipped(self.res@, post.res@, self.tb.xs[self.a[l] as int]@, bb, cc),
            flipped(self.rest@, post.rest@, self.tb.xs[self.a[l] as int]@, cc, bb),
            forall|x: int| 0 <= x < self.tb.xl ==> #[trigger] post.u[x] == (if among(
                self.tb.xs[self.a[l] as int]@,
                self.tb.xs[self.a[l] as int].len() as int,
                x,
            ) {
                self.u[x] + d
            } else {
                self.u[x] as int
            }),
        ensures
            post.infs_ok_off(l),
    {
        let v = self.a[l] as int;
        let xs = self.tb.xs[v]@;
        assert(1 <= self.a[l] < self.tb.xl);
        assert forall|x: int| 1 <= x < post.tb.xl && !dot(post.a[l], x as u16) implies #[trigger] post.inf_ok(x) by {
            if among(xs, xs.len() as int, x) {
                let j = choose|j: int| 0 <= j < xs.len() && xs[j] as int == x;
                assert(dot(v as u16, self.tb.xs[v][j]));
            }
            assert(!among(xs, xs.len() as int, x));
            assert(self.inf_ok(x));
            self.lemma_inf_keep(post, x);
        }
    }
}

} // verus!
