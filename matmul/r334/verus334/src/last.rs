//! The last step (2026-12-25; phase 6 of PLAN_334.md): from the bound 27 of the two point classes to the theorem.
//!
//! A decomposition of <3,3,4> with 27 terms or fewer, after the terms with a zero factor are dropped:
//!
//! - when every first factor has rank one, it has at least 36 terms (`lemma_rank_one_36`, flat.rs);
//! - otherwise some first factor a has rank two or three.  A symmetry of <3,3,4> maps a to the vector v2 of the
//!   point class of rank two or to the vector v3 of the point class of rank three.  The image of the
//!   decomposition under that symmetry (`lemma_transport`, quot.rs) is a decomposition with the first factor v at
//!   one term at least.  Modulo the point of v, the bound 27 of the point says that at most r - 27 first factors
//!   lie in the point (`lemma_cap`): none.
//!
//! The run checks one fact for each of the 511 nonzero matrices (`check_matrices`): a column and a row whose
//! product it is, or a checked symmetry that maps it to v2 or v3.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::quot::*;
use crate::quo::*;
use crate::flat::*;
use crate::raise::*;
use crate::ladder::*;
#[cfg(verus_keep_ghost)]
use crate::ip_sym::sym_wit;
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm334, decomp_of, rank_le, nonzero_terms, lemma_drop_zero_terms};

verus! {

/// The product of the column u and the row w (three bits each).
pub fn outer_exec(u: u16, w: u16) -> (a: u16)
    requires
        u < 8,
        w < 8,
    ensures
        is_outer(a, u, w),
{
    let r0: u16 = if u & 1 == 1 { w } else { 0 };
    let r1: u16 = if u & 2 == 2 { w << 3 } else { 0 };
    let r2: u16 = if u & 4 == 4 { w << 6 } else { 0 };
    let a: u16 = r0 | r1 | r2;
    proof {
        assert forall|i: int, j: int| 0 <= i < 3 && 0 <= j < 3 implies #[trigger] bit(a, 3 * i + j) == (bit(u, i) && bit(w, j)) by {
            let iu = i as u16;
            let ju = j as u16;
            let su = (3 * i + j) as u16;
            assert(((a >> su) & 1u16 == 1u16) == (((u >> iu) & 1u16 == 1u16) && ((w >> ju) & 1u16 == 1u16))) by (bit_vector)
                requires
                    u < 8,
                    w < 8,
                    iu < 3,
                    ju < 3,
                    su == 3 * iu + ju,
                    r0 == (if u & 1 == 1 { w } else { 0u16 }),
                    r1 == (if u & 2 == 2 { w << 3 } else { 0u16 }),
                    r2 == (if u & 4 == 4 { w << 6 } else { 0u16 }),
                    a == r0 | r1 | r2,
            ;
        }
    }
    a
}

/// The matrix a has rank one, or a symmetry of the table maps it to v2 or to v3.
pub open spec fn mat_ok(st: &SymTab, a: int, v2: u16, v3: u16) -> bool {
    rank_one(a as u16) || exists|g: int| 0 <= g < st.syms.len() && ((#[trigger] st.pts[g])[a] == v2 || st.pts[g][a] == v3)
}

/// Every nonzero matrix has rank one, or a symmetry of the table maps it to v2 or to v3.
pub open spec fn all_matrices(st: &SymTab, v2: u16, v3: u16) -> bool {
    forall|a: int| 1 <= a < 512 ==> #[trigger] mat_ok(st, a, v2, v3)
}

/// The check of the witnesses of the matrices: for the matrix a, kind[a] = 0 with a column wa[a] and a row wb[a],
/// or another kind with the number wa[a] of a symmetry of the table.
#[verifier::loop_isolation(false)]
pub fn check_matrices(st: &SymTab, kind: &Vec<u8>, wa: &Vec<u16>, wb: &Vec<u16>, v2: u16, v3: u16) -> (ok: bool)
    ensures
        ok ==> all_matrices(st, v2, v3),
{
    if kind.len() != 512 || wa.len() != 512 || wb.len() != 512 || st.pts.len() != st.syms.len() {
        return false;
    }
    let mut a: usize = 1;
    while a < 512
        invariant
            1 <= a <= 512,
            forall|a2: int| 1 <= a2 < a ==> #[trigger] mat_ok(st, a2, v2, v3),
        decreases 512 - a,
    {
        if kind[a] == 0 {
            if wa[a] >= 8 || wb[a] >= 8 {
                return false;
            }
            let o = outer_exec(wa[a], wb[a]);
            if o as usize != a {
                return false;
            }
            proof {
                assert(is_outer(a as u16, wa[a as int], wb[a as int]));
                assert(rank_one(a as u16));
            }
        } else {
            let g = wa[a] as usize;
            if g >= st.syms.len() || st.pts[g].len() != 512 {
                return false;
            }
            let img = st.pts[g][a];
            if img != v2 && img != v3 {
                return false;
            }
            proof {
                assert(st.pts[g as int][a as int] == v2 || st.pts[g as int][a as int] == v3);
                assert(mat_ok(st, a as int, v2, v3));
            }
        }
        a = a + 1;
    }
    true
}

/// A term with p counts.
pub proof fn lemma_ccount_ge1(p: spec_fn(int) -> bool, t: int, n: int)
    requires
        0 <= t < n,
        p(t),
    ensures
        ccount(p, n) >= 1,
    decreases n,
{
    if t < n - 1 {
        lemma_ccount_ge1(p, t, n - 1);
    }
}

/// **The last step.**  With the bound 27 of the points of v2 and v3, <3,3,4> has no decomposition into r <= 27
/// terms.
pub proof fn theorem_last(ts: Seq<u16>, st: &SymTab, v2: u16, v3: u16, r: int)
    requires
        is_mm334(ts),
        st.ok(ts),
        all_matrices(st, v2, v3),
        lb_ok(ts, seq![v2], 27),
        lb_ok(ts, seq![v3], 27),
        0 <= r <= 27,
    ensures
        !rank_le(ts, r),
{
    if rank_le(ts, r) {
        let (a0, b0, c0) = choose|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| #[trigger] decomp_of(ts, a, b, c, r);
        let out = lemma_drop_zero_terms(ts, a0, b0, c0, r);
        let a = out.0;
        let b = out.1;
        let c = out.2;
        let r1 = out.3;
        assert(decomp_of(ts, a, b, c, r1));
        assert(nonzero_terms(a, b, c, r1));
        if forall|t: int| 0 <= t < r1 ==> rank_one(#[trigger] a[t]) {
            lemma_rank_one_36(ts, a, b, c, r1);
        } else {
            let t1 = choose|t: int| 0 <= t < r1 && !rank_one(#[trigger] a[t]);
            let av = a[t1];
            assert(1 <= av < 512);
            assert(mat_ok(st, av as int, v2, v3));
            let g = choose|g: int| 0 <= g < st.syms.len() && ((#[trigger] st.pts[g])[av as int] == v2 || st.pts[g][av as int] == v3);
            let w = st.syms[g];
            let prow = w.prow@;
            let pt = st.pts[g]@;
            let pinv = st.pinvs[g]@;
            assert(sym_wit(ts, 9, prow, w.bs@, w.cs@, w.sw) && ptab_ok(prow, pt, pinv));
            let v = pt[av as int];
            assert(v == v2 || v == v3);
            // the image of the decomposition under the symmetry
            lemma_mod_of_decomp(ts, a, b, c, r1);
            assert(nz_pairs(b, c, r1)) by {
                assert forall|t: int| 0 <= t < r1 implies 1 <= #[trigger] b[t] < 4096 && 1 <= c[t] < 4096 by {
                    assert(a[t] != 0 && b[t] != 0 && c[t] != 0);
                    assert(a[t] < 512 && b[t] < 4096 && c[t] < 4096);
                }
            }
            let e0 = Seq::<u16>::empty();
            let o2 = lemma_transport(ts, e0, a, b, c, r1, prow, w.bs@, w.cs@, w.sw);
            let a2 = qseq(prow, 9, a);
            assert(qseq(prow, 9, e0) =~= e0);
            assert(decomp_mod(ts, e0, a2, o2.0, o2.1, r1));
            // its first factors are nonzero 9-bit vectors
            lemma_ptab_injective(prow, pt, pinv);
            lemma_qval_zero(prow);
            assert forall|t: int| 0 <= t < r1 implies 1 <= #[trigger] a2[t] < 512 by {
                lemma_qval_lt512(prow, a[t]);
                assert(a2[t] == qval(prow, 9, a[t]));
                assert(a[t] != 0 && a[t] < 512);
                if a2[t] == 0u16 {
                    assert(qval(prow, 9, a[t]) == qval(prow, 9, 0u16));
                }
            }
            // the term t1 has the first factor v
            assert(a2[t1] == qval(prow, 9, av));
            assert(pt[av as int] == qval(prow, 9, av));
            let u = seq![v];
            assert(u[0] == v);
            assert(holds_all(u, e0));
            assert(lb_ok(ts, u, 27)) by {
                if v == v2 {
                    assert(u =~= seq![v2]);
                } else {
                    assert(u =~= seq![v3]);
                }
            }
            lemma_cap(ts, e0, u, a2, o2.0, o2.1, r1, 27);
            let p = |t: int| u.contains(a2[t]);
            assert(u.contains(a2[t1]));
            lemma_ccount_ge1(p, t1, r1);
        }
    }
}

impl Ladder {
    /// **The last step on the ladder.**  c2 and c3 are the classes of the two points: one element each, with the
    /// bound 27 in the ladder.  `syms` are symmetries, and (kind, wa, wb) the witnesses of the 511 nonzero matrices
    /// (`check_matrices`).  True: under the premise of the ladder, <3,3,4> has no decomposition into 27 terms or
    /// fewer.
    pub fn last_step(&self, syms: Vec<SymW>, kind: &Vec<u8>, wa: &Vec<u16>, wb: &Vec<u16>, c2: usize, c3: usize) -> (ok: bool)
        requires
            self.inv(),
        ensures
            ok ==> (self.premise() ==> forall|r: int| 0 <= r <= 27 ==> !#[trigger] rank_le(self.trows@, r)),
    {
        if c2 >= self.reps.len() || c3 >= self.reps.len() {
            return false;
        }
        if self.reps[c2].len() != 1 || self.reps[c3].len() != 1 || self.lb[c2] < 27 || self.lb[c3] < 27 {
            return false;
        }
        let v2 = self.reps[c2][0];
        let v3 = self.reps[c3][0];
        let st = match SymTab::new(&self.trows, syms) {
            Some(t) => t,
            None => {
                return false;
            },
        };
        if !check_matrices(&st, kind, wa, wb, v2, v3) {
            return false;
        }
        proof {
            if self.premise() {
                let ts = self.trows@;
                assert(lb_ok(ts, self.reps[c2 as int]@, self.lb[c2 as int] as int));
                assert(lb_ok(ts, self.reps[c3 as int]@, self.lb[c3 as int] as int));
                assert(self.reps[c2 as int]@ =~= seq![v2]);
                assert(self.reps[c3 as int]@ =~= seq![v3]);
                lemma_lb_mono(ts, seq![v2], self.lb[c2 as int] as int, 27);
                lemma_lb_mono(ts, seq![v3], self.lb[c3 as int] as int, 27);
                assert forall|r: int| 0 <= r <= 27 implies !#[trigger] rank_le(ts, r) by {
                    theorem_last(ts, &st, v2, v3, r);
                }
            }
        }
        true
    }
}

} // verus!
