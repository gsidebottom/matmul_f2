//! The reduction at run time (stage R4 of PLAN_reduction.md): the checks that give `theorem_reduction` of
//! reduce.rs its facts, on top of the ladder.
//!
//! - `closure_class`: the capacity of the representative of a closure class, by the test of `theorem_closure` over
//!   every set of its entries; the sub-lists are subspaces inside it, each with a class and a symmetry.
//! - `list_cap`: the capacity of a row at 22 terms, from the bound of its class (`lemma_cap_of_lb`) or from the
//!   capacity of its class's representative (`lemma_cap_transport`).
//! - `points_check`: every point has the bound 21.
//! - `kept_check`: every row of the kept table has its capacity.
//! - `reduction_check`: the points, the kept table and the table of symmetries; when it returns true, the rank
//!   bound follows from the premise RR and the two premises on the search for the admissible sets.

use vstd::prelude::*;
use crate::linalg::*;
use crate::quot::*;
use crate::raise::*;
use crate::ladder::*;
use crate::reduce::*;
use crate::ip_leaf::*;
use crate::ip_sym::*;
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm3, rank_ge_23};
#[cfg(verus_keep_ghost)]
use crate::tensor::{mask_of, lemma_mask_of_bit};

verus! {

/// The rows of a table, as lists.
pub open spec fn rows_view(rows: Seq<Vec<u16>>) -> Seq<Seq<u16>> {
    Seq::new(rows.len(), |i: int| rows[i]@)
}

/// The capacities of a table, as numbers.
pub open spec fn caps_view(caps: Seq<u8>) -> Seq<int> {
    Seq::new(caps.len(), |i: int| caps[i] as int)
}

/// The count of the first factors in a list is at most the number of terms.
pub proof fn lemma_cnt_in_bound(s: Seq<u16>, a: Seq<u16>, r: int)
    requires
        0 <= r,
    ensures
        cnt_in(s, a, r) <= r,
    decreases r,
{
    if r > 0 {
        lemma_cnt_in_bound(s, a, r - 1);
    }
}

/// A capacity holds for every larger number.
pub proof fn lemma_cap_mono(ts: Seq<u16>, s: Seq<u16>, r: int, k: int, k2: int)
    requires
        cap_ok(ts, s, r, k),
        k <= k2,
    ensures
        cap_ok(ts, s, r, k2),
{
}

/// cc[c] is a capacity at 22 terms of the representative of each class, under the premise RR.
pub open spec fn cc_ok(ld: &Ladder, cc: Seq<u8>) -> bool {
    &&& cc.len() == ld.reps.len()
    &&& ld.rr_ok() ==> forall|c: int| 0 <= c < ld.reps.len() ==> cap_ok(ld.trows@, #[trigger] ld.reps[c]@, 22, cc[c] as int)
}

/// The capacities at the start: 22 for every class.
pub fn cc_new(ld: &Ladder) -> (cc: Vec<u8>)
    ensures
        cc_ok(ld, cc@),
{
    let mut cc: Vec<u8> = Vec::new();
    let mut c: usize = 0;
    while c < ld.reps.len()
        invariant
            c <= ld.reps.len(),
            cc.len() == c,
            forall|c2: int| 0 <= c2 < c ==> #[trigger] cc@[c2] == 22u8,
        decreases ld.reps.len() - c,
    {
        cc.push(22);
        c = c + 1;
    }
    proof {
        assert forall|c2: int| 0 <= c2 < ld.reps.len() implies cap_ok(ld.trows@, #[trigger] ld.reps[c2]@, 22, cc@[c2] as int) by {
            let s = ld.reps[c2]@;
            assert forall|a: Seq<u16>, b: Seq<u16>, c3: Seq<u16>| #[trigger] dec_distinct(ld.trows@, a, b, c3, 22) implies cnt_in(
                s,
                a,
                22,
            ) <= 22 by {
                lemma_cnt_in_bound(s, a, 22);
            }
        }
    }
    cc
}

/// The number of the bits below n of w.
pub fn cbits_exec(w: u16, n: usize) -> (r: u8)
    requires
        n <= 16,
    ensures
        r as nat == cbits(w, n as int),
{
    let mut r: u8 = 0;
    for i in 0..n
        invariant
            n <= 16,
            r <= i,
            r as nat == cbits(w, i as int),
    {
        if (w >> (i as u16)) & 1 == 1 {
            r = r + 1;
        }
    }
    r
}

/// The entries of the list are pairwise distinct.
#[verifier::loop_isolation(false)]
pub fn distinct_exec(s: &Vec<u16>) -> (ok: bool)
    ensures
        ok ==> distinct(s@, s.len() as int),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|t1: int, t2: int| 0 <= t1 < t2 < i ==> #[trigger] s@[t1] != #[trigger] s@[t2],
        decreases s.len() - i,
    {
        let mut j: usize = 0;
        while j < i
            invariant
                j <= i,
                i < s.len(),
                forall|t1: int| 0 <= t1 < j ==> #[trigger] s@[t1] != s@[i as int],
            decreases i - j,
        {
            if s[j] == s[i] {
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    true
}

/// **The capacity of a closure class.**  The sub-lists subs are subspaces inside the representative of class c,
/// each with its class subc[j] and a symmetry subg[j] of the table.  When the closure test passes for the capacity
/// k, the representative has the capacity k at 22 terms, and cc keeps it.
#[verifier::loop_isolation(false)]
pub fn closure_class(
    ld: &Ladder,
    st: &SymTab,
    cc: &mut Vec<u8>,
    c: usize,
    k: u8,
    subs: &Vec<Vec<u16>>,
    subc: &Vec<usize>,
    subg: &Vec<usize>,
) -> (ok: bool)
    requires
        ld.inv(),
        st.ok(ld.trows@),
        cc_ok(ld, old(cc)@),
    ensures
        cc_ok(ld, final(cc)@),
        ok ==> c < final(cc).len() && final(cc)[c as int] <= k,
{
    if c >= ld.reps.len() || subs.len() != subc.len() || subs.len() != subg.len() {
        return false;
    }
    let s = &ld.reps[c];
    let n = s.len();
    if n > 15 {
        return false;
    }
    if !distinct_exec(s) {
        return false;
    }
    let mut sm: Vec<u16> = Vec::new();
    let mut kk: Vec<i64> = Vec::new();
    let mut j: usize = 0;
    while j < subs.len()
        invariant
            j <= subs.len(),
            sm.len() == j,
            kk.len() == j,
            forall|j2: int, i: int|
                0 <= j2 < j && 0 <= i < n ==> #[trigger] bit(sm@[j2], i) == subs[j2]@.contains(#[trigger] s@[i]),
            ld.rr_ok() ==> forall|j2: int| 0 <= j2 < j ==> cap_ok(ld.trows@, #[trigger] subs[j2]@, 22, kk@[j2] as int),
        decreases subs.len() - j,
    {
        let cj = subc[j];
        let gj = subg[j];
        if cj >= ld.reps.len() || gj >= st.syms.len() {
            return false;
        }
        let l = ld.lb[cj] as i64;
        let mu = match list_mask(&subs[j]) {
            Some(m) => m,
            None => {
                return false;
            },
        };
        if !ld.bound_tabs(
            &mu,
            Ghost(subs[j as int]@),
            cj,
            Ghost(st.syms[gj as int].prow@),
            Ghost(st.syms[gj as int].bs@),
            Ghost(st.syms[gj as int].cs@),
            Ghost(st.syms[gj as int].sw),
            &st.pts[gj],
            &st.pinvs[gj],
            l,
        ) {
            return false;
        }
        proof {
            if ld.rr_ok() {
                lemma_cap_of_lb(ld.trows@, subs[j as int]@, 22, l as int);
            }
        }
        let ghost f = |i2: int| subs[j as int]@.contains(s@[i2]);
        let mut m: u16 = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                n <= 15,
                m == mask_of(f, 0, i as int),
            decreases n - i,
        {
            if has_elem(&subs[j], s[i]) {
                m = m ^ (1u16 << (i as u16));
            } else {
                proof {
                    assert(m ^ 0u16 == m) by (bit_vector);
                }
            }
            i = i + 1;
        }
        proof {
            assert forall|i2: int| 0 <= i2 < n implies #[trigger] bit(m, i2) == subs[j as int]@.contains(s@[i2]) by {
                lemma_mask_of_bit(f, 0, n as int, i2);
            }
        }
        sm.push(m);
        kk.push(22 - l);
        j = j + 1;
    }
    let mut w: u32 = 0;
    while w < 65536
        invariant
            w <= 65536,
            n <= 15,
            forall|w2: u16|
                (w2 as int) < w && #[trigger] cbits(w2, n as int) > k ==> exists|j2: int|
                    0 <= j2 < sm.len() && cbits(w2 & #[trigger] sm@[j2], n as int) > kk@[j2],
        decreases 65536 - w,
    {
        let ww = w as u16;
        if cbits_exec(ww, n) > k {
            let mut found = false;
            let mut j2: usize = 0;
            while j2 < sm.len() && !found
                invariant
                    j2 <= sm.len(),
                    n <= 15,
                    found ==> exists|j3: int| 0 <= j3 < sm.len() && cbits(ww & #[trigger] sm@[j3], n as int) > kk@[j3],
                decreases sm.len() - j2,
            {
                if (cbits_exec(ww & sm[j2], n) as i64) > kk[j2] {
                    found = true;
                }
                j2 = j2 + 1;
            }
            if !found {
                return false;
            }
        }
        w = w + 1;
    }
    let ghost kks = Seq::new(kk.len() as nat, |j2: int| kk@[j2] as int);
    let ghost subv = rows_view(subs@);
    proof {
        if ld.rr_ok() {
            assert forall|j2: int, i: int| 0 <= j2 < subv.len() && 0 <= i < s@.len() implies #[trigger] bit(sm@[j2], i)
                == subv[j2].contains(#[trigger] s@[i]) by {
                assert(subv[j2] == subs[j2]@);
            }
            assert forall|j2: int| 0 <= j2 < subv.len() implies cap_ok(ld.trows@, #[trigger] subv[j2], 22, kks[j2]) by {
                assert(subv[j2] == subs[j2]@);
            }
            assert forall|w2: u16| #[trigger] cbits(w2, n as int) > k implies exists|j2: int|
                0 <= j2 < sm@.len() && cbits(w2 & #[trigger] sm@[j2], n as int) > kks[j2] by {
                assert((w2 as int) < 65536);
                let j2 = choose|j2: int| 0 <= j2 < sm.len() && cbits(w2 & #[trigger] sm@[j2], n as int) > kk@[j2];
                assert(kks[j2] == kk@[j2] as int);
            }
            theorem_closure(ld.trows@, s@, 22, k as int, subv, sm@, kks);
        }
    }
    if k < cc[c] {
        let ghost cc0 = cc@;
        cc.set(c, k);
        proof {
            if ld.rr_ok() {
                assert forall|c2: int| 0 <= c2 < ld.reps.len() implies cap_ok(
                    ld.trows@,
                    #[trigger] ld.reps[c2]@,
                    22,
                    cc@[c2] as int,
                ) by {
                    if c2 != c as int {
                        assert(cc@[c2] == cc0[c2]);
                    }
                }
            }
        }
    }
    true
}

/// **The capacity of a row at 22 terms**, from its class c and the symmetry g of the table that maps it onto the
/// representative: by the bound of the class, or by the capacity of the representative.
pub fn list_cap(ld: &Ladder, st: &SymTab, cc: &Vec<u8>, u: &Vec<u16>, c: usize, g: usize, cap: u8) -> (ok: bool)
    requires
        ld.inv(),
        st.ok(ld.trows@),
        cc_ok(ld, cc@),
    ensures
        ok ==> (ld.rr_ok() ==> cap_ok(ld.trows@, u@, 22, cap as int)),
{
    if c >= ld.reps.len() || g >= st.syms.len() {
        return false;
    }
    let mu = match list_mask(u) {
        Some(m) => m,
        None => {
            return false;
        },
    };
    let need: i64 = 22 - cap as i64;
    if need <= ld.lb[c] as i64 {
        if !ld.bound_tabs(
            &mu,
            Ghost(u@),
            c,
            Ghost(st.syms[g as int].prow@),
            Ghost(st.syms[g as int].bs@),
            Ghost(st.syms[g as int].cs@),
            Ghost(st.syms[g as int].sw),
            &st.pts[g],
            &st.pinvs[g],
            need,
        ) {
            return false;
        }
        proof {
            if ld.rr_ok() {
                lemma_cap_of_lb(ld.trows@, u@, 22, need as int);
            }
        }
        true
    } else if cc[c] <= cap {
        if !maps_onto(&mu, &ld.rmask[c], &st.pts[g], &st.pinvs[g]) {
            return false;
        }
        proof {
            if ld.rr_ok() {
                let k = ld.reps[c as int]@;
                let prow = st.syms[g as int].prow@;
                assert forall|j: int| 0 <= j < k.len() implies #[trigger] k[j] < 512 by {
                    assert(ld.reps[c as int]@[j] < 512);
                }
                lemma_onto_holds(u@, k, mu@, ld.rmask[c as int]@, prow, st.pts[g as int]@, st.pinvs[g as int]@);
                lemma_ptab_injective(prow, st.pts[g as int]@, st.pinvs[g as int]@);
                lemma_cap_transport(
                    ld.trows@,
                    u@,
                    k,
                    22,
                    cc@[c as int] as int,
                    prow,
                    st.syms[g as int].bs@,
                    st.syms[g as int].cs@,
                    st.syms[g as int].sw,
                );
                lemma_cap_mono(ld.trows@, u@, 22, cc@[c as int] as int, cap as int);
            }
        }
        true
    } else {
        false
    }
}

/// **Every point has the bound 21**: for each nonzero 9-bit vector v, its class pc[v] and a symmetry pg[v] of the
/// table that maps v to the element of the representative.
#[verifier::loop_isolation(false)]
pub fn points_check(ld: &Ladder, st: &SymTab, pc: &Vec<usize>, pg: &Vec<usize>) -> (ok: bool)
    requires
        ld.inv(),
        st.ok(ld.trows@),
    ensures
        ok ==> (ld.rr_ok() ==> points_ok(ld.trows@)),
{
    if pc.len() != 512 || pg.len() != 512 {
        return false;
    }
    let mut v: u16 = 1;
    while v < 512
        invariant
            1 <= v <= 512,
            ld.rr_ok() ==> forall|v2: u16| 1 <= v2 < v ==> lb_ok(ld.trows@, #[trigger] seq![v2], 21),
        decreases 512 - v,
    {
        let g = pg[v as usize];
        if g >= st.syms.len() {
            return false;
        }
        let mut u: Vec<u16> = Vec::new();
        u.push(v);
        assert(u@ =~= seq![v]);
        let mu = match list_mask(&u) {
            Some(m) => m,
            None => {
                return false;
            },
        };
        if !ld.bound_tabs(
            &mu,
            Ghost(u@),
            pc[v as usize],
            Ghost(st.syms[g as int].prow@),
            Ghost(st.syms[g as int].bs@),
            Ghost(st.syms[g as int].cs@),
            Ghost(st.syms[g as int].sw),
            &st.pts[g],
            &st.pinvs[g],
            21,
        ) {
            return false;
        }
        v = v + 1;
    }
    true
}

/// **The rows of the kept table have their capacities**: for each row its class rc[i] and a symmetry rg[i] of the
/// table.
#[verifier::loop_isolation(false)]
pub fn kept_check(ld: &Ladder, st: &SymTab, cc: &Vec<u8>, rows: &Vec<Vec<u16>>, caps: &Vec<u8>, rc: &Vec<u16>, rg: &Vec<u32>) -> (ok:
    bool)
    requires
        ld.inv(),
        st.ok(ld.trows@),
        cc_ok(ld, cc@),
    ensures
        ok ==> (ld.rr_ok() ==> kept_ok(ld.trows@, rows_view(rows@), caps_view(caps@))),
{
    if caps.len() != rows.len() || rc.len() != rows.len() || rg.len() != rows.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < rows.len()
        invariant
            i <= rows.len(),
            ld.rr_ok() ==> forall|i2: int| 0 <= i2 < i ==> cap_ok(ld.trows@, #[trigger] rows[i2]@, 22, caps[i2] as int),
        decreases rows.len() - i,
    {
        if !list_cap(ld, st, cc, &rows[i], rc[i] as usize, rg[i] as usize, caps[i]) {
            return false;
        }
        i = i + 1;
    }
    proof {
        if ld.rr_ok() {
            let rv = rows_view(rows@);
            let cv = caps_view(caps@);
            assert forall|i2: int| 0 <= i2 < rv.len() implies cap_ok(ld.trows@, #[trigger] rv[i2], 22, cv[i2]) by {
                assert(rv[i2] == rows[i2]@);
                assert(cv[i2] == caps[i2] as int);
            }
        }
    }
    true
}

/// **The reduction at run time.**  Checks the points and the kept table against the ladder, the table of
/// symmetries and the capacities of the closure classes.  True means: with the premise RR, the completeness of the
/// search for the admissible sets on this kept table and this table of symmetries, and no listed sequence with a
/// completion, <3,3,3> has no decomposition with 22 terms or fewer.  With tc the search has the type condition
/// in case II, and the premise on the types (Tomar's Corollary 4.6) joins the premises.
pub fn reduction_check(
    ld: &Ladder,
    st: &SymTab,
    cc: &Vec<u8>,
    pc: &Vec<usize>,
    pg: &Vec<usize>,
    rows: &Vec<Vec<u16>>,
    caps: &Vec<u8>,
    rc: &Vec<u16>,
    rg: &Vec<u32>,
    tc: bool,
) -> (ok: bool)
    requires
        ld.inv(),
        st.ok(ld.trows@),
        cc_ok(ld, cc@),
    ensures
        ok ==> forall|listed: spec_fn(Seq<u16>) -> bool|
            ld.rr_ok() && (tc ==> types_ok(ld.trows@)) && #[trigger] admis_complete(
                rows_view(rows@),
                caps_view(caps@),
                tc,
                st.syms@,
                listed,
            ) && listed_refuted(ld.trows@, listed) ==> rank_ge_23(),
{
    if !points_check(ld, st, pc, pg) {
        return false;
    }
    if !kept_check(ld, st, cc, rows, caps, rc, rg) {
        return false;
    }
    proof {
        assert forall|listed: spec_fn(Seq<u16>) -> bool|
            ld.rr_ok() && (tc ==> types_ok(ld.trows@)) && #[trigger] admis_complete(
                rows_view(rows@),
                caps_view(caps@),
                tc,
                st.syms@,
                listed,
            ) && listed_refuted(ld.trows@, listed) implies rank_ge_23() by {
            assert forall|g: int| 0 <= g < st.syms@.len() implies sym_wit(
                ld.trows@,
                9,
                (#[trigger] st.syms@[g]).prow@,
                st.syms@[g].bs@,
                st.syms@[g].cs@,
                st.syms@[g].sw,
            ) && injective9(st.syms@[g].prow@) by {
                lemma_ptab_injective(st.syms[g].prow@, st.pts[g]@, st.pinvs[g]@);
            }
            theorem_reduction(ld.trows@, rows_view(rows@), caps_view(caps@), tc, st.syms@, listed);
        }
    }
    true
}

} // verus!
