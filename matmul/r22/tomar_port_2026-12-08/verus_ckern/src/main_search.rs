//! The search at rank 22 as an IP of the zero subspace (stage R5 of PLAN_reduction.md).
//!
//! The first factors of a decomposition of <3,3,3> into 22 terms are 22 distinct nonzero matrices that respect the
//! capacities of the kept table (reduce.rs).  The route's program admis lists such sets up to the symmetries, and
//! the kernel refutes each one.  Here the same search is an IP for the verified search of ip_search.rs, in the
//! build for 512 elements:
//! - the labels are the 511 nonzero matrices (label l is the matrix l + 1), and E is the zero subspace, so the
//!   target is <3,3,3> itself and the value of an element is its matrix;
//! - the rows are the rows of the kept table, a row of capacity 1 for each label, and three rows for the ranks:
//!   at most r1, r2 and r3 matrices of rank one, two and three (a box);
//! - the group is the table of the symmetries of <3,3,3>.
//!
//! `lemma_box` is the proof.  The rows of the kept table are semantic rows (ip_sem.rs): a set whose instance has a
//! completion gives a decomposition with distinct first factors, which respects their capacities (`kept_ok`).
//! The 514 other rows have witnesses.  So `theorem_ip_sel` gives: no solution of the IP has an instance with a
//! completion.  A decomposition into 22 terms with distinct first factors, and with its numbers of ranks in the
//! box, gives such a solution.  So there is none (`box_ok`).
//!
//! `theorem_main` puts the boxes together: when the boxes hold every type that the premises allow
//! (`boxes_cover`), <3,3,3> has no decomposition with 22 terms or fewer.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::quot::*;
use crate::raise::*;
use crate::reduce::*;
use crate::ip_bits::*;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_build::*;
use crate::ip_leaf::*;
use crate::ip_sym::*;
use crate::ip_orbit::*;
use crate::ip_sem::*;
use crate::ip_threads::*;
use crate::ip_entry::IpReport;
use crate::ladder::SymTab;
#[cfg(verus_keep_ghost)]
use crate::reduce_run::{rows_view, caps_view};
#[cfg(verus_keep_ghost)]
use crate::tensor::trow;
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm3, mm3_row, decomp_of, rank_le, rank_ge_23, nonzero_terms, completion_of, has_completion,
    lemma_drop_zero_terms};

verus! {

// ---------------------------------------------------------------- the statement of a box

/// The numbers of first factors of rank one, two and three are at most r1, r2 and r3.
pub open spec fn in_box(a: Seq<u16>, r1: int, r2: int, r3: int) -> bool {
    cnt_rank(a, 22, 1) <= r1 && cnt_rank(a, 22, 2) <= r2 && cnt_rank(a, 22, 3) <= r3
}

/// **The theorem of a box**: with the capacities of the rows of the kept table, no decomposition of ts into 22
/// terms with nonzero factors and distinct first factors has its numbers of ranks in the box.
pub open spec fn box_ok(ts: Seq<u16>, rows: Seq<Seq<u16>>, caps: Seq<int>, r1: int, r2: int, r3: int) -> bool {
    kept_ok(ts, rows, caps) ==> forall|a: Seq<u16>, bb: Seq<u16>, cc: Seq<u16>|
        #[trigger] dec_distinct(ts, a, bb, cc, 22) && a.len() == 22 && bb.len() == 22 && cc.len() == 22 ==> !in_box(
            a,
            r1,
            r2,
            r3,
        )
}

// ---------------------------------------------------------------- the IP of the zero subspace

/// Row j of the file holds the labels of the matrices of rank k.
pub open spec fn rank_row(ip: &IpFile, j: int, k: int) -> bool {
    forall|l: int| 0 <= l < 511 ==> (#[trigger] lin(ip.rlab(j), l) <==> rank3((l + 1) as u16) == k)
}

/// The file is the IP of the zero subspace over the kept table (rows, caps) with the box (r1, r2, r3): 511 labels,
/// solutions of 22 elements, the rows of the table with the labels of their matrices, a row of capacity 1 for
/// each label, and the three rows of the ranks.
pub open spec fn ip0_ok(ip: &IpFile, rows: Seq<Seq<u16>>, caps: Seq<int>, r1: int, r2: int, r3: int) -> bool {
    let nk = rows.len() as int;
    &&& ip.nl == 511
    &&& ip.r == 22
    &&& caps.len() == nk
    &&& ip.rows.len() == nk + 514
    &&& ip.caps.len() == nk + 514
    &&& forall|i: int| 0 <= i < nk ==> #[trigger] ip.caps[i] as int == caps[i] && ip.rows[i].len() == rows[i].len()
    &&& forall|i: int, t: int|
        0 <= i < nk && 0 <= t < rows[i].len() ==> 1 <= #[trigger] rows[i][t] < 512 && ip.rows[i][t] as int
            == rows[i][t] - 1
    &&& forall|l: int| 0 <= l < 511 ==> (#[trigger] ip.rows[nk + l])@ == seq![l as u16] && ip.caps[nk + l] == 1
    &&& rank_row(ip, nk + 511, 1)
    &&& rank_row(ip, nk + 512, 2)
    &&& rank_row(ip, nk + 513, 3)
    &&& ip.caps[nk + 511] as int == r1
    &&& ip.caps[nk + 512] as int == r2
    &&& ip.caps[nk + 513] as int == r3
}

/// The selected rows: the 514 rows after those of the kept table.
pub open spec fn sel0(nk: int) -> Seq<usize> {
    Seq::new(514, |t: int| (nk + t) as usize)
}

/// The value of each element is the matrix of its label: the map modulo the zero subspace is the identity.
pub open spec fn ival0(b: &IpBuilt, ival: Seq<u16>) -> bool {
    &&& ival.len() == b.md.nx
    &&& forall|x: int| 0 <= x < b.md.nx ==> #[trigger] ival[x] as int == b.lay.lab(x) + 1
}

// ---------------------------------------------------------------- counts

/// A predicate that holds exactly on the terms whose first factor has the rank k counts them.
pub proof fn lemma_cnt_rank_is(a: Seq<u16>, r: int, k: int, p: spec_fn(int) -> bool)
    requires
        0 <= r,
        forall|t: int| 0 <= t < r ==> #[trigger] p(t) == (rank3(a[t]) == k),
    ensures
        ccount(p, r) == cnt_rank(a, r, k),
    decreases r,
{
    if r > 0 {
        lemma_cnt_rank_is(a, r - 1, k, p);
    }
}

/// A label with a term has a positive count.
pub proof fn lemma_lcount_has(lab: spec_fn(int) -> int, rr: int, l: int, t: int)
    requires
        0 <= t < rr,
        lab(t) == l,
    ensures
        lcount(lab, rr, l) >= 1,
    decreases rr,
{
    if t < rr - 1 {
        lemma_lcount_has(lab, rr - 1, l, t);
    }
}

/// A label with a positive count has a term.
pub proof fn lemma_lcount_pos(lab: spec_fn(int) -> int, rr: int, l: int) -> (t: int)
    requires
        lcount(lab, rr, l) >= 1,
    ensures
        0 <= t < rr,
        lab(t) == l,
    decreases rr,
{
    if rr <= 0 {
        0
    } else if lab(rr - 1) == l {
        rr - 1
    } else {
        lemma_lcount_pos(lab, rr - 1, l)
    }
}

/// When the terms have distinct labels, a label has at most one term.
pub proof fn lemma_lcount_inj(lab: spec_fn(int) -> int, rr: int, l: int)
    requires
        forall|t1: int, t2: int| 0 <= t1 < t2 < rr ==> #[trigger] lab(t1) != #[trigger] lab(t2),
    ensures
        lcount(lab, rr, l) <= 1,
    decreases rr,
{
    if rr > 0 {
        lemma_lcount_inj(lab, rr - 1, l);
        if lab(rr - 1) == l && lcount(lab, rr - 1, l) >= 1 {
            let t = lemma_lcount_pos(lab, rr - 1, l);
            assert(lab(t) != lab(rr - 1));
        }
    }
}

/// The terms of s with p are the first factors in u, when p holds on a term exactly when its value is in u.
pub proof fn lemma_scount_cnt(s: Seq<int>, p: spec_fn(int) -> bool, u: Seq<u16>, inst: Seq<u16>)
    requires
        inst.len() >= s.len(),
        forall|t: int| 0 <= t < s.len() ==> #[trigger] p(s[t]) == u.contains(inst[t]),
    ensures
        scount(s, p) == cnt_in(u, inst, s.len() as int),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|t: int| 0 <= t < d.len() implies #[trigger] p(d[t]) == u.contains(inst[t]) by {
            assert(d[t] == s[t]);
        }
        lemma_scount_cnt(d, p, u, inst);
        assert(s.last() == s[s.len() - 1]);
    }
}

/// The sum over a list of one label is the count of that label.
pub proof fn lemma_lsum_one(c: Seq<int>, l: int)
    ensures
        lsum(c, seq![l]) == c[l],
{
    let ls = seq![l];
    assert(ls.len() == 1);
    assert(ls.last() == l);
    assert(ls.drop_last().len() == 0);
    assert(lsum(c, ls.drop_last()) == 0);
}

// ---------------------------------------------------------------- the elements of a set of labels

/// The elements of a count vector with at most one copy of each label have distinct labels, so the values of
/// its instance are distinct nonzero matrices.
pub proof fn lemma_inst0(ip: &IpFile, b: &IpBuilt, ival: Seq<u16>, c: Seq<int>)
    requires
        build_ok(ip, b),
        ip.nl == 511,
        ival0(b, ival),
        c.len() == 511,
        forall|l: int| 0 <= l < 511 ==> #[trigger] c[l] <= 1,
        b.md.elems_ok(eseq(&b.md, &b.lay, c)),
    ensures
        forall|t: int|
            0 <= t < eseq(&b.md, &b.lay, c).len() ==> 1 <= #[trigger] inst_of(ival, eseq(&b.md, &b.lay, c))[t] < 512,
        distinct(inst_of(ival, eseq(&b.md, &b.lay, c)), eseq(&b.md, &b.lay, c).len() as int),
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx as int;
    let q = lay.esel(c);
    let s = eseq(md, lay, c);
    let inst = inst_of(ival, s);
    lemma_selq(q, nx);
    assert forall|t: int| 0 <= t < s.len() implies 1 <= #[trigger] inst[t] < 512 by {
        assert(0 <= s[t] < nx);
        assert(lay.lab(s[t]) < 511 && lay.blk(lay.lab(s[t]), s[t]));
    }
    assert forall|t1: int, t2: int| 0 <= t1 < t2 < s.len() implies #[trigger] inst[t1] != #[trigger] inst[t2] by {
        let x1 = s[t1];
        let x2 = s[t2];
        assert(x1 < x2);
        assert(0 <= x1 < nx && 0 <= x2 < nx);
        assert(q(x1) && q(x2));
        let l1 = lay.lab(x1);
        let l2 = lay.lab(x2);
        assert(l1 < 511 && lay.blk(l1, x1));
        assert(l2 < 511 && lay.blk(l2, x2));
        if l1 == l2 {
            assert(lay.off(x1) < c[l1] && lay.off(x2) < c[l1]);
            assert(lay.off(x1) >= 0 && lay.off(x2) >= 0);
            assert(false);
        }
    }
}

// ---------------------------------------------------------------- the semantic premise

/// **The rows of the kept table are semantic.**  A count vector that keeps the 514 other rows has at most one
/// copy of each label.  When its instance has a completion, its 22 matrices are the first factors of a
/// decomposition with distinct first factors, so they respect the capacities of the kept table.
pub proof fn lemma_sem0(
    ip: &IpFile,
    b: &IpBuilt,
    ts: Seq<u16>,
    ival: Seq<u16>,
    rows: Seq<Seq<u16>>,
    caps: Seq<int>,
    r1: int,
    r2: int,
    r3: int,
)
    requires
        build_ok(ip, b),
        ip0_ok(ip, rows, caps, r1, r2, r3),
        ival0(b, ival),
        kept_ok(ts, rows, caps),
    ensures
        sem_ok(ip, b, ts, ival, sel0(rows.len() as int)),
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx as int;
    let nk = rows.len() as int;
    let sel = sel0(nk);
    assert forall|c: Seq<int>| #[trigger]
        lpre(ip, &b.lay, sel, c) && has_completion(ts, inst_of(ival, eseq(&b.md, &b.lay, c))) implies ip.lfeasible(c) by {
        let q = lay.esel(c);
        let s = eseq(md, lay, c);
        let inst = inst_of(ival, s);
        lemma_eseq_shape(ip, b, c);
        lemma_selq(q, nx);
        // at most one copy of each label
        assert forall|l: int| 0 <= l < 511 implies #[trigger] c[l] <= 1 by {
            assert(sel[l] as int == nk + l);
            assert(lsum(c, ip.rlab(sel[l] as int)) <= ip.caps[sel[l] as int]);
            assert(ip.rlab(nk + l) =~= seq![l]) by {
                assert(ip.rows[nk + l]@ == seq![l as u16]);
            }
            lemma_lsum_one(c, l);
        }
        lemma_inst0(ip, b, ival, c);
        // a decomposition with distinct first factors
        let (bb, cc) = choose|bb: Seq<u16>, cc: Seq<u16>| completion_of(ts, inst, bb, cc);
        lemma_mod_of_decomp(ts, inst, bb, cc, 22);
        assert(dec_distinct(ts, inst, bb, cc, 22));
        // the rows
        assert forall|j: int| 0 <= j < ip.rows.len() implies lsum(c, #[trigger] ip.rlab(j)) <= ip.caps[j] by {
            if j >= nk {
                let t = j - nk;
                assert(sel[t] as int == j);
                assert(lsum(c, ip.rlab(sel[t] as int)) <= ip.caps[sel[t] as int]);
            } else {
                let ls = ip.rlab(j);
                let u = rows[j];
                assert(ip.row_ok(j));
                assert forall|t: int| 0 <= t < ls.len() implies 0 <= #[trigger] ls[t] < 511 by {
                    assert(ls[t] == ip.rows[j][t] as int);
                }
                lemma_rowsum(lay, c, ls, 511, nx);
                let pr = |x: int| lin(ls, lay.lab(x));
                lemma_selq_scount(q, pr, nx);
                assert forall|e: int| 0 <= e < nx implies #[trigger] andp(q, pr)(e) == rowq(lay, c, ls, nx)(e) by {}
                crate::ip_bits::lemma_ccount_agree(andp(q, pr), rowq(lay, c, ls, nx), nx);
                assert forall|t: int| 0 <= t < s.len() implies #[trigger] pr(s[t]) == u.contains(inst[t]) by {
                    let x = s[t];
                    assert(0 <= x < nx);
                    let l = lay.lab(x);
                    assert(l < 511);
                    assert(inst[t] as int == l + 1);
                    if lin(ls, l) {
                        let t2 = choose|t2: int| 0 <= t2 < ls.len() && #[trigger] ls[t2] == l;
                        assert(ls[t2] == ip.rows[j][t2] as int);
                        assert(ip.rows[j][t2] as int == rows[j][t2] - 1);
                        assert(u[t2] == inst[t]);
                    }
                    if u.contains(inst[t]) {
                        let t2 = choose|t2: int| 0 <= t2 < u.len() && u[t2] == inst[t];
                        assert(ip.rows[j][t2] as int == rows[j][t2] - 1);
                        assert(ls[t2] == l);
                    }
                }
                lemma_scount_cnt(s, pr, u, inst);
                assert(cap_ok(ts, rows[j], 22, caps[j]));
            }
        }
    }
}

// ---------------------------------------------------------------- from a decomposition to a solution

/// The counts of the labels of 22 distinct nonzero matrices that respect the capacities of the kept table and
/// lie in the box are a solution of the IP, and its instance holds the same matrices.
pub proof fn lemma_fwd0(
    ip: &IpFile,
    b: &IpBuilt,
    ts: Seq<u16>,
    ival: Seq<u16>,
    rows: Seq<Seq<u16>>,
    caps: Seq<int>,
    r1: int,
    r2: int,
    r3: int,
    a: Seq<u16>,
) -> (cnt: Seq<int>)
    requires
        build_ok(ip, b),
        ip0_ok(ip, rows, caps, r1, r2, r3),
        ival0(b, ival),
        a.len() == 22,
        forall|t: int| 0 <= t < 22 ==> 1 <= #[trigger] a[t] < 512,
        distinct(a, 22),
        forall|i: int| 0 <= i < rows.len() ==> cnt_in(#[trigger] rows[i], a, 22) <= caps[i],
        in_box(a, r1, r2, r3),
    ensures
        ip.lfeasible(cnt),
        inst_of(ival, eseq(&b.md, &b.lay, cnt)).len() == 22,
        distinct(inst_of(ival, eseq(&b.md, &b.lay, cnt)), 22),
        holds_all(a, inst_of(ival, eseq(&b.md, &b.lay, cnt))),
        holds_all(inst_of(ival, eseq(&b.md, &b.lay, cnt)), a),
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx as int;
    let nk = rows.len() as int;
    let lab = |t: int| a[t] as int - 1;
    let cnt = Seq::new(511, |l: int| lcount(lab, 22, l) as int);
    assert forall|l: int| 0 <= l < 511 implies #[trigger] cnt[l] == lcount(lab, 22, l) as int by {}
    assert forall|t1: int, t2: int| 0 <= t1 < t2 < 22 implies #[trigger] lab(t1) != #[trigger] lab(t2) by {
        assert(a[t1] != a[t2]);
    }
    assert forall|l: int| 0 <= l < 511 implies #[trigger] cnt[l] <= 1 by {
        lemma_lcount_inj(lab, 22, l);
    }
    // the total
    let all = upto(511);
    assert(nodup(all));
    assert forall|t2: int| 0 <= t2 < all.len() implies 0 <= #[trigger] all[t2] < 511 by {}
    lemma_lsum_count(cnt, lab, 22, all, 511);
    let fa = |t: int| lin(all, lab(t));
    lemma_lincount_is(lab, 22, all, fa);
    assert forall|t: int| 0 <= t < 22 implies #[trigger] fa(t) by {
        assert(all[lab(t)] == lab(t));
    }
    lemma_ccount_true(fa, 22);
    // the rows
    assert forall|j: int| 0 <= j < ip.rows.len() implies lsum(cnt, #[trigger] ip.rlab(j)) <= ip.caps[j] by {
        let ls = ip.rlab(j);
        assert(ip.row_ok(j));
        assert forall|t2: int| 0 <= t2 < ls.len() implies 0 <= #[trigger] ls[t2] < 511 by {
            assert(ls[t2] == ip.rows[j][t2] as int);
        }
        lemma_lsum_count(cnt, lab, 22, ls, 511);
        let f = |t: int| lin(ls, lab(t));
        lemma_lincount_is(lab, 22, ls, f);
        if j < nk {
            let u = rows[j];
            let g = |t: int| u.contains(a[t]);
            lemma_cnt_in_is(u, a, 22, g);
            assert forall|t: int| 0 <= t < 22 implies #[trigger] f(t) == g(t) by {
                let l = lab(t);
                if lin(ls, l) {
                    let t2 = choose|t2: int| 0 <= t2 < ls.len() && #[trigger] ls[t2] == l;
                    assert(ls[t2] == ip.rows[j][t2] as int);
                    assert(ip.rows[j][t2] as int == rows[j][t2] - 1);
                    assert(u[t2] == a[t]);
                }
                if u.contains(a[t]) {
                    let t2 = choose|t2: int| 0 <= t2 < u.len() && u[t2] == a[t];
                    assert(ip.rows[j][t2] as int == rows[j][t2] - 1);
                    assert(ls[t2] == l);
                }
            }
            crate::ip_bits::lemma_ccount_agree(f, g, 22);
        } else if j < nk + 511 {
            let l = j - nk;
            assert(ip.rows[nk + l]@ == seq![l as u16]);
            assert(ls =~= seq![l]);
            lemma_lsum_one(cnt, l);
        } else {
            let k = j - nk - 510;
            assert(rank_row(ip, j, k));
            let g = |t: int| rank3(a[t]) == k;
            lemma_cnt_rank_is(a, 22, k, g);
            assert forall|t: int| 0 <= t < 22 implies #[trigger] f(t) == g(t) by {
                let l = lab(t);
                assert(0 <= l < 511);
                assert(lin(ip.rlab(j), l) <==> rank3((l + 1) as u16) == k);
                assert((l + 1) as u16 == a[t]);
            }
            crate::ip_bits::lemma_ccount_agree(f, g, 22);
        }
    }
    assert(ip.lfeasible(cnt));
    // the instance holds the same matrices
    let q = lay.esel(cnt);
    let s = eseq(md, lay, cnt);
    let inst = inst_of(ival, s);
    theorem_lfeasible(ip, b, cnt);
    assert(md.feasible(s));
    lemma_selq(q, nx);
    lemma_inst0(ip, b, ival, cnt);
    assert forall|j: int| 0 <= j < inst.len() implies a.contains(#[trigger] inst[j]) by {
        let x = s[j];
        assert(0 <= x < nx && q(x));
        let l = lay.lab(x);
        assert(l < 511 && lay.blk(l, x));
        assert(lay.off(x) >= 0);
        assert(lcount(lab, 22, l) >= 1);
        let t = lemma_lcount_pos(lab, 22, l);
        assert(a[t] == inst[j]);
    }
    assert forall|t: int| 0 <= t < a.len() implies inst.contains(#[trigger] a[t]) by {
        let l = lab(t);
        lemma_lcount_has(lab, 22, l, t);
        lemma_ub(ip, cnt, l, ip.rows.len() as int);
        assert(lay.ub[l] as int == ip.ubmin(l, ip.rows.len() as int));
        let x = lay.fst[l] as int;
        assert(lay.blk(l, x));
        assert(0 <= x < nx && lay.lab(x) == l);
        lemma_eseq_mem(md, lay, cnt, x);
        assert(mem(s, x));
        let j = choose|j: int| 0 <= j < s.len() && s[j] == x;
        assert(inst[j] == a[t]);
    }
    cnt
}

// ---------------------------------------------------------------- the theorem of a box

/// **The theorem of a box, from the search.**  The IP of the zero subspace over the kept table with the box, the
/// identity map, the group elements good on the 514 rows after the kept table, and no feasible canonical sequence
/// with a completion: then `box_ok`.
pub proof fn lemma_box(
    ip: &IpFile,
    b: &IpBuilt,
    ts: Seq<u16>,
    ival: Seq<u16>,
    rows: Seq<Seq<u16>>,
    caps: Seq<int>,
    r1: int,
    r2: int,
    r3: int,
)
    requires
        build_ok(ip, b),
        ip0_ok(ip, rows, caps, r1, r2, r3),
        ival0(b, ival),
        forall|g: int| 0 <= g < b.md.ng ==> #[trigger] g_good_sel(ip, b, ts, ival, sel0(rows.len() as int), g),
        forall|f: Seq<int>| #[trigger] b.md.feasible(f) && canonical(&b.md, f) ==> !has_completion(ts, inst_of(ival, f)),
    ensures
        box_ok(ts, rows, caps, r1, r2, r3),
{
    if kept_ok(ts, rows, caps) {
        let sel = sel0(rows.len() as int);
        lemma_sem0(ip, b, ts, ival, rows, caps, r1, r2, r3);
        assert forall|a: Seq<u16>, bb: Seq<u16>, cc: Seq<u16>|
            #[trigger] dec_distinct(ts, a, bb, cc, 22) && a.len() == 22 && bb.len() == 22 && cc.len() == 22 implies !in_box(
            a,
            r1,
            r2,
            r3,
        ) by {
            if in_box(a, r1, r2, r3) {
                assert forall|i: int| 0 <= i < rows.len() implies cnt_in(#[trigger] rows[i], a, 22) <= caps[i] by {
                    assert(cap_ok(ts, rows[i], 22, caps[i]));
                }
                let cnt = lemma_fwd0(ip, b, ts, ival, rows, caps, r1, r2, r3, a);
                let inst = inst_of(ival, eseq(&b.md, &b.lay, cnt));
                theorem_ip_sel(ip, b, ts, ival, sel, cnt);
                lemma_decomp_of_mod(ts, a, bb, cc, 22);
                assert(completion_of(ts, a, bb, cc));
                assert(has_completion(ts, a));
                lemma_completion_same(ts, a, inst);
                assert(false);
            }
        }
    }
}

// ---------------------------------------------------------------- the boxes together

/// The type (n2, n3) is in a box of the list: 22 - n2 - n3, n2 and n3 are at most its three numbers.
pub open spec fn type_in_box(bx: (int, int, int), n2: int, n3: int) -> bool {
    22 - n2 - n3 <= bx.0 && n2 <= bx.1 && n3 <= bx.2
}

/// The type (n2, n3) is open: it is the type of 22 matrices, and it is not left out.  A type with 14 or more first
/// factors of rank one is left out when tc holds and Tomar's Corollary 4.6 excludes it.
pub open spec fn type_open(tc: bool, n2: int, n3: int) -> bool {
    0 <= n2 && 0 <= n3 && n2 + n3 <= 22 && !(tc && 22 - n2 - n3 >= 14 && type_excluded(n2, n3))
}

/// The type (n2, n3) is in some box of the list.
pub open spec fn has_box(boxes: Seq<(int, int, int)>, n2: int, n3: int) -> bool {
    exists|i: int| 0 <= i < boxes.len() && type_in_box(#[trigger] boxes[i], n2, n3)
}

/// **The boxes hold every open type.**
pub open spec fn boxes_cover(boxes: Seq<(int, int, int)>, tc: bool) -> bool {
    forall|n2: int, n3: int| #[trigger] type_open(tc, n2, n3) ==> has_box(boxes, n2, n3)
}

/// The three numbers of ranks of r nonzero 3x3 matrices add up to r.
pub proof fn lemma_rank_sum(a: Seq<u16>, r: int)
    requires
        0 <= r,
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] a[t] < 512,
    ensures
        cnt_rank(a, r, 1) + cnt_rank(a, r, 2) + cnt_rank(a, r, 3) == r,
    decreases r,
{
    if r > 0 {
        lemma_rank_sum(a, r - 1);
        let v = a[r - 1];
        assert(1 <= v < 512);
        assert(v != 0u16 && v < 512u16 ==> ((v >> 0u16) & 7u16) != 0u16 || ((v >> 3u16) & 7u16) != 0u16 || ((v >> 6u16)
            & 7u16) != 0u16) by (bit_vector);
        assert(mrow(v, 0) == (v >> 0u16) & 7u16);
        assert(mrow(v, 1) == (v >> 3u16) & 7u16);
        assert(mrow(v, 2) == (v >> 6u16) & 7u16);
        assert(1 <= rank3(v) <= 3);
    }
}

/// **The main theorem**: <3,3,3> has no decomposition with 22 terms or fewer, from the bound 21 of the points, the
/// capacities of the rows of the kept table, the theorems of boxes that hold every allowed type, and, when the
/// boxes leave out the types of Tomar's Corollary 4.6 (tc), the premise on the types.
pub proof fn theorem_main(ts0: Seq<u16>, rows: Seq<Seq<u16>>, caps: Seq<int>, boxes: Seq<(int, int, int)>, tc: bool)
    requires
        is_mm3(ts0),
        points_ok(ts0),
        kept_ok(ts0, rows, caps),
        tc ==> types_ok(ts0),
        boxes_cover(boxes, tc),
        forall|i: int| 0 <= i < boxes.len() ==> box_ok(ts0, rows, caps, (#[trigger] boxes[i]).0, boxes[i].1, boxes[i].2),
    ensures
        rank_ge_23(),
{
    let em = Seq::<u16>::empty();
    assert forall|ts: Seq<u16>, r: int| is_mm3(ts) && 0 <= r <= 22 implies !#[trigger] rank_le(ts, r) by {
        if rank_le(ts, r) {
            lemma_mm3_unique(ts, ts0);
            let (a, b, c) = choose|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| decomp_of(ts, a, b, c, r);
            let out = lemma_drop_zero_terms(ts, a, b, c, r);
            let a2 = out.0;
            let b2 = out.1;
            let c2 = out.2;
            let r2 = out.3;
            assert(decomp_of(ts, a2, b2, c2, r2));
            assert(nonzero_terms(a2, b2, c2, r2));
            if r2 == 0 {
                // <3,3,3> is not zero
                assert(trow(ts, 0, 0) == mm3_row(0, 0));
                assert(trow(ts, 0, 0) == tsum(sterm(a2, b2, c2, 0, 0), 0, 0));
                assert((1u16 << 0u16) == 1u16) by (bit_vector);
                assert(false);
            }
            lemma_mod_of_decomp(ts, a2, b2, c2, r2);
            assert forall|t: int| 0 <= t < r2 implies 1 <= #[trigger] a2[t] < 512 && !em.contains(a2[t]) by {
                assert(a2[t] != 0 && b2[t] != 0 && c2[t] != 0);
                assert(a2[t] < 512 && b2[t] < 512 && c2[t] < 512);
            }
            assert forall|t: int| 0 <= t < r2 implies 1 <= #[trigger] b2[t] < 512 && 1 <= c2[t] < 512 by {
                assert(a2[t] != 0 && b2[t] != 0 && c2[t] != 0);
                assert(a2[t] < 512 && b2[t] < 512 && c2[t] < 512);
            }
            let p3 = lemma_pad(ts, em, a2, b2, c2, r2, 22);
            let a3 = p3.0;
            let b3 = p3.1;
            let c3 = p3.2;
            assert forall|t: int| 0 <= t < 22 implies 1 <= #[trigger] a3[t] < 512 by {}
            lemma_distinct(ts, a3, b3, c3);
            assert(dec_distinct(ts, a3, b3, c3, 22));
            // the type of the first factors is in a box
            let n2 = cnt_rank(a3, 22, 2) as int;
            let n3 = cnt_rank(a3, 22, 3) as int;
            lemma_rank_sum(a3, 22);
            assert(cnt_rank(a3, 22, 1) == 22 - n2 - n3);
            if tc && 22 - n2 - n3 >= 14 {
                assert(types_ok(ts));
                assert(!bad_type(a3));
                assert(!type_excluded(n2, n3));
            }
            assert(type_open(tc, n2, n3));
            assert(has_box(boxes, n2, n3));
            let i = choose|i: int| 0 <= i < boxes.len() && type_in_box(#[trigger] boxes[i], n2, n3);
            assert(box_ok(ts, rows, caps, boxes[i].0, boxes[i].1, boxes[i].2));
            assert(in_box(a3, boxes[i].0, boxes[i].1, boxes[i].2));
            assert(false);
        }
    }
}

// ---------------------------------------------------------------- the IP at run time

/// The rank of a 3x3 matrix at run time.
pub fn rank3_exec(v: u16) -> (k: u8)
    ensures
        k as int == rank3(v),
{
    let r0 = v & 7;
    let r1 = (v >> 3) & 7;
    let r2 = (v >> 6) & 7;
    proof {
        assert(((v >> 0u16) & 7u16) == (v & 7u16)) by (bit_vector);
        assert(mrow(v, 0) == r0);
        assert(mrow(v, 1) == r1);
        assert(mrow(v, 2) == r2);
    }
    if r0 == 0 && r1 == 0 && r2 == 0 {
        0
    } else if r0 != 0 && r1 != 0 && r0 != r1 && r2 != 0 && r2 != r0 && r2 != r1 && r2 != (r0 ^ r1) {
        3
    } else if (r0 == 0 || r1 == 0 || r0 == r1) && (r0 == 0 || r2 == 0 || r0 == r2) && (r1 == 0 || r2 == 0 || r1 == r2) {
        1
    } else {
        2
    }
}

/// The labels of the matrices of rank k, in increasing order.
fn rank_labels(k: u8) -> (row: Vec<u16>)
    ensures
        forall|l: int| 0 <= l < 511 ==> (#[trigger] lin(as_ints(row@), l) <==> rank3((l + 1) as u16) == k as int),
{
    let mut row: Vec<u16> = Vec::new();
    for l in 0..511usize
        invariant
            forall|t: int| 0 <= t < row.len() ==> (#[trigger] row[t] as int) < l,
            forall|l2: int| 0 <= l2 < l ==> (#[trigger] lin(as_ints(row@), l2) <==> rank3((l2 + 1) as u16) == k as int),
    {
        let ghost r0 = row@;
        let hit = rank3_exec((l + 1) as u16) == k;
        if hit {
            row.push(l as u16);
        }
        proof {
            assert forall|l2: int| 0 <= l2 < l + 1 implies (#[trigger] lin(as_ints(row@), l2) <==> rank3((l2 + 1) as u16)
                == k as int) by {
                if lin(as_ints(row@), l2) {
                    let t = choose|t: int| 0 <= t < as_ints(row@).len() && #[trigger] as_ints(row@)[t] == l2;
                    if t < r0.len() {
                        assert(as_ints(r0)[t] == l2);
                        assert(lin(as_ints(r0), l2));
                    }
                }
                if l2 < l {
                    if lin(as_ints(r0), l2) {
                        let t = choose|t: int| 0 <= t < as_ints(r0).len() && #[trigger] as_ints(r0)[t] == l2;
                        assert(as_ints(row@)[t] == l2);
                    }
                } else if hit {
                    assert(as_ints(row@)[r0.len() as int] == l2);
                } else {
                    if lin(as_ints(r0), l2) {
                        let t = choose|t: int| 0 <= t < as_ints(r0).len() && #[trigger] as_ints(r0)[t] == l2;
                        assert((r0[t] as int) < l);
                    }
                }
            }
        }
    }
    row
}

/// **The IP of the zero subspace** over the kept table (rows, caps) with the box (r1, r2, r3): the file, the
/// vectors of its labels and the 514 selected rows.  The group is the list of the tables of P of st.  None when
/// an entry of a row is not a nonzero 9-bit vector, or a table is not a table of the nonzero vectors.
#[verifier::loop_isolation(false)]
pub fn ip0_make(rows: &Vec<Vec<u16>>, caps: &Vec<u8>, st: &SymTab, r1: u8, r2: u8, r3: u8) -> (res: Option<
    (IpFile, Vec<u32>, Vec<usize>),
>)
    ensures
        res matches Some(x) ==> {
            &&& ip0_ok(&x.0, rows_view(rows@), caps_view(caps@), r1 as int, r2 as int, r3 as int)
            &&& x.1.len() == 511
            &&& forall|l: int| 0 <= l < 511 ==> #[trigger] x.1[l] as int == l + 1
            &&& x.2@ == sel0(rows.len() as int)
        },
{
    let nk = rows.len();
    if caps.len() != nk || nk >= 0x100_0000 {
        return None;
    }
    let ghost rv = rows_view(rows@);
    let ghost cv = caps_view(caps@);
    let mut iprows: Vec<Vec<u16>> = Vec::new();
    let mut ipcaps: Vec<i64> = Vec::new();
    // the rows of the kept table
    for i in 0..nk
        invariant
            iprows.len() == i,
            ipcaps.len() == i,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] ipcaps[i2] as int == caps[i2] as int && iprows[i2].len() == rows[i2].len(),
            forall|i2: int, t: int|
                0 <= i2 < i && 0 <= t < rows[i2].len() ==> 1 <= #[trigger] rows[i2][t] < 512 && iprows[i2][t] as int
                    == rows[i2][t] - 1,
    {
        let row = &rows[i];
        let mut r: Vec<u16> = Vec::new();
        for t in 0..row.len()
            invariant
                row@ == rows[i as int]@,
                r.len() == t,
                forall|t2: int| 0 <= t2 < t ==> 1 <= #[trigger] row[t2] < 512 && r[t2] as int == row[t2] - 1,
        {
            let v = row[t];
            if v == 0 || v >= 512 {
                return None;
            }
            r.push(v - 1);
        }
        iprows.push(r);
        ipcaps.push(caps[i] as i64);
    }
    // a row of capacity 1 for each label
    for l in 0..511usize
        invariant
            iprows.len() == nk + l,
            ipcaps.len() == nk + l,
            forall|i2: int| 0 <= i2 < nk ==> #[trigger] ipcaps[i2] as int == caps[i2] as int && iprows[i2].len() == rows[i2].len(),
            forall|i2: int, t: int|
                0 <= i2 < nk && 0 <= t < rows[i2].len() ==> 1 <= #[trigger] rows[i2][t] < 512 && iprows[i2][t] as int
                    == rows[i2][t] - 1,
            forall|l2: int| 0 <= l2 < l ==> (#[trigger] iprows[nk + l2])@ == seq![l2 as u16] && ipcaps[nk + l2] == 1,
    {
        let mut r: Vec<u16> = Vec::new();
        r.push(l as u16);
        proof {
            assert(r@ =~= seq![l as u16]);
        }
        iprows.push(r);
        ipcaps.push(1);
    }
    // the three rows of the ranks
    let ghost ipr0 = iprows@;
    let ghost ipc0 = ipcaps@;
    let q1 = rank_labels(1);
    let q2 = rank_labels(2);
    let q3 = rank_labels(3);
    iprows.push(q1);
    iprows.push(q2);
    iprows.push(q3);
    ipcaps.push(r1 as i64);
    ipcaps.push(r2 as i64);
    ipcaps.push(r3 as i64);
    proof {
        assert forall|i2: int| 0 <= i2 < nk + 511 implies #[trigger] iprows@[i2] == ipr0[i2] && ipcaps@[i2] == ipc0[i2] by {}
    }
    // the group: the tables of P, on the labels
    let mut perms: Vec<Vec<u16>> = Vec::new();
    for g in 0..st.syms.len() {
        if g >= st.pts.len() {
            return None;
        }
        let pt = &st.pts[g];
        if pt.len() != 512 {
            return None;
        }
        let mut perm: Vec<u16> = Vec::new();
        for l in 0..511usize
            invariant
                pt.len() == 512,
        {
            let w = pt[l + 1];
            if w == 0 || w >= 512 {
                return None;
            }
            perm.push(w - 1);
        }
        perms.push(perm);
    }
    let mut vecs: Vec<u32> = Vec::new();
    for l in 0..511usize
        invariant
            vecs.len() == l,
            forall|l2: int| 0 <= l2 < l ==> #[trigger] vecs[l2] as int == l2 + 1,
    {
        vecs.push((l + 1) as u32);
    }
    let mut sel: Vec<usize> = Vec::new();
    for t in 0..514usize
        invariant
            nk < 0x100_0000,
            sel.len() == t,
            forall|t2: int| 0 <= t2 < t ==> #[trigger] sel[t2] as int == nk + t2,
    {
        sel.push(nk + t);
    }
    let ip = IpFile { r: 22, nl: 511, rows: iprows, caps: ipcaps, perms };
    proof {
        assert(sel@ =~= sel0(nk as int));
        assert(rv.len() == nk && cv.len() == nk);
        assert forall|i: int| 0 <= i < nk implies #[trigger] ip.caps[i] as int == cv[i] && ip.rows[i].len() == rv[i].len() by {
            assert(ip.caps[i] == ipc0[i] && ip.rows[i] == ipr0[i]);
        }
        assert forall|i: int, t: int| 0 <= i < nk && 0 <= t < rv[i].len() implies 1 <= #[trigger] rv[i][t] < 512
            && ip.rows[i][t] as int == rv[i][t] - 1 by {
            assert(ip.rows[i] == ipr0[i]);
            assert(rv[i][t] == rows[i][t]);
        }
        assert forall|l: int| 0 <= l < 511 implies (#[trigger] ip.rows[nk + l])@ == seq![l as u16] && ip.caps[nk + l] == 1 by {
            assert(ip.rows[nk + l] == ipr0[nk + l] && ip.caps[nk + l] == ipc0[nk + l]);
        }
        assert(ip.rlab(nk + 511) == as_ints(q1@));
        assert(ip.rlab(nk + 512) == as_ints(q2@));
        assert(ip.rlab(nk + 513) == as_ints(q3@));
        assert(rank_row(&ip, nk + 511, 1));
        assert(rank_row(&ip, nk + 512, 2));
        assert(rank_row(&ip, nk + 513, 3));
    }
    Some((ip, vecs, sel))
}

// ---------------------------------------------------------------- the theorem of a box at run time

/// No feasible canonical sequence of the model has an instance with a completion on the target ts.
pub open spec fn all_refuted(md: IpModel, ts: Seq<u16>, ival: Seq<u16>) -> bool {
    forall|f: Seq<int>| #[trigger] md.feasible(f) && canonical(&md, f) ==> !has_completion(ts, inst_of(ival, f))
}

/// **The setup of a box at run time.**  Builds the IP of the zero subspace over the kept table with the box
/// (r1, r2, r3) and its model in the given order of the labels, sets up the leaf on <3,3,3>, checks that the
/// target is trows and that the value of each element is the matrix of its label, and checks every group element
/// of the model with witnesses made from the table of symmetries (gp[g] names the symmetry of group element g; the
/// driver finds it).  With what it returns, `box_ok` holds as soon as a search refutes every feasible canonical
/// sequence of the model (`all_refuted`): `box_prove` runs that search in one call, and box_run.rs runs it job by
/// job.
pub fn box_setup(
    trows: &Vec<u16>,
    st: &SymTab,
    rows: &Vec<Vec<u16>>,
    caps: &Vec<u8>,
    r1: u8,
    r2: u8,
    r3: u8,
    order: &Vec<usize>,
    gp: &Vec<usize>,
    maxnodes: u64,
) -> (res: (Option<(IpFile, IpBuilt, IpLeaf, Vec<u32>)>, IpReport))
    requires
        trows.len() == 81,
        st.ok(trows@),
    ensures
        res.0 matches Some(x) ==> {
            &&& build_ok(&x.0, &x.1)
            &&& x.2.inv(&x.1.md)
            &&& x.2.complete
            &&& x.2.split == 0
            &&& x.2.kern.tg.ts@ == trows@
            &&& x.2.trows@ == trows@
            &&& x.1.lay.elab.len() == x.1.md.nx
            &&& all_refuted(x.1.md, trows@, x.2.ival@) ==> box_ok(
                trows@,
                rows_view(rows@),
                caps_view(caps@),
                r1 as int,
                r2 as int,
                r3 as int,
            )
        },
{
    let zero = ThreadStats { ok: false, nodes: 0, leaves: 0, unsat: 0, sat: 0, abort: 0, kn_nodes: 0, hard: 0, hash: 0 };
    let mut rep = IpReport {
        stage: 0,
        r: 0,
        nx: 0,
        nrows: 0,
        ng: 0,
        xl: 0,
        n_wit: 0,
        n_ok: 0,
        threaded: false,
        njobs: 0,
        st: zero,
    };
    let nk = rows.len();
    if nk >= 0x100_0000 {
        return (None, rep);
    }
    let (ip, vecs, sel) = match ip0_make(rows, caps, st, r1, r2, r3) {
        Some(x) => x,
        None => {
            return (None, rep);
        },
    };
    // the model
    let b = match build(&ip, order) {
        Some(b) => b,
        None => {
            return (None, rep);
        },
    };
    rep.stage = 1;
    rep.r = b.md.r;
    rep.nx = b.md.nx;
    rep.nrows = b.md.rows.len();
    rep.ng = b.md.ng;
    // the leaf: E is the zero subspace
    let e: Vec<u16> = Vec::new();
    let lf = match IpLeaf::new(&b.md, &b.lay.elab, &vecs, &e, maxnodes) {
        Some(lf) => lf,
        None => {
            return (None, rep);
        },
    };
    rep.stage = 2;
    rep.xl = lf.kern.tg.xl;
    proof {
        reveal(IpLeaf::inv);
    }
    let nx = b.md.nx;
    if lf.trows.len() != 81 || lf.ival.len() != nx || b.lay.elab.len() != nx {
        return (None, rep);
    }
    // the target is trows
    for i in 0..81usize
        invariant
            trows.len() == 81,
            lf.trows.len() == 81,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] lf.trows[i2] == trows[i2],
    {
        if lf.trows[i] != trows[i] {
            return (None, rep);
        }
    }
    proof {
        assert(lf.trows@ =~= trows@);
    }
    // the value of each element is the matrix of its label
    for x in 0..nx
        invariant
            nx == b.md.nx,
            lf.ival.len() == nx,
            b.lay.elab.len() == nx,
            forall|x2: int| 0 <= x2 < x ==> #[trigger] lf.ival[x2] as int == b.lay.lab(x2) + 1,
    {
        if lf.ival[x] as usize != b.lay.elab[x] as usize + 1 {
            return (None, rep);
        }
    }
    // the group
    let mut gc = GroupCheckSel::new(b.md.ng);
    let mut g: usize = 0;
    let mut n_ok: usize = 0;
    while g < b.md.ng
        invariant
            build_ok(&ip, &b),
            gc.good(&ip, &b, lf.trows@, lf.ival@, sel@),
            lf.trows.len() == 81,
            lf.ival.len() == b.md.nx,
            nk < 0x100_0000,
            n_ok <= g,
        decreases b.md.ng - g,
    {
        if g >= gp.len() {
            return (None, rep);
        }
        let p = gp[g];
        if p >= st.syms.len() || p >= st.pinvs.len() {
            return (None, rep);
        }
        let pi = &st.pinvs[p];
        if pi.len() != 512 {
            return (None, rep);
        }
        // the inverse permutation of the labels, and the rows that the selected rows come from
        let mut pinv: Vec<u16> = Vec::new();
        let mut wit: Vec<usize> = Vec::new();
        for m in 0..511usize
            invariant
                pi.len() == 512,
                nk < 0x100_0000,
                pinv.len() == m,
                wit.len() == m,
        {
            let w = pi[m + 1];
            if w == 0 || w >= 512 {
                return (None, rep);
            }
            pinv.push(w - 1);
            wit.push(nk + (w as usize - 1));
        }
        wit.push(nk + 511);
        wit.push(nk + 512);
        wit.push(nk + 513);
        let w = &st.syms[p];
        if gc.check(&ip, &b, &lf.trows, &lf.ival, &sel, g, p, &pinv, &wit, 9, &w.prow, &w.bs, &w.cs, w.sw) {
            n_ok = n_ok + 1;
        }
        g = g + 1;
    }
    rep.n_wit = b.md.ng;
    rep.n_ok = n_ok;
    if !gc.all() {
        return (None, rep);
    }
    rep.stage = 3;
    let ghost ts = trows@;
    let ghost ival = lf.ival@;
    let ghost rv = rows_view(rows@);
    let ghost cv = caps_view(caps@);
    proof {
        assert(lf.kern.tg.ts@ == ts);
        assert(ival0(&b, ival));
        if all_refuted(b.md, ts, ival) {
            assert forall|g2: int| 0 <= g2 < b.md.ng implies #[trigger] g_good_sel(&ip, &b, ts, ival, sel0(rv.len() as int), g2) by {
                assert(gc.ok[g2]);
            }
            lemma_box(&ip, &b, ts, ival, rv, cv, r1 as int, r2 as int, r3 as int);
        }
    }
    (Some((ip, b, lf, vecs)), rep)
}

/// **The theorem of a box at run time.**  The setup of the box (`box_setup`), then the search with the kernel at
/// the leaves, in one call.  True only when `box_ok` holds.
pub fn box_prove(
    trows: &Vec<u16>,
    st: &SymTab,
    rows: &Vec<Vec<u16>>,
    caps: &Vec<u8>,
    r1: u8,
    r2: u8,
    r3: u8,
    order: &Vec<usize>,
    gp: &Vec<usize>,
    maxnodes: u64,
    split: usize,
    heavy: &Vec<bool>,
    split2: usize,
    nt: usize,
    round_robin: bool,
    hardmax: u64,
) -> (res: (bool, IpReport))
    requires
        trows.len() == 81,
        st.ok(trows@),
    ensures
        res.0 ==> box_ok(trows@, rows_view(rows@), caps_view(caps@), r1 as int, r2 as int, r3 as int),
{
    let (x, rep0) = box_setup(trows, st, rows, caps, r1, r2, r3, order, gp, maxnodes);
    let mut rep = rep0;
    let (ip, b, lf0, vecs) = match x {
        Some(x) => x,
        None => {
            return (false, rep);
        },
    };
    let mut lf = lf0;
    let ghost ts = trows@;
    let ghost ival = lf.ival@;
    // the search
    if nt >= 2 && split > 0 && split < b.md.r {
        let ghost bg = b;
        let elab = b.lay.elab.clone();
        let (ok, sts, njobs) = if round_robin {
            ip_canon_threads(&ip, b, &lf, &elab, &vecs, split, heavy, split2, nt, hardmax)
        } else {
            ip_canon_queue(&ip, b, &lf, &elab, &vecs, split, heavy, split2, nt, hardmax)
        };
        rep.threaded = true;
        rep.njobs = njobs;
        rep.st = sts;
        proof {
            if ok {
                assert(all_refuted(bg.md, ts, ival));
            }
        }
        (ok, rep)
    } else {
        let ok = ip_canon_run(&ip, &b, &mut lf, &b.lay.elab, &vecs, split, hardmax);
        rep.st = ThreadStats {
            ok,
            nodes: 0,
            leaves: 0,
            unsat: lf.n_unsat,
            sat: lf.n_sat,
            abort: lf.n_abort,
            kn_nodes: lf.kn_nodes,
            hard: lf.hard.len() as u64,
            hash: 0,
        };
        proof {
            if ok {
                assert(all_refuted(b.md, ts, ival));
            }
        }
        (ok, rep)
    }
}

// ---------------------------------------------------------------- the cover at run time

/// `type_excluded` at run time.
pub fn type_excluded_exec(n2: u8, n3: u8) -> (x: bool)
    requires
        n2 <= 22,
        n3 <= 22,
    ensures
        x == type_excluded(n2 as int, n3 as int),
{
    let dl: i32 = n2 as i32 + 2 * (n3 as i32) - 5;
    dl < 1 || (dl == 1 && (n3 >= 3 || (n3 >= 2 && n2 >= 2) || (n3 >= 1 && n2 >= 4))) || (n2 == 3 && n3 == 2) || (n2 == 1
        && n3 == 3)
}

/// The boxes, as triples of numbers.
pub open spec fn boxes_view(boxes: Seq<(u8, u8, u8)>) -> Seq<(int, int, int)> {
    Seq::new(boxes.len(), |i: int| (boxes[i].0 as int, boxes[i].1 as int, boxes[i].2 as int))
}

/// Do the boxes hold every open type?
pub fn cover_check(boxes: &Vec<(u8, u8, u8)>, tc: bool) -> (ok: bool)
    ensures
        ok ==> boxes_cover(boxes_view(boxes@), tc),
{
    let ghost bv = boxes_view(boxes@);
    for n2 in 0..23u8
        invariant
            bv == boxes_view(boxes@),
            forall|m2: int, m3: int| 0 <= m2 < n2 && #[trigger] type_open(tc, m2, m3) ==> has_box(bv, m2, m3),
    {
        for n3 in 0..(23 - n2)
            invariant
                n2 < 23,
                bv == boxes_view(boxes@),
                forall|m2: int, m3: int| 0 <= m2 < n2 && #[trigger] type_open(tc, m2, m3) ==> has_box(bv, m2, m3),
                forall|m3: int| 0 <= m3 < n3 && #[trigger] type_open(tc, n2 as int, m3) ==> has_box(bv, n2 as int, m3),
        {
            let n1 = 22 - n2 - n3;
            if !(tc && n1 >= 14 && type_excluded_exec(n2, n3)) {
                let mut found = false;
                for i in 0..boxes.len()
                    invariant
                        bv == boxes_view(boxes@),
                        n1 as int == 22 - n2 as int - n3 as int,
                        found ==> has_box(bv, n2 as int, n3 as int),
                {
                    let bx = boxes[i];
                    if n1 <= bx.0 && n2 <= bx.1 && n3 <= bx.2 {
                        found = true;
                        proof {
                            assert(bv[i as int] == (boxes[i as int].0 as int, boxes[i as int].1 as int, boxes[i as int].2 as int));
                            assert(n1 as int == 22 - n2 as int - n3 as int);
                            assert(type_in_box(bv[i as int], n2 as int, n3 as int));
                        }
                    }
                }
                if !found {
                    return false;
                }
            }
        }
    }
    proof {
        assert forall|m2: int, m3: int| #[trigger] type_open(tc, m2, m3) implies has_box(bv, m2, m3) by {
            assert(0 <= m2 < 23);
        }
    }
    true
}

} // verus!
