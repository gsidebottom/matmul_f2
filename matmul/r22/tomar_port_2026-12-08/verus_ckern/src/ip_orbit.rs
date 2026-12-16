//! The orbit argument (stage 7 of PLAN_ipenum.md): no solution over the labels of an IP has an instance with a
//! completion, when the search refuted the canonical ones and the group passed its checks.
//!
//! A group element g of the model is the lift of a permutation p of the labels of the file: copy k of label l goes to
//! copy k of p(l).  `g_good` holds when, with witnesses that the driver finds:
//! - p keeps the rows of the file: the labels of each row j come from those of a row wit[j] whose capacity is at
//!   most that of row j (`rows_kept`); so p maps solutions over the labels to solutions (`lact`);
//! - a symmetry (prow, bs, cs, swap) of the kernel's target (`sym_wit`, ip_sym.rs) maps the value of each element to
//!   the value of its image under g; so g maps an instance with a completion to an instance with a completion.
//! The descent (`theorem_ip`): when the elements of a solution are not canonical, a listed g maps them to a smaller
//! set: the elements of the solution lact(pinv, c).  That solution is feasible, keeps a completion, and is larger in
//! the measure `hval` (the set read as a binary number, element 0 first), which is bounded.  So the descent ends at
//! a canonical solution, which the search refuted.
//!
//! `GroupCheck` records the group elements checked at run time, and `ip_theorem_run` runs the search, refutes the
//! hard list with the kernel and proves the theorem for the IP.

use vstd::prelude::*;
use vstd::iset::*;
use crate::ip_bits::*;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_build::*;
use crate::ip_leaf::*;
use crate::ip_sym::*;
use crate::ip_search::IpSearch;
use crate::ip_job::run_split_search;
use crate::top::refute_all;
#[cfg(verus_keep_ghost)]
use crate::top::has_completion;
#[cfg(verus_keep_ghost)]
use crate::kterm::ccount;

verus! {

// ---------------------------------------------------------------- the action on the solutions over the labels

/// The solution c with its labels permuted: c'[m] = c[pinv[m]], pinv the inverse of the permutation.
pub open spec fn lact(pinv: Seq<u16>, c: Seq<int>) -> Seq<int> {
    Seq::new(c.len(), |m: int| c[pinv[m] as int])
}

/// The labels of ls mapped by pinv.
pub open spec fn mapl(pinv: Seq<u16>, ls: Seq<int>) -> Seq<int> {
    Seq::new(ls.len(), |t: int| pinv[ls[t]] as int)
}

/// pinv is the inverse of the permutation perm of the nl labels.
pub open spec fn pinv_ok(nl: int, perm: Seq<u16>, pinv: Seq<u16>) -> bool {
    &&& perm.len() == nl
    &&& pinv.len() == nl
    &&& forall|l: int| 0 <= l < nl ==> (#[trigger] perm[l] as int) < nl && pinv[perm[l] as int] as int == l
    &&& forall|m: int| 0 <= m < nl ==> (#[trigger] pinv[m] as int) < nl && perm[pinv[m] as int] as int == m
}

/// Row j of the file comes from row wit[j]: the preimages of the labels of row j are the labels of row wit[j], whose
/// capacity is at most that of row j.
pub open spec fn row_kept(ip: &IpFile, perm: Seq<u16>, pinv: Seq<u16>, wit: Seq<usize>, j: int) -> bool {
    let i = wit[j] as int;
    &&& 0 <= i < ip.rows.len()
    &&& forall|t: int| 0 <= t < ip.rlab(j).len() ==> lin(ip.rlab(i), pinv[#[trigger] ip.rlab(j)[t]] as int)
    &&& forall|t: int| 0 <= t < ip.rlab(i).len() ==> lin(ip.rlab(j), perm[#[trigger] ip.rlab(i)[t]] as int)
    &&& ip.caps[i] <= ip.caps[j]
}

/// Every row of the file comes from a row with at most its capacity.
pub open spec fn rows_kept(ip: &IpFile, perm: Seq<u16>, pinv: Seq<u16>, wit: Seq<usize>) -> bool {
    &&& wit.len() == ip.rows.len()
    &&& forall|j: int| 0 <= j < ip.rows.len() ==> #[trigger] row_kept(ip, perm, pinv, wit, j)
}

// ---------------------------------------------------------------- sums over the labels

/// The sum of c over the labels l < n of ls, counted once each.
pub open spec fn isum(c: Seq<int>, ls: Seq<int>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        isum(c, ls, n - 1) + if lin(ls, n - 1) {
            c[n - 1]
        } else {
            0int
        }
    }
}

pub proof fn lemma_isum_agree(c: Seq<int>, ls1: Seq<int>, ls2: Seq<int>, n: int)
    requires
        forall|l: int| 0 <= l < n ==> #[trigger] lin(ls1, l) == lin(ls2, l),
    ensures
        isum(c, ls1, n) == isum(c, ls2, n),
    decreases n,
{
    if n > 0 {
        lemma_isum_agree(c, ls1, ls2, n - 1);
        assert(lin(ls1, n - 1) == lin(ls2, n - 1));
    }
}

pub proof fn lemma_isum_insert(c: Seq<int>, ls0: Seq<int>, ls: Seq<int>, x: int, n: int)
    requires
        forall|l: int| #[trigger] lin(ls, l) <==> (lin(ls0, l) || l == x),
        !lin(ls0, x),
        0 <= x < n,
    ensures
        isum(c, ls, n) == isum(c, ls0, n) + c[x],
    decreases n,
{
    if n - 1 == x {
        assert forall|l: int| 0 <= l < x implies #[trigger] lin(ls0, l) == lin(ls, l) by {
            assert(lin(ls, l) <==> (lin(ls0, l) || l == x));
        }
        lemma_isum_agree(c, ls0, ls, x);
        assert(lin(ls, x));
    } else {
        lemma_isum_insert(c, ls0, ls, x, n - 1);
        assert(lin(ls, n - 1) <==> (lin(ls0, n - 1) || n - 1 == x));
    }
}

pub proof fn lemma_isum_empty(c: Seq<int>, n: int)
    ensures
        isum(c, Seq::<int>::empty(), n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_isum_empty(c, n - 1);
        assert(!lin(Seq::<int>::empty(), n - 1));
    }
}

/// lsum over the labels of a list without repeats is isum.
pub proof fn lemma_lsum_isum(c: Seq<int>, ls: Seq<int>, n: int)
    requires
        nodup(ls),
        forall|t: int| 0 <= t < ls.len() ==> 0 <= #[trigger] ls[t] < n,
    ensures
        lsum(c, ls) == isum(c, ls, n),
    decreases ls.len(),
{
    if ls.len() == 0 {
        assert(ls =~= Seq::<int>::empty());
        lemma_isum_empty(c, n);
    } else {
        let d = ls.drop_last();
        let x = ls.last();
        lemma_nodup_last(ls);
        assert forall|t: int| 0 <= t < d.len() implies 0 <= #[trigger] d[t] < n by {
            assert(d[t] == ls[t]);
        }
        lemma_lsum_isum(c, d, n);
        assert forall|l: int| #[trigger] lin(ls, l) <==> (lin(d, l) || l == x) by {
            lemma_lin_last(ls, l);
        }
        assert(0 <= x < n) by {
            assert(ls[ls.len() - 1] == x);
        }
        lemma_isum_insert(c, d, ls, x, n);
    }
}

/// Two lists without repeats with the same labels have the same lsum.
pub proof fn lemma_lsum_same(c: Seq<int>, ls1: Seq<int>, ls2: Seq<int>, n: int)
    requires
        nodup(ls1),
        nodup(ls2),
        forall|t: int| 0 <= t < ls1.len() ==> 0 <= #[trigger] ls1[t] < n,
        forall|t: int| 0 <= t < ls2.len() ==> 0 <= #[trigger] ls2[t] < n,
        forall|l: int| 0 <= l < n ==> #[trigger] lin(ls1, l) == lin(ls2, l),
    ensures
        lsum(c, ls1) == lsum(c, ls2),
{
    lemma_lsum_isum(c, ls1, n);
    lemma_lsum_isum(c, ls2, n);
    lemma_isum_agree(c, ls1, ls2, n);
}

/// lsum of the permuted solution is lsum of c over the mapped labels.
pub proof fn lemma_lsum_map(c: Seq<int>, pinv: Seq<u16>, ls: Seq<int>)
    requires
        forall|t: int| 0 <= t < ls.len() ==> 0 <= #[trigger] ls[t] < c.len(),
    ensures
        lsum(lact(pinv, c), ls) == lsum(c, mapl(pinv, ls)),
    decreases ls.len(),
{
    if ls.len() > 0 {
        let d = ls.drop_last();
        assert forall|t: int| 0 <= t < d.len() implies 0 <= #[trigger] d[t] < c.len() by {
            assert(d[t] == ls[t]);
        }
        lemma_lsum_map(c, pinv, d);
        assert(mapl(pinv, ls).drop_last() =~= mapl(pinv, d));
        assert(ls[ls.len() - 1] == ls.last());
        assert(mapl(pinv, ls).last() == pinv[ls.last()] as int);
        assert(lact(pinv, c)[ls.last()] == c[pinv[ls.last()] as int]);
    }
}

/// A permutation that keeps the rows maps solutions over the labels to solutions.
pub proof fn lemma_lfeasible_act(ip: &IpFile, perm: Seq<u16>, pinv: Seq<u16>, wit: Seq<usize>, c: Seq<int>)
    requires
        ip.rows.len() == ip.caps.len(),
        forall|i: int| 0 <= i < ip.rows.len() ==> #[trigger] ip.row_ok(i),
        pinv_ok(ip.nl as int, perm, pinv),
        rows_kept(ip, perm, pinv, wit),
        ip.lfeasible(c),
    ensures
        ip.lfeasible(lact(pinv, c)),
{
    let nl = ip.nl as int;
    let c2 = lact(pinv, c);
    // pinv is one to one
    assert forall|m1: int, m2: int| 0 <= m1 < nl && 0 <= m2 < nl && pinv[m1] == pinv[m2] implies m1 == m2 by {
        assert(perm[pinv[m1] as int] as int == m1 && perm[pinv[m2] as int] as int == m2);
    }
    // the total
    let all = upto(nl);
    let pall = mapl(pinv, all);
    assert forall|t: int| 0 <= t < all.len() implies 0 <= #[trigger] all[t] < c.len() by {
    }
    lemma_lsum_map(c, pinv, all);
    assert(nodup(all));
    assert(nodup(pall)) by {
        assert forall|t1: int, t2: int| 0 <= t1 < t2 < pall.len() implies #[trigger] pall[t1] != #[trigger] pall[t2] by {
            assert(pinv[t1] != pinv[t2]);
        }
    }
    assert forall|t: int| 0 <= t < pall.len() implies 0 <= #[trigger] pall[t] < nl by {
        assert(pinv[all[t]] as int == pinv[t] as int);
    }
    assert forall|l: int| 0 <= l < nl implies #[trigger] lin(pall, l) == lin(all, l) by {
        assert(all[l] == l);
        let m = perm[l] as int;
        assert(pall[m] == pinv[m] as int);
        assert(pall[m] == l);
    }
    lemma_lsum_same(c, pall, all, nl);
    // the rows
    assert forall|j: int| 0 <= j < ip.rows.len() implies lsum(c2, #[trigger] ip.rlab(j)) <= ip.caps[j] by {
        let i = wit[j] as int;
        assert(row_kept(ip, perm, pinv, wit, j));
        assert(ip.row_ok(j) && ip.row_ok(i));
        let rj = ip.rlab(j);
        let ri = ip.rlab(i);
        let pj = mapl(pinv, rj);
        assert forall|t: int| 0 <= t < rj.len() implies 0 <= #[trigger] rj[t] < c.len() by {
            assert(rj[t] == ip.rows[j][t] as int);
        }
        lemma_lsum_map(c, pinv, rj);
        assert(nodup(pj)) by {
            assert forall|t1: int, t2: int| 0 <= t1 < t2 < pj.len() implies #[trigger] pj[t1] != #[trigger] pj[t2] by {
                assert(rj[t1] != rj[t2]);
                assert(0 <= rj[t1] < nl && 0 <= rj[t2] < nl) by {
                    assert(rj[t1] == ip.rows[j][t1] as int && rj[t2] == ip.rows[j][t2] as int);
                }
            }
        }
        assert forall|t: int| 0 <= t < pj.len() implies 0 <= #[trigger] pj[t] < nl by {
            assert(rj[t] == ip.rows[j][t] as int);
        }
        assert forall|t: int| 0 <= t < ri.len() implies 0 <= #[trigger] ri[t] < nl by {
            assert(ri[t] == ip.rows[i][t] as int);
        }
        assert forall|l: int| 0 <= l < nl implies #[trigger] lin(pj, l) == lin(ri, l) by {
            if lin(pj, l) {
                let t = choose|t: int| 0 <= t < pj.len() && #[trigger] pj[t] == l;
                assert(lin(ri, pinv[rj[t]] as int));
            }
            if lin(ri, l) {
                let t = choose|t: int| 0 <= t < ri.len() && #[trigger] ri[t] == l;
                assert(lin(rj, perm[ri[t]] as int));
                let t2 = choose|t2: int| 0 <= t2 < rj.len() && #[trigger] rj[t2] == perm[l] as int;
                assert(pj[t2] == pinv[perm[l] as int] as int);
            }
        }
        lemma_lsum_same(c, pj, ri, nl);
    }
}

// ---------------------------------------------------------------- the image of the elements of a solution

/// x is an element of the solution c over the labels.
pub proof fn lemma_eseq_mem(md: &IpModel, lay: &IpLayout, c: Seq<int>, x: int)
    requires
        0 <= md.nx,
    ensures
        mem(eseq(md, lay, c), x) <==> (0 <= x < md.nx && lay.off(x) < c[lay.lab(x)]),
{
    let q = lay.esel(c);
    let s = eseq(md, lay, c);
    lemma_selq(q, md.nx as int);
    if mem(s, x) {
        let t = choose|t: int| 0 <= t < s.len() && s[t] == x;
        assert(q(s[t]));
    }
    if 0 <= x < md.nx && lay.off(x) < c[lay.lab(x)] {
        lemma_selq_index(q, md.nx as int, x);
        assert(s[ccount(q, x) as int] == x);
    }
}

/// The image under g of the elements of c are the elements of the permuted solution lact(pinv, c).
pub proof fn lemma_image_eseq(ip: &IpFile, b: &IpBuilt, g: int, p: int, pinv: Seq<u16>, c: Seq<int>, x: int)
    requires
        build_ok(ip, b),
        0 <= g < b.md.ng,
        lift_eq(ip, &b.lay, b.md.nx as int, b.md.gperm@, g, p),
        pinv_ok(ip.nl as int, ip.perms[p]@, pinv),
        c.len() == ip.nl,
    ensures
        mem(eseq(&b.md, &b.lay, lact(pinv, c)), x) <==> imem(&b.md, g, eseq(&b.md, &b.lay, c), x),
{
    let md = &b.md;
    let lay = &b.lay;
    let nl = ip.nl as int;
    let nx = md.nx as int;
    let perm = ip.perms[p]@;
    let s = eseq(md, lay, c);
    let c2 = lact(pinv, c);
    assert(lay.perm_ok(ip, p));
    lemma_eseq_mem(md, lay, c2, x);
    if mem(eseq(md, lay, c2), x) {
        let m = lay.lab(x);
        let o = lay.off(x);
        assert(0 <= m < nl && lay.blk(m, x));
        let l = pinv[m] as int;
        assert(perm[l] as int == m);
        assert(lay.ub[perm[l] as int] == lay.ub[l]);
        let e = lay.fst[l] as int + o;
        assert(lay.blk(l, e));
        assert(0 <= e < nx && lay.lab(e) == l);
        assert(lay.off(e) == o);
        lemma_eseq_mem(md, lay, c, e);
        assert(mem(s, e));
        let t = choose|t: int| 0 <= t < s.len() && s[t] == e;
        assert(md.gimg(g, e) == lay.fst[perm[lay.lab(e)] as int] as int + lay.off(e));
        assert(md.gimg(g, s[t]) == x);
        assert(imem(md, g, s, x));
    }
    if imem(md, g, s, x) {
        let t = choose|t: int| 0 <= t < s.len() && #[trigger] md.gimg(g, s[t]) == x;
        let e = s[t];
        assert(mem(s, e));
        lemma_eseq_mem(md, lay, c, e);
        let l = lay.lab(e);
        assert(0 <= l < nl && lay.blk(l, e));
        let m = perm[l] as int;
        assert(0 <= m < nl);
        assert(lay.ub[m] == lay.ub[l]);
        assert(x == lay.fst[m] as int + lay.off(e));
        assert(lay.blk(m, x));
        assert(lay.lab(x) == m && lay.off(x) == lay.off(e));
        assert(pinv[m] as int == l);
        assert(c2[m] == c[l]);
    }
}

// ---------------------------------------------------------------- the measure of the descent

/// The set p of [0, n) read as a binary number, element 0 first: element 0 is the highest bit.
pub open spec fn hval(p: spec_fn(int) -> bool, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        2 * hval(p, n - 1) + if p(n - 1) {
            1int
        } else {
            0int
        }
    }
}

pub proof fn lemma_hval_agree(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool, n: int)
    requires
        forall|x: int| 0 <= x < n ==> #[trigger] p(x) == q(x),
    ensures
        hval(p, n) == hval(q, n),
    decreases n,
{
    if n > 0 {
        lemma_hval_agree(p, q, n - 1);
        assert(p(n - 1) == q(n - 1));
    }
}

pub proof fn lemma_hval_bound(p: spec_fn(int) -> bool, n: int)
    ensures
        0 <= hval(p, n) <= hval(|x: int| true, n),
    decreases n,
{
    if n > 0 {
        lemma_hval_bound(p, n - 1);
    }
}

/// p is the larger number when its first difference with q is an element of p.
pub proof fn lemma_hval_gt(p: spec_fn(int) -> bool, q: spec_fn(int) -> bool, c: int, n: int)
    requires
        0 <= c < n,
        p(c),
        !q(c),
        forall|x: int| 0 <= x < c ==> #[trigger] p(x) == q(x),
    ensures
        hval(p, n) > hval(q, n),
    decreases n,
{
    if n - 1 == c {
        lemma_hval_agree(p, q, c);
    } else {
        lemma_hval_gt(p, q, c, n - 1);
    }
}

// ---------------------------------------------------------------- the descent

/// What the descent needs of the group element g of the model, with its witnesses: g is the lift of permutation p
/// of the file, pinv is the inverse of p, p keeps the rows, and (prow, bs, cs, sw) is a symmetry of the target ts
/// that maps the value of each element to the value of its image under g.
pub open spec fn g_good_with(
    ip: &IpFile,
    b: &IpBuilt,
    ts: Seq<u16>,
    ival: Seq<u16>,
    g: int,
    p: int,
    pinv: Seq<u16>,
    wit: Seq<usize>,
    k: int,
    prow: Seq<u16>,
    bs: Seq<u16>,
    cs: Seq<u16>,
    sw: bool,
) -> bool {
    &&& lift_eq(ip, &b.lay, b.md.nx as int, b.md.gperm@, g, p)
    &&& pinv_ok(ip.nl as int, ip.perms[p]@, pinv)
    &&& rows_kept(ip, ip.perms[p]@, pinv, wit)
    &&& sym_wit(ts, k, prow, bs, cs, sw)
    &&& forall|x: int| 0 <= x < b.md.nx ==> #[trigger] qval(prow, k, ival[x]) == ival[b.md.gimg(g, x)]
}

pub open spec fn g_good(ip: &IpFile, b: &IpBuilt, ts: Seq<u16>, ival: Seq<u16>, g: int) -> bool {
    exists|p: int, pinv: Seq<u16>, wit: Seq<usize>, k: int, prow: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>, sw: bool| #[trigger]
        g_good_with(ip, b, ts, ival, g, p, pinv, wit, k, prow, bs, cs, sw)
}

/// **The theorem of an IP.**  When every group element of the model is good and no feasible canonical sequence of
/// elements has an instance with a completion, no solution c over the labels has one.
pub proof fn theorem_ip(ip: &IpFile, b: &IpBuilt, ts: Seq<u16>, ival: Seq<u16>, c: Seq<int>)
    requires
        build_ok(ip, b),
        ip.r <= 32,
        ival.len() == b.md.nx,
        forall|g: int| 0 <= g < b.md.ng ==> #[trigger] g_good(ip, b, ts, ival, g),
        forall|f: Seq<int>| #[trigger] b.md.feasible(f) && canonical(&b.md, f) ==> !has_completion(ts, inst_of(ival, f)),
        ip.lfeasible(c),
    ensures
        !has_completion(ts, inst_of(ival, eseq(&b.md, &b.lay, c))),
    decreases hval(|x: int| true, b.md.nx as int) - hval(|x: int| mem(eseq(&b.md, &b.lay, c), x), b.md.nx as int),
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx as int;
    let r = md.r as int;
    let s = eseq(md, lay, c);
    theorem_lfeasible(ip, b, c);
    assert(md.feasible(s));
    if has_completion(ts, inst_of(ival, s)) && !canonical(md, s) {
        let g = choose|g: int| 0 <= g < md.ng && #[trigger] img_smaller(md, g, s);
        assert(g_good(ip, b, ts, ival, g));
        let (p, pinv, wit, k, prow, bs, cs, sw) = choose|
            p: int,
            pinv: Seq<u16>,
            wit: Seq<usize>,
            k: int,
            prow: Seq<u16>,
            bs: Seq<u16>,
            cs: Seq<u16>,
            sw: bool,
        | #[trigger] g_good_with(ip, b, ts, ival, g, p, pinv, wit, k, prow, bs, cs, sw);
        let perm = ip.perms[p]@;
        let c2 = lact(pinv, c);
        lemma_lfeasible_act(ip, perm, pinv, wit, c);
        let s2 = eseq(md, lay, c2);
        theorem_lfeasible(ip, b, c2);
        assert(md.feasible(s2));
        assert forall|x: int| #[trigger] mem(s2, x) <==> imem(md, g, s, x) by {
            lemma_image_eseq(ip, b, g, p, pinv, c, x);
        }
        // the image instance has a completion
        let inst = inst_of(ival, s);
        lemma_sym_completion(ts, inst, k, prow, bs, cs, sw);
        let a = qseq(prow, k, inst);
        let a2 = inst_of(ival, s2);
        let sig = |u: int| choose|t: int| 0 <= t < r && md.gimg(g, s[t]) == s2[u];
        let sigi = |t: int| choose|u: int| 0 <= u < r && s2[u] == md.gimg(g, s[t]);
        assert forall|u: int| 0 <= u < r implies 0 <= #[trigger] sig(u) < r && md.gimg(g, s[sig(u)]) == s2[u] by {
            assert(mem(s2, s2[u]));
            assert(imem(md, g, s, s2[u]));
        }
        assert forall|t: int| 0 <= t < r implies 0 <= #[trigger] sigi(t) < r && s2[sigi(t)] == md.gimg(g, s[t]) by {
            assert(imem(md, g, s, md.gimg(g, s[t])));
            assert(mem(s2, md.gimg(g, s[t])));
        }
        assert forall|u: int| 0 <= u < r implies 0 <= #[trigger] sig(u) < r && sigi(sig(u)) == u by {
            let t = sig(u);
            let u2 = sigi(t);
            assert(s2[u2] == s2[u]);
            if u2 != u {
                if u2 < u {
                    assert(s2[u2] < s2[u]);
                } else {
                    assert(s2[u] < s2[u2]);
                }
            }
        }
        assert forall|t: int| 0 <= t < r implies 0 <= #[trigger] sigi(t) < r && sig(sigi(t)) == t by {
            let u = sigi(t);
            let t2 = sig(u);
            assert(md.gimg(g, s[t2]) == md.gimg(g, s[t]));
            assert(0 <= s[t2] < nx && 0 <= s[t] < nx);
            assert(s[t2] == s[t]);
            if t2 != t {
                if t2 < t {
                    assert(s[t2] < s[t]);
                } else {
                    assert(s[t] < s[t2]);
                }
            }
        }
        assert forall|u: int| 0 <= u < a.len() implies #[trigger] a2[u] == a[sig(u)] by {
            let t = sig(u);
            assert(a[t] == qval(prow, k, ival[s[t]]));
            assert(0 <= s[t] < nx);
            assert(qval(prow, k, ival[s[t]]) == ival[md.gimg(g, s[t])]);
        }
        lemma_completion_perm(ts, a, a2, sig, sigi);
        // the measure grows
        let cc = choose|cc: int| #[trigger] imem(md, g, s, cc) && !mem(s, cc) && agree_below(md, g, s, cc);
        assert(0 <= cc < nx) by {
            let t = choose|t: int| 0 <= t < s.len() && #[trigger] md.gimg(g, s[t]) == cc;
            assert(0 <= s[t] < nx);
        }
        let pim = |x: int| imem(md, g, s, x);
        let pm = |x: int| mem(s, x);
        let pm2 = |x: int| mem(s2, x);
        assert forall|x: int| 0 <= x < cc implies #[trigger] pim(x) == pm(x) by {
            assert(imem(md, g, s, x) <==> mem(s, x));
        }
        lemma_hval_gt(pim, pm, cc, nx);
        assert forall|x: int| 0 <= x < nx implies #[trigger] pm2(x) == pim(x) by {
        }
        lemma_hval_agree(pm2, pim, nx);
        lemma_hval_bound(pm2, nx);
        theorem_ip(ip, b, ts, ival, c2);
    }
}

// ---------------------------------------------------------------- the checks at run time

/// The group elements of the model checked so far.
pub struct GroupCheck {
    pub ok: Vec<bool>,
}

impl GroupCheck {
    pub open spec fn good(&self, ip: &IpFile, b: &IpBuilt, ts: Seq<u16>, ival: Seq<u16>) -> bool {
        &&& self.ok.len() == b.md.ng
        &&& forall|g: int| 0 <= g < self.ok.len() && #[trigger] self.ok[g] ==> g_good(ip, b, ts, ival, g)
    }

    pub fn new(ng: usize) -> (gc: GroupCheck)
        ensures
            gc.ok.len() == ng,
            forall|g: int| 0 <= g < ng ==> !#[trigger] gc.ok[g],
    {
        let mut ok: Vec<bool> = Vec::new();
        for g in 0..ng
            invariant
                ok.len() == g,
                forall|g2: int| 0 <= g2 < g ==> !#[trigger] ok[g2],
        {
            ok.push(false);
        }
        GroupCheck { ok }
    }

    /// Has every group element been checked?
    pub fn all(&self) -> (res: bool)
        ensures
            res ==> forall|g: int| 0 <= g < self.ok.len() ==> #[trigger] self.ok[g],
    {
        for g in 0..self.ok.len()
            invariant
                forall|g2: int| 0 <= g2 < g ==> #[trigger] self.ok[g2],
        {
            if !self.ok[g] {
                return false;
            }
        }
        true
    }

    /// Check group element g of the model with its witnesses: the permutation p of the file with inverse pinv, the
    /// rows wit, and the symmetry (k, prow, bs, cs, sw) of the target with rows trows.
    pub fn check(
        &mut self,
        ip: &IpFile,
        b: &IpBuilt,
        trows: &Vec<u16>,
        ival: &Vec<u16>,
        g: usize,
        p: usize,
        pinv: &Vec<u16>,
        wit: &Vec<usize>,
        k: usize,
        prow: &Vec<u16>,
        bs: &Vec<u16>,
        cs: &Vec<u16>,
        sw: bool,
    ) -> (ok: bool)
        requires
            build_ok(ip, b),
            old(self).good(ip, b, trows@, ival@),
            trows.len() == 81,
            ival.len() == b.md.nx,
        ensures
            final(self).good(ip, b, trows@, ival@),
            ok ==> g < b.md.ng && final(self).ok[g as int],
    {
        if g >= b.md.ng || p >= ip.perms.len() || k > 9 || ip.nl > INB || prow.len() != 9 {
            return false;
        }
        if !check_lift(ip, b, g, p) {
            return false;
        }
        if !check_pinv(&ip.perms[p], pinv, ip.nl) {
            return false;
        }
        if !check_rows(ip, &ip.perms[p], pinv, wit) {
            return false;
        }
        if !check_sym(trows, k, prow, bs, cs, sw) {
            return false;
        }
        let img = image_of(b, g);
        if !check_values(ival, &img, k, prow) {
            return false;
        }
        proof {
            assert forall|x: int| 0 <= x < b.md.nx implies #[trigger] qval(prow@, k as int, ival@[x]) == ival@[b.md.gimg(g as int, x)] by {
                assert(img[x] as int == b.md.gimg(g as int, x));
                assert(qval(prow@, k as int, ival[x]) == ival[img[x] as int]);
            }
            assert(g_good_with(ip, b, trows@, ival@, g as int, p as int, pinv@, wit@, k as int, prow@, bs@, cs@, sw));
        }
        let ghost o = self.ok@;
        self.ok.set(g, true);
        proof {
            assert forall|g2: int| 0 <= g2 < self.ok.len() && #[trigger] self.ok[g2] implies g_good(ip, b, trows@, ival@, g2) by {
                if g2 != g as int {
                    assert(self.ok[g2] == o[g2]);
                } else {
                    assert(g_good_with(ip, b, trows@, ival@, g as int, p as int, pinv@, wit@, k as int, prow@, bs@, cs@, sw));
                }
            }
        }
        true
    }
}

/// Is group element g of the model the lift of permutation p of the file?
#[verifier::loop_isolation(false)]
pub(crate) fn check_lift(ip: &IpFile, b: &IpBuilt, g: usize, p: usize) -> (ok: bool)
    requires
        build_ok(ip, b),
        g < b.md.ng,
        p < ip.perms.len(),
    ensures
        ok ==> lift_eq(ip, &b.lay, b.md.nx as int, b.md.gperm@, g as int, p as int),
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx;
    let nl = ip.nl;
    let perm = &ip.perms[p];
    proof {
        assert(lay.perm_ok(ip, p as int));
        assert(lay.layout_ok(nl as int, nx as int));
    }
    for e in 0..nx
        invariant
            nx == b.md.nx,
            perm@ == ip.perms[p as int]@,
            forall|e2: int| 0 <= e2 < e ==> #[trigger] b.md.gperm@[g * nx + e2] as int == b.lay.fst[ip.perms[p as int][b.lay.lab(e2)] as int] as int
                + b.lay.off(e2),
    {
        proof {
            assert(b.lay.lab(e as int) < nl && b.lay.blk(b.lay.lab(e as int), e as int));
            crate::ip_search::lemma_flat(g as int, nx as int, e as int, b.md.ng as int);
        }
        let l = lay.elab[e] as usize;
        let m = perm[l] as usize;
        proof {
            assert(m < nl && b.lay.ub[m as int] == b.lay.ub[l as int]);
            assert(b.lay.fst[m as int] as int + b.lay.ub[m as int] as int <= nx);
        }
        let want = lay.fst[m] + (e - lay.fst[l]);
        if md.gperm[g * nx + e] as usize != want {
            return false;
        }
    }
    true
}

/// Is pinv the inverse of the permutation perm of the nl labels?
pub(crate) fn check_pinv(perm: &Vec<u16>, pinv: &Vec<u16>, nl: usize) -> (ok: bool)
    ensures
        ok ==> pinv_ok(nl as int, perm@, pinv@),
{
    if perm.len() != nl || pinv.len() != nl {
        return false;
    }
    for l in 0..nl
        invariant
            perm.len() == nl,
            pinv.len() == nl,
            forall|l2: int| 0 <= l2 < l ==> (#[trigger] perm[l2] as int) < nl && pinv[perm[l2] as int] as int == l2,
    {
        let m = perm[l] as usize;
        if m >= nl || pinv[m] as usize != l {
            return false;
        }
    }
    for m in 0..nl
        invariant
            perm.len() == nl,
            pinv.len() == nl,
            forall|l2: int| 0 <= l2 < nl ==> (#[trigger] perm[l2] as int) < nl && pinv[perm[l2] as int] as int == l2,
            forall|m2: int| 0 <= m2 < m ==> (#[trigger] pinv[m2] as int) < nl && perm[pinv[m2] as int] as int == m2,
    {
        let l = pinv[m] as usize;
        if l >= nl || perm[l] as usize != m {
            return false;
        }
    }
    true
}

/// Does the permutation perm (inverse pinv) keep the rows of the file, with the witnesses wit?
#[verifier::loop_isolation(false)]
fn check_rows(ip: &IpFile, perm: &Vec<u16>, pinv: &Vec<u16>, wit: &Vec<usize>) -> (ok: bool)
    requires
        ip.rows.len() == ip.caps.len(),
        forall|i: int| 0 <= i < ip.rows.len() ==> #[trigger] ip.row_ok(i),
        ip.nl <= INB,
        pinv_ok(ip.nl as int, perm@, pinv@),
    ensures
        ok ==> rows_kept(ip, perm@, pinv@, wit@),
{
    let nl = ip.nl;
    let nr = ip.rows.len();
    if wit.len() != nr {
        return false;
    }
    for j in 0..nr
        invariant
            nr == ip.rows.len(),
            wit.len() == nr,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] row_kept(ip, perm@, pinv@, wit@, j2),
    {
        let i = wit[j];
        if i >= nr {
            return false;
        }
        proof {
            assert(ip.row_ok(i as int) && ip.row_ok(j as int));
        }
        let rj = &ip.rows[j];
        let ri = &ip.rows[i];
        let mi = label_mask(ri, nl);
        let mj = label_mask(rj, nl);
        for t in 0..rj.len()
            invariant
                rj@ == ip.rows[j as int]@,
                forall|t2: int| 0 <= t2 < t ==> lin(ip.rlab(i as int), pinv[#[trigger] ip.rlab(j as int)[t2]] as int),
        {
            proof {
                assert(ip.rlab(j as int)[t as int] == rj[t as int] as int);
            }
            let q = pinv[rj[t] as usize];
            if q as usize >= INB || !i_get(&mi, q as usize) {
                return false;
            }
        }
        for t in 0..ri.len()
            invariant
                ri@ == ip.rows[i as int]@,
                forall|t2: int| 0 <= t2 < t ==> lin(ip.rlab(j as int), perm[#[trigger] ip.rlab(i as int)[t2]] as int),
        {
            proof {
                assert(ip.rlab(i as int)[t as int] == ri[t as int] as int);
            }
            let q = perm[ri[t] as usize];
            if q as usize >= INB || !i_get(&mj, q as usize) {
                return false;
            }
        }
        if ip.caps[i] > ip.caps[j] {
            return false;
        }
        proof {
            assert(row_kept(ip, perm@, pinv@, wit@, j as int));
        }
    }
    true
}

/// The image of each element under group element g of the model.
#[verifier::loop_isolation(false)]
pub(crate) fn image_of(b: &IpBuilt, g: usize) -> (img: Vec<u16>)
    requires
        b.md.group_ok(),
        g < b.md.ng,
    ensures
        img.len() == b.md.nx,
        forall|x: int| 0 <= x < b.md.nx ==> #[trigger] img[x] as int == b.md.gimg(g as int, x),
{
    let nx = b.md.nx;
    let mut img: Vec<u16> = Vec::new();
    for x in 0..nx
        invariant
            nx == b.md.nx,
            img.len() == x,
            forall|x2: int| 0 <= x2 < x ==> #[trigger] img[x2] as int == b.md.gimg(g as int, x2),
    {
        proof {
            crate::ip_search::lemma_flat(g as int, nx as int, x as int, b.md.ng as int);
        }
        img.push(b.md.gperm[g * nx + x]);
    }
    img
}

/// The labels of a row, as a set (labels below INB).
pub(crate) fn label_mask(row: &Vec<u16>, nl: usize) -> (m: MSet)
    requires
        nl <= INB,
        forall|t: int| 0 <= t < row.len() ==> (#[trigger] row[t] as int) < nl,
    ensures
        forall|l: int| #[trigger] ibit(m, l) <==> lin(as_ints(row@), l),
{
    let mut m = i_zero();
    for t in 0..row.len()
        invariant
            nl <= INB,
            forall|t2: int| 0 <= t2 < row.len() ==> (#[trigger] row[t2] as int) < nl,
            forall|l: int| #[trigger] ibit(m, l) <==> (exists|t2: int| 0 <= t2 < t && row[t2] as int == l),
    {
        let ghost m0 = m;
        i_set(&mut m, row[t] as usize);
        proof {
            assert forall|l: int| #[trigger] ibit(m, l) <==> (exists|t2: int| 0 <= t2 < t + 1 && row[t2] as int == l) by {
                if ibit(m, l) && l != row[t as int] as int {
                    assert(ibit(m0, l));
                }
                if exists|t2: int| 0 <= t2 < t + 1 && row[t2] as int == l {
                    let t2 = choose|t2: int| 0 <= t2 < t + 1 && row[t2] as int == l;
                    if t2 < t {
                        assert(ibit(m0, l));
                    }
                }
            }
        }
    }
    proof {
        assert forall|l: int| #[trigger] ibit(m, l) <==> lin(as_ints(row@), l) by {
            if ibit(m, l) {
                let t2 = choose|t2: int| 0 <= t2 < row.len() && row[t2] as int == l;
                assert(as_ints(row@)[t2] == l);
            }
            if lin(as_ints(row@), l) {
                let t2 = choose|t2: int| 0 <= t2 < as_ints(row@).len() && #[trigger] as_ints(row@)[t2] == l;
                assert(row[t2] as int == l);
            }
        }
    }
    m
}

// ---------------------------------------------------------------- the theorem at run time

#[verifier::loop_isolation(false)]
/// The search of an IP at run time, on one thread: the search from the root (split at depth split when
/// 0 < split < r), and the hard list refuted by the kernel with the node limit hardmax.  true: no feasible
/// canonical sequence of elements has an instance with a completion on the kernel's target.  `ip_theorem_run` adds
/// the group argument.
pub fn ip_canon_run(
    ip: &IpFile,
    b: &IpBuilt,
    lf: &mut IpLeaf,
    elab: &Vec<u16>,
    vecs: &Vec<u32>,
    split: usize,
    hardmax: u64,
) -> (ok: bool)
    requires
        build_ok(ip, b),
        old(lf).inv(&b.md),
        old(lf).complete,
        old(lf).split == 0,
        elab.len() == b.md.nx,
    ensures
        final(lf).kern.tg == old(lf).kern.tg,
        final(lf).ival@ == old(lf).ival@,
        ok ==> forall|f: Seq<int>| #[trigger]
            b.md.feasible(f) && canonical(&b.md, f) ==> !has_completion(old(lf).kern.tg.ts@, inst_of(old(lf).ival@, f)),
{
    let ghost lf0 = *lf;
    proof {
        reveal(IpLeaf::inv);
    }
    let md = &b.md;
    if split > 0 && split < md.r {
        let _res = run_split_search(md, elab, vecs, lf, split);
    } else {
        let _s: IpSearch = run_search(md, lf);
    }
    let ghost lfs = *lf;
    proof {
        reveal(IpLeaf::inv);
        reveal(IpLeaf::same);
        assert(lfs.kern.tg == lf0.kern.tg);
        assert(lfs.ival@ == lf0.ival@);
        assert(lfs.complete);
        assert(forall|f: Seq<int>| b.md.feasible(f) && canonical(&b.md, f) ==> #[trigger] lfs.done(f));
        assert(forall|s2: Seq<int>| #[trigger] lfs.hset@.contains(s2) ==> hard_has(lfs.hard@, s2));
        assert(lfs.kern.tg.target_ok());
    }
    // the instances of the hard list
    let nx = md.nx;
    let mut insts: Vec<Vec<u16>> = Vec::new();
    for i in 0..lf.hard.len()
        invariant
            insts.len() == i,
            lf.ival.len() == nx,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] insts[i2]@ == inst_of(lf.ival@, as_ints(lf.hard[i2]@)),
    {
        let h = &lf.hard[i];
        let mut v: Vec<u16> = Vec::new();
        for t in 0..h.len()
            invariant
                v.len() == t,
                lf.ival.len() == nx,
                forall|t2: int| 0 <= t2 < t ==> (#[trigger] h[t2] as int) < nx && v[t2] == lf.ival[h[t2] as int],
        {
            if h[t] as usize >= nx {
                return false;
            }
            v.push(lf.ival[h[t] as usize]);
        }
        proof {
            assert(v@ =~= inst_of(lf.ival@, as_ints(h@)));
        }
        insts.push(v);
    }
    // the kernel with the node limit hardmax
    let ghost kb = lf.kern;
    lf.kern.maxnodes = hardmax;
    proof {
        kb.lemma_cache_same(&lf.kern);
    }
    let ok = refute_all(&mut lf.kern, &insts);
    if !ok {
        return false;
    }
    proof {
        let ts = lf0.kern.tg.ts@;
        let ival = lf0.ival@;
        assert(lfs.hard@ == lf.hard@);
        assert forall|f: Seq<int>| #[trigger] b.md.feasible(f) && canonical(&b.md, f) implies !has_completion(ts, inst_of(ival, f)) by {
            assert(lfs.done(f));
            if has_completion(ts, inst_of(ival, f)) {
                assert(lfs.hset@.contains(f));
                assert(hard_has(lfs.hard@, f));
                let i = choose|i: int| 0 <= i < lfs.hard@.len() && as_ints(#[trigger] lfs.hard@[i]@) == f;
                assert(insts[i]@ == inst_of(ival, f));
            }
        }
    }
    true
}

/// The theorem of an IP at run time, on one thread: `ip_canon_run` with the group checked (gc).  true: no solution
/// over the labels has an instance with a completion on the kernel's target (`theorem_ip`).
pub fn ip_theorem_run(
    ip: &IpFile,
    b: &IpBuilt,
    lf: &mut IpLeaf,
    gc: &GroupCheck,
    elab: &Vec<u16>,
    vecs: &Vec<u32>,
    split: usize,
    hardmax: u64,
) -> (ok: bool)
    requires
        build_ok(ip, b),
        old(lf).inv(&b.md),
        old(lf).complete,
        old(lf).split == 0,
        gc.good(ip, b, old(lf).kern.tg.ts@, old(lf).ival@),
        elab.len() == b.md.nx,
    ensures
        final(lf).kern.tg == old(lf).kern.tg,
        final(lf).ival@ == old(lf).ival@,
        ok ==> forall|c: Seq<int>| #[trigger] ip.lfeasible(c) ==> !has_completion(
            old(lf).kern.tg.ts@,
            inst_of(old(lf).ival@, eseq(&b.md, &b.lay, c)),
        ),
{
    let ghost ts = lf.kern.tg.ts@;
    let ghost ival = lf.ival@;
    proof {
        reveal(IpLeaf::inv);
    }
    if !gc.all() {
        return false;
    }
    let ok = ip_canon_run(ip, b, lf, elab, vecs, split, hardmax);
    proof {
        if ok {
            assert forall|g: int| 0 <= g < b.md.ng implies #[trigger] g_good(ip, b, ts, ival, g) by {
                assert(gc.ok[g]);
            }
            assert forall|c: Seq<int>| #[trigger] ip.lfeasible(c) implies !has_completion(ts, inst_of(ival, eseq(&b.md, &b.lay, c))) by {
                theorem_ip(ip, b, ts, ival, c);
            }
        }
    }
    ok
}

// ---------------------------------------------------------------- premise 2 of top.rs for the IPs of parts 2 to 4

/// i is the instance of a solution over the labels of the IP (ip, b), on the target ts with the values ival of the
/// elements.
pub open spec fn ip_inst(ip: &IpFile, b: &IpBuilt, ts: Seq<u16>, ival: Seq<u16>, i: (Seq<u16>, Seq<u16>)) -> bool {
    &&& i.0 == ts
    &&& exists|c: Seq<int>| #[trigger] ip.lfeasible(c) && i.1 == inst_of(ival, eseq(&b.md, &b.lay, c))
}

/// Premise 2 of top.rs for a set of instances of one IP: when the theorem of the IP holds (ip_theorem_run returned
/// true), no instance of the set has a completion.
pub proof fn lemma_ip_refuted(insts: Set<(Seq<u16>, Seq<u16>)>, ip: &IpFile, b: &IpBuilt, ts: Seq<u16>, ival: Seq<u16>)
    requires
        forall|i: (Seq<u16>, Seq<u16>)| #[trigger] insts.contains(i) ==> ip_inst(ip, b, ts, ival, i),
        forall|c: Seq<int>| #[trigger] ip.lfeasible(c) ==> !has_completion(ts, inst_of(ival, eseq(&b.md, &b.lay, c))),
    ensures
        crate::top::refuted(insts),
{
    assert forall|i: (Seq<u16>, Seq<u16>)| #[trigger] insts.contains(i) implies !has_completion(i.0, i.1) by {
        let c = choose|c: Seq<int>| #[trigger] ip.lfeasible(c) && i.1 == inst_of(ival, eseq(&b.md, &b.lay, c));
    }
}

/// Premise 2 holds for a union when it holds for each part: a part made of the instances of several IPs.
pub proof fn lemma_refuted_union(s1: Set<(Seq<u16>, Seq<u16>)>, s2: Set<(Seq<u16>, Seq<u16>)>)
    requires
        crate::top::refuted(s1),
        crate::top::refuted(s2),
    ensures
        crate::top::refuted(s1.union(s2)),
{
    assert forall|i: (Seq<u16>, Seq<u16>)| #[trigger] s1.union(s2).contains(i) implies !has_completion(i.0, i.1) by {
        if s1.contains(i) {
        } else {
            assert(s2.contains(i));
        }
    }
}

} // verus!
