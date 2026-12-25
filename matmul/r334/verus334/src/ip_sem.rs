//! The orbit argument with semantic rows (stage R5 of PLAN_reduction.md).
//!
//! `theorem_ip` of ip_orbit.rs needs, for each group element, a witness row for every row of the file: the
//! permutation maps the rows to rows.  The search at rank 22, as an IP of the zero subspace, has 3.78 million
//! capacity rows and 56,448 group elements.  That is too many witnesses.  But those rows hold for another reason:
//! the first factors of every decomposition respect them.  So this module proves the theorem with two kinds of
//! rows.
//! - The selected rows (`sel`, a list of row numbers) have witnesses, as before (`rows_kept_sel`).
//! - The other rows are semantic.  `sem_ok` says: a count vector with the shape of a solution that keeps the
//!   selected rows, and whose instance has a completion, keeps every row.
//!
//! The descent of `theorem_ip_sel` is that of `theorem_ip`.  The image of a solution keeps the selected rows by
//! the witnesses.  It has a completion by the symmetry of the target.  So it keeps the other rows by `sem_ok`.
//! `GroupCheckSel` records the group elements checked at run time with witnesses for the selected rows only.

use vstd::prelude::*;
use crate::ip_bits::*;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_build::*;
use crate::ip_inst::*;
use crate::ip_sym::*;
#[cfg(verus_keep_ghost)]
use crate::quo::{qval, qseq};
use crate::ip_orbit::*;
#[cfg(verus_keep_ghost)]
use crate::top::has_completion;

verus! {

// ---------------------------------------------------------------- the two kinds of rows

/// Row j of the file comes from row i: the preimages of the labels of row j are the labels of row i, whose
/// capacity is at most that of row j.  (`row_kept` of ip_orbit.rs, with the row i given.)
pub open spec fn row_from(ip: &IpFile, perm: Seq<u16>, pinv: Seq<u16>, j: int, i: int) -> bool {
    &&& 0 <= i < ip.rows.len()
    &&& forall|t: int| 0 <= t < ip.rlab(j).len() ==> lin(ip.rlab(i), pinv[#[trigger] ip.rlab(j)[t]] as int)
    &&& forall|t: int| 0 <= t < ip.rlab(i).len() ==> lin(ip.rlab(j), perm[#[trigger] ip.rlab(i)[t]] as int)
    &&& ip.caps[i] <= ip.caps[j]
}

/// Every selected row sel[t] comes from the row wit[t].
pub open spec fn rows_kept_sel(ip: &IpFile, perm: Seq<u16>, pinv: Seq<u16>, sel: Seq<usize>, wit: Seq<usize>) -> bool {
    &&& wit.len() == sel.len()
    &&& forall|t: int|
        0 <= t < sel.len() ==> (#[trigger] sel[t] as int) < ip.rows.len() && row_from(
            ip,
            perm,
            pinv,
            sel[t] as int,
            wit[t] as int,
        )
}

/// c has the shape of a solution over the labels (c[l] copies of label l, within the bound of the label, r in all)
/// and keeps the selected rows.
pub open spec fn lpre(ip: &IpFile, lay: &IpLayout, sel: Seq<usize>, c: Seq<int>) -> bool {
    &&& c.len() == ip.nl
    &&& forall|l: int| 0 <= l < ip.nl ==> 0 <= #[trigger] c[l] <= lay.ub[l] as int
    &&& lsum(c, upto(ip.nl as int)) == ip.r
    &&& forall|t: int| 0 <= t < sel.len() ==> lsum(c, ip.rlab(#[trigger] sel[t] as int)) <= ip.caps[sel[t] as int]
}

/// **The semantic premise**: a count vector with the shape of a solution that keeps the selected rows, and whose
/// instance has a completion on ts, is a solution: it keeps every row.
pub open spec fn sem_ok(ip: &IpFile, b: &IpBuilt, ts: Seq<u16>, ival: Seq<u16>, sel: Seq<usize>) -> bool {
    forall|c: Seq<int>| #[trigger]
        lpre(ip, &b.lay, sel, c) && has_completion(ts, inst_of(ival, eseq(&b.md, &b.lay, c))) ==> ip.lfeasible(c)
}

/// What the descent needs of the group element g of the model, with its witnesses: as `g_good_with` of
/// ip_orbit.rs, with row witnesses for the selected rows only.
pub open spec fn g_good_sel_with(
    ip: &IpFile,
    b: &IpBuilt,
    ts: Seq<u16>,
    ival: Seq<u16>,
    sel: Seq<usize>,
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
    &&& rows_kept_sel(ip, ip.perms[p]@, pinv, sel, wit)
    &&& sym_wit(ts, k, prow, bs, cs, sw)
    &&& forall|x: int| 0 <= x < b.md.nx ==> #[trigger] qval(prow, k, ival[x]) == ival[b.md.gimg(g, x)]
}

pub open spec fn g_good_sel(ip: &IpFile, b: &IpBuilt, ts: Seq<u16>, ival: Seq<u16>, sel: Seq<usize>, g: int) -> bool {
    exists|p: int, pinv: Seq<u16>, wit: Seq<usize>, k: int, prow: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>, sw: bool| #[trigger]
        g_good_sel_with(ip, b, ts, ival, sel, g, p, pinv, wit, k, prow, bs, cs, sw)
}

// ---------------------------------------------------------------- the action on a solution

/// The elements of a count vector within the bounds of the labels: r elements in increasing order.  (The first
/// half of `theorem_lfeasible` of ip_build.rs, which takes the bounds from the rows.)
pub proof fn lemma_eseq_shape(ip: &IpFile, b: &IpBuilt, c: Seq<int>)
    requires
        build_ok(ip, b),
        c.len() == ip.nl,
        forall|l: int| 0 <= l < ip.nl ==> 0 <= #[trigger] c[l] <= b.lay.ub[l] as int,
        lsum(c, upto(ip.nl as int)) == ip.r,
    ensures
        eseq(&b.md, &b.lay, c).len() == b.md.r,
        b.md.elems_ok(eseq(&b.md, &b.lay, c)),
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx as int;
    let nl = ip.nl as int;
    let q = lay.esel(c);
    let s = selq(q, nx);
    assert(s == eseq(md, lay, c));
    lemma_selq(q, nx);
    let all = upto(nl);
    assert forall|t: int| 0 <= t < all.len() implies 0 <= #[trigger] all[t] < nl by {}
    assert forall|t1: int, t2: int| 0 <= t1 < t2 < all.len() implies #[trigger] all[t1] != #[trigger] all[t2] by {}
    lemma_rowsum(lay, c, all, nl, nx);
    assert forall|e: int| 0 <= e < nx implies #[trigger] q(e) == rowq(lay, c, all, nx)(e) by {
        assert(lay.lab(e) < nl);
        assert(all[lay.lab(e)] == lay.lab(e));
    }
    lemma_ccount_agree(q, rowq(lay, c, all, nx), nx);
    assert(s.len() == md.r);
    assert(md.elems_ok(s));
}

/// A row that comes from row i has, in the permuted count vector, the sum of row i in c.
pub proof fn lemma_row_act(ip: &IpFile, perm: Seq<u16>, pinv: Seq<u16>, j: int, i: int, c: Seq<int>)
    requires
        0 <= j < ip.rows.len(),
        ip.row_ok(j),
        ip.row_ok(i),
        pinv_ok(ip.nl as int, perm, pinv),
        row_from(ip, perm, pinv, j, i),
        c.len() == ip.nl,
    ensures
        lsum(lact(pinv, c), ip.rlab(j)) == lsum(c, ip.rlab(i)),
{
    let nl = ip.nl as int;
    let rj = ip.rlab(j);
    let ri = ip.rlab(i);
    let pj = mapl(pinv, rj);
    assert forall|m1: int, m2: int| 0 <= m1 < nl && 0 <= m2 < nl && pinv[m1] == pinv[m2] implies m1 == m2 by {
        assert(perm[pinv[m1] as int] as int == m1 && perm[pinv[m2] as int] as int == m2);
    }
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

/// A permutation of the file with witnesses for the selected rows maps a solution to a count vector with the
/// shape of a solution that keeps the selected rows.
pub proof fn lemma_lpre_act(ip: &IpFile, b: &IpBuilt, p: int, pinv: Seq<u16>, sel: Seq<usize>, wit: Seq<usize>, c: Seq<int>)
    requires
        build_ok(ip, b),
        0 <= p < ip.perms.len(),
        pinv_ok(ip.nl as int, ip.perms[p]@, pinv),
        rows_kept_sel(ip, ip.perms[p]@, pinv, sel, wit),
        ip.lfeasible(c),
    ensures
        lpre(ip, &b.lay, sel, lact(pinv, c)),
{
    let nl = ip.nl as int;
    let lay = &b.lay;
    let perm = ip.perms[p]@;
    let c2 = lact(pinv, c);
    assert(lay.perm_ok(ip, p));
    // the bounds of the labels
    assert forall|m: int| 0 <= m < nl implies 0 <= #[trigger] c2[m] <= lay.ub[m] as int by {
        let l = pinv[m] as int;
        assert(0 <= l < nl && perm[l] as int == m);
        lemma_ub(ip, c, l, ip.rows.len() as int);
        assert(lay.ub[l] as int == ip.ubmin(l, ip.rows.len() as int));
        assert(lay.ub[ip.perms[p][l] as int] == lay.ub[l]);
    }
    // pinv is one to one
    assert forall|m1: int, m2: int| 0 <= m1 < nl && 0 <= m2 < nl && pinv[m1] == pinv[m2] implies m1 == m2 by {
        assert(perm[pinv[m1] as int] as int == m1 && perm[pinv[m2] as int] as int == m2);
    }
    // the total
    let all = upto(nl);
    let pall = mapl(pinv, all);
    assert forall|t: int| 0 <= t < all.len() implies 0 <= #[trigger] all[t] < c.len() by {}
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
    // the selected rows
    assert forall|t: int| 0 <= t < sel.len() implies lsum(c2, ip.rlab(#[trigger] sel[t] as int)) <= ip.caps[sel[t] as int] by {
        let j = sel[t] as int;
        let i = wit[t] as int;
        assert(row_from(ip, perm, pinv, j, i));
        assert(ip.row_ok(j) && ip.row_ok(i));
        lemma_row_act(ip, perm, pinv, j, i, c);
        assert(lsum(c, ip.rlab(i)) <= ip.caps[i]);
    }
}

// ---------------------------------------------------------------- the descent

/// **The theorem of an IP with semantic rows.**  When every group element of the model is good on the selected
/// rows, the other rows are semantic (`sem_ok`), and no feasible canonical sequence of elements has an instance with
/// a completion, no solution c over the labels has one.
pub proof fn theorem_ip_sel(ip: &IpFile, b: &IpBuilt, ts: Seq<u16>, ival: Seq<u16>, sel: Seq<usize>, c: Seq<int>)
    requires
        build_ok(ip, b),
        ip.r <= 32,
        ival.len() == b.md.nx,
        forall|g: int| 0 <= g < b.md.ng ==> #[trigger] g_good_sel(ip, b, ts, ival, sel, g),
        forall|f: Seq<int>| #[trigger] b.md.feasible(f) && canonical(&b.md, f) ==> !has_completion(ts, inst_of(ival, f)),
        sem_ok(ip, b, ts, ival, sel),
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
        assert(g_good_sel(ip, b, ts, ival, sel, g));
        let (p, pinv, wit, k, prow, bs, cs, sw) = choose|
            p: int,
            pinv: Seq<u16>,
            wit: Seq<usize>,
            k: int,
            prow: Seq<u16>,
            bs: Seq<u16>,
            cs: Seq<u16>,
            sw: bool,
        | #[trigger] g_good_sel_with(ip, b, ts, ival, sel, g, p, pinv, wit, k, prow, bs, cs, sw);
        let c2 = lact(pinv, c);
        lemma_lpre_act(ip, b, p, pinv, sel, wit, c);
        let s2 = eseq(md, lay, c2);
        lemma_eseq_shape(ip, b, c2);
        assert(md.elems_ok(s2) && s2.len() == r);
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
        // so the image keeps every row: the semantic premise
        assert(has_completion(ts, inst_of(ival, eseq(&b.md, &b.lay, c2))));
        assert(lpre(ip, &b.lay, sel, c2));
        assert(ip.lfeasible(c2));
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
        assert forall|x: int| 0 <= x < nx implies #[trigger] pm2(x) == pim(x) by {}
        lemma_hval_agree(pm2, pim, nx);
        lemma_hval_bound(pm2, nx);
        theorem_ip_sel(ip, b, ts, ival, sel, c2);
    }
}

// ---------------------------------------------------------------- the checks at run time

/// Do the selected rows sel[t] come from the rows wit[t], under the permutation perm with inverse pinv?
#[verifier::loop_isolation(false)]
fn check_rows_sel(ip: &IpFile, perm: &Vec<u16>, pinv: &Vec<u16>, sel: &Vec<usize>, wit: &Vec<usize>) -> (ok: bool)
    requires
        ip.rows.len() == ip.caps.len(),
        forall|i: int| 0 <= i < ip.rows.len() ==> #[trigger] ip.row_ok(i),
        ip.nl <= INB,
        pinv_ok(ip.nl as int, perm@, pinv@),
    ensures
        ok ==> rows_kept_sel(ip, perm@, pinv@, sel@, wit@),
{
    let nl = ip.nl;
    let nr = ip.rows.len();
    if wit.len() != sel.len() {
        return false;
    }
    for t0 in 0..sel.len()
        invariant
            nr == ip.rows.len(),
            wit.len() == sel.len(),
            forall|t: int|
                0 <= t < t0 ==> (#[trigger] sel[t] as int) < ip.rows.len() && row_from(
                    ip,
                    perm@,
                    pinv@,
                    sel[t] as int,
                    wit[t] as int,
                ),
    {
        let j = sel[t0];
        let i = wit[t0];
        if j >= nr || i >= nr {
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
            assert(row_from(ip, perm@, pinv@, j as int, i as int));
        }
    }
    true
}

/// The group elements of the model checked so far, with witnesses for the selected rows.
pub struct GroupCheckSel {
    pub ok: Vec<bool>,
}

impl GroupCheckSel {
    pub open spec fn good(&self, ip: &IpFile, b: &IpBuilt, ts: Seq<u16>, ival: Seq<u16>, sel: Seq<usize>) -> bool {
        &&& self.ok.len() == b.md.ng
        &&& forall|g: int| 0 <= g < self.ok.len() && #[trigger] self.ok[g] ==> g_good_sel(ip, b, ts, ival, sel, g)
    }

    pub fn new(ng: usize) -> (gc: GroupCheckSel)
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
        GroupCheckSel { ok }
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
    /// rows wit of the selected rows sel, and the symmetry (k, prow, bs, cs, sw) of the target with rows trows.
    pub fn check(
        &mut self,
        ip: &IpFile,
        b: &IpBuilt,
        trows: &Vec<u16>,
        ival: &Vec<u16>,
        sel: &Vec<usize>,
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
            old(self).good(ip, b, trows@, ival@, sel@),
            trows.len() == 108,
            ival.len() == b.md.nx,
        ensures
            final(self).good(ip, b, trows@, ival@, sel@),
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
        if !check_rows_sel(ip, &ip.perms[p], pinv, sel, wit) {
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
            assert(g_good_sel_with(ip, b, trows@, ival@, sel@, g as int, p as int, pinv@, wit@, k as int, prow@, bs@, cs@, sw));
        }
        let ghost o = self.ok@;
        self.ok.set(g, true);
        proof {
            assert forall|g2: int| 0 <= g2 < self.ok.len() && #[trigger] self.ok[g2] implies g_good_sel(ip, b, trows@, ival@, sel@, g2) by {
                if g2 != g as int {
                    assert(self.ok[g2] == o[g2]);
                } else {
                    assert(g_good_sel_with(ip, b, trows@, ival@, sel@, g as int, p as int, pinv@, wit@, k as int, prow@, bs@, cs@, sw));
                }
            }
        }
        true
    }
}

} // verus!
