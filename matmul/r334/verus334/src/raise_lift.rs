//! The raise of a point in lift mode (stage S9c of PLAN_334.md): the search of the IP of the point v at the size R
//! proves `no_lift(ts, v, R)`, the fact that the finer last step needs for v3.
//!
//! In lift mode a leaf is refuted when no completion of its instance on the quotient has a small lift in the full
//! target (lift.rs), with the vector of the label of each element as the representative of its first factor.  The
//! group of the IP must keep that.  So each group element has a witness as a symmetry of <3,3,4> itself (k = 9) that
//! fixes v and maps the representative of each element into the coset of the representative of its image
//! (`g_lift_with`).  Such a symmetry maps a small lift to a small lift (`lemma_lift_transport`), and the image of the
//! instance is the instance of the image solution after a permutation of its terms (`lemma_lift_perm`) and a change
//! of representatives inside the cosets (`lemma_lift_rep`).
//!
//! - `theorem_ip_lift`: the descent of `theorem_ip_sel` (ip_sem.rs) with small lifts in the place of completions:
//!   when every canonical solution has no small lift, no solution has one.
//! - `theorem_raise_lift`: with the bounds of the spaces of the rows, no R terms modulo v with first factors outside
//!   {0, v} and nonzero pairs have a small lift.  The steps are those of `theorem_raise` (raise.rs): the terms modulo
//!   v give a solution of the IP by the labels of their first factors, the solution has an instance with a small lift
//!   (the terms in the order of the elements, the representatives of the labels), and the descent says it has none.
//!   The rule for equal first factors is off in lift mode, so the bound of v itself is not needed.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::quot::*;
use crate::quo::*;
use crate::qmap::*;
use crate::ip_bits::*;
use crate::ip_spec::*;
use crate::ip_canon::*;
use crate::ip_build::*;
use crate::ip_inst::*;
use crate::ip_orbit::*;
use crate::ip_sem::*;
use crate::ip_sym::*;
use crate::lift::*;
use crate::raise::*;
use crate::ip_sym::check_sym;
use crate::quo::qval_exec;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, tx};
#[cfg(verus_keep_ghost)]
use crate::top::{is_mm334, completion_of, has_completion, lemma_mm334_unique};

verus! {

// ---------------------------------------------------------------- the statements

/// **No small lift with l terms** at the point v: no l terms modulo v, with first factors outside {0, v} and nonzero
/// 12-bit pairs, have a small lift (lift.rs: a lift of the first factors and one more term v (x) x (x) y give the
/// target exactly).
pub open spec fn no_lift(ts: Seq<u16>, v: u16, l: int) -> bool {
    forall|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>|
        avoid(seq![v], a, l) && nz_pairs(b, c, l) ==> !#[trigger] small_lift(ts, v, a, b, c, l)
}

/// The first factors reps of r terms have a small lift with nonzero 12-bit pairs.
pub open spec fn has_lift(ts: Seq<u16>, v: u16, reps: Seq<u16>, r: int) -> bool {
    exists|b: Seq<u16>, c: Seq<u16>| #[trigger] small_lift(ts, v, reps, b, c, r) && b.len() == r && c.len() == r && nz_pairs(b, c, r)
}

/// p and q lie in one coset of the point v.
pub open spec fn same_coset(p: u16, q: u16, v: u16) -> bool {
    p == q || p == q ^ v
}

/// What the descent needs of the group element g of the model in lift mode: g is the lift of the permutation p of
/// the file (inverse pinv), and (prow, bs, cs, sw) is a symmetry of the full target with k = 9 that fixes v and maps
/// the representative rvec[x] of each element x into the coset of the representative of its image.
pub open spec fn g_lift_with(
    ip: &IpFile,
    b: &IpBuilt,
    full: Seq<u16>,
    v: u16,
    rvec: Seq<u16>,
    g: int,
    p: int,
    pinv: Seq<u16>,
    prow: Seq<u16>,
    bs: Seq<u16>,
    cs: Seq<u16>,
    sw: bool,
) -> bool {
    &&& lift_eq(ip, &b.lay, b.md.nx as int, b.md.gperm@, g, p)
    &&& pinv_ok(ip.nl as int, ip.perms[p]@, pinv)
    &&& sym_wit(full, 9, prow, bs, cs, sw)
    &&& qval(prow, 9, v) == v
    &&& forall|x: int| 0 <= x < b.md.nx ==> #[trigger] same_coset(qval(prow, 9, rvec[x]), rvec[b.md.gimg(g, x)], v)
}

pub open spec fn g_lift(ip: &IpFile, b: &IpBuilt, full: Seq<u16>, v: u16, rvec: Seq<u16>, g: int) -> bool {
    exists|p: int, pinv: Seq<u16>, prow: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>, sw: bool| #[trigger]
        g_lift_with(ip, b, full, v, rvec, g, p, pinv, prow, bs, cs, sw)
}

/// **The semantic premise in lift mode**: a count vector with the shape of a solution whose instance has a small
/// lift is a solution.
pub open spec fn sem_lift(ip: &IpFile, b: &IpBuilt, full: Seq<u16>, v: u16, rvec: Seq<u16>) -> bool {
    forall|c: Seq<int>| #[trigger]
        lpre(ip, &b.lay, Seq::<usize>::empty(), c) && has_lift(full, v, inst_of(rvec, eseq(&b.md, &b.lay, c)), ip.r as int)
            ==> ip.lfeasible(c)
}

// ---------------------------------------------------------------- the descent

/// **The theorem of an IP in lift mode.**  When every group element of the model has a witness in lift mode, the
/// rows are semantic for small lifts, and no feasible canonical sequence of elements has a small lift, no solution c
/// over the labels has one.
pub proof fn theorem_ip_lift(ip: &IpFile, b: &IpBuilt, full: Seq<u16>, v: u16, rvec: Seq<u16>, c: Seq<int>)
    requires
        build_ok(ip, b),
        ip.r <= 32,
        rvec.len() == b.md.nx,
        forall|g: int| 0 <= g < b.md.ng ==> #[trigger] g_lift(ip, b, full, v, rvec, g),
        forall|f: Seq<int>| #[trigger] b.md.feasible(f) && canonical(&b.md, f) ==> !has_lift(full, v, inst_of(rvec, f), ip.r as int),
        sem_lift(ip, b, full, v, rvec),
        ip.lfeasible(c),
    ensures
        !has_lift(full, v, inst_of(rvec, eseq(&b.md, &b.lay, c)), ip.r as int),
    decreases hval(|x: int| true, b.md.nx as int) - hval(|x: int| mem(eseq(&b.md, &b.lay, c), x), b.md.nx as int),
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx as int;
    let r = md.r as int;
    let s = eseq(md, lay, c);
    theorem_lfeasible(ip, b, c);
    assert(md.feasible(s));
    if has_lift(full, v, inst_of(rvec, s), r) && !canonical(md, s) {
        let g = choose|g: int| 0 <= g < md.ng && #[trigger] img_smaller(md, g, s);
        assert(g_lift(ip, b, full, v, rvec, g));
        let (p, pinv, prow, bs, cs, sw) = choose|p: int, pinv: Seq<u16>, prow: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>, sw: bool| #[trigger]
            g_lift_with(ip, b, full, v, rvec, g, p, pinv, prow, bs, cs, sw);
        let sel = Seq::<usize>::empty();
        let wit = Seq::<usize>::empty();
        assert(rows_kept_sel(ip, ip.perms[p]@, pinv, sel, wit));
        let c2 = lact(pinv, c);
        lemma_lpre_act(ip, b, p, pinv, sel, wit, c);
        let s2 = eseq(md, lay, c2);
        lemma_eseq_shape(ip, b, c2);
        assert(md.elems_ok(s2) && s2.len() == r);
        assert forall|x: int| #[trigger] mem(s2, x) <==> imem(md, g, s, x) by {
            lemma_image_eseq(ip, b, g, p, pinv, c, x);
        }
        // the image of the small lift under the symmetry
        let reps = inst_of(rvec, s);
        let (bb, cc) = choose|bb: Seq<u16>, cc: Seq<u16>| #[trigger] small_lift(full, v, reps, bb, cc, r) && bb.len() == r && cc.len()
            == r && nz_pairs(bb, cc, r);
        let o = lemma_lift_transport(full, v, reps, bb, cc, r, prow, bs, cs, sw);
        let preps = qseq(prow, 9, reps);
        // the terms in the order of the elements of the image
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
        lemma_lift_perm(full, v, preps, o.0, o.1, r, sig, sigi);
        let pa = Seq::new(r as nat, |u: int| preps[sig(u)]);
        let pb = Seq::new(r as nat, |u: int| o.0[sig(u)]);
        let pc = Seq::new(r as nat, |u: int| o.1[sig(u)]);
        // the representatives of the image solution lie in the cosets of the images
        let reps2 = inst_of(rvec, s2);
        assert forall|u: int| 0 <= u < r implies #[trigger] reps2[u] == pa[u] || reps2[u] == pa[u] ^ v by {
            let t = sig(u);
            assert(0 <= s[t] < nx);
            assert(same_coset(qval(prow, 9, rvec[s[t]]), rvec[md.gimg(g, s[t])], v));
            assert(pa[u] == preps[t]);
            assert(preps[t] == qval(prow, 9, reps[t]));
            assert(reps[t] == rvec[s[t]]);
            assert(reps2[u] == rvec[s2[u]]);
            let p0 = pa[u];
            let q0 = reps2[u];
            assert(p0 == q0 || p0 == q0 ^ v);
            assert((q0 ^ v) ^ v == q0) by (bit_vector);
        }
        lemma_lift_rep(full, v, pa, reps2, pb, pc, r);
        assert forall|u: int| 0 <= u < r implies 1 <= #[trigger] pb[u] < 4096 && 1 <= pc[u] < 4096 by {
            let t = sig(u);
            assert(1 <= o.0[t] < 4096 && 1 <= o.1[t] < 4096);
        }
        assert(small_lift(full, v, reps2, pb, pc, r) && pb.len() == r && pc.len() == r && nz_pairs(pb, pc, r));
        assert(has_lift(full, v, inst_of(rvec, eseq(&b.md, &b.lay, c2)), ip.r as int));
        // so the image is a solution: the semantic premise
        assert(lpre(ip, &b.lay, sel, c2));
        assert(ip.lfeasible(c2));
        // the measure grows
        let cc0 = choose|cc0: int| #[trigger] imem(md, g, s, cc0) && !mem(s, cc0) && agree_below(md, g, s, cc0);
        assert(0 <= cc0 < nx) by {
            let t = choose|t: int| 0 <= t < s.len() && #[trigger] md.gimg(g, s[t]) == cc0;
            assert(0 <= s[t] < nx);
        }
        let pim = |x: int| imem(md, g, s, x);
        let pm = |x: int| mem(s, x);
        let pm2 = |x: int| mem(s2, x);
        assert forall|x: int| 0 <= x < cc0 implies #[trigger] pim(x) == pm(x) by {
            assert(imem(md, g, s, x) <==> mem(s, x));
        }
        lemma_hval_gt(pim, pm, cc0, nx);
        assert forall|x: int| 0 <= x < nx implies #[trigger] pm2(x) == pim(x) by {}
        lemma_hval_agree(pm2, pim, nx);
        lemma_hval_bound(pm2, nx);
        theorem_ip_lift(ip, b, full, v, rvec, c2);
    }
}

// ---------------------------------------------------------------- the raise in lift mode

/// `ip_proved_lift` with its witnesses: the built model b, the map qm modulo E = {0, v}, the quotient target tq, the
/// value ival and the representative rvec of each element, and the full target.
pub open spec fn ip_lift_with(
    ip: &IpFile,
    vecs: Seq<u32>,
    e: Seq<u16>,
    b: IpBuilt,
    qm: QMap,
    tq: Seq<u16>,
    ival: Seq<u16>,
    rvec: Seq<u16>,
    full: Seq<u16>,
) -> bool {
    // the model and the layout of the elements are those of the IP; a point v
    &&& build_ok(ip, &b)
    &&& ip.r <= 31
    &&& e.len() == 1
    &&& e[0] != 0
    // the map modulo E, with its checks, and tq the quotient of <3,3,4> under it
    &&& qm.ok(e)
    &&& is_mm334(full)
    &&& is_quot(full, qm.fx@, qm.k as int, tq)
    // the representative of an element is the vector of its label, its value the image of that vector
    &&& ival.len() == b.md.nx
    &&& rvec.len() == b.md.nx
    &&& forall|x: int|
        0 <= x < b.md.nx ==> (#[trigger] b.lay.elab[x] as int) < vecs.len() && vecs[b.lay.elab[x] as int] < 512
    &&& forall|x: int| 0 <= x < b.md.nx ==> #[trigger] rvec[x] == vecs[b.lay.elab[x] as int] as u16
    &&& forall|x: int|
        0 <= x < b.md.nx ==> #[trigger] ival[x] == qval(qm.fx@, qm.k as int, vecs[b.lay.elab[x] as int] as u16) && ival[x] != 0
    // every group element has a witness in lift mode
    &&& forall|g: int| 0 <= g < b.md.ng ==> #[trigger] g_lift(ip, &b, full, e[0], rvec, g)
    // the instance of every canonical solution has no completion with a small lift
    &&& forall|f: Seq<int>| #[trigger]
        b.md.feasible(f) && canonical(&b.md, f) ==> !has_lift_completion(tq, inst_of(ival, f), full, e[0], inst_of(rvec, f))
}

/// **The theorem of the search of the IP of a point in lift mode, on its inputs.**  For the IP of the file, the
/// vectors vecs of its labels and the point e[0]: every group element is a symmetry of <3,3,4> that fixes the point
/// and maps the cosets of the labels as it maps the elements, and no instance of a canonical solution has a
/// completion with a small lift.
pub open spec fn ip_proved_lift(ip: &IpFile, vecs: Seq<u32>, e: Seq<u16>) -> bool {
    exists|b: IpBuilt, qm: QMap, tq: Seq<u16>, ival: Seq<u16>, rvec: Seq<u16>, full: Seq<u16>| #[trigger]
        ip_lift_with(ip, vecs, e, b, qm, tq, ival, rvec, full)
}

/// The nonzero combinations of one vector v: the list of a span of [v] holds v and only v.
pub proof fn lemma_point_list(e: Seq<u16>, elist: Seq<u16>)
    requires
        e.len() == 1,
        e[0] != 0,
        span_list(e, elist),
    ensures
        elist.contains(e[0]),
        holds_all(elist, seq![e[0]]),
        holds_all(seq![e[0]], elist),
        forall|m: u16| #[trigger] comb(e, m, 1) == 0u16 || comb(e, m, 1) == e[0],
{
    let v = e[0];
    assert forall|m: u16| #[trigger] comb(e, m, 1) == 0u16 || comb(e, m, 1) == e[0] by {
        assert(comb(e, m, 0) == 0u16);
        assert(comb(e, m, 1) == comb(e, m, 0) ^ (if bit(m, 0) { e[0] } else { 0u16 }));
        let w = e[0];
        assert(0u16 ^ w == w && 0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
    lemma_comb_single(e, 0, 1);
    assert((1u16 << 0u16) == 1u16) by (bit_vector);
    assert(comb(e, 1u16, 1) == v);
    assert(elist.contains(v));
    let sv = seq![v];
    assert forall|j: int| 0 <= j < sv.len() implies elist.contains(#[trigger] sv[j]) by {
        assert(sv[j] == v);
    }
    assert forall|j: int| 0 <= j < elist.len() implies sv.contains(#[trigger] elist[j]) by {
        assert(is_comb(e, elist[j]));
        let m = choose|m: u16| elist[j] == #[trigger] comb(e, m, e.len() as int);
        assert(comb(e, m, 1) == 0u16 || comb(e, m, 1) == v);
        assert(elist[j] == v);
        assert(sv[0] == v);
    }
}

/// **The raise in lift mode**: with the theorem of the search of the IP of the point v in lift mode, the structure of
/// its inputs and the bounds of the spaces of its rows, no R terms modulo v have a small lift.
pub proof fn theorem_raise_lift(ts: Seq<u16>, ip: &IpFile, vecs: Seq<u32>, e: Seq<u16>, elist: Seq<u16>)
    requires
        is_mm334(ts),
        ip_proved_lift(ip, vecs, e),
        span_list(e, elist),
        labels_cover(e, elist, vecs, ip.nl as int),
        forall|i: int|
            0 <= i < ip.rows.len() ==> lb_ok(ts, #[trigger] row_space(ip, e, vecs, elist, i), ip.r as int - ip.caps[i] as int),
    ensures
        no_lift(ts, e[0], ip.r as int),
{
    let n = e.len() as int;
    let nl = ip.nl as int;
    let rr = ip.r as int;
    let (b, qm, tq, ival, rvec, full) = choose|b: IpBuilt, qm: QMap, tq: Seq<u16>, ival: Seq<u16>, rvec: Seq<u16>, full: Seq<u16>| #[trigger]
        ip_lift_with(ip, vecs, e, b, qm, tq, ival, rvec, full);
    assert(ip_lift_with(ip, vecs, e, b, qm, tq, ival, rvec, full));
    lemma_mm334_unique(ts, full);
    let v = e[0];
    let fx = qm.fx@;
    let k = qm.k as int;
    let s = qm.elist@;
    let md = &b.md;
    let lay = &b.lay;
    lemma_span_same(e, elist, s);
    lemma_point_list(e, elist);
    // the functionals kill E, and the map sends v to zero
    assert forall|i: int| 0 <= i < k implies kills_all(elist, #[trigger] fx[i]) by {
        assert forall|j: int| 0 <= j < elist.len() implies !dot(#[trigger] elist[j], fx[i]) by {
            assert(s.contains(elist[j]));
            let j2 = choose|j2: int| 0 <= j2 < s.len() && s[j2] == elist[j];
            assert(kills(fx, k, s[j2]));
        }
    }
    lemma_basis_killed(e, s, fx, k);
    assert(kills(fx, k, e[0]));
    assert forall|i: int| 0 <= i < k implies !dot(v, #[trigger] fx[i]) by {
        assert(kills(fx, k, e[0]));
    }
    // a small lift of an instance gives a completion of it on the quotient
    assert forall|f: Seq<int>, bb: Seq<u16>, cc: Seq<u16>|
        md.elems_ok(f) && f.len() == rr && bb.len() == rr && cc.len() == rr && nz_pairs(bb, cc, rr) && #[trigger] small_lift(
            full,
            v,
            inst_of(rvec, f),
            bb,
            cc,
            rr,
        ) implies completion_of(tq, inst_of(ival, f), bb, cc) by {
        lemma_lift_quot(full, v, inst_of(rvec, f), bb, cc, rr, fx, k, tq);
        assert forall|u: int| 0 <= u < rr implies #[trigger] qseq(fx, k, inst_of(rvec, f))[u] == inst_of(ival, f)[u] by {
            assert(0 <= f[u] < md.nx);
            assert(rvec[f[u]] == vecs[lay.elab[f[u]] as int] as u16);
        }
        assert(qseq(fx, k, inst_of(rvec, f)) =~= inst_of(ival, f));
    }
    // 1. the rows are semantic for small lifts
    lemma_sem_rows(ts, ip, &b, vecs, e, elist, &qm, tq, ival);
    assert forall|c: Seq<int>| #[trigger]
        lpre(ip, &b.lay, Seq::<usize>::empty(), c) && has_lift(full, v, inst_of(rvec, eseq(&b.md, &b.lay, c)), rr) implies ip.lfeasible(c) by {
        let es = eseq(md, lay, c);
        lemma_eseq_shape(ip, &b, c);
        let (bb, cc) = choose|bb: Seq<u16>, cc: Seq<u16>| #[trigger] small_lift(full, v, inst_of(rvec, es), bb, cc, rr) && bb.len() == rr
            && cc.len() == rr && nz_pairs(bb, cc, rr);
        assert(completion_of(tq, inst_of(ival, es), bb, cc));
        assert(has_completion(tq, inst_of(ival, es)));
    }
    assert(sem_lift(ip, &b, full, v, rvec));
    // 2. the leaves: no small lift
    assert forall|f: Seq<int>| #[trigger] b.md.feasible(f) && canonical(&b.md, f) implies !has_lift(full, v, inst_of(rvec, f), rr) by {
        assert(!has_lift_completion(tq, inst_of(ival, f), full, v, inst_of(rvec, f)));
        if has_lift(full, v, inst_of(rvec, f), rr) {
            let (bb, cc) = choose|bb: Seq<u16>, cc: Seq<u16>| #[trigger] small_lift(full, v, inst_of(rvec, f), bb, cc, rr) && bb.len() == rr
                && cc.len() == rr && nz_pairs(bb, cc, rr);
            assert(completion_of(tq, inst_of(ival, f), bb, cc));
            assert(inst_of(ival, f).len() == rr);
            assert(completion_of(tq, inst_of(ival, f), bb, cc) && small_lift(full, v, inst_of(rvec, f), bb, cc, inst_of(ival, f).len() as int));
        }
    }
    // 3. every R terms modulo v with a small lift give a solution of the IP whose instance has a small lift
    assert forall|a: Seq<u16>, bb: Seq<u16>, cc: Seq<u16>| avoid(seq![v], a, rr) && nz_pairs(bb, cc, rr) implies !#[trigger] small_lift(
        ts,
        v,
        a,
        bb,
        cc,
        rr,
    ) by {
        if small_lift(ts, v, a, bb, cc, rr) {
            let (a20, x0, y0) = choose|a20: Seq<u16>, x0: u16, y0: u16| #[trigger] lift_dec(ts, v, a, a20, bb, cc, rr, x0, y0);
            assert(rr <= a.len() && rr <= bb.len() && rr <= cc.len());
            let a2 = a.subrange(0, rr);
            let b2 = bb.subrange(0, rr);
            let c2 = cc.subrange(0, rr);
            lemma_lift_agree(ts, v, a, bb, cc, b2, c2, rr);
            lemma_lift_rep(ts, v, a, a2, b2, c2, rr);
            assert(small_lift(ts, v, a2, b2, c2, rr));
            lemma_lift_decmod(ts, v, elist, a2, b2, c2, rr);
            assert forall|t: int| 0 <= t < rr implies 1 <= #[trigger] a2[t] < 512 && !seq![v].contains(a2[t]) by {
                assert(a2[t] == a[t]);
            }
            lemma_avoid_holds(seq![v], elist, a2, rr);
            assert forall|t: int| 0 <= t < rr implies 1 <= #[trigger] b2[t] < 4096 && 1 <= c2[t] < 4096 by {
                assert(b2[t] == bb[t] && c2[t] == cc[t]);
            }
            // the labels of the terms
            let lab = |t: int| labof(e, vecs, nl, a2[t]);
            assert forall|t: int| 0 <= t < rr implies 0 <= #[trigger] lab(t) < nl && in_coset(e, vecs, lab(t), a2[t]) by {
                assert(1 <= a2[t] < 512 && !elist.contains(a2[t]));
                assert(exists|l: int, m: u16| 0 <= l < nl && a2[t] == #[trigger] cosv(e, vecs, l, m));
                let (l1, m1) = choose|l: int, m: u16| 0 <= l < nl && a2[t] == #[trigger] cosv(e, vecs, l, m);
                assert(in_coset(e, vecs, l1, a2[t]));
                assert(exists|l: int| 0 <= l < nl && #[trigger] in_coset(e, vecs, l, a2[t]));
                let l0 = labof(e, vecs, nl, a2[t]);
                assert(0 <= l0 < nl && in_coset(e, vecs, l0, a2[t]));
            }
            // the counts of the labels form a solution
            let cnt = Seq::new(nl as nat, |l: int| lcount(lab, rr, l) as int);
            assert forall|l: int| 0 <= l < nl implies #[trigger] cnt[l] == lcount(lab, rr, l) as int by {
            }
            assert forall|i: int| 0 <= i < ip.rows.len() implies lsum(cnt, #[trigger] ip.rlab(i)) <= ip.caps[i] by {
                let u = row_space(ip, e, vecs, elist, i);
                let ls = ip.rlab(i);
                assert(ip.row_ok(i));
                assert forall|t2: int| 0 <= t2 < ls.len() implies 0 <= #[trigger] ls[t2] < nl by {
                    assert(ls[t2] == ip.rows[i][t2] as int);
                }
                lemma_lsum_count(cnt, lab, rr, ls, nl);
                let f = |t: int| lin(ls, lab(t));
                lemma_lincount_is(lab, rr, ls, f);
                let g = |t: int| u.contains(a2[t]);
                assert forall|t: int| 0 <= t < rr && #[trigger] f(t) implies g(t) by {
                    let m = choose|m: u16| a2[t] == #[trigger] cosv(e, vecs, lab(t), m);
                    let t2 = choose|t2: int| 0 <= t2 < ls.len() && #[trigger] ls[t2] == lab(t);
                    assert(ip.rows[i][t2] as int == lab(t));
                    lemma_row_space_has(ip, e, vecs, elist, i, t2, m);
                }
                lemma_ccount_le(f, g, rr);
                lemma_row_space_holds(ip, e, vecs, elist, i);
                assert forall|t: int| 0 <= t < rr implies 1 <= #[trigger] a2[t] < 512 by {
                }
                lemma_cap(ts, elist, u, a2, b2, c2, rr, rr - ip.caps[i] as int);
            }
            // the sum of the counts is rr
            let all = upto(nl);
            assert(nodup(all));
            assert forall|t2: int| 0 <= t2 < all.len() implies 0 <= #[trigger] all[t2] < nl by {
            }
            lemma_lsum_count(cnt, lab, rr, all, nl);
            let f = |t: int| lin(all, lab(t));
            lemma_lincount_is(lab, rr, all, f);
            assert forall|t: int| 0 <= t < rr implies #[trigger] f(t) by {
                assert(all[lab(t)] == lab(t));
            }
            lemma_ccount_true(f, rr);
            assert(ip.lfeasible(cnt));
            // the instance of that solution has a small lift: the terms in the order of its elements
            let (sg, sgi) = lemma_inst_sigma(ip, &b, lab, rr, cnt);
            let es = eseq(md, lay, cnt);
            lemma_lift_perm(ts, v, a2, b2, c2, rr, sg, sgi);
            let pa = Seq::new(rr as nat, |u: int| a2[sg(u)]);
            let pb = Seq::new(rr as nat, |u: int| b2[sg(u)]);
            let pc = Seq::new(rr as nat, |u: int| c2[sg(u)]);
            let reps = inst_of(rvec, es);
            assert(md.elems_ok(es));
            assert forall|u: int| 0 <= u < rr implies #[trigger] reps[u] == pa[u] || reps[u] == pa[u] ^ v by {
                let t = sg(u);
                let x = es[u];
                assert(0 <= x < md.nx);
                assert(lab(t) == lay.lab(x));
                assert(reps[u] == rvec[x]);
                assert(rvec[x] == vecs[lay.elab[x] as int] as u16);
                let m = choose|m: u16| a2[t] == #[trigger] cosv(e, vecs, lab(t), m);
                assert(comb(e, m, 1) == 0u16 || comb(e, m, 1) == v);
                let w = vecs[lab(t)] as u16;
                let cm = comb(e, m, 1);
                assert(a2[t] == w ^ cm);
                assert(pa[u] == a2[t]);
                assert(w ^ 0u16 == w && (w ^ v) ^ v == w) by (bit_vector);
            }
            lemma_lift_rep(ts, v, pa, reps, pb, pc, rr);
            assert forall|u: int| 0 <= u < rr implies 1 <= #[trigger] pb[u] < 4096 && 1 <= pc[u] < 4096 by {
                let t = sg(u);
                assert(1 <= b2[t] < 4096 && 1 <= c2[t] < 4096);
            }
            assert(small_lift(full, v, reps, pb, pc, rr) && pb.len() == rr && pc.len() == rr && nz_pairs(pb, pc, rr));
            assert(has_lift(full, v, inst_of(rvec, es), rr));
            // 4. the descent: it has none
            theorem_ip_lift(ip, &b, full, v, rvec, cnt);
            assert(false);
        }
    }
}

// ---------------------------------------------------------------- the checks at run time

/// The representative of every element: the vector of its label.  None when a label has no 9-bit vector.
pub fn element_reps(b: &IpBuilt, vecs: &Vec<u32>) -> (res: Option<Vec<u16>>)
    requires
        b.lay.elab.len() == b.md.nx,
    ensures
        res matches Some(rvec) ==> {
            &&& rvec.len() == b.md.nx
            &&& forall|x: int|
                0 <= x < b.md.nx ==> (#[trigger] b.lay.elab[x] as int) < vecs.len() && vecs[b.lay.elab[x] as int] < 512 && rvec[x]
                    == vecs[b.lay.elab[x] as int] as u16
        },
{
    let nx = b.md.nx;
    let mut rvec: Vec<u16> = Vec::new();
    let mut x: usize = 0;
    while x < nx
        invariant
            nx == b.md.nx,
            b.lay.elab.len() == nx,
            x <= nx,
            rvec.len() == x,
            forall|x2: int|
                0 <= x2 < x ==> (#[trigger] b.lay.elab[x2] as int) < vecs.len() && vecs[b.lay.elab[x2] as int] < 512 && rvec[x2]
                    == vecs[b.lay.elab[x2] as int] as u16,
        decreases nx - x,
    {
        let l = b.lay.elab[x] as usize;
        if l >= vecs.len() || vecs[l] >= 512 {
            return None;
        }
        rvec.push(vecs[l] as u16);
        x = x + 1;
    }
    Some(rvec)
}

/// The group elements of the model checked in lift mode.
pub struct GroupCheckLift {
    pub ok: Vec<bool>,
}

impl GroupCheckLift {
    pub open spec fn good(&self, ip: &IpFile, b: &IpBuilt, full: Seq<u16>, v: u16, rvec: Seq<u16>) -> bool {
        &&& self.ok.len() == b.md.ng
        &&& forall|g: int| 0 <= g < self.ok.len() && #[trigger] self.ok[g] ==> g_lift(ip, b, full, v, rvec, g)
    }

    pub fn new(ng: usize) -> (gc: GroupCheckLift)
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
        GroupCheckLift { ok }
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

    /// Check group element g of the model in lift mode: the permutation p of the file with the inverse pinv, and the
    /// symmetry (prow, bs, cs, sw) of the full target with k = 9 that fixes v and maps the representative of each
    /// element into the coset of the representative of its image.
    pub fn check(
        &mut self,
        ip: &IpFile,
        b: &IpBuilt,
        full: &Vec<u16>,
        v: u16,
        rvec: &Vec<u16>,
        g: usize,
        p: usize,
        pinv: &Vec<u16>,
        prow: &Vec<u16>,
        bs: &Vec<u16>,
        cs: &Vec<u16>,
        sw: bool,
    ) -> (ok: bool)
        requires
            build_ok(ip, b),
            old(self).good(ip, b, full@, v, rvec@),
            full.len() == 108,
            rvec.len() == b.md.nx,
        ensures
            final(self).good(ip, b, full@, v, rvec@),
            ok ==> g < b.md.ng && final(self).ok[g as int],
    {
        if g >= b.md.ng || p >= ip.perms.len() || prow.len() != 9 {
            return false;
        }
        if !check_lift(ip, b, g, p) {
            return false;
        }
        if !check_pinv(&ip.perms[p], pinv, ip.nl) {
            return false;
        }
        if !check_sym(full, 9, prow, bs, cs, sw) {
            return false;
        }
        if qval_exec(prow, 9, v) != v {
            return false;
        }
        let img = image_of(b, g);
        let nx = b.md.nx;
        let mut x: usize = 0;
        while x < nx
            invariant
                build_ok(ip, b),
                self.good(ip, b, full@, v, rvec@),
                nx == b.md.nx,
                rvec.len() == nx,
                img.len() == nx,
                prow.len() == 9,
                forall|x2: int| 0 <= x2 < nx ==> #[trigger] img[x2] as int == b.md.gimg(g as int, x2),
                x <= nx,
                forall|x2: int|
                    0 <= x2 < x ==> #[trigger] same_coset(qval(prow@, 9, rvec@[x2]), rvec@[b.md.gimg(g as int, x2)], v),
            decreases nx - x,
        {
            let y = img[x] as usize;
            if y >= nx {
                return false;
            }
            let q = qval_exec(prow, 9, rvec[x]);
            let w = rvec[y];
            if q != w && q != (w ^ v) {
                return false;
            }
            proof {
                assert(y as int == b.md.gimg(g as int, x as int));
                assert(same_coset(qval(prow@, 9, rvec@[x as int]), rvec@[b.md.gimg(g as int, x as int)], v));
            }
            x = x + 1;
        }
        proof {
            assert(g_lift_with(ip, b, full@, v, rvec@, g as int, p as int, pinv@, prow@, bs@, cs@, sw));
        }
        let ghost o = self.ok@;
        self.ok.set(g, true);
        proof {
            assert forall|g2: int| 0 <= g2 < self.ok.len() && #[trigger] self.ok[g2] implies g_lift(ip, b, full@, v, rvec@, g2) by {
                if g2 != g as int {
                    assert(self.ok[g2] == o[g2]);
                } else {
                    assert(g_lift_with(ip, b, full@, v, rvec@, g as int, p as int, pinv@, prow@, bs@, cs@, sw));
                }
            }
        }
        true
    }
}

} // verus!
