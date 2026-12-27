//! The ladder (2026-12-25; from ladder.rs of the <3,3,3> crate): the bounds of the classes of Tomar's table, raised
//! one class at a time.
//!
//! The table has 710 classes of subspaces of the first factors under the symmetries of <3,3,4>.  `reps[c]` holds the
//! nonzero elements of the representative of class c, and `tab[c]` the bound of the table: the premise `premise`
//! (the premise T of the plan).  `lb[c]` is the bound proved so far.  Everything holds under the premise: `inv` says
//! that, when every class has the bound of the table, every class has the bound `lb`.
//!
//! A row of an IP is a subspace U.  With its class c and a symmetry of <3,3,4> whose map P on the first factors is
//! one to one and sends U onto the representative, a bound of the class is a bound of U (`lemma_lb_transport` of
//! quot.rs).  `bound_tabs` checks such a witness: the symmetry is checked once for a raise (`SymTab::new`:
//! `check_sym` of ip_sym.rs, and the table of P with its inverse), and `maps_onto` compares the sets.
//! `rows_bounded` does this for every row of an IP, whose space is E with the cosets of the labels of the row
//! (`row_mask`).
//!
//! `raise` proves the bound R + 1 of the class of E: the class has the bound R, the checks of the inputs
//! (`check_raise`), the rows, the theorem of the search of the IP (`ip_prove`), and `theorem_raise` (raise.rs).
//!
//! A class without an IP gets its bound from another class (`mono`): a symmetry maps its representative into the
//! representative of that class, and a bound of a subspace is a bound of every subspace inside it
//! (`lemma_lb_sub`).  The steps by the transposition are of this kind.

use vstd::prelude::*;
use std::sync::Arc;
use crate::linalg::*;
use crate::quot::*;
use crate::quo::*;
use crate::qmap::*;
use crate::raise::*;
use crate::ip_dfs::IpOracle;
use crate::ip_run::JobPlan;
use crate::ip_build::*;
use crate::ip_inst::*;
use crate::ip_entry::*;
use crate::ip_sym::*;
use crate::kstate::Opt;
use crate::ksym::Gl4;
use crate::top::mm334_rows;
use crate::raise_lift::*;
#[cfg(verus_keep_ghost)]
use crate::top::is_mm334;

verus! {

// ---------------------------------------------------------------- a symmetry and the table of its map P

/// A symmetry of the target, as `check_sym` takes it with k = 9: the nine functionals of P, the images of the unit
/// vectors under Q and R, and the swap.
pub struct SymW {
    pub prow: Vec<u16>,
    pub bs: Vec<u16>,
    pub cs: Vec<u16>,
    pub sw: bool,
}

/// pt is the table of P on the 9-bit vectors, and pinv[pt[v]] = v: so P is one to one.
pub open spec fn ptab_ok(prow: Seq<u16>, pt: Seq<u16>, pinv: Seq<u16>) -> bool {
    &&& prow.len() == 9
    &&& pt.len() == 512
    &&& pinv.len() == 512
    &&& forall|v: int| 0 <= v < 512 ==> #[trigger] pt[v] == qval(prow, 9, v as u16) && pt[v] < 512
    &&& forall|v: int| 0 <= v < 512 ==> pinv[#[trigger] pt[v] as int] == v
}

pub proof fn lemma_ptab_injective(prow: Seq<u16>, pt: Seq<u16>, pinv: Seq<u16>)
    requires
        ptab_ok(prow, pt, pinv),
    ensures
        injective9(prow),
{
    assert forall|v: u16, w: u16|
        v < 512 && w < 512 && #[trigger] qval(prow, 9, v) == #[trigger] qval(prow, 9, w) implies v == w by {
        assert(pt[v as int] == qval(prow, 9, v));
        assert(pt[w as int] == qval(prow, 9, w));
        assert(pinv[pt[v as int] as int] == v as int);
        assert(pinv[pt[w as int] as int] == w as int);
    }
}

/// Checks the symmetry w on the target trows and makes the table of P and its inverse.  None when the check fails
/// or P is not one to one.
#[verifier::loop_isolation(false)]
pub fn sym_tables(trows: &Vec<u16>, w: &SymW) -> (res: Option<(Vec<u16>, Vec<u16>)>)
    requires
        trows.len() == 108,
    ensures
        res matches Some(t) ==> sym_wit(trows@, 9, w.prow@, w.bs@, w.cs@, w.sw) && ptab_ok(w.prow@, t.0@, t.1@),
{
    if !check_sym(trows, 9, &w.prow, &w.bs, &w.cs, w.sw) {
        return None;
    }
    let mut pt: Vec<u16> = Vec::new();
    let mut v: u16 = 0;
    while v < 512
        invariant
            v <= 512,
            pt.len() == v,
            forall|v2: int| 0 <= v2 < v ==> #[trigger] pt@[v2] == qval(w.prow@, 9, v2 as u16) && pt@[v2] < 512,
        decreases 512 - v,
    {
        let q = qval_exec(&w.prow, 9, v);
        proof {
            lemma_qval_lt512(w.prow@, v);
        }
        pt.push(q);
        v = v + 1;
    }
    let mut pinv: Vec<u16> = Vec::new();
    let mut i: usize = 0;
    while i < 512
        invariant
            i <= 512,
            pinv.len() == i,
        decreases 512 - i,
    {
        pinv.push(0);
        i = i + 1;
    }
    let mut v2: usize = 0;
    while v2 < 512
        invariant
            v2 <= 512,
            pinv.len() == 512,
        decreases 512 - v2,
    {
        pinv.set(pt[v2] as usize, v2 as u16);
        v2 = v2 + 1;
    }
    let mut v3: usize = 0;
    while v3 < 512
        invariant
            v3 <= 512,
            pinv.len() == 512,
            forall|x: int| 0 <= x < v3 ==> pinv@[#[trigger] pt@[x] as int] == x,
        decreases 512 - v3,
    {
        if pinv[pt[v3] as usize] != v3 as u16 {
            return None;
        }
        v3 = v3 + 1;
    }
    Some((pt, pinv))
}

/// A table of symmetries, each checked on the target, with the table of its map P and the inverse table.
pub struct SymTab {
    pub syms: Vec<SymW>,
    pub pts: Vec<Vec<u16>>,
    pub pinvs: Vec<Vec<u16>>,
}

impl SymTab {
    /// Every entry is a symmetry of ts with a one-to-one P, and has its tables.
    pub open spec fn ok(&self, ts: Seq<u16>) -> bool {
        &&& self.pts.len() == self.syms.len()
        &&& self.pinvs.len() == self.syms.len()
        &&& forall|g: int|
            0 <= g < self.syms.len() ==> sym_wit(
                ts,
                9,
                (#[trigger] self.syms[g]).prow@,
                self.syms[g].bs@,
                self.syms[g].cs@,
                self.syms[g].sw,
            ) && ptab_ok(self.syms[g].prow@, self.pts[g]@, self.pinvs[g]@)
    }

    /// Checks every symmetry of the list on the target and makes its tables.  None when one fails.
    pub fn new(trows: &Vec<u16>, syms: Vec<SymW>) -> (res: Option<SymTab>)
        requires
            trows.len() == 108,
        ensures
            res matches Some(st) ==> st.ok(trows@) && st.syms@ == syms@,
    {
        let mut pts: Vec<Vec<u16>> = Vec::new();
        let mut pinvs: Vec<Vec<u16>> = Vec::new();
        let mut g: usize = 0;
        while g < syms.len()
            invariant
                trows.len() == 108,
                g <= syms.len(),
                pts.len() == g,
                pinvs.len() == g,
                forall|g2: int|
                    0 <= g2 < g ==> sym_wit(
                        trows@,
                        9,
                        (#[trigger] syms[g2]).prow@,
                        syms[g2].bs@,
                        syms[g2].cs@,
                        syms[g2].sw,
                    ) && ptab_ok(syms[g2].prow@, pts[g2]@, pinvs[g2]@),
            decreases syms.len() - g,
        {
            match sym_tables(trows, &syms[g]) {
                Some(t) => {
                    pts.push(t.0);
                    pinvs.push(t.1);
                },
                None => {
                    return None;
                },
            }
            g = g + 1;
        }
        Some(SymTab { syms, pts, pinvs })
    }
}

// ---------------------------------------------------------------- sets of 9-bit vectors

/// m is the set of the 9-bit vectors of the list s.
pub open spec fn mask_is(m: Seq<bool>, s: Seq<u16>) -> bool {
    &&& m.len() == 512
    &&& forall|v: int| 0 <= v < 512 ==> #[trigger] m[v] == s.contains(v as u16)
}

/// v is one of the first j entries of the list.
pub open spec fn in_pre(list: Seq<u16>, j: int, v: int) -> bool {
    exists|j2: int| 0 <= j2 < j && #[trigger] list[j2] as int == v
}

/// The empty set.
pub fn falses() -> (m: Vec<bool>)
    ensures
        m.len() == 512,
        forall|v: int| 0 <= v < 512 ==> !#[trigger] m@[v],
{
    let mut m: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < 512
        invariant
            i <= 512,
            m.len() == i,
            forall|v: int| 0 <= v < i ==> !#[trigger] m@[v],
        decreases 512 - i,
    {
        m.push(false);
        i = i + 1;
    }
    m
}

/// The set of a list of 9-bit vectors.  None when an entry is not a 9-bit vector.
#[verifier::loop_isolation(false)]
pub fn list_mask(list: &Vec<u16>) -> (res: Option<Vec<bool>>)
    ensures
        res matches Some(m) ==> mask_is(m@, list@) && forall|j: int| 0 <= j < list.len() ==> #[trigger] list@[j] < 512,
{
    let mut m = falses();
    let mut j: usize = 0;
    while j < list.len()
        invariant
            j <= list.len(),
            m.len() == 512,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] list@[j2] < 512,
            forall|v: int| 0 <= v < 512 ==> #[trigger] m@[v] == in_pre(list@, j as int, v),
        decreases list.len() - j,
    {
        let x = list[j];
        if x >= 512 {
            return None;
        }
        let ghost m0 = m@;
        m.set(x as usize, true);
        proof {
            assert forall|v: int| 0 <= v < 512 implies #[trigger] m@[v] == in_pre(list@, j + 1, v) by {
                if v == x as int {
                    assert(list@[j as int] as int == v);
                } else {
                    assert(m@[v] == m0[v]);
                    if in_pre(list@, j + 1, v) {
                        let j2 = choose|j2: int| 0 <= j2 < j + 1 && #[trigger] list@[j2] as int == v;
                        assert(j2 < j);
                    }
                    if in_pre(list@, j as int, v) {
                        let j2 = choose|j2: int| 0 <= j2 < j && #[trigger] list@[j2] as int == v;
                        assert(j2 < j + 1);
                    }
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|v: int| 0 <= v < 512 implies #[trigger] m@[v] == list@.contains(v as u16) by {
            if in_pre(list@, list.len() as int, v) {
                let j2 = choose|j2: int| 0 <= j2 < list.len() && #[trigger] list@[j2] as int == v;
                assert(list@[j2] == v as u16);
            }
            if list@.contains(v as u16) {
                let j2 = choose|j2: int| 0 <= j2 < list.len() && list@[j2] == v as u16;
                assert(list@[j2] as int == v);
            }
        }
    }
    Some(m)
}

/// The table pt maps the set mu into the set mk, and every member of mk is the image of a member of mu.
pub open spec fn onto_ok(mu: Seq<bool>, mk: Seq<bool>, pt: Seq<u16>, pinv: Seq<u16>) -> bool {
    &&& forall|v: int| 0 <= v < 512 && #[trigger] mu[v] ==> mk[pt[v] as int]
    &&& forall|x: int| 0 <= x < 512 && #[trigger] mk[x] ==> pinv[x] < 512 && mu[pinv[x] as int] && pt[pinv[x] as int] == x
}

pub fn maps_onto(mu: &Vec<bool>, mk: &Vec<bool>, pt: &Vec<u16>, pinv: &Vec<u16>) -> (ok: bool)
    requires
        mu.len() == 512,
        mk.len() == 512,
        pt.len() == 512,
        pinv.len() == 512,
        forall|v: int| 0 <= v < 512 ==> #[trigger] pt@[v] < 512,
    ensures
        ok ==> onto_ok(mu@, mk@, pt@, pinv@),
{
    let mut v: usize = 0;
    while v < 512
        invariant
            v <= 512,
            mu.len() == 512,
            mk.len() == 512,
            pt.len() == 512,
            pinv.len() == 512,
            forall|v2: int| 0 <= v2 < 512 ==> #[trigger] pt@[v2] < 512,
            forall|v2: int| 0 <= v2 < v && #[trigger] mu@[v2] ==> mk@[pt@[v2] as int],
            forall|x: int|
                0 <= x < v && #[trigger] mk@[x] ==> pinv@[x] < 512 && mu@[pinv@[x] as int] && pt@[pinv@[x] as int] == x,
        decreases 512 - v,
    {
        if mu[v] && !mk[pt[v] as usize] {
            return false;
        }
        if mk[v] {
            let y = pinv[v];
            if y >= 512 || !mu[y as usize] || pt[y as usize] != v as u16 {
                return false;
            }
        }
        v = v + 1;
    }
    true
}

/// With the sets and the tables right, the images of the list u and the list k hold each other.
pub proof fn lemma_onto_holds(
    u: Seq<u16>,
    k: Seq<u16>,
    mu: Seq<bool>,
    mk: Seq<bool>,
    prow: Seq<u16>,
    pt: Seq<u16>,
    pinv: Seq<u16>,
)
    requires
        mask_is(mu, u),
        mask_is(mk, k),
        forall|j: int| 0 <= j < u.len() ==> #[trigger] u[j] < 512,
        forall|j: int| 0 <= j < k.len() ==> #[trigger] k[j] < 512,
        ptab_ok(prow, pt, pinv),
        onto_ok(mu, mk, pt, pinv),
    ensures
        holds_all(k, qseq(prow, 9, u)),
        holds_all(qseq(prow, 9, u), k),
{
    let pu = qseq(prow, 9, u);
    assert forall|j: int| 0 <= j < pu.len() implies k.contains(#[trigger] pu[j]) by {
        let v = u[j] as int;
        assert(u.contains(v as u16));
        assert(mu[v]);
        assert(mk[pt[v] as int]);
        assert(pu[j] == qval(prow, 9, u[j]));
        assert(pt[v] == qval(prow, 9, v as u16));
    }
    assert forall|j: int| 0 <= j < k.len() implies pu.contains(#[trigger] k[j]) by {
        let x = k[j] as int;
        assert(k.contains(x as u16));
        assert(mk[x]);
        let v = pinv[x] as int;
        assert(mu[v]);
        assert(u.contains(v as u16));
        let i = choose|i: int| 0 <= i < u.len() && u[i] == v as u16;
        assert(pu[i] == qval(prow, 9, u[i]));
        assert(pt[v] == qval(prow, 9, v as u16));
    }
}

/// The table pt maps the set mu into the set mk.
pub open spec fn into_ok(mu: Seq<bool>, mk: Seq<bool>, pt: Seq<u16>) -> bool {
    forall|v: int| 0 <= v < 512 && #[trigger] mu[v] ==> mk[pt[v] as int]
}

pub fn maps_into(mu: &Vec<bool>, mk: &Vec<bool>, pt: &Vec<u16>) -> (ok: bool)
    requires
        mu.len() == 512,
        mk.len() == 512,
        pt.len() == 512,
        forall|v: int| 0 <= v < 512 ==> #[trigger] pt@[v] < 512,
    ensures
        ok ==> into_ok(mu@, mk@, pt@),
{
    let mut v: usize = 0;
    while v < 512
        invariant
            v <= 512,
            mu.len() == 512,
            mk.len() == 512,
            pt.len() == 512,
            forall|v2: int| 0 <= v2 < 512 ==> #[trigger] pt@[v2] < 512,
            forall|v2: int| 0 <= v2 < v && #[trigger] mu@[v2] ==> mk@[pt@[v2] as int],
        decreases 512 - v,
    {
        if mu[v] && !mk[pt[v] as usize] {
            return false;
        }
        v = v + 1;
    }
    true
}

/// With the sets and the table right, the list k holds the images of the list u.
pub proof fn lemma_into_holds(u: Seq<u16>, k: Seq<u16>, mu: Seq<bool>, mk: Seq<bool>, prow: Seq<u16>, pt: Seq<u16>, pinv: Seq<u16>)
    requires
        mask_is(mu, u),
        mask_is(mk, k),
        forall|j: int| 0 <= j < u.len() ==> #[trigger] u[j] < 512,
        ptab_ok(prow, pt, pinv),
        into_ok(mu, mk, pt),
    ensures
        holds_all(k, qseq(prow, 9, u)),
{
    let pu = qseq(prow, 9, u);
    assert forall|j: int| 0 <= j < pu.len() implies k.contains(#[trigger] pu[j]) by {
        let v = u[j] as int;
        assert(u.contains(v as u16));
        assert(mu[v]);
        assert(mk[pt[v] as int]);
        assert(pu[j] == qval(prow, 9, u[j]));
        assert(pt[v] == qval(prow, 9, v as u16));
    }
}

// ---------------------------------------------------------------- bounds

/// **A bound of a subspace is a bound of every subspace inside it** (Tomar's R(S) >= R(S') for S inside S'): a
/// decomposition modulo s whose first factors avoid s gives, by the terms outside s2, a decomposition modulo s2
/// with no more terms.
pub proof fn lemma_lb_sub(ts: Seq<u16>, s: Seq<u16>, s2: Seq<u16>, l: int)
    requires
        lb_ok(ts, s2, l),
        holds_all(s2, s),
    ensures
        lb_ok(ts, s, l),
{
    assert forall|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int|
        #[trigger] decomp_mod(ts, s, a, b, c, r) && avoid(s, a, r) && nz_pairs(b, c, r) implies r >= l by {
        let ix = lemma_drop_in(ts, s, s2, a, b, c, r);
        let a2 = pick(a, ix);
        let b2 = pick(b, ix);
        let c2 = pick(c, ix);
        let r2 = ix.len() as int;
        assert forall|j: int| 0 <= j < r2 implies 1 <= #[trigger] a2[j] < 512 && !s2.contains(a2[j]) by {
            assert(a2[j] == a[ix[j]]);
            assert(1 <= a[ix[j]] < 512);
        }
        assert forall|j: int| 0 <= j < r2 implies 1 <= #[trigger] b2[j] < 4096 && 1 <= c2[j] < 4096 by {
            assert(b2[j] == b[ix[j]] && c2[j] == c[ix[j]]);
            assert(1 <= b[ix[j]] < 4096 && 1 <= c[ix[j]] < 4096);
        }
        assert(decomp_mod(ts, s2, a2, b2, c2, r2) && avoid(s2, a2, r2) && nz_pairs(b2, c2, r2));
        assert(r2 >= l);
        crate::kterm::lemma_ccount_bound(outside(s2, a), r);
    }
}

/// A bound holds for every smaller number.
pub proof fn lemma_lb_mono(ts: Seq<u16>, s: Seq<u16>, l: int, l2: int)
    requires
        lb_ok(ts, s, l),
        l2 <= l,
    ensures
        lb_ok(ts, s, l2),
{
}

/// The bound 0 holds for every list.
pub proof fn lemma_lb_trivial(ts: Seq<u16>, s: Seq<u16>, l: int)
    requires
        l <= 0,
    ensures
        lb_ok(ts, s, l),
{
}

/// **The bound of a row from its class**: a symmetry with a one-to-one P that maps the list u onto the list k
/// gives u every bound of k.
pub proof fn lemma_row_bound(
    ts: Seq<u16>,
    u: Seq<u16>,
    k: Seq<u16>,
    l: int,
    mu: Seq<bool>,
    mk: Seq<bool>,
    prow: Seq<u16>,
    bs: Seq<u16>,
    cs: Seq<u16>,
    sw: bool,
    pt: Seq<u16>,
    pinv: Seq<u16>,
)
    requires
        sym_wit(ts, 9, prow, bs, cs, sw),
        ptab_ok(prow, pt, pinv),
        mask_is(mu, u),
        mask_is(mk, k),
        forall|j: int| 0 <= j < u.len() ==> #[trigger] u[j] < 512,
        forall|j: int| 0 <= j < k.len() ==> #[trigger] k[j] < 512,
        onto_ok(mu, mk, pt, pinv),
        lb_ok(ts, k, l),
    ensures
        lb_ok(ts, u, l),
{
    lemma_onto_holds(u, k, mu, mk, prow, pt, pinv);
    lemma_ptab_injective(prow, pt, pinv);
    lemma_lb_transport(ts, u, k, l, prow, bs, cs, sw);
}

// ---------------------------------------------------------------- the space of a row of an IP, as a set

/// v lies in E or in the coset of one of the first t labels of row i.
pub open spec fn in_row(ip: &IpFile, e: Seq<u16>, vecs: Seq<u32>, elist: Seq<u16>, i: int, t: int, v: u16) -> bool {
    elist.contains(v) || exists|t2: int| 0 <= t2 < t && #[trigger] in_coset(e, vecs, ip.rows[i][t2] as int, v)
}

/// The space of row i is E with the cosets of all its labels.
pub proof fn lemma_row_space_set(ip: &IpFile, e: Seq<u16>, vecs: Seq<u32>, elist: Seq<u16>, i: int, v: u16)
    requires
        e.len() <= 9,
    ensures
        row_space(ip, e, vecs, elist, i).contains(v) == in_row(ip, e, vecs, elist, i, ip.rows[i].len() as int, v),
{
    let u = row_space(ip, e, vecs, elist, i);
    let n = ip.rows[i].len() as int;
    if u.contains(v) {
        let j = choose|j: int| 0 <= j < u.len() && u[j] == v;
        if j < elist.len() {
            assert(elist[j] == v);
        } else {
            let j2 = j - elist.len();
            let t = j2 / 512;
            let m = (j2 % 512) as u16;
            assert(0 <= t < n);
            assert(v == cosv(e, vecs, ip.rows[i][t] as int, m));
            assert(in_coset(e, vecs, ip.rows[i][t] as int, v));
        }
    }
    if in_row(ip, e, vecs, elist, i, n, v) {
        if elist.contains(v) {
            let j = choose|j: int| 0 <= j < elist.len() && elist[j] == v;
            assert(u[j] == v);
        } else {
            let t2 = choose|t2: int| 0 <= t2 < n && #[trigger] in_coset(e, vecs, ip.rows[i][t2] as int, v);
            let m = choose|m: u16| v == #[trigger] cosv(e, vecs, ip.rows[i][t2] as int, m);
            lemma_row_space_has(ip, e, vecs, elist, i, t2, m);
        }
    }
}

/// v is the vector of label l plus 0 or one of the first jx - 1 entries of elist.
pub open spec fn in_cos_pre(vecs: Seq<u32>, elist: Seq<u16>, l: int, jx: int, v: u16) -> bool {
    (jx >= 1 && v == lvec(vecs, l)) || exists|j2: int| 0 <= j2 < jx - 1 && v == lvec(vecs, l) ^ #[trigger] elist[j2]
}

/// With 0 and every entry of elist, these are the vectors of the coset of the label.
pub proof fn lemma_cos_full(e: Seq<u16>, vecs: Seq<u32>, elist: Seq<u16>, l: int, v: u16)
    requires
        span_list(e, elist),
    ensures
        in_cos_pre(vecs, elist, l, elist.len() as int + 1, v) == in_coset(e, vecs, l, v),
{
    let n = e.len() as int;
    let lv = lvec(vecs, l);
    if in_cos_pre(vecs, elist, l, elist.len() as int + 1, v) {
        if v == lv {
            lemma_comb_zero(e, n);
            assert(lv ^ 0u16 == lv) by (bit_vector);
            assert(v == cosv(e, vecs, l, 0u16));
        } else {
            let j2 = choose|j2: int| 0 <= j2 < elist.len() && v == lv ^ #[trigger] elist[j2];
            assert(is_comb(e, elist[j2]));
            let m = choose|m: u16| elist[j2] == #[trigger] comb(e, m, n);
            assert(v == cosv(e, vecs, l, m));
        }
    }
    if in_coset(e, vecs, l, v) {
        let m = choose|m: u16| v == #[trigger] cosv(e, vecs, l, m);
        let x = comb(e, m, n);
        if x == 0u16 {
            assert(lv ^ 0u16 == lv) by (bit_vector);
        } else {
            assert(elist.contains(x));
            let j2 = choose|j2: int| 0 <= j2 < elist.len() && elist[j2] == x;
            assert(v == lv ^ elist[j2]);
        }
    }
}

/// The set of the space of row i of the IP.  None when a label of the row has no 9-bit vector, or elist has more
/// than 512 entries.
#[verifier::loop_isolation(false)]
pub fn row_mask(ip: &IpFile, i: usize, vecs: &Vec<u32>, e: &Vec<u16>, elist: &Vec<u16>) -> (res: Option<Vec<bool>>)
    requires
        i < ip.rows.len(),
        span_list(e@, elist@),
    ensures
        res matches Some(m) ==> {
            &&& mask_is(m@, row_space(ip, e@, vecs@, elist@, i as int))
            &&& forall|j: int|
                0 <= j < row_space(ip, e@, vecs@, elist@, i as int).len() ==> #[trigger] row_space(
                    ip,
                    e@,
                    vecs@,
                    elist@,
                    i as int,
                )[j] < 512
        },
{
    let ghost n = e.len() as int;
    let me = match list_mask(elist) {
        Some(m) => m,
        None => {
            return None;
        },
    };
    if elist.len() > 512 {
        return None;
    }
    let mut m = me;
    let row = &ip.rows[i];
    let mut t: usize = 0;
    while t < row.len()
        invariant
            t <= row.len(),
            m.len() == 512,
            forall|t2: int| 0 <= t2 < t ==> (#[trigger] row@[t2] as int) < vecs.len() && vecs@[row@[t2] as int] < 512,
            forall|v: int| 0 <= v < 512 ==> #[trigger] m@[v] == in_row(ip, e@, vecs@, elist@, i as int, t as int, v as u16),
        decreases row.len() - t,
    {
        let l = row[t] as usize;
        if l >= vecs.len() || vecs[l] >= 512 {
            return None;
        }
        let lv = vecs[l] as u16;
        let mut jx: usize = 0;
        while jx < elist.len() + 1
            invariant
                jx <= elist.len() + 1,
                m.len() == 512,
                lv == lvec(vecs@, l as int),
                lv < 512,
                forall|v: int|
                    0 <= v < 512 ==> #[trigger] m@[v] == (in_row(ip, e@, vecs@, elist@, i as int, t as int, v as u16)
                        || in_cos_pre(vecs@, elist@, l as int, jx as int, v as u16)),
            decreases elist.len() + 1 - jx,
        {
            let x: u16 = if jx == 0 {
                0
            } else {
                elist[jx - 1]
            };
            let y = lv ^ x;
            proof {
                assert(lv < 512 && x < 512 ==> (lv ^ x) < 512) by (bit_vector);
                assert(lv ^ 0u16 == lv) by (bit_vector);
            }
            let ghost m0 = m@;
            m.set(y as usize, true);
            proof {
                assert forall|v: int| 0 <= v < 512 implies #[trigger] m@[v] == (in_row(
                    ip,
                    e@,
                    vecs@,
                    elist@,
                    i as int,
                    t as int,
                    v as u16,
                ) || in_cos_pre(vecs@, elist@, l as int, jx + 1, v as u16)) by {
                    let vv = v as u16;
                    if v == y as int {
                        if jx > 0 {
                            assert(vv == lv ^ elist@[jx - 1]);
                        }
                        assert(in_cos_pre(vecs@, elist@, l as int, jx + 1, vv));
                    } else {
                        assert(m@[v] == m0[v]);
                        if in_cos_pre(vecs@, elist@, l as int, jx + 1, vv) && !in_cos_pre(vecs@, elist@, l as int, jx as int, vv) {
                            if vv == lv {
                                assert(jx == 0);
                            } else {
                                let j2 = choose|j2: int| 0 <= j2 < jx && vv == lv ^ #[trigger] elist@[j2];
                                assert(j2 == jx - 1);
                            }
                            assert(false);
                        }
                        if in_cos_pre(vecs@, elist@, l as int, jx as int, vv) {
                            if vv != lv {
                                let j2 = choose|j2: int| 0 <= j2 < jx - 1 && vv == lv ^ #[trigger] elist@[j2];
                                assert(j2 < jx);
                            }
                            assert(in_cos_pre(vecs@, elist@, l as int, jx + 1, vv));
                        }
                    }
                }
            }
            jx = jx + 1;
        }
        proof {
            assert forall|v: int| 0 <= v < 512 implies #[trigger] m@[v] == in_row(
                ip,
                e@,
                vecs@,
                elist@,
                i as int,
                t + 1,
                v as u16,
            ) by {
                let vv = v as u16;
                lemma_cos_full(e@, vecs@, elist@, l as int, vv);
                assert(ip.rows[i as int][t as int] as int == l as int);
                if in_row(ip, e@, vecs@, elist@, i as int, t + 1, vv) && !elist@.contains(vv) {
                    let t2 = choose|t2: int| 0 <= t2 < t + 1 && #[trigger] in_coset(e@, vecs@, ip.rows[i as int][t2] as int, vv);
                    if t2 < t {
                        assert(in_row(ip, e@, vecs@, elist@, i as int, t as int, vv));
                    }
                }
                if in_row(ip, e@, vecs@, elist@, i as int, t as int, vv) && !elist@.contains(vv) {
                    let t2 = choose|t2: int| 0 <= t2 < t && #[trigger] in_coset(e@, vecs@, ip.rows[i as int][t2] as int, vv);
                    assert(t2 < t + 1);
                }
                if in_coset(e@, vecs@, l as int, vv) {
                    assert(in_coset(e@, vecs@, ip.rows[i as int][t as int] as int, vv));
                }
            }
        }
        t = t + 1;
    }
    proof {
        let u = row_space(ip, e@, vecs@, elist@, i as int);
        assert forall|v: int| 0 <= v < 512 implies #[trigger] m@[v] == u.contains(v as u16) by {
            lemma_row_space_set(ip, e@, vecs@, elist@, i as int, v as u16);
        }
        assert forall|j: int| 0 <= j < u.len() implies #[trigger] u[j] < 512 by {
            if j < elist.len() {
                assert(u[j] == elist@[j]);
            } else {
                let j2 = j - elist.len();
                let t2 = j2 / 512;
                let mm = (j2 % 512) as u16;
                assert(0 <= t2 < row.len());
                let l2 = ip.rows[i as int][t2] as int;
                assert(l2 == row@[t2] as int);
                assert(u[j] == cosv(e@, vecs@, l2, mm));
                lemma_comb_lt512(e@, mm, n);
                let a = lvec(vecs@, l2);
                let b = comb(e@, mm, n);
                assert(a < 512 && b < 512 ==> (a ^ b) < 512) by (bit_vector);
            }
        }
    }
    Some(m)
}

// ---------------------------------------------------------------- the ladder

/// The classes with their representatives, the bounds of Tomar's table, and the bounds proved so far.
pub struct Ladder {
    /// The rows of <3,3,4>.
    pub trows: Vec<u16>,
    /// The nonzero elements of the representative of each class.
    pub reps: Vec<Vec<u16>>,
    /// Their sets.
    pub rmask: Vec<Vec<bool>>,
    /// The bound of each class in the table: the premise.
    pub tab: Vec<u8>,
    /// The bound of each class proved so far.
    pub lb: Vec<u8>,
    /// For a class whose representative is a point v: the size l of the fact `no_lift(v, l)` proved so far by a
    /// raise in lift mode (raise_lift.rs), or 0.
    pub nl: Vec<u8>,
    /// The symmetry tables of the completion search, shared by the raises.
    pub sy: Arc<Gl4>,
}

impl Ladder {
    /// **The premise T**: every class has the bound of the table.
    pub open spec fn premise(&self) -> bool {
        forall|c: int| 0 <= c < self.reps.len() ==> lb_ok(self.trows@, #[trigger] self.reps[c]@, self.tab[c] as int)
    }

    /// The classes proved so far have their bounds.
    pub open spec fn lb_all(&self) -> bool {
        forall|c: int| 0 <= c < self.reps.len() ==> lb_ok(self.trows@, #[trigger] self.reps[c]@, self.lb[c] as int)
    }

    /// The facts of the raises in lift mode: a class with nl > 0 is a point v, and no nl terms modulo v have a
    /// small lift.
    pub open spec fn nl_all(&self) -> bool {
        forall|c: int|
            0 <= c < self.reps.len() && #[trigger] self.nl[c] > 0 ==> self.reps[c].len() == 1 && no_lift(
                self.trows@,
                self.reps[c]@[0],
                self.nl[c] as int,
            )
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.trows.len() == 108
        &&& is_mm334(self.trows@)
        &&& self.rmask.len() == self.reps.len()
        &&& self.tab.len() == self.reps.len()
        &&& self.lb.len() == self.reps.len()
        &&& self.nl.len() == self.reps.len()
        &&& forall|c: int| 0 <= c < self.reps.len() ==> mask_is(#[trigger] self.rmask[c]@, self.reps[c]@)
        &&& forall|c: int, j: int| 0 <= c < self.reps.len() && 0 <= j < self.reps[c].len() ==> #[trigger] self.reps[c]@[j] < 512
        &&& self.sy.wf()
    }

    /// With the premise T, every class has the bound proved so far, and the facts of the raises in lift mode hold.
    pub open spec fn inv(&self) -> bool {
        &&& self.wf()
        &&& self.premise() ==> self.lb_all() && self.nl_all()
    }

    /// The ladder at its start: the bounds are those of the table.  None when a representative has an entry that is
    /// not a 9-bit vector, the two lists differ in length, or the symmetry tables of the completion search do not fit
    /// their bounds.
    #[verifier::loop_isolation(false)]
    pub fn new(reps: Vec<Vec<u16>>, tab: Vec<u8>) -> (res: Option<Ladder>)
        ensures
            res matches Some(ld) ==> ld.inv() && ld.reps@ == reps@ && ld.tab@ == tab@ && ld.lb@ == tab@ && forall|c: int|
                0 <= c < ld.nl.len() ==> #[trigger] ld.nl[c] == 0,
    {
        if reps.len() != tab.len() {
            return None;
        }
        let sy = match Gl4::new() {
            Some(s) => Arc::new(s),
            None => {
                return None;
            },
        };
        let trows = mm334_rows();
        let mut rmask: Vec<Vec<bool>> = Vec::new();
        let mut c: usize = 0;
        while c < reps.len()
            invariant
                c <= reps.len(),
                rmask.len() == c,
                forall|c2: int| 0 <= c2 < c ==> mask_is(#[trigger] rmask[c2]@, reps[c2]@),
                forall|c2: int, j: int| 0 <= c2 < c && 0 <= j < reps[c2].len() ==> #[trigger] reps[c2]@[j] < 512,
            decreases reps.len() - c,
        {
            match list_mask(&reps[c]) {
                Some(m) => {
                    rmask.push(m);
                },
                None => {
                    return None;
                },
            }
            c = c + 1;
        }
        let mut lb: Vec<u8> = Vec::new();
        let mut c3: usize = 0;
        while c3 < tab.len()
            invariant
                c3 <= tab.len(),
                lb.len() == c3,
                forall|c2: int| 0 <= c2 < c3 ==> #[trigger] lb@[c2] == tab@[c2],
            decreases tab.len() - c3,
        {
            lb.push(tab[c3]);
            c3 = c3 + 1;
        }
        assert(lb@ =~= tab@);
        let mut nl: Vec<u8> = Vec::new();
        let mut c4: usize = 0;
        while c4 < tab.len()
            invariant
                c4 <= tab.len(),
                nl.len() == c4,
                forall|c2: int| 0 <= c2 < c4 ==> #[trigger] nl@[c2] == 0,
            decreases tab.len() - c4,
        {
            nl.push(0);
            c4 = c4 + 1;
        }
        let ld = Ladder { trows, reps, rmask, tab, lb, nl, sy };
        proof {
            assert forall|c: int| 0 <= c < ld.reps.len() && #[trigger] ld.nl[c] > 0 implies ld.reps[c].len() == 1 && no_lift(
                ld.trows@,
                ld.reps[c]@[0],
                ld.nl[c] as int,
            ) by {
                assert(ld.nl[c] == 0);
            }
        }
        Some(ld)
    }

    /// **The bound of a subspace from its class.**  mu is the set of the list u.  With the class c and a symmetry w
    /// of <3,3,4> whose map P is one to one and sends u onto the representative of c, true means: under the premise
    /// T, u has the bound l.
    pub fn row_bound(&self, mu: &Vec<bool>, Ghost(u): Ghost<Seq<u16>>, c: usize, w: &SymW, l: i64) -> (ok: bool)
        requires
            self.inv(),
            mask_is(mu@, u),
            forall|j: int| 0 <= j < u.len() ==> #[trigger] u[j] < 512,
        ensures
            ok ==> (self.premise() ==> lb_ok(self.trows@, u, l as int)),
    {
        let (pt, pinv) = match sym_tables(&self.trows, w) {
            Some(t) => t,
            None => {
                return false;
            },
        };
        self.bound_tabs(mu, Ghost(u), c, Ghost(w.prow@), Ghost(w.bs@), Ghost(w.cs@), Ghost(w.sw), &pt, &pinv, l)
    }

    /// `row_bound` with a symmetry that is checked already: its map P by the table pt and the inverse table pinv.
    pub fn bound_tabs(
        &self,
        mu: &Vec<bool>,
        Ghost(u): Ghost<Seq<u16>>,
        c: usize,
        Ghost(prow): Ghost<Seq<u16>>,
        Ghost(bs): Ghost<Seq<u16>>,
        Ghost(cs): Ghost<Seq<u16>>,
        Ghost(sw): Ghost<bool>,
        pt: &Vec<u16>,
        pinv: &Vec<u16>,
        l: i64,
    ) -> (ok: bool)
        requires
            self.inv(),
            mask_is(mu@, u),
            forall|j: int| 0 <= j < u.len() ==> #[trigger] u[j] < 512,
            sym_wit(self.trows@, 9, prow, bs, cs, sw),
            ptab_ok(prow, pt@, pinv@),
        ensures
            ok ==> (self.premise() ==> lb_ok(self.trows@, u, l as int)),
            ok ==> c < self.reps.len() && onto_ok(mu@, self.rmask[c as int]@, pt@, pinv@),
    {
        if c >= self.reps.len() {
            return false;
        }
        if l > self.lb[c] as i64 {
            return false;
        }
        if !maps_onto(mu, &self.rmask[c], pt, pinv) {
            return false;
        }
        proof {
            if self.premise() {
                let k = self.reps[c as int]@;
                assert(lb_ok(self.trows@, k, self.lb[c as int] as int));
                assert forall|j: int| 0 <= j < k.len() implies #[trigger] k[j] < 512 by {
                    assert(self.reps[c as int]@[j] < 512);
                }
                lemma_row_bound(self.trows@, u, k, self.lb[c as int] as int, mu@, self.rmask[c as int]@, prow, bs, cs, sw, pt@, pinv@);
                lemma_lb_mono(self.trows@, u, self.lb[c as int] as int, l as int);
            }
        }
        true
    }

    /// `row_bound` for a subspace given as the list u of its nonzero elements.
    pub fn list_bound(&self, u: &Vec<u16>, c: usize, w: &SymW, l: i64) -> (ok: bool)
        requires
            self.inv(),
        ensures
            ok ==> (self.premise() ==> lb_ok(self.trows@, u@, l as int)),
    {
        let m = match list_mask(u) {
            Some(m) => m,
            None => {
                return false;
            },
        };
        self.row_bound(&m, Ghost(u@), c, w, l)
    }

    /// **A bound by monotonicity.**  With a symmetry w whose one-to-one map P sends the representative of class c
    /// into the representative of class c2, class c gets the bound of c2.  True means that it now has that bound
    /// at least.
    pub fn mono(&mut self, c: usize, c2: usize, w: &SymW) -> (ok: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).trows@ == old(self).trows@,
            final(self).reps@ == old(self).reps@,
            final(self).tab@ == old(self).tab@,
            final(self).nl@ == old(self).nl@,
            forall|c3: int| 0 <= c3 < old(self).lb.len() ==> #[trigger] final(self).lb[c3] >= old(self).lb[c3],
            ok ==> c < final(self).lb.len() && c2 < old(self).lb.len() && final(self).lb[c as int] >= old(self).lb[c2 as int],
    {
        if c >= self.reps.len() || c2 >= self.reps.len() {
            return false;
        }
        let (pt, pinv) = match sym_tables(&self.trows, w) {
            Some(t) => t,
            None => {
                return false;
            },
        };
        if !maps_into(&self.rmask[c], &self.rmask[c2], &pt) {
            return false;
        }
        let nb = self.lb[c2];
        proof {
            if self.premise() {
                let u = self.reps[c as int]@;
                let k = self.reps[c2 as int]@;
                let pu = qseq(w.prow@, 9, u);
                assert forall|j: int| 0 <= j < u.len() implies #[trigger] u[j] < 512 by {
                    assert(self.reps[c as int]@[j] < 512);
                }
                lemma_into_holds(u, k, self.rmask[c as int]@, self.rmask[c2 as int]@, w.prow@, pt@, pinv@);
                assert(lb_ok(self.trows@, k, nb as int));
                lemma_lb_sub(self.trows@, pu, k, nb as int);
                lemma_holds_refl(pu);
                lemma_ptab_injective(w.prow@, pt@, pinv@);
                lemma_lb_transport(self.trows@, u, pu, nb as int, w.prow@, w.bs@, w.cs@, w.sw);
            }
        }
        if nb > self.lb[c] {
            let ghost old_lb = self.lb@;
            let ghost g0 = *self;
            self.lb.set(c, nb);
            proof {
                assert(self.reps@ == g0.reps@ && self.tab@ == g0.tab@ && self.trows@ == g0.trows@);
                if self.premise() {
                    assert(g0.premise());
                    assert(g0.lb_all());
                    assert forall|c3: int| 0 <= c3 < self.reps.len() implies lb_ok(
                        self.trows@,
                        #[trigger] self.reps[c3]@,
                        self.lb[c3] as int,
                    ) by {
                        if c3 != c as int {
                            assert(self.lb[c3] == old_lb[c3]);
                            assert(lb_ok(g0.trows@, g0.reps[c3]@, g0.lb[c3] as int));
                        }
                    }
                }
            }
        }
        true
    }

    /// **The bounds of the rows of an IP.**  Runs the checks of the inputs of the raise, and `bound_tabs` on the
    /// space of every row with a capacity below R, with the class rowc[i] and the symmetry number rowg[i] of the
    /// table st of checked symmetries.  Returns the elements of E when all pass: then, under the premise T, every
    /// row has the bound R minus its capacity.
    #[verifier::loop_isolation(false)]
    pub fn rows_bounded(&self, ip: &IpFile, vecs: &Vec<u32>, e: &Vec<u16>, st: &SymTab, rowc: &Vec<usize>, rowg: &Vec<usize>) -> (res:
        Option<Vec<u16>>)
        requires
            self.inv(),
            st.ok(self.trows@),
        ensures
            res matches Some(elist) ==> {
                &&& span_list(e@, elist@)
                &&& labels_cover(e@, elist@, vecs@, ip.nl as int)
                &&& self.premise() ==> forall|i: int|
                    0 <= i < ip.rows.len() ==> lb_ok(
                        self.trows@,
                        #[trigger] row_space(ip, e@, vecs@, elist@, i),
                        ip.r as int - ip.caps[i] as int,
                    )
            },
    {
        if ip.rows.len() != ip.caps.len() || rowc.len() != ip.rows.len() || rowg.len() != ip.rows.len() || ip.r > 255 {
            return None;
        }
        let elist = match check_raise(vecs, e, ip.nl) {
            Some(l) => l,
            None => {
                return None;
            },
        };
        let r = ip.r as i64;
        let mut i: usize = 0;
        while i < ip.rows.len()
            invariant
                i <= ip.rows.len(),
                self.premise() ==> forall|i2: int|
                    0 <= i2 < i ==> lb_ok(
                        self.trows@,
                        #[trigger] row_space(ip, e@, vecs@, elist@, i2),
                        ip.r as int - ip.caps[i2] as int,
                    ),
            decreases ip.rows.len() - i,
        {
            let cap = ip.caps[i];
            if cap < 0 {
                return None;
            }
            if cap < r {
                let m = match row_mask(ip, i, vecs, e, &elist) {
                    Some(m) => m,
                    None => {
                        return None;
                    },
                };
                let g = rowg[i];
                if g >= st.syms.len() {
                    return None;
                }
                let w = &st.syms[g];
                if !self.bound_tabs(
                    &m,
                    Ghost(row_space(ip, e@, vecs@, elist@, i as int)),
                    rowc[i],
                    Ghost(w.prow@),
                    Ghost(w.bs@),
                    Ghost(w.cs@),
                    Ghost(w.sw),
                    &st.pts[g],
                    &st.pinvs[g],
                    r - cap,
                ) {
                    return None;
                }
            } else {
                proof {
                    lemma_lb_trivial(self.trows@, row_space(ip, e@, vecs@, elist@, i as int), ip.r as int - cap as int);
                }
            }
            i = i + 1;
        }
        Some(elist)
    }

    /// **The raise of class c by its IP.**  The class has the bound R already (the ladder starts there, and it is
    /// the premise of the rule for equal first factors).  The checks of the inputs and of the rows
    /// (`rows_bounded`), E against the representative of c, and the theorem of the search of the IP (`ip_prove`).
    /// True means that the class now has the bound R + 1 at least; the ladder keeps its invariant in each case.
    #[verifier::loop_isolation(false)]
    pub fn raise<O: IpOracle + Send + 'static, P: JobPlan>(
        &mut self,
        c: usize,
        ip: &IpFile,
        order: &Vec<usize>,
        vecs: &Vec<u32>,
        e: &Vec<u16>,
        syms: Vec<SymW>,
        rowc: &Vec<usize>,
        rowg: &Vec<usize>,
        wits: &Vec<Option<GroupWit>>,
        orcs: Vec<O>,
        plan: &mut P,
        split: usize,
        rounds: usize,
        opt: Opt,
        maxnodes: u64,
        hardmax: u64,
        secondmax: u64,
    ) -> (res: (bool, IpReport))
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).trows@ == old(self).trows@,
            final(self).reps@ == old(self).reps@,
            final(self).tab@ == old(self).tab@,
            final(self).nl@ == old(self).nl@,
            forall|c2: int| 0 <= c2 < old(self).lb.len() ==> #[trigger] final(self).lb[c2] >= old(self).lb[c2],
            res.0 ==> c < final(self).lb.len() && final(self).lb[c as int] as int >= ip.r + 1,
    {
        if c >= self.reps.len() || ip.r >= 255 {
            return (false, empty_report());
        }
        // the bound R of the class
        if (self.lb[c] as usize) < ip.r {
            return (false, empty_report());
        }
        let st = match SymTab::new(&self.trows, syms) {
            Some(t) => t,
            None => {
                return (false, empty_report());
            },
        };
        let elist = match self.rows_bounded(ip, vecs, e, &st, rowc, rowg) {
            Some(l) => l,
            None => {
                return (false, empty_report());
            },
        };
        // E is the representative of c
        let me = match list_mask(&elist) {
            Some(m) => m,
            None => {
                return (false, empty_report());
            },
        };
        let mut v: usize = 0;
        while v < 512
            invariant
                v <= 512,
                me.len() == 512,
                self.rmask[c as int].len() == 512,
                forall|v2: int| 0 <= v2 < v ==> #[trigger] me@[v2] == self.rmask[c as int]@[v2],
            decreases 512 - v,
        {
            if me[v] != self.rmask[c][v] {
                return (false, empty_report());
            }
            v = v + 1;
        }
        let sy2 = self.sy.clone();
        let (ok, rep) = ip_prove(ip, order, vecs, e, wits, orcs, plan, split, rounds, sy2, opt, maxnodes, hardmax, secondmax, false);
        if !ok {
            return (false, rep);
        }
        let nb = (ip.r + 1) as u8;
        proof {
            let k = self.reps[c as int]@;
            assert forall|j: int| 0 <= j < elist.len() implies k.contains(#[trigger] elist@[j]) by {
                let x = elist@[j] as int;
                assert(elist@.contains(x as u16));
                assert(me@[x]);
                assert(self.rmask[c as int]@[x]);
            }
            assert forall|j: int| 0 <= j < k.len() implies elist@.contains(#[trigger] k[j]) by {
                assert(self.reps[c as int]@[j] < 512);
                let x = k[j] as int;
                assert(k.contains(x as u16));
                assert(self.rmask[c as int]@[x]);
                assert(me@[x]);
            }
            if self.premise() {
                assert(lb_ok(self.trows@, k, self.lb[c as int] as int));
                lemma_lb_mono(self.trows@, k, self.lb[c as int] as int, ip.r as int);
                lemma_lb_same(self.trows@, k, elist@, ip.r as int);
                theorem_raise(self.trows@, ip, vecs@, e@, opt.gauge, elist@);
                lemma_lb_same(self.trows@, elist@, k, ip.r as int + 1);
            }
        }
        if nb > self.lb[c] {
            let ghost old_lb = self.lb@;
            let ghost g0 = *self;
            self.lb.set(c, nb);
            proof {
                assert(self.reps@ == g0.reps@ && self.tab@ == g0.tab@ && self.trows@ == g0.trows@);
                if self.premise() {
                    assert(g0.premise());
                    assert(g0.lb_all());
                    assert forall|c2: int| 0 <= c2 < self.reps.len() implies lb_ok(
                        self.trows@,
                        #[trigger] self.reps[c2]@,
                        self.lb[c2] as int,
                    ) by {
                        if c2 != c as int {
                            assert(self.lb[c2] == old_lb[c2]);
                            assert(lb_ok(g0.trows@, g0.reps[c2]@, g0.lb[c2] as int));
                        }
                    }
                }
            }
        } else {
            proof {
                if self.premise() {
                    lemma_lb_mono(self.trows@, self.reps[c as int]@, self.lb[c as int] as int, ip.r as int + 1);
                }
            }
        }
        (true, rep)
    }

    /// **A raise in lift mode** (stage S9c of PLAN_334.md): the class c, whose representative is a point v, by its IP
    /// at the size R, with the search in lift mode.  When it returns true: under the premise T, no R terms modulo v
    /// have a small lift (`no_lift`, raise_lift.rs).  The rule for equal first factors must be off.
    #[verifier::loop_isolation(false)]
    pub fn raise_lift<O: IpOracle + Send + 'static, P: JobPlan>(
        &mut self,
        c: usize,
        ip: &IpFile,
        order: &Vec<usize>,
        vecs: &Vec<u32>,
        e: &Vec<u16>,
        syms: Vec<SymW>,
        rowc: &Vec<usize>,
        rowg: &Vec<usize>,
        wits: &Vec<Option<GroupWit>>,
        orcs: Vec<O>,
        plan: &mut P,
        split: usize,
        rounds: usize,
        opt: Opt,
        maxnodes: u64,
        hardmax: u64,
        secondmax: u64,
    ) -> (res: (bool, IpReport))
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).trows@ == old(self).trows@,
            final(self).reps@ == old(self).reps@,
            final(self).tab@ == old(self).tab@,
            final(self).lb@ == old(self).lb@,
            final(self).nl.len() == old(self).nl.len(),
            forall|c2: int| 0 <= c2 < old(self).nl.len() && c2 != c ==> #[trigger] final(self).nl[c2] == old(self).nl[c2],
            res.0 ==> c < final(self).nl.len() && final(self).nl[c as int] as int == ip.r,
    {
        if c >= self.reps.len() || ip.r == 0 || ip.r > 31 || self.reps[c].len() != 1 {
            return (false, empty_report());
        }
        let st = match SymTab::new(&self.trows, syms) {
            Some(t) => t,
            None => {
                return (false, empty_report());
            },
        };
        let elist = match self.rows_bounded(ip, vecs, e, &st, rowc, rowg) {
            Some(l) => l,
            None => {
                return (false, empty_report());
            },
        };
        // E is the representative of c
        let me = match list_mask(&elist) {
            Some(m) => m,
            None => {
                return (false, empty_report());
            },
        };
        let mut v: usize = 0;
        while v < 512
            invariant
                v <= 512,
                me.len() == 512,
                self.rmask[c as int].len() == 512,
                forall|v2: int| 0 <= v2 < v ==> #[trigger] me@[v2] == self.rmask[c as int]@[v2],
            decreases 512 - v,
        {
            if me[v] != self.rmask[c][v] {
                return (false, empty_report());
            }
            v = v + 1;
        }
        let sy2 = self.sy.clone();
        let (ok, rep) = ip_prove(ip, order, vecs, e, wits, orcs, plan, split, rounds, sy2, opt, maxnodes, hardmax, secondmax, true);
        if !ok {
            return (false, rep);
        }
        let nr = ip.r as u8;
        proof {
            let k = self.reps[c as int]@;
            assert forall|j: int| 0 <= j < elist.len() implies k.contains(#[trigger] elist@[j]) by {
                let x = elist@[j] as int;
                assert(elist@.contains(x as u16));
                assert(me@[x]);
                assert(self.rmask[c as int]@[x]);
            }
            assert forall|j: int| 0 <= j < k.len() implies elist@.contains(#[trigger] k[j]) by {
                assert(self.reps[c as int]@[j] < 512);
                let x = k[j] as int;
                assert(k.contains(x as u16));
                assert(self.rmask[c as int]@[x]);
                assert(me@[x]);
            }
            // the point of the class is e[0]
            let (b0, qm0, tq0, iv0, rv0, fl0) = choose|b0: IpBuilt, qm0: QMap, tq0: Seq<u16>, iv0: Seq<u16>, rv0: Seq<u16>, fl0: Seq<u16>| #[trigger]
                ip_lift_with(ip, vecs@, e@, b0, qm0, tq0, iv0, rv0, fl0);
            assert(e@.len() == 1 && e@[0] != 0);
            lemma_point_list(e@, elist@);
            assert(elist@.contains(k[0]));
            let j0 = choose|j0: int| 0 <= j0 < elist@.len() && elist@[j0] == k[0];
            assert(seq![e@[0]].contains(elist@[j0]));
            assert(k[0] == e@[0]);
            if self.premise() {
                theorem_raise_lift(self.trows@, ip, vecs@, e@, elist@);
            }
        }
        let ghost g0 = *self;
        self.nl.set(c, nr);
        proof {
            assert(self.reps@ == g0.reps@ && self.tab@ == g0.tab@ && self.trows@ == g0.trows@ && self.lb@ == g0.lb@);
            if self.premise() {
                assert(g0.premise());
                assert(g0.lb_all());
                assert(g0.nl_all());
                assert forall|c3: int| 0 <= c3 < self.reps.len() implies lb_ok(
                    self.trows@,
                    #[trigger] self.reps[c3]@,
                    self.lb[c3] as int,
                ) by {
                    assert(lb_ok(g0.trows@, g0.reps[c3]@, g0.lb[c3] as int));
                }
                assert forall|c3: int| 0 <= c3 < self.reps.len() && #[trigger] self.nl[c3] > 0 implies self.reps[c3].len() == 1
                    && no_lift(self.trows@, self.reps[c3]@[0], self.nl[c3] as int) by {
                    assert(self.reps[c3] == g0.reps[c3]);
                    if c3 != c as int {
                        assert(self.nl[c3] == g0.nl[c3]);
                    }
                }
            }
        }
        (true, rep)
    }
}

} // verus!
