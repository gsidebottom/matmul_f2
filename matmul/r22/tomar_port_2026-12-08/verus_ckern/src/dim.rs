//! Dimension over F2: an independent family of vectors with fewer than n
//! bits has at most n members.  This is the step of linear algebra that the
//! soundness of ckern's pruning rests on (rank subadditivity, the tight and
//! slack-1 rules); ckern itself has no code for it.
//!
//! The proof is rank9's echelon insertion run in ghost code: each vector of
//! the family is reduced by the echelon family built so far.  If one reduced
//! to 0, a selection of the family with sum 0 would contain it, against
//! independence; so each takes a new leading bit below n.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u16_leading_zeros, u16_leading_zeros};
use crate::linalg::*;

verus! {

/// No bit of x is at or above bit b.
pub open spec fn below(x: u16, b: int) -> bool {
    (x >> (b as u16)) == 0u16
}

/// The first m entries of k are independent: a selection with sum 0 selects none of them.
pub open spec fn indep(k: Seq<u16>, m: int) -> bool {
    forall|sel: u16| #[trigger] comb(k, sel, m) == 0u16 ==> forall|t: int| 0 <= t < m ==> !bit(sel, t)
}

/// A combination of combinations: if e[h] = comb(k, g[h]), then comb(e, sel) = comb(k, comb(g, sel)).
pub proof fn lemma_comb_compose(e: Seq<u16>, g: Seq<u16>, k: Seq<u16>, sel: u16, nn: int, m: int)
    requires
        0 <= nn <= 16,
        nn <= e.len(),
        nn <= g.len(),
        0 <= m <= 16,
        forall|h: int| 0 <= h < nn ==> #[trigger] e[h] == comb(k, g[h], m),
    ensures
        comb(e, sel, nn) == comb(k, comb(g, sel, nn), m),
    decreases nn,
{
    lemma_comb_zero(k, m);
    if nn > 0 {
        lemma_comb_compose(e, g, k, sel, nn - 1, m);
        let gp = comb(g, sel, nn - 1);
        if bit(sel, nn - 1) {
            lemma_comb_xor(k, gp, g[nn - 1], m);
        } else {
            lemma_comb_xor(k, gp, 0u16, m);
            assert(gp ^ 0u16 == gp) by (bit_vector);
        }
    }
}

/// A combination of vectors below bit b is below bit b.
pub proof fn lemma_comb_below(g: Seq<u16>, sel: u16, nn: int, b: int)
    requires
        0 <= nn <= 16,
        nn <= g.len(),
        0 <= b <= 15,
        forall|h: int| 0 <= h < nn ==> below(#[trigger] g[h], b),
    ensures
        below(comb(g, sel, nn), b),
    decreases nn,
{
    let tb = b as u16;
    if nn > 0 {
        lemma_comb_below(g, sel, nn - 1, b);
        let c = comb(g, sel, nn - 1);
        let x = g[nn - 1];
        assert((c >> tb) == 0u16 && (x >> tb) == 0u16 ==> ((c ^ x) >> tb) == 0u16) by (bit_vector);
        assert((c >> tb) == 0u16 ==> ((c ^ 0u16) >> tb) == 0u16) by (bit_vector);
    } else {
        assert((0u16 >> tb) == 0u16) by (bit_vector);
    }
}

proof fn lemma_count_nz_tail(e: Seq<u16>, n: int, nn: int)
    requires
        0 <= n <= nn <= e.len(),
        forall|h: int| n <= h < nn ==> e[h] == 0,
    ensures
        count_nz(e, nn) == count_nz(e, n),
    decreases nn,
{
    if nn > n {
        lemma_count_nz_tail(e, n, nn - 1);
    }
}

/// Reduce v by the echelon family e: v = r.0 + comb(e, r.1), and r.0 is 0 or has a leading bit where e has no
/// entry.
proof fn reduce(e: Seq<u16>, n: int, v: u16) -> (r: (u16, u16))
    requires
        0 <= n <= 15,
        e.len() == 16,
        forall|h: int| 0 <= h < 16 ==> (e[h] == 0 || lead(e[h], h)),
        forall|h: int| n <= h < 16 ==> e[h] == 0,
        below(v, n),
    ensures
        below(r.0, n),
        v == r.0 ^ comb(e, r.1, 16),
        r.0 == 0 || exists|h: int| 0 <= h < n && lead(r.0, h) && e[h] == 0,
        v == 0 ==> r.0 == 0,
    decreases v,
{
    lemma_comb_zero(e, 16);
    if v == 0 {
        assert(0u16 == 0u16 ^ 0u16) by (bit_vector);
        (0u16, 0u16)
    } else {
        axiom_u16_leading_zeros(v);
        let lz = u16_leading_zeros(v);
        let th = sub(15u16, lz as u16);
        let tn = n as u16;
        assert(lz < 16);
        assert((v >> th) & 1u16 != 0u16 && v >> sub(16, lz as u16) == 0 && lz < 16 ==> (v >> th) == 1u16)
            by (bit_vector)
            requires
                th == sub(15u16, lz as u16),
        ;
        assert((v >> tn) == 0u16 && (v >> th) & 1u16 != 0u16 && tn < 16 && th < 16 ==> th < tn)
            by (bit_vector);
        let h = th as int;
        assert(lead(v, h));
        if e[h] == 0 {
            assert(v == v ^ 0u16) by (bit_vector);
            (v, 0u16)
        } else {
            let w = e[h];
            assert(lead(w, h));
            assert((v >> th) == 1u16 && (w >> th) == 1u16 && th < 16 ==> (v ^ w) < v) by (bit_vector);
            assert((v >> tn) == 0u16 && (w >> tn) == 0u16 ==> ((v ^ w) >> tn) == 0u16) by (bit_vector);
            assert(below(w, n)) by {
                assert((w >> th) == 1u16 && th < tn && tn < 16 ==> (w >> tn) == 0u16) by (bit_vector);
            }
            let r2 = reduce(e, n, v ^ w);
            let bh = 1u16 << th;
            lemma_comb_xor(e, r2.1, bh, 16);
            lemma_comb_single(e, h, 16);
            let c = comb(e, r2.1, 16);
            let r0 = r2.0;
            assert((v ^ w) == r0 ^ c ==> v == r0 ^ (c ^ w)) by (bit_vector);
            (r2.0, r2.1 ^ bh)
        }
    }
}

/// The echelon insertion of k[i..m], with e the echelon family of k[0..i] and e[h] = comb(k, g[h]).
proof fn echelon_count(k: Seq<u16>, m: int, n: int, i: int, e: Seq<u16>, g: Seq<u16>)
    requires
        0 <= i <= m <= 15,
        0 <= n <= 15,
        m <= k.len(),
        forall|j: int| 0 <= j < m ==> below(#[trigger] k[j], n),
        indep(k, m),
        e.len() == 16,
        g.len() == 16,
        forall|h: int| 0 <= h < 16 ==> (e[h] == 0 || lead(e[h], h)),
        forall|h: int| n <= h < 16 ==> e[h] == 0,
        forall|h: int| 0 <= h < 16 ==> #[trigger] e[h] == comb(k, g[h], m),
        forall|h: int| 0 <= h < 16 ==> below(#[trigger] g[h], i),
        count_nz(e, 16) == i,
    ensures
        m <= n,
    decreases m - i,
{
    if i == m {
        lemma_count_nz_tail(e, n, 16);
        lemma_count_nz_bound(e, n);
    } else {
        let ki = k[i];
        let r = reduce(e, n, ki);
        let v = r.0;
        let gv = r.1;
        lemma_comb_compose(e, g, k, gv, 16, m);
        lemma_comb_below(g, gv, 16, i);
        let gg = comb(g, gv, 16);
        let ce = comb(k, gg, m);
        let bi = 1u16 << (i as u16);
        let ti = i as u16;
        lemma_comb_xor(k, gg, bi, m);
        lemma_comb_single(k, i, m);
        // the selection gg + bit i: it contains entry i, since gg is below bit i
        assert((gg >> ti) == 0u16 && ti < 16 ==> ((gg ^ (1u16 << ti)) >> ti) & 1u16 == 1u16) by (bit_vector);
        assert(bit(gg ^ bi, i));
        if v == 0 {
            // then k[i] = comb(k, gg): the selection gg + bit i has sum 0, against independence
            assert(ki == 0u16 ^ ce);
            assert(0u16 ^ ce == ce) by (bit_vector);
            assert(ce ^ ce == 0u16) by (bit_vector);
            assert(comb(k, gg ^ bi, m) == 0u16);
            assert(false);
        } else {
            let h = choose|h: int| 0 <= h < n && lead(v, h) && e[h] == 0;
            let e2 = e.update(h, v);
            let g2 = g.update(h, gg ^ bi);
            assert(v == ce ^ ki) by {
                assert(ki == v ^ ce ==> v == ce ^ ki) by (bit_vector);
            }
            lemma_count_nz_insert(e, h, v, 16);
            assert forall|h2: int| 0 <= h2 < 16 implies below(#[trigger] g2[h2], i + 1) by {
                let ti1 = (i + 1) as u16;
                if h2 == h {
                    assert((gg >> ti) == 0u16 && ti < 15 ==> ((gg ^ (1u16 << ti)) >> ti1) == 0u16) by (bit_vector)
                        requires
                            ti1 == ti + 1,
                    ;
                } else {
                    let x = g[h2];
                    assert((x >> ti) == 0u16 && ti < 15 ==> (x >> ti1) == 0u16) by (bit_vector)
                        requires
                            ti1 == ti + 1,
                    ;
                }
            }
            assert forall|h2: int| 0 <= h2 < 16 implies #[trigger] e2[h2] == comb(k, g2[h2], m) by {
                if h2 == h {
                    assert(e2[h2] == v);
                }
            }
            echelon_count(k, m, n, i + 1, e2, g2);
        }
    }
}

/// An independent family of m vectors below bit n has m <= n.
pub proof fn lemma_indep_le(k: Seq<u16>, m: int, n: int)
    requires
        0 <= m <= 15,
        0 <= n <= 15,
        m <= k.len(),
        forall|j: int| 0 <= j < m ==> below(#[trigger] k[j], n),
        indep(k, m),
    ensures
        m <= n,
{
    let e = Seq::new(16, |h: int| 0u16);
    let g = Seq::new(16, |h: int| 0u16);
    lemma_comb_zero(k, m);
    assert((0u16 >> 0u16) == 0u16) by (bit_vector);
    lemma_count_nz_zeros(e, 16);
    echelon_count(k, m, n, 0, e, g);
}

/// The nonzero entries among the first m of k are independent: a selection with sum 0 selects only zero entries.
pub open spec fn indep0(k: Seq<u16>, m: int) -> bool {
    forall|sel: u16| #[trigger] comb(k, sel, m) == 0u16 ==> forall|t: int| 0 <= t < m && #[trigger] bit(sel, t) ==> k[t] == 0u16
}

/// echelon_count, where zero entries are allowed and skipped.
proof fn echelon_count0(k: Seq<u16>, m: int, n: int, i: int, e: Seq<u16>, g: Seq<u16>)
    requires
        0 <= i <= m <= 15,
        0 <= n <= 15,
        m <= k.len(),
        forall|j: int| 0 <= j < m ==> below(#[trigger] k[j], n),
        indep0(k, m),
        e.len() == 16,
        g.len() == 16,
        forall|h: int| 0 <= h < 16 ==> (e[h] == 0 || lead(e[h], h)),
        forall|h: int| n <= h < 16 ==> e[h] == 0,
        forall|h: int| 0 <= h < 16 ==> #[trigger] e[h] == comb(k, g[h], m),
        forall|h: int| 0 <= h < 16 ==> below(#[trigger] g[h], i),
        count_nz(e, 16) == count_nz(k, i),
    ensures
        count_nz(k, m) <= n,
    decreases m - i,
{
    if i == m {
        lemma_count_nz_tail(e, n, 16);
        lemma_count_nz_bound(e, n);
    } else {
        let ki = k[i];
        let r = reduce(e, n, ki);
        let v = r.0;
        let gv = r.1;
        let ti = i as u16;
        if ki == 0 {
            assert forall|h2: int| 0 <= h2 < 16 implies below(#[trigger] g[h2], i + 1) by {
                let ti1 = (i + 1) as u16;
                let x = g[h2];
                assert((x >> ti) == 0u16 && ti < 15 ==> (x >> ti1) == 0u16) by (bit_vector)
                    requires
                        ti1 == ti + 1,
                ;
            }
            echelon_count0(k, m, n, i + 1, e, g);
        } else {
            lemma_comb_compose(e, g, k, gv, 16, m);
            lemma_comb_below(g, gv, 16, i);
            let gg = comb(g, gv, 16);
            let ce = comb(k, gg, m);
            let bi = 1u16 << ti;
            lemma_comb_xor(k, gg, bi, m);
            lemma_comb_single(k, i, m);
            assert((gg >> ti) == 0u16 && ti < 16 ==> ((gg ^ (1u16 << ti)) >> ti) & 1u16 == 1u16) by (bit_vector);
            assert(bit(gg ^ bi, i));
            if v == 0 {
                assert(ki == 0u16 ^ ce);
                assert(0u16 ^ ce == ce) by (bit_vector);
                assert(ce ^ ce == 0u16) by (bit_vector);
                assert(comb(k, gg ^ bi, m) == 0u16);
                assert(false);
            } else {
                let h = choose|h: int| 0 <= h < n && lead(v, h) && e[h] == 0;
                let e2 = e.update(h, v);
                let g2 = g.update(h, gg ^ bi);
                assert(v == ce ^ ki) by {
                    assert(ki == v ^ ce ==> v == ce ^ ki) by (bit_vector);
                }
                lemma_count_nz_insert(e, h, v, 16);
                assert forall|h2: int| 0 <= h2 < 16 implies below(#[trigger] g2[h2], i + 1) by {
                    let ti1 = (i + 1) as u16;
                    if h2 == h {
                        assert((gg >> ti) == 0u16 && ti < 15 ==> ((gg ^ (1u16 << ti)) >> ti1) == 0u16)
                            by (bit_vector)
                            requires
                                ti1 == ti + 1,
                        ;
                    } else {
                        let x = g[h2];
                        assert((x >> ti) == 0u16 && ti < 15 ==> (x >> ti1) == 0u16) by (bit_vector)
                            requires
                                ti1 == ti + 1,
                        ;
                    }
                }
                assert forall|h2: int| 0 <= h2 < 16 implies #[trigger] e2[h2] == comb(k, g2[h2], m) by {
                    if h2 == h {
                        assert(e2[h2] == v);
                    }
                }
                echelon_count0(k, m, n, i + 1, e2, g2);
            }
        }
    }
}

/// A family of m vectors below bit n whose nonzero entries are independent has at most n nonzero entries.
pub proof fn lemma_indep0_le(k: Seq<u16>, m: int, n: int)
    requires
        0 <= m <= 15,
        0 <= n <= 15,
        m <= k.len(),
        forall|j: int| 0 <= j < m ==> below(#[trigger] k[j], n),
        indep0(k, m),
    ensures
        count_nz(k, m) <= n,
{
    let e = Seq::new(16, |h: int| 0u16);
    let g = Seq::new(16, |h: int| 0u16);
    lemma_comb_zero(k, m);
    assert((0u16 >> 0u16) == 0u16) by (bit_vector);
    lemma_count_nz_zeros(e, 16);
    lemma_count_nz_zeros(k, 0);
    echelon_count0(k, m, n, 0, e, g);
}

} // verus!
