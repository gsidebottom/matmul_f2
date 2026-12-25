//! The dimension lemma for masks with any support s (pilot 2): an
//! independent family of masks inside s has at most |s| nonzero entries.
//! From it, rank subadditivity: a residual whose rows are combinations of
//! the c_l over the terms in s has rank at most |s|.  This is the soundness
//! of ckern's count test (`load`: rank T(X) <= u[X]).

use vstd::prelude::*;
use crate::linalg::*;
use crate::dim::*;
use crate::tight::*;

verus! {

/// No bit of x is outside s.
pub open spec fn within(x: u16, s: u16) -> bool {
    x & !s == 0u16
}

/// The number of bits of s below n.
pub open spec fn nbits(s: u16, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        nbits(s, n - 1) + if bit(s, n - 1) {
            1nat
        } else {
            0nat
        }
    }
}

proof fn lemma_count_nz_support(e: Seq<u16>, s: u16, n: int)
    requires
        0 <= n <= e.len(),
        forall|h: int| 0 <= h < n && !#[trigger] bit(s, h) ==> e[h] == 0,
    ensures
        count_nz(e, n) <= nbits(s, n),
    decreases n,
{
    if n > 0 {
        lemma_count_nz_support(e, s, n - 1);
    }
}

/// Combinations of masks inside s stay inside s.
pub proof fn lemma_comb_within(g: Seq<u16>, sel: u16, nn: int, s: u16)
    requires
        0 <= nn <= 16,
        nn <= g.len(),
        forall|h: int| 0 <= h < nn ==> within(#[trigger] g[h], s),
    ensures
        within(comb(g, sel, nn), s),
    decreases nn,
{
    if nn > 0 {
        lemma_comb_within(g, sel, nn - 1, s);
        let c = comb(g, sel, nn - 1);
        let x = g[nn - 1];
        assert((c & !s) == 0u16 && (x & !s) == 0u16 ==> ((c ^ x) & !s) == 0u16) by (bit_vector);
        assert((c & !s) == 0u16 ==> ((c ^ 0u16) & !s) == 0u16) by (bit_vector);
    } else {
        assert((0u16 & !s) == 0u16) by (bit_vector);
    }
}

proof fn reduce_s(e: Seq<u16>, s: u16, v: u16) -> (r: (u16, u16))
    requires
        e.len() == 16,
        forall|h: int| 0 <= h < 16 ==> (e[h] == 0 || lead(e[h], h)),
        forall|h: int| 0 <= h < 16 && !#[trigger] bit(s, h) ==> e[h] == 0,
        forall|h: int| 0 <= h < 16 ==> within(#[trigger] e[h], s),
        within(v, s),
    ensures
        within(r.0, s),
        v == r.0 ^ comb(e, r.1, 16),
        r.0 == 0 || exists|h: int| 0 <= h < 16 && bit(s, h) && lead(r.0, h) && e[h] == 0,
        v == 0 ==> r.0 == 0,
    decreases v,
{
    lemma_comb_zero(e, 16);
    if v == 0 {
        assert(0u16 == 0u16 ^ 0u16) by (bit_vector);
        (0u16, 0u16)
    } else {
        vstd::std_specs::bits::axiom_u16_leading_zeros(v);
        let lz = vstd::std_specs::bits::u16_leading_zeros(v);
        let th = sub(15u16, lz as u16);
        assert(lz < 16);
        assert((v >> th) & 1u16 != 0u16 && v >> sub(16, lz as u16) == 0 && lz < 16 ==> (v >> th) == 1u16)
            by (bit_vector)
            requires
                th == sub(15u16, lz as u16),
        ;
        assert((v & !s) == 0u16 && (v >> th) & 1u16 != 0u16 && th < 16 ==> (s >> th) & 1u16 == 1u16)
            by (bit_vector);
        let h = th as int;
        assert(lead(v, h));
        assert(bit(s, h));
        if e[h] == 0 {
            assert(v == v ^ 0u16) by (bit_vector);
            (v, 0u16)
        } else {
            let w = e[h];
            assert(lead(w, h));
            assert(within(w, s));
            assert((v >> th) == 1u16 && (w >> th) == 1u16 && th < 16 ==> (v ^ w) < v) by (bit_vector);
            assert((v & !s) == 0u16 && (w & !s) == 0u16 ==> ((v ^ w) & !s) == 0u16) by (bit_vector);
            let r2 = reduce_s(e, s, v ^ w);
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

proof fn echelon_count_s(k: Seq<u16>, m: int, s: u16, i: int, e: Seq<u16>, g: Seq<u16>)
    requires
        0 <= i <= m <= 15,
        m <= k.len(),
        forall|j: int| 0 <= j < m ==> within(#[trigger] k[j], s),
        indep0(k, m),
        e.len() == 16,
        g.len() == 16,
        forall|h: int| 0 <= h < 16 ==> (e[h] == 0 || lead(e[h], h)),
        forall|h: int| 0 <= h < 16 && !#[trigger] bit(s, h) ==> e[h] == 0,
        forall|h: int| 0 <= h < 16 ==> within(#[trigger] e[h], s),
        forall|h: int| 0 <= h < 16 ==> #[trigger] e[h] == comb(k, g[h], m),
        forall|h: int| 0 <= h < 16 ==> below(#[trigger] g[h], i),
        count_nz(e, 16) == count_nz(k, i),
    ensures
        count_nz(k, m) <= nbits(s, 16),
    decreases m - i,
{
    if i == m {
        lemma_count_nz_support(e, s, 16);
    } else {
        let ki = k[i];
        let r = reduce_s(e, s, ki);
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
            echelon_count_s(k, m, s, i + 1, e, g);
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
                let h = choose|h: int| 0 <= h < 16 && bit(s, h) && lead(v, h) && e[h] == 0;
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
                assert forall|h2: int| 0 <= h2 < 16 && !#[trigger] bit(s, h2) implies e2[h2] == 0 by {
                    assert(h2 != h);
                }
                echelon_count_s(k, m, s, i + 1, e2, g2);
            }
        }
    }
}

/// An independent family of masks inside s has at most nbits(s) nonzero entries.
pub proof fn lemma_indep_within(k: Seq<u16>, m: int, s: u16)
    requires
        0 <= m <= 15,
        m <= k.len(),
        forall|j: int| 0 <= j < m ==> within(#[trigger] k[j], s),
        indep0(k, m),
    ensures
        count_nz(k, m) <= nbits(s, 16),
{
    let e = Seq::new(16, |h: int| 0u16);
    let g = Seq::new(16, |h: int| 0u16);
    lemma_comb_zero(k, m);
    assert((0u16 >> 0u16) == 0u16) by (bit_vector);
    assert((0u16 & !s) == 0u16) by (bit_vector);
    lemma_count_nz_zeros(e, 16);
    lemma_count_nz_zeros(k, 0);
    echelon_count_s(k, m, s, 0, e, g);
}

/// Rank subadditivity: if the rows of R are combinations of the c_l with term masks inside s, rank R <= nbits(s).
pub proof fn lemma_rank_le(rr: Seq<u16>, c: Seq<u16>, r: int, mk: Seq<u16>, s: u16, bas: Seq<u16>, gk: Seq<u16>,
    gr: Seq<u16>, rk: nat)
    requires
        0 <= r <= 15,
        r <= c.len(),
        mk.len() == 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] rr[y] == comb(c, mk[y], r),
        forall|y: int| 0 <= y < 12 ==> within(#[trigger] mk[y], s),
        rank_witness(rr, bas, gk, gr, rk),
    ensures
        rk <= nbits(s, 16),
{
    lemma_comb_zero(c, r);
    let km = Seq::new(12, |h: int| if bas[h] == 0 { 0u16 } else { comb(mk, gk[h], 12) });
    assert forall|h: int| 0 <= h < 12 implies #[trigger] bas[h] == comb(c, km[h], r) by {
        if bas[h] != 0 {
            lemma_comb_compose(rr, mk, c, gk[h], 12, r);
        }
    }
    assert forall|h: int| 0 <= h < 12 implies within(#[trigger] km[h], s) by {
        if bas[h] != 0 {
            lemma_comb_within(mk, gk[h], 12, s);
        } else {
            assert((0u16 & !s) == 0u16) by (bit_vector);
        }
    }
    assert forall|h: int| 0 <= h < 12 implies (km[h] == 0u16 <==> bas[h] == 0u16) by {
    }
    assert forall|sel: u16| #[trigger] comb(km, sel, 12) == 0u16 implies forall|h: int|
        0 <= h < 12 && #[trigger] bit(sel, h) ==> km[h] == 0u16 by {
        lemma_comb_compose(bas, km, c, sel, 12, r);
        lemma_echelon_indep(bas, sel, 12);
    }
    assert(indep0(km, 12));
    lemma_indep_within(km, 12, s);
    lemma_count_nz_agree(km, bas, 12);
}

pub proof fn lemma_nbits_add(m: u16, l: int, n: int)
    requires
        0 <= l < 16,
        0 <= n <= 16,
        !bit(m, l),
    ensures
        nbits(m ^ (1u16 << (l as u16)), n) == nbits(m, n) + (if l < n { 1nat } else { 0nat }),
    decreases n,
{
    if n > 0 {
        lemma_nbits_add(m, l, n - 1);
        let tl = l as u16;
        let tn = (n - 1) as u16;
        assert(tl < 16 && tn < 16 ==> ((((m ^ (1u16 << tl)) >> tn) & 1u16 == 1u16) == (((m >> tn) & 1u16
            == 1u16) != (tn == tl)))) by (bit_vector);
    }
}

pub proof fn lemma_within_bits(x: u16, s: u16)
    requires
        forall|l: int| 0 <= l < 16 && #[trigger] bit(x, l) ==> bit(s, l),
    ensures
        within(x, s),
{
    assert(bit(x, 0) ==> bit(s, 0));
    assert(bit(x, 1) ==> bit(s, 1));
    assert(bit(x, 2) ==> bit(s, 2));
    assert(bit(x, 3) ==> bit(s, 3));
    assert(bit(x, 4) ==> bit(s, 4));
    assert(bit(x, 5) ==> bit(s, 5));
    assert(bit(x, 6) ==> bit(s, 6));
    assert(bit(x, 7) ==> bit(s, 7));
    assert(bit(x, 8) ==> bit(s, 8));
    assert(bit(x, 9) ==> bit(s, 9));
    assert(bit(x, 10) ==> bit(s, 10));
    assert(bit(x, 11) ==> bit(s, 11));
    assert(bit(x, 12) ==> bit(s, 12));
    assert(bit(x, 13) ==> bit(s, 13));
    assert(bit(x, 14) ==> bit(s, 14));
    assert(bit(x, 15) ==> bit(s, 15));
    assert((((x >> 0u16) & 1u16 == 1u16) ==> ((s >> 0u16) & 1u16 == 1u16)) && (((x >> 1u16) & 1u16 == 1u16) ==> ((s
        >> 1u16) & 1u16 == 1u16)) && (((x >> 2u16) & 1u16 == 1u16) ==> ((s >> 2u16) & 1u16 == 1u16)) && (((x
        >> 3u16) & 1u16 == 1u16) ==> ((s >> 3u16) & 1u16 == 1u16)) && (((x >> 4u16) & 1u16 == 1u16) ==> ((s
        >> 4u16) & 1u16 == 1u16)) && (((x >> 5u16) & 1u16 == 1u16) ==> ((s >> 5u16) & 1u16 == 1u16)) && (((x
        >> 6u16) & 1u16 == 1u16) ==> ((s >> 6u16) & 1u16 == 1u16)) && (((x >> 7u16) & 1u16 == 1u16) ==> ((s
        >> 7u16) & 1u16 == 1u16)) && (((x >> 8u16) & 1u16 == 1u16) ==> ((s >> 8u16) & 1u16 == 1u16)) && (((x
        >> 9u16) & 1u16 == 1u16) ==> ((s >> 9u16) & 1u16 == 1u16)) && (((x >> 10u16) & 1u16 == 1u16) ==> ((s
        >> 10u16) & 1u16 == 1u16)) && (((x >> 11u16) & 1u16 == 1u16) ==> ((s >> 11u16) & 1u16 == 1u16)) && (((x
        >> 12u16) & 1u16 == 1u16) ==> ((s >> 12u16) & 1u16 == 1u16)) && (((x >> 13u16) & 1u16 == 1u16) ==> ((s
        >> 13u16) & 1u16 == 1u16)) && (((x >> 14u16) & 1u16 == 1u16) ==> ((s >> 14u16) & 1u16 == 1u16)) && (((x
        >> 15u16) & 1u16 == 1u16) ==> ((s >> 15u16) & 1u16 == 1u16)) ==> (x & !s) == 0u16) by (bit_vector);
}

} // verus!
