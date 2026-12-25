//! The rule behind ckern's tight functionals, on the row side: if the rows of
//! a residual R are combinations of u vectors c, as they are when u terms
//! b_t c_t^T are still to come, and R has rank u, then every c_t lies in the
//! row space of R.  ckern keeps for such a term only the c in that row space
//! (`count` and `list`, the mask row_c of a tight functional).

use vstd::prelude::*;
use crate::linalg::*;
use crate::dim::*;

verus! {

/// comb only reads the first n entries.
pub proof fn lemma_comb_agree(v1: Seq<u16>, v2: Seq<u16>, sel: u16, n: int)
    requires
        0 <= n,
        n <= v1.len(),
        n <= v2.len(),
        forall|j: int| 0 <= j < n ==> v1[j] == v2[j],
    ensures
        comb(v1, sel, n) == comb(v2, sel, n),
    decreases n,
{
    if n > 0 {
        lemma_comb_agree(v1, v2, sel, n - 1);
    }
}

/// count_nz only sees which entries are zero.
pub proof fn lemma_count_nz_agree(v1: Seq<u16>, v2: Seq<u16>, n: int)
    requires
        0 <= n,
        n <= v1.len(),
        n <= v2.len(),
        forall|j: int| 0 <= j < n ==> (v1[j] == 0 <==> v2[j] == 0),
    ensures
        count_nz(v1, n) == count_nz(v2, n),
    decreases n,
{
    if n > 0 {
        lemma_count_nz_agree(v1, v2, n - 1);
    }
}

/// The nonzero entries of an echelon family are independent.
pub proof fn lemma_echelon_indep(bas: Seq<u16>, sel: u16, n: int)
    requires
        0 <= n <= 15,
        n <= bas.len(),
        forall|h: int| 0 <= h < n ==> (bas[h] == 0 || lead(bas[h], h)),
        comb(bas, sel, n) == 0u16,
    ensures
        forall|h: int| 0 <= h < n && #[trigger] bit(sel, h) ==> bas[h] == 0u16,
    decreases n,
{
    if n > 0 {
        let tn1 = (n - 1) as u16;
        assert forall|h: int| 0 <= h < n - 1 implies below(#[trigger] bas[h], n - 1) by {
            let x = bas[h];
            if x == 0 {
                assert((0u16 >> tn1) == 0u16) by (bit_vector);
            } else {
                let th = h as u16;
                assert((x >> th) == 1u16 && th < tn1 && tn1 < 16 ==> (x >> tn1) == 0u16) by (bit_vector);
            }
        }
        lemma_comb_below(bas, sel, n - 1, n - 1);
        let c = comb(bas, sel, n - 1);
        if bit(sel, n - 1) && bas[n - 1] != 0 {
            let x = bas[n - 1];
            assert(lead(x, n - 1));
            assert((c >> tn1) == 0u16 && (x >> tn1) == 1u16 ==> (c ^ x) != 0u16) by (bit_vector);
            assert(false);
        } else {
            assert(c ^ 0u16 == c) by (bit_vector);
            lemma_echelon_indep(bas, sel, n - 1);
        }
    }
}

/// If R's rows are combinations of the u vectors c (R[y] = comb(c, mk[y])) and R has rank u, every c[t] is a
/// combination of the echelon family bas of R, so it lies in the row space of R.
pub proof fn lemma_tight_row(rr: Seq<u16>, c: Seq<u16>, u: int, mk: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, gr:
    Seq<u16>, t: int)
    requires
        0 <= u <= 15,
        u <= c.len(),
        mk.len() == 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] rr[y] == comb(c, mk[y], u),
        forall|y: int| 0 <= y < 12 ==> below(#[trigger] mk[y], u),
        rank_witness(rr, bas, gk, gr, u as nat),
        0 <= t < u,
    ensures
        exists|sel: u16| c[t] == comb(bas, sel, 12),
{
    if !(exists|sel: u16| c[t] == comb(bas, sel, 12)) {
        let ct = c[t];
        let tt = t as u16;
        let bt = 1u16 << tt;
        lemma_comb_zero(bas, 12);
        lemma_comb_zero(c, u);
        assert(ct != 0u16) by {
            assert(c[t] != comb(bas, 0u16, 12));
        }
        // the masks, over c, of the entries of bas and of c[t]
        let km = Seq::new(13, |h: int| if h < 12 { if bas[h] == 0 { 0u16 } else { comb(mk, gk[h], 12) } } else { bt });
        let vv = Seq::new(13, |h: int| if h < 12 { bas[h] } else { ct });
        lemma_comb_single(c, t, u);
        assert forall|h: int| 0 <= h < 13 implies #[trigger] vv[h] == comb(c, km[h], u) by {
            if h < 12 && bas[h] != 0 {
                lemma_comb_compose(rr, mk, c, gk[h], 12, u);
            }
        }
        assert forall|h: int| 0 <= h < 13 implies below(#[trigger] km[h], u) by {
            if h < 12 && bas[h] != 0 {
                lemma_comb_below(mk, gk[h], 12, u);
            } else if h < 12 {
                let tu = u as u16;
                assert((0u16 >> tu) == 0u16) by (bit_vector);
            } else {
                let tu = u as u16;
                assert(tt < tu && tu < 16 ==> ((1u16 << tt) >> tu) == 0u16) by (bit_vector);
            }
        }
        // km[h] is zero exactly when vv[h] is
        assert forall|h: int| 0 <= h < 13 implies (km[h] == 0u16 <==> vv[h] == 0u16) by {
            if h == 12 {
                assert(tt < 16 ==> (1u16 << tt) != 0u16) by (bit_vector);
            }
        }
        // the nonzero entries of vv are independent
        assert forall|sel: u16| #[trigger] comb(vv, sel, 13) == 0u16 implies forall|h: int|
            0 <= h < 13 && #[trigger] bit(sel, h) ==> vv[h] == 0u16 by {
            lemma_comb_agree(vv, bas, sel, 12);
            let cb = comb(bas, sel, 12);
            if bit(sel, 12) {
                assert(cb ^ ct == 0u16 ==> ct == cb) by (bit_vector);
                assert(false);
            } else {
                assert(cb ^ 0u16 == cb) by (bit_vector);
                lemma_echelon_indep(bas, sel, 12);
            }
        }
        // so are those of km
        assert forall|sel: u16| #[trigger] comb(km, sel, 13) == 0u16 implies forall|h: int|
            0 <= h < 13 && #[trigger] bit(sel, h) ==> km[h] == 0u16 by {
            lemma_comb_compose(vv, km, c, sel, 13, u);
            assert(comb(vv, sel, 13) == 0u16);
        }
        assert(indep0(km, 13));
        lemma_indep0_le(km, 13, u);
        // count: the twelve entries of km agree with bas on being zero, and the thirteenth is nonzero
        lemma_count_nz_agree(km, bas, 12);
        assert(count_nz(km, 13) == count_nz(km, 12) + 1);
        assert(false);
    }
}

} // verus!
