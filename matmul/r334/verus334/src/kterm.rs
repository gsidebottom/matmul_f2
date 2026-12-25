//! Terms up to 32 (full ckern, stage 2): sums over terms as recursive xors,
//! decompositions and the contraction T(X), residuals over a set of assigned
//! terms (a u32, as ckern's `assigned`), and the compression of the terms
//! that reach X into a short list, through which the u16 lemmas apply.

use vstd::prelude::*;
use crate::linalg::*;
use crate::dim::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dotn, dot, trow, tcol, tx};
#[cfg(verus_keep_ghost)]
use crate::tight::{lemma_comb_agree, lemma_echelon_indep, lemma_count_nz_agree};
#[cfg(verus_keep_ghost)]
use crate::tensor::lemma_comb_low_bits;

verus! {

/// The xor of f(t) over t in [lo, hi).
pub open spec fn tsum(f: spec_fn(int) -> u16, lo: int, hi: int) -> u16
    decreases hi - lo,
{
    if hi <= lo {
        0u16
    } else {
        tsum(f, lo, hi - 1) ^ f(hi - 1)
    }
}

pub proof fn lemma_tsum_agree(f: spec_fn(int) -> u16, g: spec_fn(int) -> u16, lo: int, hi: int)
    requires
        forall|t: int| lo <= t < hi ==> #[trigger] f(t) == g(t),
    ensures
        tsum(f, lo, hi) == tsum(g, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_tsum_agree(f, g, lo, hi - 1);
    }
}

pub proof fn lemma_tsum_xor(f: spec_fn(int) -> u16, g: spec_fn(int) -> u16, h: spec_fn(int) -> u16, lo: int, hi: int)
    requires
        forall|t: int| lo <= t < hi ==> #[trigger] h(t) == f(t) ^ g(t),
    ensures
        tsum(h, lo, hi) == tsum(f, lo, hi) ^ tsum(g, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_tsum_xor(f, g, h, lo, hi - 1);
        let p = tsum(f, lo, hi - 1);
        let q = tsum(g, lo, hi - 1);
        let x = f(hi - 1);
        let y = g(hi - 1);
        assert((p ^ q) ^ (x ^ y) == (p ^ x) ^ (q ^ y)) by (bit_vector);
    } else {
        assert(0u16 == 0u16 ^ 0u16) by (bit_vector);
    }
}

pub proof fn lemma_tsum_zero(f: spec_fn(int) -> u16, lo: int, hi: int)
    requires
        forall|t: int| lo <= t < hi ==> #[trigger] f(t) == 0u16,
    ensures
        tsum(f, lo, hi) == 0u16,
    decreases hi - lo,
{
    if hi > lo {
        lemma_tsum_zero(f, lo, hi - 1);
        assert(0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
}

/// The contribution of term t to row y of slice x.
pub open spec fn sterm(a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, x: int, y: int) -> spec_fn(int) -> u16 {
    |t: int| if bit(a[t], x) && bit(b[t], y) { c[t] } else { 0u16 }
}

/// The contribution of term t to row y of T(X), over the first n slices.
pub open spec fn xterm(a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, xx: u16, y: int, n: int) -> spec_fn(int) -> u16 {
    |t: int| if dotn(a[t], xx, n) && bit(b[t], y) { c[t] } else { 0u16 }
}

/// The r terms (a, b, c) are a decomposition of the target (r <= 32).
pub open spec fn is_decomp32(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    &&& ts.len() == 108
    &&& r <= a.len()
    &&& r <= b.len()
    &&& r <= c.len()
    &&& forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 12 ==> #[trigger] trow(ts, x, y) == tsum(sterm(a, b, c, x, y), 0, r)
}

/// The contribution of term t to row y of T(X), over all terms.
pub open spec fn fterm(a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, xx: u16, y: int) -> spec_fn(int) -> u16 {
    |t: int| if dot(a[t], xx) && bit(b[t], y) { c[t] } else { 0u16 }
}

/// The r terms (a, b, c), b and c nonzero 12-bit vectors, give T(X) for every functional X in [1, xl).
pub open spec fn decomp_on(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, xl: int) -> bool {
    &&& b.len() == r
    &&& c.len() == r
    &&& forall|t: int| 0 <= t < r ==> 1 <= #[trigger] b[t] < 4096 && 1 <= c[t] < 4096
    &&& forall|xx: u16, y: int| 1 <= xx < xl && 0 <= y < 12 ==> #[trigger] tx(ts, xx, y) == tsum(fterm(a, b, c, xx, y), 0, r)
}

/// The unit vector of slice i.
pub open spec fn unit16(i: int) -> u16 {
    1u16 << (i as u16)
}

/// Every slice whose unit vector is not a functional of the search (not below xl) is zero.
pub open spec fn outer_slices_zero(ts: Seq<u16>, xl: int) -> bool {
    forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 12 && xl <= unit16(i) as int ==> #[trigger] trow(ts, i, y) == 0u16
}

/// With 512 functionals every unit vector is one of them.
pub proof fn lemma_outer_slices_zero_512(ts: Seq<u16>)
    ensures
        outer_slices_zero(ts, 512),
{
    assert forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 12 && 512 <= unit16(i) as int implies #[trigger] trow(ts, i, y)
        == 0u16 by {
        let iu = i as u16;
        assert(iu < 9 ==> (1u16 << iu) <= 256u16) by (bit_vector);
    }
}

/// The dot product with the unit vector of i is bit i (over the first n slices).
pub proof fn lemma_dotn_unit(a: u16, i: int, n: int)
    requires
        0 <= i < 16,
        0 <= n <= 16,
    ensures
        dotn(a, unit16(i), n) == (i < n && bit(a, i)),
    decreases n,
{
    if n > 0 {
        lemma_dotn_unit(a, i, n - 1);
        let iu = i as u16;
        let j = (n - 1) as u16;
        assert(iu < 16 && j < 16 ==> (((1u16 << iu) >> j) & 1u16 == 1u16 <==> iu == j)) by (bit_vector);
    }
}

/// T(X) for every functional X in [1, xl) gives a decomposition when the other slices are zero.
pub proof fn lemma_decomp_on_full(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, xl: int)
    requires
        decomp_on(ts, a, b, c, r, xl),
        ts.len() == 108,
        r <= a.len(),
        xl <= 512,
        forall|t: int| 0 <= t < r ==> #[trigger] a[t] < xl,
        outer_slices_zero(ts, xl),
    ensures
        is_decomp32(ts, a, b, c, r),
{
    assert forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 12 implies #[trigger] trow(ts, x, y) == tsum(
        sterm(a, b, c, x, y),
        0,
        r,
    ) by {
        let k = unit16(x);
        let xu = x as u16;
        assert(xu < 9 ==> 1u16 <= (1u16 << xu) && (1u16 << xu) <= 256u16) by (bit_vector);
        if (k as int) < xl {
            // X = e_x is a functional of the search
            assert(tx(ts, k, y) == tsum(fterm(a, b, c, k, y), 0, r));
            lemma_comb_single(tcol(ts, y), x, 9);
            assert(tx(ts, k, y) == trow(ts, x, y));
            assert forall|t: int| 0 <= t < r implies #[trigger] fterm(a, b, c, k, y)(t) == sterm(a, b, c, x, y)(t) by {
                lemma_dotn_unit(a[t], x, 9);
            }
            lemma_tsum_agree(fterm(a, b, c, k, y), sterm(a, b, c, x, y), 0, r);
        } else {
            // no first factor has bit x, and slice x of the target is zero
            assert forall|t: int| 0 <= t < r implies #[trigger] sterm(a, b, c, x, y)(t) == 0u16 by {
                let at = a[t];
                assert(at < (1u16 << xu) && xu < 16 ==> (at >> xu) & 1u16 == 0u16) by (bit_vector);
            }
            lemma_tsum_zero(sterm(a, b, c, x, y), 0, r);
        }
    }
}

pub proof fn lemma_sel_xor(p: bool, q: bool, c: u16)
    ensures
        (if p { c } else { 0u16 }) ^ (if q { c } else { 0u16 }) == (if p != q { c } else { 0u16 }),
{
    assert(c ^ c == 0u16 && c ^ 0u16 == c && 0u16 ^ c == c && 0u16 ^ 0u16 == 0u16) by (bit_vector);
}

proof fn lemma_contract_n(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, xx: u16, y: int, n: int)
    requires
        is_decomp32(ts, a, b, c, r),
        0 <= r,
        0 <= y < 12,
        0 <= n <= 9,
    ensures
        comb(tcol(ts, y), xx, n) == tsum(xterm(a, b, c, xx, y, n), 0, r),
    decreases n,
{
    if n == 0 {
        lemma_tsum_zero(xterm(a, b, c, xx, y, 0), 0, r);
    } else {
        lemma_contract_n(ts, a, b, c, r, xx, y, n - 1);
        let f = xterm(a, b, c, xx, y, n - 1);
        let g = sterm(a, b, c, n - 1, y);
        let h = xterm(a, b, c, xx, y, n);
        let p = comb(tcol(ts, y), xx, n - 1);
        if bit(xx, n - 1) {
            assert(trow(ts, n - 1, y) == tsum(g, 0, r));
            assert forall|t: int| 0 <= t < r implies #[trigger] h(t) == f(t) ^ g(t) by {
                lemma_sel_xor(dotn(a[t], xx, n - 1) && bit(b[t], y), bit(a[t], n - 1) && bit(b[t], y), c[t]);
            }
            lemma_tsum_xor(f, g, h, 0, r);
        } else {
            assert(p ^ 0u16 == p) by (bit_vector);
            assert forall|t: int| 0 <= t < r implies #[trigger] h(t) == f(t) by {
            }
            lemma_tsum_agree(h, f, 0, r);
        }
    }
}

/// For a decomposition, row y of T(X) is the sum of the terms that reach it.
pub proof fn lemma_contract32(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, xx: u16, y: int)
    requires
        is_decomp32(ts, a, b, c, r),
        0 <= r,
        0 <= y < 12,
    ensures
        tx(ts, xx, y) == tsum(xterm(a, b, c, xx, y, 9), 0, r),
{
    lemma_contract_n(ts, a, b, c, r, xx, y, 9);
}

/// Bit t of the set of assigned terms.
pub open spec fn abit(asg: u32, t: int) -> bool {
    (asg >> (t as u32)) & 1u32 == 1u32
}

/// The contribution of term t to row y of the residual of X: assigned (inside == true) or not.
pub open spec fn aterm(a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, asg: u32, inside: bool, xx: u16, y: int) -> spec_fn(int)
    -> u16 {
    |t: int| if abit(asg, t) == inside && dot(a[t], xx) && bit(b[t], y) { c[t] } else { 0u16 }
}

/// Row y of the residual of X after the assigned terms.
pub open spec fn resid32(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, asg: u32, xx: u16, y: int, r: int) -> u16 {
    tx(ts, xx, y) ^ tsum(aterm(a, b, c, asg, true, xx, y), 0, r)
}

/// b2, c2 complete the assigned terms of b, c with nonzero 12-bit vectors.
pub open spec fn completes32(b: Seq<u16>, c: Seq<u16>, asg: u32, b2: Seq<u16>, c2: Seq<u16>, r: int) -> bool {
    &&& b2.len() == r
    &&& c2.len() == r
    &&& forall|t: int| 0 <= t < r && abit(asg, t) ==> #[trigger] b2[t] == b[t]
    &&& forall|t: int| 0 <= t < r && abit(asg, t) ==> #[trigger] c2[t] == c[t]
    &&& forall|t: int| 0 <= t < r ==> 1 <= #[trigger] b2[t] < 4096
    &&& forall|t: int| 0 <= t < r ==> 1 <= #[trigger] c2[t] < 4096
}

/// For a decomposition completing the assigned terms, the residual is the sum of the unassigned terms that reach X.
pub proof fn lemma_resid32_rest(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, asg: u32, b2: Seq<u16>, c2:
    Seq<u16>, r: int, xx: u16, y: int)
    requires
        0 <= r <= 32,
        r <= a.len(),
        r <= b.len(),
        r <= c.len(),
        completes32(b, c, asg, b2, c2, r),
        is_decomp32(ts, a, b2, c2, r),
        0 <= y < 12,
    ensures
        resid32(ts, a, b, c, asg, xx, y, r) == tsum(aterm(a, b2, c2, asg, false, xx, y), 0, r),
{
    lemma_contract32(ts, a, b2, c2, r, xx, y);
    let all = xterm(a, b2, c2, xx, y, 9);
    let fin = aterm(a, b2, c2, asg, true, xx, y);
    let fout = aterm(a, b2, c2, asg, false, xx, y);
    let fin1 = aterm(a, b, c, asg, true, xx, y);
    assert forall|t: int| 0 <= t < r implies #[trigger] all(t) == fin(t) ^ fout(t) by {
        let v = c2[t];
        assert(v ^ 0u16 == v && 0u16 ^ v == v && 0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
    lemma_tsum_xor(fin, fout, all, 0, r);
    assert forall|t: int| 0 <= t < r implies #[trigger] fin1(t) == fin(t) by {
        if abit(asg, t) {
            assert(b2[t] == b[t] && c2[t] == c[t]);
        }
    }
    lemma_tsum_agree(fin1, fin, 0, r);
    let p = tsum(fin, 0, r);
    let q = tsum(fout, 0, r);
    assert((p ^ q) ^ p == q) by (bit_vector);
}

/// The number of t < n with p(t).
pub open spec fn ccount(p: spec_fn(int) -> bool, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        ccount(p, n - 1) + if p(n - 1) {
            1nat
        } else {
            0nat
        }
    }
}

/// The values cv(t) of the t < n with p(t), in order.
pub open spec fn clist(p: spec_fn(int) -> bool, cv: spec_fn(int) -> u16, n: int) -> Seq<u16>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if p(n - 1) {
        clist(p, cv, n - 1).push(cv(n - 1))
    } else {
        clist(p, cv, n - 1)
    }
}

/// The positions in clist of the t < n with p(t) and bb(t).
pub open spec fn cmask(p: spec_fn(int) -> bool, bb: spec_fn(int) -> bool, n: int) -> u16
    decreases n,
{
    if n <= 0 {
        0u16
    } else if p(n - 1) {
        cmask(p, bb, n - 1) ^ (if bb(n - 1) { 1u16 << (ccount(p, n - 1) as u16) } else { 0u16 })
    } else {
        cmask(p, bb, n - 1)
    }
}

pub proof fn lemma_clist_len(p: spec_fn(int) -> bool, cv: spec_fn(int) -> u16, n: int)
    requires
        0 <= n,
    ensures
        clist(p, cv, n).len() == ccount(p, n),
    decreases n,
{
    if n > 0 {
        lemma_clist_len(p, cv, n - 1);
    }
}

pub proof fn lemma_ccount_bound(p: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
    ensures
        ccount(p, n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_ccount_bound(p, n - 1);
    }
}

/// The mask has no bit at or above the count.
pub proof fn lemma_cmask_below(p: spec_fn(int) -> bool, bb: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
        ccount(p, n) <= 15,
    ensures
        below(cmask(p, bb, n), ccount(p, n) as int),
    decreases n,
{
    if n > 0 {
        lemma_cmask_below(p, bb, n - 1);
        let m = cmask(p, bb, n - 1);
        let k = ccount(p, n - 1) as u16;
        if p(n - 1) {
            let k1 = (k + 1) as u16;
            assert(k < 15 && (m >> k) == 0u16 ==> ((m ^ (1u16 << k)) >> k1) == 0u16 && ((m ^ 0u16) >> k1) == 0u16)
                by (bit_vector)
                requires
                    k1 == k + 1,
            ;
        }
    } else {
        assert((0u16 >> 0u16) == 0u16) by (bit_vector);
    }
}

/// The compression: the sum over the t < n with p(t) and bb(t) of cv(t) is a combination of the short list.
pub proof fn lemma_compress(p: spec_fn(int) -> bool, bb: spec_fn(int) -> bool, cv: spec_fn(int) -> u16, n: int)
    requires
        0 <= n,
        ccount(p, n) <= 15,
    ensures
        tsum(|t: int| if p(t) && bb(t) { cv(t) } else { 0u16 }, 0, n) == comb(clist(p, cv, n), cmask(p, bb, n),
            ccount(p, n) as int),
    decreases n,
{
    let f = |t: int| if p(t) && bb(t) { cv(t) } else { 0u16 };
    if n == 0 {
        lemma_comb_zero(clist(p, cv, 0), 0);
    } else {
        lemma_compress(p, bb, cv, n - 1);
        let l0 = clist(p, cv, n - 1);
        let m0 = cmask(p, bb, n - 1);
        let k = ccount(p, n - 1) as int;
        lemma_clist_len(p, cv, n - 1);
        let s0 = tsum(f, 0, n - 1);
        if p(n - 1) {
            let l1 = clist(p, cv, n);
            let m1 = cmask(p, bb, n);
            let tk = k as u16;
            lemma_cmask_below(p, bb, n - 1);
            // m1 agrees with m0 below k, and has bit k when bb(n - 1)
            assert forall|j: int| 0 <= j < k implies #[trigger] bit(m1, j) == bit(m0, j) by {
                let tj = j as u16;
                assert(tj < tk && tk < 16 ==> ((((m0 ^ (1u16 << tk)) >> tj) & 1u16 == 1u16) == ((m0 >> tj) & 1u16
                    == 1u16)) && ((((m0 ^ 0u16) >> tj) & 1u16 == 1u16) == ((m0 >> tj) & 1u16 == 1u16))) by (bit_vector);
            }
            assert(bit(m1, k) == bb(n - 1)) by {
                assert(tk < 16 && (m0 >> tk) == 0u16 ==> (((m0 ^ (1u16 << tk)) >> tk) & 1u16 == 1u16) && !(((m0
                    ^ 0u16) >> tk) & 1u16 == 1u16)) by (bit_vector);
            }
            lemma_comb_low_bits(l1, m1, m0, k);
            assert forall|j: int| 0 <= j < k implies l1[j] == l0[j] by {
            }
            lemma_comb_agree(l1, l0, m0, k);
            let x = cv(n - 1);
            assert(s0 ^ (if bb(n - 1) { x } else { 0u16 }) == comb(l1, m1, k + 1));
        } else {
            assert(s0 ^ 0u16 == s0) by (bit_vector);
        }
    }
}

/// Rank subadditivity with the support below bit n: if the rows of R are combinations of c with masks below n,
/// then rank R <= n.
pub proof fn lemma_rank_le_below(rr: Seq<u16>, c: Seq<u16>, n: int, mk: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, gr:
    Seq<u16>, rk: nat)
    requires
        0 <= n <= 15,
        n <= c.len(),
        mk.len() == 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] rr[y] == comb(c, mk[y], n),
        forall|y: int| 0 <= y < 12 ==> below(#[trigger] mk[y], n),
        rank_witness(rr, bas, gk, gr, rk),
    ensures
        rk <= n,
{
    lemma_comb_zero(c, n);
    let km = Seq::new(12, |h: int| if bas[h] == 0 { 0u16 } else { comb(mk, gk[h], 12) });
    assert forall|h: int| 0 <= h < 12 implies #[trigger] bas[h] == comb(c, km[h], n) by {
        if bas[h] != 0 {
            lemma_comb_compose(rr, mk, c, gk[h], 12, n);
        }
    }
    assert forall|h: int| 0 <= h < 12 implies below(#[trigger] km[h], n) by {
        if bas[h] != 0 {
            lemma_comb_below(mk, gk[h], 12, n);
        } else {
            let tn = n as u16;
            assert((0u16 >> tn) == 0u16) by (bit_vector);
        }
    }
    assert forall|h: int| 0 <= h < 12 implies (km[h] == 0u16 <==> bas[h] == 0u16) by {
    }
    assert forall|sel: u16| #[trigger] comb(km, sel, 12) == 0u16 implies forall|h: int|
        0 <= h < 12 && #[trigger] bit(sel, h) ==> km[h] == 0u16 by {
        lemma_comb_compose(bas, km, c, sel, 12, n);
        lemma_echelon_indep(bas, sel, 12);
    }
    assert(indep0(km, 12));
    lemma_indep0_le(km, 12, n);
    lemma_count_nz_agree(km, bas, 12);
}

/// The unassigned terms that reach X.
pub open spec fn reaches(a: Seq<u16>, asg: u32, xx: u16) -> spec_fn(int) -> bool {
    |t: int| !abit(asg, t) && dot(a[t], xx)
}

/// For a decomposition completing the assigned terms, the residual of X has rank at most the number of unassigned
/// terms that reach X (the soundness of ckern's count test).
pub proof fn lemma_count_sound32(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, asg: u32, b2: Seq<u16>, c2:
    Seq<u16>, r: int, xx: u16, row: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, rk: nat)
    requires
        0 <= r <= 32,
        r <= a.len(),
        r <= b.len(),
        r <= c.len(),
        completes32(b, c, asg, b2, c2, r),
        is_decomp32(ts, a, b2, c2, r),
        row.len() == 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] row[y] == resid32(ts, a, b, c, asg, xx, y, r),
        rank_witness(row, bas, gk, gr, rk),
    ensures
        rk <= ccount(reaches(a, asg, xx), r),
{
    let p = reaches(a, asg, xx);
    let u = ccount(p, r);
    lemma_count_nz_bound(bas, 12);
    if u <= 15 {
        let cv = |t: int| c2[t];
        let lst = clist(p, cv, r);
        let mk = Seq::new(12, |y: int| cmask(p, |t: int| bit(b2[t], y), r));
        lemma_clist_len(p, cv, r);
        assert forall|y: int| 0 <= y < 12 implies #[trigger] row[y] == comb(lst, mk[y], u as int) by {
            lemma_resid32_rest(ts, a, b, c, asg, b2, c2, r, xx, y);
            let bb = |t: int| bit(b2[t], y);
            lemma_compress(p, bb, cv, r);
            let f1 = aterm(a, b2, c2, asg, false, xx, y);
            let f2 = |t: int| if p(t) && bb(t) { cv(t) } else { 0u16 };
            assert forall|t: int| 0 <= t < r implies #[trigger] f1(t) == f2(t) by {
            }
            lemma_tsum_agree(f1, f2, 0, r);
        }
        assert forall|y: int| 0 <= y < 12 implies below(#[trigger] mk[y], u as int) by {
            lemma_cmask_below(p, |t: int| bit(b2[t], y), r);
        }
        lemma_rank_le_below(row, lst, u as int, mk, bas, gk, gr, rk);
    }
}

} // verus!
