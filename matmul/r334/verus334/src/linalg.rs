//! Linear algebra over F2 on 12-bit vectors: the rank of a 12x12 matrix, as
//! ckern's rank12 (`ckern_lib.rs` lines 38-54) computes it.
//!
//! A vector is a u16 below 4096; addition is xor.  A matrix is 12 rows.  The
//! rank is shown by a witness: an echelon family (entry h is 0 or has its
//! leading bit at h), each entry a combination of the rows, each row a
//! combination of the entries, and the number of nonzero entries.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u16_leading_zeros, u16_leading_zeros};

verus! {

/// Bit s of k is set.
pub open spec fn bit(k: u16, s: int) -> bool {
    (k >> (s as u16)) & 1u16 == 1u16
}

/// The sum (xor) of v[j] over the j < n whose bit j in k is set.
pub open spec fn comb(v: Seq<u16>, k: u16, n: int) -> u16
    decreases n,
{
    if n <= 0 {
        0u16
    } else {
        comb(v, k, n - 1) ^ (if bit(k, n - 1) {
            v[n - 1]
        } else {
            0u16
        })
    }
}

/// x is nonzero and its highest set bit is bit h.
pub open spec fn lead(x: u16, h: int) -> bool {
    0 <= h < 16 && (x >> (h as u16)) == 1u16
}

/// The number of nonzero entries among the first n of v.
pub open spec fn count_nz(v: Seq<u16>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        count_nz(v, n - 1) + if v[n - 1] != 0 {
            1nat
        } else {
            0nat
        }
    }
}

/// The 12x12 matrix m has rank r, shown by bas (echelon), gk (bas[h] = comb(m, gk[h])) and gr
/// (m[j] = comb(bas, gr[j])).
pub open spec fn rank_witness(m: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, r: nat) -> bool {
    &&& m.len() == 12
    &&& bas.len() == 12
    &&& gk.len() == 12
    &&& gr.len() == 12
    &&& forall|h: int| 0 <= h < 12 ==> (bas[h] == 0 || lead(bas[h], h))
    &&& forall|h: int| 0 <= h < 12 ==> bas[h] == comb(m, gk[h], 12)
    &&& forall|j: int| 0 <= j < 12 ==> m[j] == comb(bas, gr[j], 12)
    &&& count_nz(bas, 12) == r
}

pub proof fn lemma_comb_low_zero(v: Seq<u16>, k: u16, n: int)
    requires
        0 <= n <= 16,
        forall|s: int| 0 <= s < n ==> !#[trigger] bit(k, s),
    ensures
        comb(v, k, n) == 0u16,
    decreases n,
{
    if n > 0 {
        lemma_comb_low_zero(v, k, n - 1);
        assert(!bit(k, n - 1));
        assert(0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
}

pub proof fn lemma_comb_zero(v: Seq<u16>, n: int)
    requires
        0 <= n <= 16,
    ensures
        comb(v, 0u16, n) == 0u16,
{
    assert forall|s: int| 0 <= s < n implies !#[trigger] bit(0u16, s) by {
        let t = s as u16;
        assert((0u16 >> t) & 1u16 == 0u16) by (bit_vector);
    }
    lemma_comb_low_zero(v, 0u16, n);
}

/// Selecting one entry gives that entry.
pub proof fn lemma_comb_single(v: Seq<u16>, i: int, n: int)
    requires
        0 <= i < n <= 16,
    ensures
        comb(v, (1u16 << (i as u16)), n) == v[i],
    decreases n,
{
    let k = 1u16 << (i as u16);
    let ti = i as u16;
    if n - 1 == i {
        assert forall|s: int| 0 <= s < i implies !#[trigger] bit(k, s) by {
            let ts = s as u16;
            assert(ts < ti && ti < 16 ==> ((1u16 << ti) >> ts) & 1u16 == 0u16) by (bit_vector);
        }
        lemma_comb_low_zero(v, k, i);
        assert(ti < 16 ==> ((1u16 << ti) >> ti) & 1u16 == 1u16) by (bit_vector);
        let x = v[i];
        assert(0u16 ^ x == x) by (bit_vector);
    } else {
        lemma_comb_single(v, i, n - 1);
        let ts = (n - 1) as u16;
        assert(ti < ts && ts < 16 ==> ((1u16 << ti) >> ts) & 1u16 == 0u16) by (bit_vector);
        let c = comb(v, k, n - 1);
        assert(c ^ 0u16 == c) by (bit_vector);
    }
}

/// comb is linear in the selection.
pub proof fn lemma_comb_xor(v: Seq<u16>, k1: u16, k2: u16, n: int)
    requires
        0 <= n <= 16,
    ensures
        comb(v, k1 ^ k2, n) == comb(v, k1, n) ^ comb(v, k2, n),
    decreases n,
{
    if n > 0 {
        lemma_comb_xor(v, k1, k2, n - 1);
        let s = (n - 1) as u16;
        let a = comb(v, k1, n - 1);
        let b = comb(v, k2, n - 1);
        let x = v[n - 1];
        let p = (k1 >> s) & 1u16;
        let q = (k2 >> s) & 1u16;
        assert(((k1 ^ k2) >> s) & 1u16 == p ^ q) by (bit_vector)
            requires
                p == (k1 >> s) & 1u16,
                q == (k2 >> s) & 1u16,
        ;
        assert(p <= 1u16 && q <= 1u16) by (bit_vector)
            requires
                p == (k1 >> s) & 1u16,
                q == (k2 >> s) & 1u16,
        ;
        let sp = if p == 1u16 { x } else { 0u16 };
        let sq = if q == 1u16 { x } else { 0u16 };
        let spq = if p ^ q == 1u16 { x } else { 0u16 };
        assert(spq == sp ^ sq) by (bit_vector)
            requires
                p <= 1u16,
                q <= 1u16,
                sp == (if p == 1u16 { x } else { 0u16 }),
                sq == (if q == 1u16 { x } else { 0u16 }),
                spq == (if p ^ q == 1u16 { x } else { 0u16 }),
        ;
        assert(bit(k1 ^ k2, n - 1) <==> p ^ q == 1u16);
        assert(bit(k1, n - 1) <==> p == 1u16);
        assert(bit(k2, n - 1) <==> q == 1u16);
        assert(comb(v, k1 ^ k2, n) == comb(v, k1 ^ k2, n - 1) ^ spq);
        assert(comb(v, k1, n) == a ^ sp);
        assert(comb(v, k2, n) == b ^ sq);
        assert((a ^ b) ^ (sp ^ sq) == (a ^ sp) ^ (b ^ sq)) by (bit_vector);
    } else {
        assert(0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
}

/// Changing an entry that the selection does not use leaves the combination unchanged.
pub proof fn lemma_comb_update_unselected(v: Seq<u16>, h: int, x: u16, k: u16, n: int)
    requires
        0 <= h < v.len(),
        0 <= n <= 16,
        n <= v.len(),
        !bit(k, h),
    ensures
        comb(v.update(h, x), k, n) == comb(v, k, n),
    decreases n,
{
    if n > 0 {
        lemma_comb_update_unselected(v, h, x, k, n - 1);
    }
}

pub proof fn lemma_count_nz_same(v: Seq<u16>, h: int, x: u16, n: int)
    requires
        0 <= h < v.len(),
        0 <= n <= h,
    ensures
        count_nz(v.update(h, x), n) == count_nz(v, n),
    decreases n,
{
    if n > 0 {
        lemma_count_nz_same(v, h, x, n - 1);
    }
}

pub proof fn lemma_count_nz_insert(v: Seq<u16>, h: int, x: u16, n: int)
    requires
        0 <= h < n <= v.len(),
        v[h] == 0,
        x != 0,
    ensures
        count_nz(v.update(h, x), n) == count_nz(v, n) + 1,
    decreases n,
{
    if n - 1 == h {
        lemma_count_nz_same(v, h, x, h);
    } else {
        lemma_count_nz_insert(v, h, x, n - 1);
    }
}

pub proof fn lemma_count_nz_bound(v: Seq<u16>, n: int)
    requires
        0 <= n,
    ensures
        count_nz(v, n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_count_nz_bound(v, n - 1);
    }
}

pub proof fn lemma_count_nz_zeros(v: Seq<u16>, n: int)
    requires
        0 <= n <= v.len(),
        forall|j: int| 0 <= j < n ==> v[j] == 0,
    ensures
        count_nz(v, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_count_nz_zeros(v, n - 1);
    }
}

/// The rank of the 12x12 matrix m over F2 (ckern's rank12), with the break of the inner loop written as a flag.
#[verifier::loop_isolation(false)]
#[inline(always)]
pub fn rank12(m: &[u16; 12]) -> (rk: u8)
    requires
        forall|j: int| 0 <= j < 12 ==> m[j] < 4096,
    ensures
        exists|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(m@, bas, gk, gr, rk as nat),
{
    let mut bas = [0u16; 12];
    let ghost mut gk: Seq<u16> = Seq::new(12, |h: int| 0u16);
    let ghost mut gr: Seq<u16> = Seq::new(12, |j: int| 0u16);
    let mut rk = 0u8;
    proof {
        lemma_comb_zero(m@, 12);
        lemma_count_nz_zeros(bas@, 12);
    }
    for i in 0..12
        invariant
            gk.len() == 12,
            gr.len() == 12,
            forall|h: int| 0 <= h < 12 ==> (bas[h] == 0 || lead(bas[h], h)),
            forall|h: int| 0 <= h < 12 ==> bas[h] == comb(m@, gk[h], 12),
            forall|j: int| 0 <= j < i ==> m[j] == comb(bas@, gr[j], 12),
            forall|j: int, h: int| 0 <= j < i && 0 <= h < 12 && #[trigger] bit(gr[j], h) ==> bas[h] != 0,
            rk as nat == count_nz(bas@, 12),
            rk <= 12,
    {
        let mut v = m[i];
        let mut placed = false;
        let ghost mut kv: u16 = 1u16 << (i as u16);
        let ghost mut gv: u16 = 0u16;
        proof {
            lemma_comb_single(m@, i as int, 12);
            lemma_comb_zero(bas@, 12);
            let w = v;
            assert(w ^ 0u16 == w) by (bit_vector);
            assert forall|h: int| 0 <= h < 12 implies !#[trigger] bit(0u16, h) by {
                let t = h as u16;
                assert((0u16 >> t) & 1u16 == 0u16) by (bit_vector);
            }
        }
        while v != 0 && !placed
            invariant
                gk.len() == 12,
                gr.len() == 12,
                forall|h: int| 0 <= h < 12 ==> (bas[h] == 0 || lead(bas[h], h)),
                forall|h: int| 0 <= h < 12 ==> bas[h] == comb(m@, gk[h], 12),
                rk as nat == count_nz(bas@, 12),
                rk <= 12,
                v < 4096,
                !placed ==> v == comb(m@, kv, 12),
                !placed ==> m[i as int] == v ^ comb(bas@, gv, 12),
                !placed ==> forall|h: int| 0 <= h < 12 && #[trigger] bit(gv, h) ==> bas[h] != 0,
                !placed ==> forall|j: int| 0 <= j < i ==> m[j] == comb(bas@, gr[j], 12),
                !placed ==> forall|j: int, h: int|
                    0 <= j < i && 0 <= h < 12 && #[trigger] bit(gr[j], h) ==> bas[h] != 0,
                placed ==> forall|j: int| 0 <= j <= i ==> m[j] == comb(bas@, gr[j], 12),
                placed ==> forall|j: int, h: int|
                    0 <= j <= i && 0 <= h < 12 && #[trigger] bit(gr[j], h) ==> bas[h] != 0,
            decreases v + (if placed { 0int } else { 1int }),
        {
            proof {
                axiom_u16_leading_zeros(v);
            }
            let lz = v.leading_zeros();
            proof {
                let t = sub(15u16, lz as u16);
                assert(lz < 16);
                assert(v < 4096u16 && (v >> t) & 1u16 != 0u16 ==> t < 12u16) by (bit_vector);
                assert((v >> t) & 1u16 != 0u16 && v >> sub(16, lz as u16) == 0 && lz < 16 ==> (v
                    >> t) == 1u16) by (bit_vector)
                    requires
                        t == sub(15u16, lz as u16),
                ;
            }
            let h = (15 - lz) as usize;
            assert(lead(v, h as int));
            if bas[h] == 0 {
                let ghost old_bas = bas@;
                let ghost hh = h as int;
                let ghost bit_h = 1u16 << (h as u16);
                proof {
                    assert(!bit(gv, hh));
                    lemma_comb_update_unselected(old_bas, hh, v, gv, 12);
                    assert forall|j: int| 0 <= j < i implies #[trigger] comb(old_bas.update(hh, v), gr[j], 12)
                        == comb(old_bas, gr[j], 12) by {
                        assert(!bit(gr[j], hh));
                        lemma_comb_update_unselected(old_bas, hh, v, gr[j], 12);
                    }
                    lemma_count_nz_insert(old_bas, hh, v, 12);
                    lemma_count_nz_bound(old_bas.update(hh, v), 12);
                    lemma_comb_single(old_bas.update(hh, v), hh, 12);
                    lemma_comb_xor(old_bas.update(hh, v), gv, bit_h, 12);
                }
                bas[h] = v;
                rk = rk + 1;
                proof {
                    gk = gk.update(hh, kv);
                    gr = gr.update(i as int, gv ^ bit_h);
                    let c = comb(old_bas, gv, 12);
                    assert((v ^ c) == (c ^ v)) by (bit_vector);
                    assert forall|j: int, g: int|
                        0 <= j <= i && 0 <= g < 12 && #[trigger] bit(gr[j], g) implies bas[g] != 0 by {
                        if j == i && g != hh {
                            let a = gv;
                            let tg = g as u16;
                            let th = h as u16;
                            assert(((a ^ (1u16 << th)) >> tg) & 1u16 == 1u16 && tg != th && th < 16
                                && tg < 16 ==> (a >> tg) & 1u16 == 1u16) by (bit_vector);
                            assert(bit(gv, g));
                        }
                    }
                }
                placed = true;
            } else {
                let ghost hh = h as int;
                let ghost bit_h = 1u16 << (h as u16);
                proof {
                    lemma_comb_xor(m@, kv, gk[hh], 12);
                    lemma_comb_single(bas@, hh, 12);
                    lemma_comb_xor(bas@, gv, bit_h, 12);
                    let b = bas[h as int];
                    let th = h as u16;
                    assert(th < 16 && (v >> th) == 1u16 && (b >> th) == 1u16 ==> (v ^ b) < v && (v ^ b)
                        < 4096u16 || v >= 4096u16) by (bit_vector);
                    let c = comb(bas@, gv, 12);
                    assert(v ^ c == (v ^ b) ^ (c ^ b)) by (bit_vector);
                    assert forall|g: int| 0 <= g < 12 && #[trigger] bit(gv ^ bit_h, g) implies bas[g] != 0 by {
                        if g != hh {
                            let a = gv;
                            let tg = g as u16;
                            assert(((a ^ (1u16 << th)) >> tg) & 1u16 == 1u16 && tg != th && th < 16
                                && tg < 16 ==> (a >> tg) & 1u16 == 1u16) by (bit_vector);
                            assert(bit(gv, g));
                        }
                    }
                }
                v = v ^ bas[h];
                proof {
                    kv = kv ^ gk[hh];
                    gv = gv ^ bit_h;
                }
            }
        }
        proof {
            if !placed {
                gr = gr.update(i as int, gv);
                let c = comb(bas@, gv, 12);
                assert(0u16 ^ c == c) by (bit_vector);
            }
        }
    }
    proof {
        assert(rank_witness(m@, bas@, gk, gr, rk as nat));
    }
    rk
}

/// Bit p of a combination, when among the selected entries only entry i can have bit p.
pub proof fn lemma_comb_bit(v: Seq<u16>, k: u16, n: int, i: int, p: int)
    requires
        0 <= n <= 16,
        n <= v.len(),
        0 <= i,
        0 <= p < 16,
        forall|j: int| 0 <= j < n && j != i && #[trigger] bit(k, j) ==> !bit(v[j], p),
    ensures
        bit(comb(v, k, n), p) == (i < n && bit(k, i) && bit(v[i], p)),
    decreases n,
{
    if n > 0 {
        lemma_comb_bit(v, k, n - 1, i, p);
        let c = comb(v, k, n - 1);
        let sel = if bit(k, n - 1) { v[n - 1] } else { 0u16 };
        let tp = p as u16;
        assert(((c ^ sel) >> tp) & 1u16 == 1u16 <==> (((c >> tp) & 1u16 == 1u16) != ((sel >> tp) & 1u16
            == 1u16))) by (bit_vector);
        if n - 1 != i {
            if bit(k, n - 1) {
                assert(!bit(v[n - 1], p));
            } else {
                assert((0u16 >> tp) & 1u16 == 0u16) by (bit_vector);
            }
        } else if !bit(k, i) {
            assert((0u16 >> tp) & 1u16 == 0u16) by (bit_vector);
        }
    } else {
        let tp = p as u16;
        assert((0u16 >> tp) & 1u16 == 0u16) by (bit_vector);
    }
}

/// x with comb(cols, x) = b when b is in the span of the echelon family cb (pivots ch, decreasing), whose entries
/// are the combinations cc of cols (ckern's Info::pre_x; cols are the columns of a residual).  For b outside the
/// span the result is some x: ckern also calls it there, and nothing depends on it.
#[verifier::loop_isolation(false)]
#[inline(always)]
pub fn pre_x(cb: &[u16; 12], cc: &[u16; 12], ch: &[u8; 12], ncb: u8, b: u16, Ghost(cols): Ghost<Seq<u16>>) -> (x:
    u16)
    requires
        ncb <= 12,
        forall|i: int| 0 <= i < ncb ==> ch[i] < 12 && lead(#[trigger] cb[i], ch[i] as int),
        forall|i: int, j: int| 0 <= i < j < ncb ==> ch[i] > ch[j],
        forall|i: int| 0 <= i < ncb ==> #[trigger] cb[i] == comb(cols, cc[i], 12),
        forall|i: int| 0 <= i < ncb ==> #[trigger] cc[i] < 4096,
    ensures
        (exists|sel: u16| b == comb(cb@, sel, ncb as int)) ==> comb(cols, x, 12) == b,
        x < 4096,
{
    let ghost ok = exists|sel: u16| b == comb(cb@, sel, ncb as int);
    let mut a = b;
    let mut x = 0u16;
    let ghost mut sel: u16 = if ok { choose|sel: u16| b == comb(cb@, sel, ncb as int) } else { 0u16 };
    proof {
        lemma_comb_zero(cols, 12);
        assert(b ^ b == 0u16) by (bit_vector);
    }
    for i in 0..ncb as usize
        invariant
            comb(cols, x, 12) == b ^ a,
            x < 4096,
            ok ==> a == comb(cb@, sel, ncb as int),
            ok ==> forall|j: int| 0 <= j < i ==> !#[trigger] bit(sel, j),
    {
        let p = ch[i] as u16;
        let ghost ii = i as int;
        proof {
            assert(0 <= ii < ncb);
            assert(lead(cb[ii], ch[ii] as int));
            assert(ch[ii] < 12);
            if ok {
                // among the selected entries at or after i, only cb[i] has bit p
                assert forall|j: int| 0 <= j < ncb && j != ii && #[trigger] bit(sel, j) implies !bit(cb[j], p as int) by {
                    assert(j > ii);
                    let hj = ch[j] as u16;
                    let v = cb[j];
                    assert((v >> hj) == 1u16 && hj < p && p < 16 ==> (v >> p) & 1u16 == 0u16) by (bit_vector);
                }
                lemma_comb_bit(cb@, sel, ncb as int, ii, p as int);
                let v = cb[ii];
                assert((v >> p) == 1u16 ==> (v >> p) & 1u16 == 1u16) by (bit_vector);
            }
            crate::resid::lemma_flip_mask(a, cb[ii], p);
            crate::resid::lemma_flip_mask(a, cc[ii], p);
        }
        let m = 0u16.wrapping_sub((a >> p) & 1);
        let ghost a_old = a;
        let ghost x_old = x;
        a = a ^ (cb[i] & m);
        x = x ^ (cc[i] & m);
        proof {
            let ci = cc[ii];
            assert(x_old < 4096u16 && ci < 4096u16 ==> (x_old ^ (ci & m)) < 4096u16) by (bit_vector);
            if (a_old >> p) & 1u16 == 1u16 {
                lemma_comb_xor(cols, x_old, cc[ii], 12);
                let q = cb[ii];
                assert((b ^ a_old) ^ q == b ^ (a_old ^ q)) by (bit_vector);
            } else {
                assert(a_old ^ 0u16 == a_old && x_old ^ 0u16 == x_old) by (bit_vector);
            }
            if ok {
                let bi = 1u16 << (i as u16);
                let sel_old = sel;
                if bit(sel, ii) {
                    lemma_comb_xor(cb@, sel, bi, ncb as int);
                    lemma_comb_single(cb@, ii, ncb as int);
                    sel = sel_old ^ bi;
                    assert forall|j: int| 0 <= j < ii + 1 implies !#[trigger] bit(sel, j) by {
                        let s0 = sel_old;
                        let tj = j as u16;
                        let ti = i as u16;
                        assert(ti < 16 && tj < 16 ==> (((s0 ^ (1u16 << ti)) >> tj) & 1u16 == 1u16 <==> (((s0 >> tj)
                            & 1u16 == 1u16) != (tj == ti)))) by (bit_vector);
                        if j < ii {
                            assert(!bit(sel_old, j));
                        }
                    }
                }
            }
        }
    }
    proof {
        if ok {
            lemma_comb_low_zero(cb@, sel, ncb as int);
            assert(b ^ 0u16 == b) by (bit_vector);
        }
    }
    x
}

/// As `pre_x`, with what is left of b after the reduction by the family (ccore's in_col: b is in the span exactly
/// when nothing is left).  x with comb(cols, x) = b when b is in the span of the echelon family cb (pivots ch, decreasing), whose entries
/// are the combinations cc of cols (ckern's Info::pre_x; cols are the columns of a residual).  For b outside the
/// span the result is some x: ckern also calls it there, and nothing depends on it.
#[verifier::loop_isolation(false)]
#[inline(always)]
pub fn pre_xa(cb: &[u16; 12], cc: &[u16; 12], ch: &[u8; 12], ncb: u8, b: u16, Ghost(cols): Ghost<Seq<u16>>) -> (out: (u16, u16))
    requires
        ncb <= 12,
        forall|i: int| 0 <= i < ncb ==> ch[i] < 12 && lead(#[trigger] cb[i], ch[i] as int),
        forall|i: int, j: int| 0 <= i < j < ncb ==> ch[i] > ch[j],
        forall|i: int| 0 <= i < ncb ==> #[trigger] cb[i] == comb(cols, cc[i], 12),
        forall|i: int| 0 <= i < ncb ==> #[trigger] cc[i] < 4096,
    ensures
        comb(cols, out.0, 12) == b ^ out.1,
        (exists|sel: u16| b == comb(cb@, sel, ncb as int)) ==> out.1 == 0,
        out.0 < 4096,
{
    let ghost ok = exists|sel: u16| b == comb(cb@, sel, ncb as int);
    let mut a = b;
    let mut x = 0u16;
    let ghost mut sel: u16 = if ok { choose|sel: u16| b == comb(cb@, sel, ncb as int) } else { 0u16 };
    proof {
        lemma_comb_zero(cols, 12);
        assert(b ^ b == 0u16) by (bit_vector);
    }
    for i in 0..ncb as usize
        invariant
            comb(cols, x, 12) == b ^ a,
            x < 4096,
            ok ==> a == comb(cb@, sel, ncb as int),
            ok ==> forall|j: int| 0 <= j < i ==> !#[trigger] bit(sel, j),
    {
        let p = ch[i] as u16;
        let ghost ii = i as int;
        proof {
            assert(0 <= ii < ncb);
            assert(lead(cb[ii], ch[ii] as int));
            assert(ch[ii] < 12);
            if ok {
                // among the selected entries at or after i, only cb[i] has bit p
                assert forall|j: int| 0 <= j < ncb && j != ii && #[trigger] bit(sel, j) implies !bit(cb[j], p as int) by {
                    assert(j > ii);
                    let hj = ch[j] as u16;
                    let v = cb[j];
                    assert((v >> hj) == 1u16 && hj < p && p < 16 ==> (v >> p) & 1u16 == 0u16) by (bit_vector);
                }
                lemma_comb_bit(cb@, sel, ncb as int, ii, p as int);
                let v = cb[ii];
                assert((v >> p) == 1u16 ==> (v >> p) & 1u16 == 1u16) by (bit_vector);
            }
            crate::resid::lemma_flip_mask(a, cb[ii], p);
            crate::resid::lemma_flip_mask(a, cc[ii], p);
        }
        let m = 0u16.wrapping_sub((a >> p) & 1);
        let ghost a_old = a;
        let ghost x_old = x;
        a = a ^ (cb[i] & m);
        x = x ^ (cc[i] & m);
        proof {
            let ci = cc[ii];
            assert(x_old < 4096u16 && ci < 4096u16 ==> (x_old ^ (ci & m)) < 4096u16) by (bit_vector);
            if (a_old >> p) & 1u16 == 1u16 {
                lemma_comb_xor(cols, x_old, cc[ii], 12);
                let q = cb[ii];
                assert((b ^ a_old) ^ q == b ^ (a_old ^ q)) by (bit_vector);
            } else {
                assert(a_old ^ 0u16 == a_old && x_old ^ 0u16 == x_old) by (bit_vector);
            }
            if ok {
                let bi = 1u16 << (i as u16);
                let sel_old = sel;
                if bit(sel, ii) {
                    lemma_comb_xor(cb@, sel, bi, ncb as int);
                    lemma_comb_single(cb@, ii, ncb as int);
                    sel = sel_old ^ bi;
                    assert forall|j: int| 0 <= j < ii + 1 implies !#[trigger] bit(sel, j) by {
                        let s0 = sel_old;
                        let tj = j as u16;
                        let ti = i as u16;
                        assert(ti < 16 && tj < 16 ==> (((s0 ^ (1u16 << ti)) >> tj) & 1u16 == 1u16 <==> (((s0 >> tj)
                            & 1u16 == 1u16) != (tj == ti)))) by (bit_vector);
                        if j < ii {
                            assert(!bit(sel_old, j));
                        }
                    }
                }
            }
        }
    }
    proof {
        if ok {
            lemma_comb_low_zero(cb@, sel, ncb as int);
            assert(b ^ 0u16 == b) by (bit_vector);
        }
    }
    (x, a)
}

} // verus!
