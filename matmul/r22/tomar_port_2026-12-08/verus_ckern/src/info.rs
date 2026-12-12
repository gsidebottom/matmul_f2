//! Info::compute (`ckern_lib.rs` lines 56-142): the echelon families of the
//! column space and of the row space of a residual, the combinations that
//! give them, and the two kernels; with pre_y and masks_of (full ckern,
//! stage 1).
//!
//! ckern writes the column pass and the row pass out; here both are one
//! verified function, `echelon_pass`, and the descending extraction is
//! another, `extract`.

use vstd::prelude::*;
use crate::bits::*;
use crate::linalg::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::axiom_u16_leading_zeros;

verus! {

/// v[j] is a combination of the first n entries of e.
pub open spec fn in_span(e: Seq<u16>, n: int, v: u16) -> bool {
    exists|sel: u16| v == comb(e, sel, n)
}

/// The echelon pass over nine vectors v (ckern's column loop over rest, or its row loop over res): an echelon
/// family bv with bv[h] = comb(v, bk[h]), every v[j] in its span, and the combinations ker[0..nk] of v that are 0.
#[verifier::loop_isolation(false)]
#[inline(always)]
pub fn echelon_pass(v: &[u16; 9]) -> (out: ([u16; 9], [u16; 9], [u16; 9], u8))
    requires
        forall|j: int| 0 <= j < 9 ==> v[j] < 512,
    ensures
        forall|h: int| 0 <= h < 9 ==> (out.0[h] == 0 || lead(out.0[h], h)),
        forall|h: int| 0 <= h < 9 ==> #[trigger] out.0[h] == comb(v@, out.1[h], 9),
        forall|j: int| 0 <= j < 9 ==> in_span(out.0@, 9, #[trigger] v[j]),
        out.3 <= 9,
        forall|i: int| 0 <= i < out.3 ==> comb(v@, #[trigger] out.2[i], 9) == 0u16,
        forall|i: int| 0 <= i < out.3 ==> #[trigger] out.2[i] < 512,
        forall|h: int| 0 <= h < 9 ==> #[trigger] out.1[h] < 512,
{
    let mut bv = [0u16; 9];
    let mut bc = [0u16; 9];
    let mut ker = [0u16; 9];
    let mut nk: u8 = 0;
    let ghost mut gr: Seq<u16> = Seq::new(9, |j: int| 0u16);
    proof {
        lemma_comb_zero(v@, 9);
    }
    for z in 0..9
        invariant
            gr.len() == 9,
            forall|h: int| 0 <= h < 9 ==> (bv[h] == 0 || lead(bv[h], h)),
            forall|h: int| 0 <= h < 9 ==> #[trigger] bv[h] == comb(v@, bc[h], 9),
            forall|j: int| 0 <= j < z ==> v[j] == comb(bv@, #[trigger] gr[j], 9),
            forall|j: int, h: int| 0 <= j < z && 0 <= h < 9 && #[trigger] bit(gr[j], h) ==> bv[h] != 0,
            nk <= z,
            forall|i: int| 0 <= i < nk ==> comb(v@, #[trigger] ker[i], 9) == 0u16,
            forall|i: int| 0 <= i < nk ==> #[trigger] ker[i] < 512,
            forall|h: int| 0 <= h < 9 ==> #[trigger] bc[h] < 512,
    {
        let mut a = v[z];
        let mut k = 1u16 << (z as u16);
        let mut placed = false;
        let ghost mut gv: u16 = 0u16;
        proof {
            let tz = z as u16;
            assert(tz < 9 ==> (1u16 << tz) < 512u16) by (bit_vector);
            lemma_comb_single(v@, z as int, 9);
            lemma_comb_zero(bv@, 9);
            let w = a;
            assert(w ^ 0u16 == w) by (bit_vector);
            assert forall|h: int| 0 <= h < 9 implies !#[trigger] bit(0u16, h) by {
                let t = h as u16;
                assert((0u16 >> t) & 1u16 == 0u16) by (bit_vector);
            }
        }
        while a != 0 && !placed
            invariant
                gr.len() == 9,
                forall|h: int| 0 <= h < 9 ==> (bv[h] == 0 || lead(bv[h], h)),
                forall|h: int| 0 <= h < 9 ==> #[trigger] bv[h] == comb(v@, bc[h], 9),
                a < 512,
                nk <= z,
                forall|i: int| 0 <= i < nk ==> comb(v@, #[trigger] ker[i], 9) == 0u16,
                a == comb(v@, k, 9),
                k < 512,
                forall|i: int| 0 <= i < nk ==> #[trigger] ker[i] < 512,
                forall|h: int| 0 <= h < 9 ==> #[trigger] bc[h] < 512,
                placed ==> a != 0,
                !placed ==> v[z as int] == a ^ comb(bv@, gv, 9),
                !placed ==> forall|h: int| 0 <= h < 9 && #[trigger] bit(gv, h) ==> bv[h] != 0,
                !placed ==> forall|j: int| 0 <= j < z ==> v[j] == comb(bv@, #[trigger] gr[j], 9),
                !placed ==> forall|j: int, h: int|
                    0 <= j < z && 0 <= h < 9 && #[trigger] bit(gr[j], h) ==> bv[h] != 0,
                placed ==> forall|j: int| 0 <= j <= z ==> v[j] == comb(bv@, #[trigger] gr[j], 9),
                placed ==> forall|j: int, h: int|
                    0 <= j <= z && 0 <= h < 9 && #[trigger] bit(gr[j], h) ==> bv[h] != 0,
            decreases a + (if placed { 0int } else { 1int }),
        {
            proof {
                axiom_u16_leading_zeros(a);
            }
            let lz = a.leading_zeros();
            proof {
                let t = sub(15u16, lz as u16);
                assert(lz < 16);
                assert(a < 512u16 && (a >> t) & 1u16 != 0u16 ==> t < 9u16) by (bit_vector);
                assert((a >> t) & 1u16 != 0u16 && a >> sub(16, lz as u16) == 0 && lz < 16 ==> (a >> t) == 1u16)
                    by (bit_vector)
                    requires
                        t == sub(15u16, lz as u16),
                ;
            }
            let h = (15 - lz) as usize;
            assert(lead(a, h as int));
            if bv[h] == 0 {
                let ghost old_bv = bv@;
                let ghost hh = h as int;
                let ghost bit_h = 1u16 << (h as u16);
                proof {
                    assert(!bit(gv, hh));
                    lemma_comb_update_unselected(old_bv, hh, a, gv, 9);
                    assert forall|j: int| 0 <= j < z implies #[trigger] comb(old_bv.update(hh, a), gr[j], 9)
                        == comb(old_bv, gr[j], 9) by {
                        assert(!bit(gr[j], hh));
                        lemma_comb_update_unselected(old_bv, hh, a, gr[j], 9);
                    }
                    lemma_comb_single(old_bv.update(hh, a), hh, 9);
                    lemma_comb_xor(old_bv.update(hh, a), gv, bit_h, 9);
                }
                bv[h] = a;
                bc[h] = k;
                proof {
                    gr = gr.update(z as int, gv ^ bit_h);
                    let c = comb(old_bv, gv, 9);
                    assert((a ^ c) == (c ^ a)) by (bit_vector);
                    assert forall|j: int, g: int|
                        0 <= j <= z && 0 <= g < 9 && #[trigger] bit(gr[j], g) implies bv[g] != 0 by {
                        if j == z && g != hh {
                            let s0 = gv;
                            let tg = g as u16;
                            let th = h as u16;
                            assert(((s0 ^ (1u16 << th)) >> tg) & 1u16 == 1u16 && tg != th && th < 16 && tg < 16
                                ==> (s0 >> tg) & 1u16 == 1u16) by (bit_vector);
                            assert(bit(gv, g));
                        }
                    }
                }
                placed = true;
            } else {
                let ghost hh = h as int;
                let ghost bit_h = 1u16 << (h as u16);
                proof {
                    lemma_comb_xor(v@, k, bc[hh], 9);
                    lemma_comb_single(bv@, hh, 9);
                    lemma_comb_xor(bv@, gv, bit_h, 9);
                    let w = bv[hh];
                    let th = h as u16;
                    assert(th < 16 && (a >> th) == 1u16 && (w >> th) == 1u16 ==> (a ^ w) < a && (a ^ w) < 512u16
                        || a >= 512u16) by (bit_vector);
                    let c = comb(bv@, gv, 9);
                    assert(a ^ c == (a ^ w) ^ (c ^ w)) by (bit_vector);
                    assert forall|g: int| 0 <= g < 9 && #[trigger] bit(gv ^ bit_h, g) implies bv[g] != 0 by {
                        if g != hh {
                            let s0 = gv;
                            let tg = g as u16;
                            assert(((s0 ^ (1u16 << th)) >> tg) & 1u16 == 1u16 && tg != th && th < 16 && tg < 16
                                ==> (s0 >> tg) & 1u16 == 1u16) by (bit_vector);
                            assert(bit(gv, g));
                        }
                    }
                }
                proof {
                    let k0 = k;
                    let k1 = bc[hh];
                    assert(k0 < 512u16 && k1 < 512u16 ==> (k0 ^ k1) < 512u16) by (bit_vector);
                }
                a = a ^ bv[h];
                k = k ^ bc[h];
                proof {
                    gv = gv ^ bit_h;
                }
            }
        }
        if a == 0 {
            proof {
                assert(!placed);
            }
            ker[nk as usize] = k;
            nk = nk + 1;
            proof {
                gr = gr.update(z as int, gv);
                let c = comb(bv@, gv, 9);
                assert(0u16 ^ c == c) by (bit_vector);
            }
        }
    }
    proof {
        assert forall|j: int| 0 <= j < 9 implies in_span(bv@, 9, #[trigger] v[j]) by {
            assert(v[j] == comb(bv@, gr[j], 9));
        }
    }
    (bv, bc, ker, nk)
}

/// Bits below lo cleared.
pub open spec fn clr_low(sel: u16, lo: int) -> u16 {
    ((sel >> (lo as u16)) << (lo as u16))
}

proof fn lemma_clr_low_step(sel: u16, h: int)
    requires
        0 <= h < 9,
    ensures
        clr_low(sel, h) == clr_low(sel, h + 1) ^ (if bit(sel, h) { 1u16 << (h as u16) } else { 0u16 }),
        forall|l: int| 0 <= l < 16 && #[trigger] bit(clr_low(sel, h + 1), l) ==> l > h,
{
    let th = h as u16;
    let th1 = (h + 1) as u16;
    assert(th < 9 && th1 == th + 1 ==> ((sel >> th) << th) == ((sel >> th1) << th1) ^ (if (sel >> th) & 1u16
        == 1u16 { 1u16 << th } else { 0u16 })) by (bit_vector);
    assert forall|l: int| 0 <= l < 16 && #[trigger] bit(clr_low(sel, h + 1), l) implies l > h by {
        let tl = l as u16;
        assert(th1 < 16 && tl < 16 && (((sel >> th1) << th1) >> tl) & 1u16 == 1u16 ==> tl >= th1) by (bit_vector);
    }
}

/// The nonzero entries of the echelon family bv, in decreasing order of their leading bits (ckern's loops over h
/// from 8 down to 0 after each pass): every combination of bv is a combination of the first n entries of cb.
#[inline(always)]
pub fn extract(bv: &[u16; 9], bk: &[u16; 9]) -> (out: ([u16; 9], [u16; 9], [u8; 9], u8))
    requires
        forall|h: int| 0 <= h < 9 ==> (bv[h] == 0 || lead(bv[h], h)),
    ensures
        out.3 <= 9,
        out.3 == count_nz(bv@, 9),
        forall|i: int| 0 <= i < out.3 ==> #[trigger] out.2[i] < 9 && out.0[i] == bv[out.2[i] as int] && out.1[i]
            == bk[out.2[i] as int] && bv[out.2[i] as int] != 0,
        forall|i: int, j: int| 0 <= i < j < out.3 ==> out.2[i] > out.2[j],
        forall|sel: u16| in_span(out.0@, out.3 as int, #[trigger] comb(bv@, sel, 9)),
{
    let mut cb = [0u16; 9];
    let mut cc = [0u16; 9];
    let mut ch = [0u8; 9];
    let mut n: u8 = 0;
    let mut h: usize = 9;
    proof {
        lemma_count_nz_bound(bv@, 9);
        assert forall|sel: u16| in_span(cb@, 0, #[trigger] comb(bv@, clr_low(sel, 9), 9)) by {
            let s9 = clr_low(sel, 9);
            assert(((sel >> 9u16) << 9u16) >> 0u16 == (sel >> 9u16) << 9u16) by (bit_vector);
            assert forall|l: int| 0 <= l < 9 implies !#[trigger] bit(s9, l) by {
                let tl = l as u16;
                assert(tl < 9 ==> (((sel >> 9u16) << 9u16) >> tl) & 1u16 == 0u16) by (bit_vector);
            }
            lemma_comb_low_zero(bv@, s9, 9);
            lemma_comb_zero(cb@, 0);
            assert(comb(bv@, s9, 9) == comb(cb@, 0u16, 0));
        }
    }
    while h > 0
        invariant
            h <= 9,
            n <= 9 - h,
            n as nat + count_nz(bv@, h as int) == count_nz(bv@, 9),
            forall|i: int| 0 <= i < n ==> #[trigger] ch[i] < 9 && ch[i] >= h && cb[i] == bv[ch[i] as int] && cc[i]
                == bk[ch[i] as int] && bv[ch[i] as int] != 0,
            forall|i: int, j: int| 0 <= i < j < n ==> ch[i] > ch[j],
            forall|sel: u16| in_span(cb@, n as int, #[trigger] comb(bv@, clr_low(sel, h as int), 9)),
        decreases h,
    {
        h = h - 1;
        let ghost cb_old = cb@;
        let ghost n_old = n as int;
        if bv[h] != 0 {
            cb[n as usize] = bv[h];
            cc[n as usize] = bk[h];
            ch[n as usize] = h as u8;
            n = n + 1;
        }
        proof {
            let hh = h as int;
            assert forall|sel: u16| in_span(cb@, n as int, #[trigger] comb(bv@, clr_low(sel, hh), 9)) by {
                lemma_clr_low_step(sel, hh);
                let hi = clr_low(sel, hh + 1);
                let bh = if bit(sel, hh) { 1u16 << (hh as u16) } else { 0u16 };
                assert(in_span(cb_old, n_old, comb(bv@, hi, 9)));
                let s0 = choose|s: u16| comb(bv@, hi, 9) == comb(cb_old, s, n_old);
                lemma_comb_xor(bv@, hi, bh, 9);
                if bit(sel, hh) {
                    lemma_comb_single(bv@, hh, 9);
                } else {
                    lemma_comb_zero(bv@, 9);
                }
                let x = comb(bv@, hi, 9);
                // s1: the bits of s0 below n_old
                let s1 = s0 & sub(1u16 << (n_old as u16), 1u16);
                assert forall|l: int| 0 <= l < n_old implies #[trigger] bit(s1, l) == bit(s0, l) by {
                    let tl = l as u16;
                    let tn = n_old as u16;
                    assert(tl < tn && tn <= 9 ==> (((s0 & sub(1u16 << tn, 1u16)) >> tl) & 1u16 == 1u16) == ((s0 >> tl)
                        & 1u16 == 1u16)) by (bit_vector);
                }
                crate::tensor::lemma_comb_low_bits(cb_old, s1, s0, n_old);
                assert forall|l: int| 0 <= l < n_old implies cb@[l] == cb_old[l] by {
                }
                crate::tight::lemma_comb_agree(cb@, cb_old, s1, n_old);
                if bv[h as int] != 0 {
                    // cb[n_old] = bv[h]: add bit n_old to the selection when sel has bit h
                    let tn = n_old as u16;
                    let bn = if bit(sel, hh) { 1u16 << tn } else { 0u16 };
                    assert(!bit(s1, n_old)) by {
                        assert(tn <= 9 ==> ((s1 >> tn) & 1u16 == 0u16)) by (bit_vector)
                            requires
                                s1 == s0 & sub(1u16 << tn, 1u16),
                        ;
                    }
                    lemma_comb_xor(cb@, s1, bn, n_old + 1);
                    if bit(sel, hh) {
                        lemma_comb_single(cb@, n_old, n_old + 1);
                    } else {
                        lemma_comb_zero(cb@, n_old + 1);
                    }
                    let c0 = comb(cb@, s1, n_old);
                    assert(c0 ^ 0u16 == c0) by (bit_vector);
                    assert(comb(cb@, s1, n_old + 1) == comb(cb@, s1, n_old));
                    let c1 = comb(cb@, s1, n_old);
                    let e = bv[hh];
                    assert(comb(bv@, clr_low(sel, hh), 9) == comb(cb@, s1 ^ bn, n_old + 1));
                } else {
                    let c1 = comb(cb@, s1, n_old);
                    assert(c1 ^ 0u16 == c1) by (bit_vector);
                    assert(comb(bv@, clr_low(sel, hh), 9) == comb(cb@, s1, n as int));
                }
            }
        }
    }
    proof {
        assert forall|sel: u16| in_span(cb@, n as int, #[trigger] comb(bv@, sel, 9)) by {
            assert((sel >> 0u16) << 0u16 == sel) by (bit_vector);
            assert(clr_low(sel, 0) == sel);
            assert(in_span(cb@, n as int, comb(bv@, clr_low(sel, 0), 9)));
        }
    }
    (cb, cc, ch, n)
}

/// What a functional's residual gives (ckern's Info): its column rank, echelon families of the column and the row
/// space with the combinations that produce them, and the two kernels.
#[derive(Clone, Copy)]
pub struct Info {
    pub rk: u8,
    pub ncb: u8,
    pub nrb: u8,
    pub nlk: u8,
    pub nrk: u8,
    pub cb: [u16; 9],
    pub cc: [u16; 9],
    pub ch: [u8; 9],
    pub rb: [u16; 9],
    pub rc: [u16; 9],
    pub rh: [u8; 9],
    pub lker: [u16; 9],
    pub rker: [u16; 9],
}

/// An echelon family in decreasing order of leading bits whose entries are combinations of v, and whose span
/// contains every combination of v.
pub open spec fn family_ok(f: Seq<u16>, fc: Seq<u16>, fh: Seq<u8>, n: int, v: Seq<u16>) -> bool {
    &&& 0 <= n <= 9
    &&& f.len() == 9
    &&& fc.len() == 9
    &&& fh.len() == 9
    &&& forall|i: int| 0 <= i < n ==> #[trigger] fh[i] < 9 && lead(f[i], fh[i] as int) && f[i] == comb(v, fc[i], 9)
    &&& forall|i: int, j: int| 0 <= i < j < n ==> fh[i] > fh[j]
    &&& forall|w: u16| in_span(f, n, #[trigger] comb(v, w, 9))
    &&& forall|i: int| 0 <= i < n ==> #[trigger] fc[i] < 512
}

/// The facts that Info holds about a residual with rows res and columns rest.
pub open spec fn info_ok(inf: Info, res: Seq<u16>, rest: Seq<u16>) -> bool {
    &&& inf.nlk <= 9
    &&& inf.nrk <= 9
    &&& inf.rk == inf.ncb
    &&& family_ok(inf.cb@, inf.cc@, inf.ch@, inf.ncb as int, rest)
    &&& family_ok(inf.rb@, inf.rc@, inf.rh@, inf.nrb as int, res)
    &&& forall|i: int| 0 <= i < inf.nlk ==> comb(res, #[trigger] inf.lker[i], 9) == 0u16 && inf.lker[i] < 512
    &&& forall|i: int| 0 <= i < inf.nrk ==> comb(rest, #[trigger] inf.rker[i], 9) == 0u16 && inf.rker[i] < 512
    &&& exists|bv: Seq<u16>, bk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(rest, bv, bk, gr, inf.rk as nat)
}

/// The echelon pass and the extraction give a family_ok family; the indexed family is a rank witness.
proof fn lemma_pass_family(v: Seq<u16>, bv: Seq<u16>, bk: Seq<u16>, f: Seq<u16>, fc: Seq<u16>, fh: Seq<u8>, n: int)
    requires
        v.len() == 9,
        bv.len() == 9,
        bk.len() == 9,
        f.len() == 9,
        fc.len() == 9,
        fh.len() == 9,
        forall|h: int| 0 <= h < 9 ==> (bv[h] == 0 || lead(bv[h], h)),
        forall|h: int| 0 <= h < 9 ==> #[trigger] bv[h] == comb(v, bk[h], 9),
        forall|h: int| 0 <= h < 9 ==> #[trigger] bk[h] < 512,
        forall|j: int| 0 <= j < 9 ==> in_span(bv, 9, #[trigger] v[j]),
        0 <= n <= 9,
        n == count_nz(bv, 9),
        forall|i: int| 0 <= i < n ==> #[trigger] fh[i] < 9 && f[i] == bv[fh[i] as int] && fc[i] == bk[fh[i] as int]
            && bv[fh[i] as int] != 0,
        forall|i: int, j: int| 0 <= i < j < n ==> fh[i] > fh[j],
        forall|sel: u16| in_span(f, n, #[trigger] comb(bv, sel, 9)),
    ensures
        family_ok(f, fc, fh, n, v),
        exists|gr: Seq<u16>| #[trigger] rank_witness(v, bv, bk, gr, n as nat),
{
    let gr = Seq::new(9, |j: int| choose|s: u16| v[j] == comb(bv, s, 9));
    assert forall|j: int| 0 <= j < 9 implies #[trigger] v[j] == comb(bv, gr[j], 9) by {
        assert(in_span(bv, 9, v[j]));
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] fh[i] < 9 && lead(f[i], fh[i] as int) && f[i] == comb(v,
        fc[i], 9) by {
        let h = fh[i] as int;
        assert(bv[h] == comb(v, bk[h], 9));
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] fc[i] < 512 by {
        let h = fh[i] as int;
        assert(bk[h] < 512);
    }
    assert forall|w: u16| in_span(f, n, #[trigger] comb(v, w, 9)) by {
        crate::dim::lemma_comb_compose(v, gr, bv, w, 9, 9);
        assert(in_span(f, n, comb(bv, comb(gr, w, 9), 9)));
    }
    assert(rank_witness(v, bv, bk, gr, n as nat));
}

/// ckern's Info::compute.
#[inline(always)]
pub fn info_compute(res: &[u16; 9], rest: &[u16; 9]) -> (inf: Info)
    requires
        forall|j: int| 0 <= j < 9 ==> res[j] < 512 && rest[j] < 512,
    ensures
        info_ok(inf, res@, rest@),
{
    let (bv, bc, rker, nrk) = echelon_pass(rest);
    let (cb, cc, ch, ncb) = extract(&bv, &bc);
    let (lv, lc, lker, nlk) = echelon_pass(res);
    let (rb, rc, rh, nrb) = extract(&lv, &lc);
    let inf = Info { rk: ncb, ncb, nrb, nlk, nrk, cb, cc, ch, rb, rc, rh, lker, rker };
    proof {
        lemma_pass_family(rest@, bv@, bc@, cb@, cc@, ch@, ncb as int);
        lemma_pass_family(res@, lv@, lc@, rb@, rc@, rh@, nrb as int);
        let gr = choose|gr: Seq<u16>| #[trigger] rank_witness(rest@, bv@, bc@, gr, ncb as nat);
        assert(rank_witness(rest@, bv@, bc@, gr, inf.rk as nat));
        assert(inf.cb@ == cb@ && inf.cc@ == cc@ && inf.ch@ == ch@);
        assert(inf.rb@ == rb@ && inf.rc@ == rc@ && inf.rh@ == rh@);
        assert(forall|i: int| 0 <= i < inf.nlk ==> comb(res@, #[trigger] inf.lker[i], 9) == 0u16 && inf.lker[i] < 512);
        assert(forall|i: int| 0 <= i < inf.nrk ==> comb(rest@, #[trigger] inf.rker[i], 9) == 0u16 && inf.rker[i] < 512);
    }
    inf
}

/// x with comb(rest, x) = b for b in the column space (ckern's Info::pre_x).
#[inline(always)]
pub fn info_pre_x(inf: &Info, b: u16, Ghost(res): Ghost<Seq<u16>>, Ghost(rest): Ghost<Seq<u16>>) -> (x: u16)
    requires
        info_ok(*inf, res, rest),
    ensures
        in_span(inf.cb@, inf.ncb as int, b) ==> comb(rest, x, 9) == b,
        x < 512,
{
    proof {
        assert forall|i: int| 0 <= i < inf.ncb implies inf.ch[i] < 9 && lead(#[trigger] inf.cb[i], inf.ch[i] as int) by {
            assert(inf.ch@[i] < 9);
        }
        assert forall|i: int| 0 <= i < inf.ncb implies #[trigger] inf.cb[i] == comb(rest, inf.cc[i], 9) by {
            assert(inf.ch@[i] < 9);
        }
        assert forall|i: int| 0 <= i < inf.ncb implies #[trigger] inf.cc[i] < 512 by {
            assert(inf.cc@[i] < 512);
        }
    }
    pre_x(&inf.cb, &inf.cc, &inf.ch, inf.ncb, b, Ghost(rest))
}

/// y with comb(res, y) = c for c in the row space (ckern's Info::pre_y).
#[inline(always)]
pub fn info_pre_y(inf: &Info, c: u16, Ghost(res): Ghost<Seq<u16>>, Ghost(rest): Ghost<Seq<u16>>) -> (y: u16)
    requires
        info_ok(*inf, res, rest),
    ensures
        in_span(inf.rb@, inf.nrb as int, c) ==> comb(res, y, 9) == c,
        y < 512,
{
    proof {
        assert forall|i: int| 0 <= i < inf.nrb implies inf.rh[i] < 9 && lead(#[trigger] inf.rb[i], inf.rh[i] as int) by {
            assert(inf.rh@[i] < 9);
        }
        assert forall|i: int| 0 <= i < inf.nrb implies #[trigger] inf.rb[i] == comb(res, inf.rc[i], 9) by {
            assert(inf.rh@[i] < 9);
        }
        assert forall|i: int| 0 <= i < inf.nrb implies #[trigger] inf.rc[i] < 512 by {
            assert(inf.rc@[i] < 512);
        }
    }
    pre_x(&inf.rb, &inf.rc, &inf.rh, inf.nrb, c, Ghost(res))
}

/// rest holds the columns of the matrix whose rows are res.
pub open spec fn transposed(res: Seq<u16>, rest: Seq<u16>) -> bool {
    &&& res.len() == 9
    &&& rest.len() == 9
    &&& forall|y: int, z: int| 0 <= y < 9 && 0 <= z < 9 ==> #[trigger] bit(rest[z], y) == bit(res[y], z)
}

/// The xor of f(y, z) over z < m, and over y < m.
pub open spec fn rsum(f: spec_fn(int, int) -> bool, y: int, m: int) -> bool
    decreases m,
{
    if m <= 0 {
        false
    } else {
        rsum(f, y, m - 1) != f(y, m - 1)
    }
}

pub open spec fn csum(f: spec_fn(int, int) -> bool, z: int, m: int) -> bool
    decreases m,
{
    if m <= 0 {
        false
    } else {
        csum(f, z, m - 1) != f(m - 1, z)
    }
}

/// The xor of the rows sums over y < ny, and of the column sums over z < nz.
pub open spec fn ysum(f: spec_fn(int, int) -> bool, ny: int, nz: int) -> bool
    decreases ny,
{
    if ny <= 0 {
        false
    } else {
        ysum(f, ny - 1, nz) != rsum(f, ny - 1, nz)
    }
}

pub open spec fn zsum(f: spec_fn(int, int) -> bool, nz: int, ny: int) -> bool
    decreases nz,
{
    if nz <= 0 {
        false
    } else {
        zsum(f, nz - 1, ny) != csum(f, nz - 1, ny)
    }
}

proof fn lemma_zsum_last(f: spec_fn(int, int) -> bool, nz: int, ny: int)
    requires
        nz >= 0,
        ny >= 1,
    ensures
        zsum(f, nz, ny) == (zsum(f, nz, ny - 1) != rsum(f, ny - 1, nz)),
    decreases nz,
{
    if nz > 0 {
        lemma_zsum_last(f, nz - 1, ny);
    }
}

/// The double xor does not depend on the order of the two sums.
proof fn lemma_swap(f: spec_fn(int, int) -> bool, ny: int, nz: int)
    requires
        ny >= 0,
        nz >= 0,
    ensures
        ysum(f, ny, nz) == zsum(f, nz, ny),
    decreases ny,
{
    if ny > 0 {
        lemma_swap(f, ny - 1, nz);
        lemma_zsum_last(f, nz, ny);
    } else {
        lemma_zsum_zero(f, nz);
    }
}

proof fn lemma_zsum_zero(f: spec_fn(int, int) -> bool, nz: int)
    requires
        nz >= 0,
    ensures
        zsum(f, nz, 0) == false,
    decreases nz,
{
    if nz > 0 {
        lemma_zsum_zero(f, nz - 1);
    }
}

/// The term of the double sum: bit y of k, bit z of w, entry (y, z) of the matrix.
pub open spec fn tterm(res: Seq<u16>, k: u16, w: u16) -> spec_fn(int, int) -> bool {
    |y: int, z: int| bit(k, y) && bit(w, z) && bit(res[y], z)
}

proof fn lemma_row_part(res: Seq<u16>, rest: Seq<u16>, k: u16, w: u16, y: int, m: int)
    requires
        transposed(res, rest),
        0 <= y < 9,
        0 <= m <= 9,
    ensures
        (bit(k, y) && crate::tensor::bsum(rest, w, m, y)) == rsum(tterm(res, k, w), y, m),
    decreases m,
{
    if m > 0 {
        lemma_row_part(res, rest, k, w, y, m - 1);
        assert(bit(rest[m - 1], y) == bit(res[y], m - 1));
    }
}

proof fn lemma_col_part(res: Seq<u16>, k: u16, w: u16, z: int, m: int)
    requires
        res.len() == 9,
        0 <= z < 9,
        0 <= m <= 9,
    ensures
        (bit(w, z) && crate::tensor::bsum(res, k, m, z)) == csum(tterm(res, k, w), z, m),
    decreases m,
{
    if m > 0 {
        lemma_col_part(res, k, w, z, m - 1);
    }
}

proof fn lemma_dot_rows(res: Seq<u16>, rest: Seq<u16>, k: u16, w: u16, n: int)
    requires
        transposed(res, rest),
        0 <= n <= 9,
    ensures
        crate::tensor::dotn(comb(rest, w, 9), k, n) == ysum(tterm(res, k, w), n, 9),
    decreases n,
{
    if n > 0 {
        lemma_dot_rows(res, rest, k, w, n - 1);
        crate::tensor::lemma_comb_bitsum(rest, w, 9, n - 1);
        lemma_row_part(res, rest, k, w, n - 1, 9);
    }
}

proof fn lemma_dot_cols(res: Seq<u16>, k: u16, w: u16, n: int)
    requires
        res.len() == 9,
        0 <= n <= 9,
    ensures
        crate::tensor::dotn(comb(res, k, 9), w, n) == zsum(tterm(res, k, w), n, 9),
    decreases n,
{
    if n > 0 {
        lemma_dot_cols(res, k, w, n - 1);
        crate::tensor::lemma_comb_bitsum(res, k, 9, n - 1);
        lemma_col_part(res, k, w, n - 1, 9);
    }
}

/// k . (M w) = (k^T M) . w: the dot product of k with a combination of the columns equals the dot product of
/// the matching combination of the rows with w.
pub proof fn lemma_transpose_dot(res: Seq<u16>, rest: Seq<u16>, w: u16, k: u16)
    requires
        transposed(res, rest),
    ensures
        crate::tensor::dotn(comb(rest, w, 9), k, 9) == crate::tensor::dotn(comb(res, k, 9), w, 9),
{
    lemma_dot_rows(res, rest, k, w, 9);
    lemma_dot_cols(res, k, w, 9);
    lemma_swap(tterm(res, k, w), 9, 9);
}

proof fn lemma_dot_zero(w: u16, n: int)
    requires
        0 <= n <= 9,
    ensures
        crate::tensor::dotn(0u16, w, n) == false,
    decreases n,
{
    if n > 0 {
        lemma_dot_zero(w, n - 1);
        let t = (n - 1) as u16;
        assert((0u16 >> t) & 1u16 == 0u16) by (bit_vector);
    }
}

/// A combination of vectors below 512 is below 512.
pub proof fn lemma_comb_lt512(v: Seq<u16>, k: u16, n: int)
    requires
        0 <= n <= 16,
        n <= v.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] v[j] < 512,
    ensures
        comb(v, k, n) < 512,
    decreases n,
{
    if n > 0 {
        lemma_comb_lt512(v, k, n - 1);
        let c = comb(v, k, n - 1);
        let x = v[n - 1];
        assert(c < 512u16 && x < 512u16 ==> (c ^ x) < 512u16 && (c ^ 0u16) < 512u16) by (bit_vector);
    }
}

/// ckern's masks_of: the vectors orthogonal to every left-kernel vector (col) and to every right-kernel vector
/// (row).  hyp0[k] is the set of v with v . k = 0.
#[verifier::loop_isolation(false)]
#[inline(always)]
pub fn masks_of(inf: &Info, hyp0: &Vec<M512>) -> (out: (M512, M512))
    requires
        hyp0.len() == 512,
        forall|k: int, v: int| 0 <= k < 512 && 0 <= v < 512 ==> #[trigger] mbit(hyp0[k], v) == !crate::tensor::dotn(
            v as u16,
            k as u16,
            9,
        ),
        inf.nlk <= 9,
        inf.nrk <= 9,
        forall|i: int| 0 <= i < inf.nlk ==> #[trigger] inf.lker[i] < 512,
        forall|i: int| 0 <= i < inf.nrk ==> #[trigger] inf.rker[i] < 512,
    ensures
        forall|v: int| 0 <= v < 512 ==> (mbit(out.0, v) <==> forall|i: int| 0 <= i < inf.nlk ==> !crate::tensor::dotn(
            v as u16,
            #[trigger] inf.lker[i],
            9,
        )),
        forall|v: int| 0 <= v < 512 ==> (mbit(out.1, v) <==> forall|i: int| 0 <= i < inf.nrk ==> !crate::tensor::dotn(
            v as u16,
            #[trigger] inf.rker[i],
            9,
        )),
{
    let mut col: M512 = [0xffff_ffff_ffff_ffffu64; 8];
    proof {
        assert forall|v: int| 0 <= v < 512 implies #[trigger] mbit(col, v) by {
            let s = (v % 64) as u64;
            assert(s < 64 ==> ((0xffff_ffff_ffff_ffffu64 >> s) & 1u64) == 1u64) by (bit_vector);
        }
    }
    let mut i: usize = 0;
    while i < inf.nlk as usize
        invariant
            hyp0.len() == 512,
            inf.nlk <= 9,
            i <= inf.nlk,
            forall|v: int| 0 <= v < 512 ==> (mbit(col, v) <==> forall|j: int| 0 <= j < i ==> !crate::tensor::dotn(
                v as u16,
                #[trigger] inf.lker[j],
                9,
            )),
        decreases inf.nlk - i,
    {
        let k = inf.lker[i] as usize;
        proof {
            assert(inf.lker[i as int] < 512);
            assert forall|v: int| 0 <= v < 512 implies mbit(hyp0[k as int], v) == !crate::tensor::dotn(v as u16,
                inf.lker[i as int], 9) by {
                assert(mbit(hyp0[k as int], v) == !crate::tensor::dotn(v as u16, k as u16, 9));
            }
        }
        let ghost m_old = col;
        m_and(&mut col, &hyp0[k]);
        proof {
            let ii = i as int;
            assert forall|v: int| 0 <= v < 512 implies (mbit(col, v) <==> forall|j: int| 0 <= j < ii + 1
                ==> !crate::tensor::dotn(v as u16, #[trigger] inf.lker[j], 9)) by {
                if mbit(col, v) {
                    assert(mbit(m_old, v) && mbit(hyp0[k as int], v));
                    assert forall|j: int| 0 <= j < ii + 1 implies !crate::tensor::dotn(v as u16, #[trigger] inf.lker[j],
                        9) by {
                        if j < ii {
                            assert(forall|j2: int| 0 <= j2 < ii ==> !crate::tensor::dotn(v as u16, #[trigger] inf.lker[j2], 9));
                        }
                    }
                } else if forall|j: int| 0 <= j < ii + 1 ==> !crate::tensor::dotn(v as u16, #[trigger] inf.lker[j], 9) {
                    assert(!crate::tensor::dotn(v as u16, inf.lker[ii], 9));
                    assert(forall|j2: int| 0 <= j2 < ii ==> !crate::tensor::dotn(v as u16, #[trigger] inf.lker[j2], 9));
                    assert(mbit(m_old, v));
                    assert(mbit(hyp0[k as int], v));
                }
            }
        }
        i = i + 1;
    }
    let mut row: M512 = [0xffff_ffff_ffff_ffffu64; 8];
    proof {
        assert forall|v: int| 0 <= v < 512 implies #[trigger] mbit(row, v) by {
            let s = (v % 64) as u64;
            assert(s < 64 ==> ((0xffff_ffff_ffff_ffffu64 >> s) & 1u64) == 1u64) by (bit_vector);
        }
    }
    let mut i: usize = 0;
    while i < inf.nrk as usize
        invariant
            hyp0.len() == 512,
            inf.nrk <= 9,
            i <= inf.nrk,
            forall|v: int| 0 <= v < 512 ==> (mbit(row, v) <==> forall|j: int| 0 <= j < i ==> !crate::tensor::dotn(
                v as u16,
                #[trigger] inf.rker[j],
                9,
            )),
        decreases inf.nrk - i,
    {
        let k = inf.rker[i] as usize;
        proof {
            assert(inf.rker[i as int] < 512);
            assert forall|v: int| 0 <= v < 512 implies mbit(hyp0[k as int], v) == !crate::tensor::dotn(v as u16,
                inf.rker[i as int], 9) by {
                assert(mbit(hyp0[k as int], v) == !crate::tensor::dotn(v as u16, k as u16, 9));
            }
        }
        let ghost m_old = row;
        m_and(&mut row, &hyp0[k]);
        proof {
            let ii = i as int;
            assert forall|v: int| 0 <= v < 512 implies (mbit(row, v) <==> forall|j: int| 0 <= j < ii + 1
                ==> !crate::tensor::dotn(v as u16, #[trigger] inf.rker[j], 9)) by {
                if mbit(row, v) {
                    assert(mbit(m_old, v) && mbit(hyp0[k as int], v));
                    assert forall|j: int| 0 <= j < ii + 1 implies !crate::tensor::dotn(v as u16, #[trigger] inf.rker[j],
                        9) by {
                        if j < ii {
                            assert(forall|j2: int| 0 <= j2 < ii ==> !crate::tensor::dotn(v as u16, #[trigger] inf.rker[j2], 9));
                        }
                    }
                } else if forall|j: int| 0 <= j < ii + 1 ==> !crate::tensor::dotn(v as u16, #[trigger] inf.rker[j], 9) {
                    assert(!crate::tensor::dotn(v as u16, inf.rker[ii], 9));
                    assert(forall|j2: int| 0 <= j2 < ii ==> !crate::tensor::dotn(v as u16, #[trigger] inf.rker[j2], 9));
                    assert(mbit(m_old, v));
                    assert(mbit(hyp0[k as int], v));
                }
            }
        }
        i = i + 1;
    }
    (col, row)
}

/// Soundness of the masks: every combination of the columns lies in col, and every combination of the rows in row.
pub proof fn lemma_masks_sound(inf: Info, res: Seq<u16>, rest: Seq<u16>, w: u16)
    requires
        info_ok(inf, res, rest),
        transposed(res, rest),
    ensures
        forall|i: int| 0 <= i < inf.nlk ==> !crate::tensor::dotn(comb(rest, w, 9), #[trigger] inf.lker[i], 9),
        forall|i: int| 0 <= i < inf.nrk ==> !crate::tensor::dotn(comb(res, w, 9), #[trigger] inf.rker[i], 9),
{
    assert forall|i: int| 0 <= i < inf.nlk implies !crate::tensor::dotn(comb(rest, w, 9), #[trigger] inf.lker[i], 9) by {
        lemma_transpose_dot(res, rest, w, inf.lker[i]);
        lemma_dot_zero(w, 9);
    }
    assert(transposed(rest, res)) by {
        assert forall|y: int, z: int| 0 <= y < 9 && 0 <= z < 9 implies #[trigger] bit(res[z], y) == bit(rest[y], z) by {
            assert(bit(rest[y], z) == bit(res[z], y));
        }
    }
    assert forall|i: int| 0 <= i < inf.nrk implies !crate::tensor::dotn(comb(res, w, 9), #[trigger] inf.rker[i], 9) by {
        lemma_transpose_dot(rest, res, w, inf.rker[i]);
        lemma_dot_zero(w, 9);
    }
}

} // verus!
