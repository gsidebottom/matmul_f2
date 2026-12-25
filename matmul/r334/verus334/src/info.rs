//! Info::compute (`ckern_lib.rs` lines 56-142): the echelon families of the
//! column space and of the row space of a residual, the combinations that
//! give them, and the two kernels; with pre_y.
//!
//! ckern writes the column pass and the row pass out; here both are one
//! verified function, `echelon_pass`, and the descending extraction is
//! another, `extract`.

use vstd::prelude::*;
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
pub fn echelon_pass(v: &[u16; 12]) -> (out: ([u16; 12], [u16; 12], [u16; 12], u8))
    requires
        forall|j: int| 0 <= j < 12 ==> v[j] < 4096,
    ensures
        forall|h: int| 0 <= h < 12 ==> (out.0[h] == 0 || lead(out.0[h], h)),
        forall|h: int| 0 <= h < 12 ==> #[trigger] out.0[h] == comb(v@, out.1[h], 12),
        forall|j: int| 0 <= j < 12 ==> in_span(out.0@, 12, #[trigger] v[j]),
        out.3 <= 12,
        forall|i: int| 0 <= i < out.3 ==> comb(v@, #[trigger] out.2[i], 12) == 0u16,
        forall|i: int| 0 <= i < out.3 ==> #[trigger] out.2[i] < 4096,
        forall|h: int| 0 <= h < 12 ==> #[trigger] out.1[h] < 4096,
{
    let mut bv = [0u16; 12];
    let mut bc = [0u16; 12];
    let mut ker = [0u16; 12];
    let mut nk: u8 = 0;
    let ghost mut gr: Seq<u16> = Seq::new(12, |j: int| 0u16);
    proof {
        lemma_comb_zero(v@, 12);
    }
    for z in 0..12
        invariant
            gr.len() == 12,
            forall|h: int| 0 <= h < 12 ==> (bv[h] == 0 || lead(bv[h], h)),
            forall|h: int| 0 <= h < 12 ==> #[trigger] bv[h] == comb(v@, bc[h], 12),
            forall|j: int| 0 <= j < z ==> v[j] == comb(bv@, #[trigger] gr[j], 12),
            forall|j: int, h: int| 0 <= j < z && 0 <= h < 12 && #[trigger] bit(gr[j], h) ==> bv[h] != 0,
            nk <= z,
            forall|i: int| 0 <= i < nk ==> comb(v@, #[trigger] ker[i], 12) == 0u16,
            forall|i: int| 0 <= i < nk ==> #[trigger] ker[i] < 4096,
            forall|h: int| 0 <= h < 12 ==> #[trigger] bc[h] < 4096,
    {
        let mut a = v[z];
        let mut k = 1u16 << (z as u16);
        let mut placed = false;
        let ghost mut gv: u16 = 0u16;
        proof {
            let tz = z as u16;
            assert(tz < 12 ==> (1u16 << tz) < 4096u16) by (bit_vector);
            lemma_comb_single(v@, z as int, 12);
            lemma_comb_zero(bv@, 12);
            let w = a;
            assert(w ^ 0u16 == w) by (bit_vector);
            assert forall|h: int| 0 <= h < 12 implies !#[trigger] bit(0u16, h) by {
                let t = h as u16;
                assert((0u16 >> t) & 1u16 == 0u16) by (bit_vector);
            }
        }
        while a != 0 && !placed
            invariant
                gr.len() == 12,
                forall|h: int| 0 <= h < 12 ==> (bv[h] == 0 || lead(bv[h], h)),
                forall|h: int| 0 <= h < 12 ==> #[trigger] bv[h] == comb(v@, bc[h], 12),
                a < 4096,
                nk <= z,
                forall|i: int| 0 <= i < nk ==> comb(v@, #[trigger] ker[i], 12) == 0u16,
                a == comb(v@, k, 12),
                k < 4096,
                forall|i: int| 0 <= i < nk ==> #[trigger] ker[i] < 4096,
                forall|h: int| 0 <= h < 12 ==> #[trigger] bc[h] < 4096,
                placed ==> a != 0,
                !placed ==> v[z as int] == a ^ comb(bv@, gv, 12),
                !placed ==> forall|h: int| 0 <= h < 12 && #[trigger] bit(gv, h) ==> bv[h] != 0,
                !placed ==> forall|j: int| 0 <= j < z ==> v[j] == comb(bv@, #[trigger] gr[j], 12),
                !placed ==> forall|j: int, h: int|
                    0 <= j < z && 0 <= h < 12 && #[trigger] bit(gr[j], h) ==> bv[h] != 0,
                placed ==> forall|j: int| 0 <= j <= z ==> v[j] == comb(bv@, #[trigger] gr[j], 12),
                placed ==> forall|j: int, h: int|
                    0 <= j <= z && 0 <= h < 12 && #[trigger] bit(gr[j], h) ==> bv[h] != 0,
            decreases a + (if placed { 0int } else { 1int }),
        {
            proof {
                axiom_u16_leading_zeros(a);
            }
            let lz = a.leading_zeros();
            proof {
                let t = sub(15u16, lz as u16);
                assert(lz < 16);
                assert(a < 4096u16 && (a >> t) & 1u16 != 0u16 ==> t < 12u16) by (bit_vector);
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
                    lemma_comb_update_unselected(old_bv, hh, a, gv, 12);
                    assert forall|j: int| 0 <= j < z implies #[trigger] comb(old_bv.update(hh, a), gr[j], 12)
                        == comb(old_bv, gr[j], 12) by {
                        assert(!bit(gr[j], hh));
                        lemma_comb_update_unselected(old_bv, hh, a, gr[j], 12);
                    }
                    lemma_comb_single(old_bv.update(hh, a), hh, 12);
                    lemma_comb_xor(old_bv.update(hh, a), gv, bit_h, 12);
                }
                bv[h] = a;
                bc[h] = k;
                proof {
                    gr = gr.update(z as int, gv ^ bit_h);
                    let c = comb(old_bv, gv, 12);
                    assert((a ^ c) == (c ^ a)) by (bit_vector);
                    assert forall|j: int, g: int|
                        0 <= j <= z && 0 <= g < 12 && #[trigger] bit(gr[j], g) implies bv[g] != 0 by {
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
                    lemma_comb_xor(v@, k, bc[hh], 12);
                    lemma_comb_single(bv@, hh, 12);
                    lemma_comb_xor(bv@, gv, bit_h, 12);
                    let w = bv[hh];
                    let th = h as u16;
                    assert(th < 16 && (a >> th) == 1u16 && (w >> th) == 1u16 ==> (a ^ w) < a && (a ^ w) < 4096u16
                        || a >= 4096u16) by (bit_vector);
                    let c = comb(bv@, gv, 12);
                    assert(a ^ c == (a ^ w) ^ (c ^ w)) by (bit_vector);
                    assert forall|g: int| 0 <= g < 12 && #[trigger] bit(gv ^ bit_h, g) implies bv[g] != 0 by {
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
                    assert(k0 < 4096u16 && k1 < 4096u16 ==> (k0 ^ k1) < 4096u16) by (bit_vector);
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
                let c = comb(bv@, gv, 12);
                assert(0u16 ^ c == c) by (bit_vector);
            }
        }
    }
    proof {
        assert forall|j: int| 0 <= j < 12 implies in_span(bv@, 12, #[trigger] v[j]) by {
            assert(v[j] == comb(bv@, gr[j], 12));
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
        0 <= h < 12,
    ensures
        clr_low(sel, h) == clr_low(sel, h + 1) ^ (if bit(sel, h) { 1u16 << (h as u16) } else { 0u16 }),
        forall|l: int| 0 <= l < 16 && #[trigger] bit(clr_low(sel, h + 1), l) ==> l > h,
{
    let th = h as u16;
    let th1 = (h + 1) as u16;
    assert(th < 12 && th1 == th + 1 ==> ((sel >> th) << th) == ((sel >> th1) << th1) ^ (if (sel >> th) & 1u16
        == 1u16 { 1u16 << th } else { 0u16 })) by (bit_vector);
    assert forall|l: int| 0 <= l < 16 && #[trigger] bit(clr_low(sel, h + 1), l) implies l > h by {
        let tl = l as u16;
        assert(th1 < 16 && tl < 16 && (((sel >> th1) << th1) >> tl) & 1u16 == 1u16 ==> tl >= th1) by (bit_vector);
    }
}

/// The nonzero entries of the echelon family bv, in decreasing order of their leading bits (ckern's loops over h
/// from 8 down to 0 after each pass): every combination of bv is a combination of the first n entries of cb.
#[inline(always)]
pub fn extract(bv: &[u16; 12], bk: &[u16; 12]) -> (out: ([u16; 12], [u16; 12], [u8; 12], u8))
    requires
        forall|h: int| 0 <= h < 12 ==> (bv[h] == 0 || lead(bv[h], h)),
    ensures
        out.3 <= 12,
        out.3 == count_nz(bv@, 12),
        forall|i: int| 0 <= i < out.3 ==> #[trigger] out.2[i] < 12 && out.0[i] == bv[out.2[i] as int] && out.1[i]
            == bk[out.2[i] as int] && bv[out.2[i] as int] != 0,
        forall|i: int, j: int| 0 <= i < j < out.3 ==> out.2[i] > out.2[j],
        forall|sel: u16| in_span(out.0@, out.3 as int, #[trigger] comb(bv@, sel, 12)),
{
    let mut cb = [0u16; 12];
    let mut cc = [0u16; 12];
    let mut ch = [0u8; 12];
    let mut n: u8 = 0;
    let mut h: usize = 12;
    proof {
        lemma_count_nz_bound(bv@, 12);
        assert forall|sel: u16| in_span(cb@, 0, #[trigger] comb(bv@, clr_low(sel, 12), 12)) by {
            let s9 = clr_low(sel, 12);
            assert(((sel >> 12u16) << 12u16) >> 0u16 == (sel >> 12u16) << 12u16) by (bit_vector);
            assert forall|l: int| 0 <= l < 12 implies !#[trigger] bit(s9, l) by {
                let tl = l as u16;
                assert(tl < 12 ==> (((sel >> 12u16) << 12u16) >> tl) & 1u16 == 0u16) by (bit_vector);
            }
            lemma_comb_low_zero(bv@, s9, 12);
            lemma_comb_zero(cb@, 0);
            assert(comb(bv@, s9, 12) == comb(cb@, 0u16, 0));
        }
    }
    while h > 0
        invariant
            h <= 12,
            n <= 12 - h,
            n as nat + count_nz(bv@, h as int) == count_nz(bv@, 12),
            forall|i: int| 0 <= i < n ==> #[trigger] ch[i] < 12 && ch[i] >= h && cb[i] == bv[ch[i] as int] && cc[i]
                == bk[ch[i] as int] && bv[ch[i] as int] != 0,
            forall|i: int, j: int| 0 <= i < j < n ==> ch[i] > ch[j],
            forall|sel: u16| in_span(cb@, n as int, #[trigger] comb(bv@, clr_low(sel, h as int), 12)),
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
            assert forall|sel: u16| in_span(cb@, n as int, #[trigger] comb(bv@, clr_low(sel, hh), 12)) by {
                lemma_clr_low_step(sel, hh);
                let hi = clr_low(sel, hh + 1);
                let bh = if bit(sel, hh) { 1u16 << (hh as u16) } else { 0u16 };
                assert(in_span(cb_old, n_old, comb(bv@, hi, 12)));
                let s0 = choose|s: u16| comb(bv@, hi, 12) == comb(cb_old, s, n_old);
                lemma_comb_xor(bv@, hi, bh, 12);
                if bit(sel, hh) {
                    lemma_comb_single(bv@, hh, 12);
                } else {
                    lemma_comb_zero(bv@, 12);
                }
                let x = comb(bv@, hi, 12);
                // s1: the bits of s0 below n_old
                let s1 = s0 & sub(1u16 << (n_old as u16), 1u16);
                assert forall|l: int| 0 <= l < n_old implies #[trigger] bit(s1, l) == bit(s0, l) by {
                    let tl = l as u16;
                    let tn = n_old as u16;
                    assert(tl < tn && tn <= 12 ==> (((s0 & sub(1u16 << tn, 1u16)) >> tl) & 1u16 == 1u16) == ((s0 >> tl)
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
                        assert(tn <= 12 ==> ((s1 >> tn) & 1u16 == 0u16)) by (bit_vector)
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
                    assert(comb(bv@, clr_low(sel, hh), 12) == comb(cb@, s1 ^ bn, n_old + 1));
                } else {
                    let c1 = comb(cb@, s1, n_old);
                    assert(c1 ^ 0u16 == c1) by (bit_vector);
                    assert(comb(bv@, clr_low(sel, hh), 12) == comb(cb@, s1, n as int));
                }
            }
        }
    }
    proof {
        assert forall|sel: u16| in_span(cb@, n as int, #[trigger] comb(bv@, sel, 12)) by {
            assert((sel >> 0u16) << 0u16 == sel) by (bit_vector);
            assert(clr_low(sel, 0) == sel);
            assert(in_span(cb@, n as int, comb(bv@, clr_low(sel, 0), 12)));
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
    pub cb: [u16; 12],
    pub cc: [u16; 12],
    pub ch: [u8; 12],
    pub rb: [u16; 12],
    pub rc: [u16; 12],
    pub rh: [u8; 12],
    pub lker: [u16; 12],
    pub rker: [u16; 12],
    /// Stage S7 (kvirt.rs): 0 for the information of an elimination; 1 to 5 for one derived from the parent's, with
    /// the data of its case for `solve_v` (v, k0, y0 and the pair (b, c) of the child).  No proof reads them.
    pub vcase: u8,
    pub vv: u16,
    pub vk0: u16,
    pub vy0: u16,
    pub vpb: u16,
    pub vpc: u16,
    /// Stage S7: 1 when the families and kernels are those of an elimination of the residual that the information
    /// was made for (then `Kern::inf_ok` asks them up to slack 3); 0 otherwise.
    pub kf: u8,
}

/// An echelon family in decreasing order of leading bits whose entries are combinations of v, and whose span
/// contains every combination of v.
pub open spec fn family_ok(f: Seq<u16>, fc: Seq<u16>, fh: Seq<u8>, n: int, v: Seq<u16>) -> bool {
    &&& 0 <= n <= 12
    &&& f.len() == 12
    &&& fc.len() == 12
    &&& fh.len() == 12
    &&& forall|i: int| 0 <= i < n ==> #[trigger] fh[i] < 12 && lead(f[i], fh[i] as int) && f[i] == comb(v, fc[i], 12)
    &&& forall|i: int, j: int| 0 <= i < j < n ==> fh[i] > fh[j]
    &&& forall|w: u16| in_span(f, n, #[trigger] comb(v, w, 12))
    &&& forall|i: int| 0 <= i < n ==> #[trigger] fc[i] < 4096
}

/// The facts that Info holds about a residual with rows res and columns rest.
pub open spec fn info_ok(inf: Info, res: Seq<u16>, rest: Seq<u16>) -> bool {
    &&& inf.nlk <= 12
    &&& inf.nrk <= 12
    &&& inf.rk == inf.ncb
    &&& family_ok(inf.cb@, inf.cc@, inf.ch@, inf.ncb as int, rest)
    &&& family_ok(inf.rb@, inf.rc@, inf.rh@, inf.nrb as int, res)
    &&& forall|i: int| 0 <= i < inf.nlk ==> comb(res, #[trigger] inf.lker[i], 12) == 0u16 && inf.lker[i] < 4096
    &&& forall|i: int| 0 <= i < inf.nrk ==> comb(rest, #[trigger] inf.rker[i], 12) == 0u16 && inf.rker[i] < 4096
    &&& exists|bv: Seq<u16>, bk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(rest, bv, bk, gr, inf.rk as nat)
}

/// The facts about the kernels that the search needs of an information (stage S7): every vector of the left kernel
/// that it holds is in the left kernel of the residual, and every one of the right kernel in the right kernel.  The
/// families and the rank of the columns are not asked for: a solution that the count reads is checked when it is
/// made, and the rank of the columns follows from that of the rows (rankex.rs, rank2.rs).
pub open spec fn info_kok(inf: Info, res: Seq<u16>, rest: Seq<u16>) -> bool {
    &&& inf.nlk <= 12
    &&& inf.nrk <= 12
    &&& forall|i: int| 0 <= i < inf.nlk ==> comb(res, #[trigger] inf.lker[i], 12) == 0u16 && inf.lker[i] < 4096
    &&& forall|i: int| 0 <= i < inf.nrk ==> comb(rest, #[trigger] inf.rker[i], 12) == 0u16 && inf.rker[i] < 4096
}

/// The echelon pass and the extraction give a family_ok family; the indexed family is a rank witness.
proof fn lemma_pass_family(v: Seq<u16>, bv: Seq<u16>, bk: Seq<u16>, f: Seq<u16>, fc: Seq<u16>, fh: Seq<u8>, n: int)
    requires
        v.len() == 12,
        bv.len() == 12,
        bk.len() == 12,
        f.len() == 12,
        fc.len() == 12,
        fh.len() == 12,
        forall|h: int| 0 <= h < 12 ==> (bv[h] == 0 || lead(bv[h], h)),
        forall|h: int| 0 <= h < 12 ==> #[trigger] bv[h] == comb(v, bk[h], 12),
        forall|h: int| 0 <= h < 12 ==> #[trigger] bk[h] < 4096,
        forall|j: int| 0 <= j < 12 ==> in_span(bv, 12, #[trigger] v[j]),
        0 <= n <= 12,
        n == count_nz(bv, 12),
        forall|i: int| 0 <= i < n ==> #[trigger] fh[i] < 12 && f[i] == bv[fh[i] as int] && fc[i] == bk[fh[i] as int]
            && bv[fh[i] as int] != 0,
        forall|i: int, j: int| 0 <= i < j < n ==> fh[i] > fh[j],
        forall|sel: u16| in_span(f, n, #[trigger] comb(bv, sel, 12)),
    ensures
        family_ok(f, fc, fh, n, v),
        exists|gr: Seq<u16>| #[trigger] rank_witness(v, bv, bk, gr, n as nat),
{
    let gr = Seq::new(12, |j: int| choose|s: u16| v[j] == comb(bv, s, 12));
    assert forall|j: int| 0 <= j < 12 implies #[trigger] v[j] == comb(bv, gr[j], 12) by {
        assert(in_span(bv, 12, v[j]));
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] fh[i] < 12 && lead(f[i], fh[i] as int) && f[i] == comb(v,
        fc[i], 12) by {
        let h = fh[i] as int;
        assert(bv[h] == comb(v, bk[h], 12));
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] fc[i] < 4096 by {
        let h = fh[i] as int;
        assert(bk[h] < 4096);
    }
    assert forall|w: u16| in_span(f, n, #[trigger] comb(v, w, 12)) by {
        crate::dim::lemma_comb_compose(v, gr, bv, w, 12, 12);
        assert(in_span(f, n, comb(bv, comb(gr, w, 12), 12)));
    }
    assert(rank_witness(v, bv, bk, gr, n as nat));
}

/// ckern's Info::compute.
#[inline(always)]
pub fn info_compute(res: &[u16; 12], rest: &[u16; 12]) -> (inf: Info)
    requires
        forall|j: int| 0 <= j < 12 ==> res[j] < 4096 && rest[j] < 4096,
    ensures
        info_ok(inf, res@, rest@),
{
    let (bv, bc, rker, nrk) = echelon_pass(rest);
    let (cb, cc, ch, ncb) = extract(&bv, &bc);
    let (lv, lc, lker, nlk) = echelon_pass(res);
    let (rb, rc, rh, nrb) = extract(&lv, &lc);
    let inf = Info { rk: ncb, ncb, nrb, nlk, nrk, cb, cc, ch, rb, rc, rh, lker, rker, vcase: 0, vv: 0, vk0: 0, vy0: 0, vpb: 0, vpc: 0, kf: 1 };
    proof {
        lemma_pass_family(rest@, bv@, bc@, cb@, cc@, ch@, ncb as int);
        lemma_pass_family(res@, lv@, lc@, rb@, rc@, rh@, nrb as int);
        let gr = choose|gr: Seq<u16>| #[trigger] rank_witness(rest@, bv@, bc@, gr, ncb as nat);
        assert(rank_witness(rest@, bv@, bc@, gr, inf.rk as nat));
        assert(inf.cb@ == cb@ && inf.cc@ == cc@ && inf.ch@ == ch@);
        assert(inf.rb@ == rb@ && inf.rc@ == rc@ && inf.rh@ == rh@);
        assert(forall|i: int| 0 <= i < inf.nlk ==> comb(res@, #[trigger] inf.lker[i], 12) == 0u16 && inf.lker[i] < 4096);
        assert(forall|i: int| 0 <= i < inf.nrk ==> comb(rest@, #[trigger] inf.rker[i], 12) == 0u16 && inf.rker[i] < 4096);
    }
    inf
}

/// x with comb(rest, x) = b for b in the column space (ckern's Info::pre_x).
#[inline(always)]
pub fn info_pre_x(inf: &Info, b: u16, Ghost(res): Ghost<Seq<u16>>, Ghost(rest): Ghost<Seq<u16>>) -> (x: u16)
    requires
        info_ok(*inf, res, rest),
    ensures
        in_span(inf.cb@, inf.ncb as int, b) ==> comb(rest, x, 12) == b,
        x < 4096,
{
    proof {
        assert forall|i: int| 0 <= i < inf.ncb implies inf.ch[i] < 12 && lead(#[trigger] inf.cb[i], inf.ch[i] as int) by {
            assert(inf.ch@[i] < 12);
        }
        assert forall|i: int| 0 <= i < inf.ncb implies #[trigger] inf.cb[i] == comb(rest, inf.cc[i], 12) by {
            assert(inf.ch@[i] < 12);
        }
        assert forall|i: int| 0 <= i < inf.ncb implies #[trigger] inf.cc[i] < 4096 by {
            assert(inf.cc@[i] < 4096);
        }
    }
    pre_x(&inf.cb, &inf.cc, &inf.ch, inf.ncb, b, Ghost(rest))
}

/// As `info_pre_x`, with what is left of b after the reduction (ccore's in_col): the rest is 0 when b is in the
/// span of the column family.
#[inline(always)]
pub fn info_pre_xa(inf: &Info, b: u16, Ghost(res): Ghost<Seq<u16>>, Ghost(rest): Ghost<Seq<u16>>) -> (out: (u16, u16))
    requires
        info_ok(*inf, res, rest),
    ensures
        comb(rest, out.0, 12) == b ^ out.1,
        in_span(inf.cb@, inf.ncb as int, b) ==> out.1 == 0,
        out.0 < 4096,
{
    proof {
        assert forall|i: int| 0 <= i < inf.ncb implies inf.ch[i] < 12 && lead(#[trigger] inf.cb[i], inf.ch[i] as int) by {
            assert(inf.ch@[i] < 12);
        }
        assert forall|i: int| 0 <= i < inf.ncb implies #[trigger] inf.cb[i] == comb(rest, inf.cc[i], 12) by {
            assert(inf.ch@[i] < 12);
        }
        assert forall|i: int| 0 <= i < inf.ncb implies #[trigger] inf.cc[i] < 4096 by {
            assert(inf.cc@[i] < 4096);
        }
    }
    pre_xa(&inf.cb, &inf.cc, &inf.ch, inf.ncb, b, Ghost(rest))
}

/// y with comb(res, y) = c for c in the row space (ckern's Info::pre_y).
#[inline(always)]
pub fn info_pre_y(inf: &Info, c: u16, Ghost(res): Ghost<Seq<u16>>, Ghost(rest): Ghost<Seq<u16>>) -> (y: u16)
    requires
        info_ok(*inf, res, rest),
    ensures
        in_span(inf.rb@, inf.nrb as int, c) ==> comb(res, y, 12) == c,
        y < 4096,
{
    proof {
        assert forall|i: int| 0 <= i < inf.nrb implies inf.rh[i] < 12 && lead(#[trigger] inf.rb[i], inf.rh[i] as int) by {
            assert(inf.rh@[i] < 12);
        }
        assert forall|i: int| 0 <= i < inf.nrb implies #[trigger] inf.rb[i] == comb(res, inf.rc[i], 12) by {
            assert(inf.rh@[i] < 12);
        }
        assert forall|i: int| 0 <= i < inf.nrb implies #[trigger] inf.rc[i] < 4096 by {
            assert(inf.rc@[i] < 4096);
        }
    }
    pre_x(&inf.rb, &inf.rc, &inf.rh, inf.nrb, c, Ghost(res))
}

/// rest holds the columns of the matrix whose rows are res.
pub open spec fn transposed(res: Seq<u16>, rest: Seq<u16>) -> bool {
    &&& res.len() == 12
    &&& rest.len() == 12
    &&& forall|y: int, z: int| 0 <= y < 12 && 0 <= z < 12 ==> #[trigger] bit(rest[z], y) == bit(res[y], z)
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
        0 <= y < 12,
        0 <= m <= 12,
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
        res.len() == 12,
        0 <= z < 12,
        0 <= m <= 12,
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
        0 <= n <= 12,
    ensures
        crate::tensor::dotn(comb(rest, w, 12), k, n) == ysum(tterm(res, k, w), n, 12),
    decreases n,
{
    if n > 0 {
        lemma_dot_rows(res, rest, k, w, n - 1);
        crate::tensor::lemma_comb_bitsum(rest, w, 12, n - 1);
        lemma_row_part(res, rest, k, w, n - 1, 12);
    }
}

proof fn lemma_dot_cols(res: Seq<u16>, k: u16, w: u16, n: int)
    requires
        res.len() == 12,
        0 <= n <= 12,
    ensures
        crate::tensor::dotn(comb(res, k, 12), w, n) == zsum(tterm(res, k, w), n, 12),
    decreases n,
{
    if n > 0 {
        lemma_dot_cols(res, k, w, n - 1);
        crate::tensor::lemma_comb_bitsum(res, k, 12, n - 1);
        lemma_col_part(res, k, w, n - 1, 12);
    }
}

/// k . (M w) = (k^T M) . w: the dot product of k with a combination of the columns equals the dot product of
/// the matching combination of the rows with w.
pub proof fn lemma_transpose_dot(res: Seq<u16>, rest: Seq<u16>, w: u16, k: u16)
    requires
        transposed(res, rest),
    ensures
        crate::tensor::dotn(comb(rest, w, 12), k, 12) == crate::tensor::dotn(comb(res, k, 12), w, 12),
{
    lemma_dot_rows(res, rest, k, w, 12);
    lemma_dot_cols(res, k, w, 12);
    lemma_swap(tterm(res, k, w), 12, 12);
}

proof fn lemma_dot_zero(w: u16, n: int)
    requires
        0 <= n <= 12,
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

/// A combination of vectors below 4096 is below 4096.
pub proof fn lemma_comb_lt4096(v: Seq<u16>, k: u16, n: int)
    requires
        0 <= n <= 16,
        n <= v.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] v[j] < 4096,
    ensures
        comb(v, k, n) < 4096,
    decreases n,
{
    if n > 0 {
        lemma_comb_lt4096(v, k, n - 1);
        let c = comb(v, k, n - 1);
        let x = v[n - 1];
        assert(c < 4096u16 && x < 4096u16 ==> (c ^ x) < 4096u16 && (c ^ 0u16) < 4096u16) by (bit_vector);
    }
}

/// Every combination of the columns is orthogonal to the left kernel, and every combination of the rows to the
/// right kernel.
pub proof fn lemma_span_orth(inf: Info, res: Seq<u16>, rest: Seq<u16>, w: u16)
    requires
        info_kok(inf, res, rest),
        transposed(res, rest),
    ensures
        forall|i: int| 0 <= i < inf.nlk ==> !crate::tensor::dotn(comb(rest, w, 12), #[trigger] inf.lker[i], 12),
        forall|i: int| 0 <= i < inf.nrk ==> !crate::tensor::dotn(comb(res, w, 12), #[trigger] inf.rker[i], 12),
{
    assert forall|i: int| 0 <= i < inf.nlk implies !crate::tensor::dotn(comb(rest, w, 12), #[trigger] inf.lker[i], 12) by {
        lemma_transpose_dot(res, rest, w, inf.lker[i]);
        lemma_dot_zero(w, 12);
    }
    assert(transposed(rest, res)) by {
        assert forall|y: int, z: int| 0 <= y < 12 && 0 <= z < 12 implies #[trigger] bit(res[z], y) == bit(rest[y], z) by {
            assert(bit(rest[y], z) == bit(res[z], y));
        }
    }
    assert forall|i: int| 0 <= i < inf.nrk implies !crate::tensor::dotn(comb(res, w, 12), #[trigger] inf.rker[i], 12) by {
        lemma_transpose_dot(rest, res, w, inf.rker[i]);
        lemma_dot_zero(w, 12);
    }
}

} // verus!
