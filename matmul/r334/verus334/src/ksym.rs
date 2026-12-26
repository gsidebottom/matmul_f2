//! The symmetries of the pairs (stage S2 of PLAN_334.md): the tables of ../ccore.rs `setup`.
//!
//! An element S of GL4 acts on the second and third factors by (b, c) -> (b S, S^-1 c).  A table element holds the
//! images of the twelve unit vectors under both maps (`gb`, `gc`), so the action is `comb(gb, b, 12)`.
//!
//! What the proofs use, and how the run gets it (nothing here is assumed about GL4):
//! - every element keeps nonzero vectors nonzero (`nz_ok`): `linv_check` multiplies the images with those of the
//!   inverse matrix and finds the unit vectors (`lemma_left_inverse`); an element that fails is left out;
//! - every element keeps the target (`inv_ok`): `KRoot::new` checks it for each element on the rows of the target
//!   (`inv_check`), and gives no tables when one fails;
//! - a second factor outside `omin` has an element that lowers it (`lowers_b`), and a third factor whose bit in
//!   `cmin` is clear has an element that fixes the second factor and lowers it (`lowers_c`): the loops that build
//!   the two tables find these elements.
//! The lists of the elements that fix a second factor (`stab_g`) need no property: the search checks each element
//! that it takes from them.  A list that misses an element only makes the search larger.
//!
//! `KRoot` holds, for the target of a class: for every functional X and every second factor b of `omin`, the
//! vector x with T(X) x = b when there is one (`xcol`), and the products of b with the left kernel of T(X)
//! (`mcol`).  The root of every leaf reads them (ccore's xcol).

use vstd::prelude::*;
use crate::linalg::*;
use crate::sym::*;
use crate::info::*;
use crate::ktab::*;
use crate::kcand::*;
use crate::lsys::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dotn, mask_of};
#[cfg(verus_keep_ghost)]
use crate::sym::lemma_bit_xor;

verus! {

/// comb(img, k, 12).
#[inline]
pub fn comb12(img: &[u16; 12], k: u16) -> (v: u16)
    ensures
        v == comb(img@, k, 12),
{
    let mut v: u16 = 0;
    let mut j: usize = 0;
    while j < 12
        invariant
            j <= 12,
            v == comb(img@, k, j as int),
        decreases 12 - j,
    {
        let ghost v0 = v;
        if (k >> (j as u16)) & 1 == 1 {
            v = v ^ img[j];
        } else {
            proof {
                assert(v0 ^ 0u16 == v0) by (bit_vector);
            }
        }
        j = j + 1;
    }
    v
}

/// Applying img1 and then img2 is the action of the images comp of the composition.
pub proof fn lemma_comb_compose(img1: Seq<u16>, img2: Seq<u16>, comp: Seq<u16>, w: u16, n: int)
    requires
        0 <= n <= 12,
        forall|y: int| 0 <= y < n ==> #[trigger] comp[y] == comb(img2, img1[y], 12),
    ensures
        comb(img2, comb(img1, w, n), 12) == comb(comp, w, n),
    decreases n,
{
    if n <= 0 {
        lemma_comb_zero(img2, 12);
    } else {
        lemma_comb_compose(img1, img2, comp, w, n - 1);
        let p = comb(img1, w, n - 1);
        let q = if bit(w, n - 1) {
            img1[n - 1]
        } else {
            0u16
        };
        lemma_comb_xor(img2, p, q, 12);
        lemma_comb_zero(img2, 12);
        assert(comp[n - 1] == comb(img2, img1[n - 1], 12));
    }
}

/// The combination of the unit vectors by w is w below 2^n.
pub proof fn lemma_comb_units(u: Seq<u16>, w: u16, n: int)
    requires
        0 <= n <= 12,
        forall|y: int| 0 <= y < n ==> #[trigger] u[y] == (1u16 << (y as u16)),
    ensures
        comb(u, w, n) == w & sub(1u16 << (n as u16), 1u16),
    decreases n,
{
    if n <= 0 {
        assert(w & sub(1u16 << 0u16, 1u16) == 0u16) by (bit_vector);
    } else {
        lemma_comb_units(u, w, n - 1);
        let tn = (n - 1) as u16;
        let tn1 = n as u16;
        assert(u[n - 1] == (1u16 << tn));
        assert(tn < 12 && tn1 == add(tn, 1) ==> ((w & sub(1u16 << tn, 1u16)) ^ (if (w >> tn) & 1u16 == 1u16 {
            1u16 << tn
        } else {
            0u16
        })) == w & sub(1u16 << tn1, 1u16)) by (bit_vector);
    }
}

/// Images with a left inverse keep nonzero vectors nonzero.
pub proof fn lemma_left_inverse(img: Seq<u16>, inv: Seq<u16>)
    requires
        img.len() == 12,
        forall|y: int| 0 <= y < 12 ==> #[trigger] img[y] < 4096,
        forall|y: int| 0 <= y < 12 ==> comb(inv, #[trigger] img[y], 12) == (1u16 << (y as u16)),
    ensures
        nz_ok(img),
{
    assert forall|w: u16| 1 <= w < 4096 implies 1 <= #[trigger] comb(img, w, 12) < 4096 by {
        lemma_comb_lt4096(img, w, 12);
        let u = Seq::new(12, |y: int| 1u16 << (y as u16));
        assert forall|y: int| 0 <= y < 12 implies #[trigger] u[y] == comb(inv, img[y], 12) by {
            assert(comb(inv, img[y], 12) == (1u16 << (y as u16)));
        }
        lemma_comb_compose(img, inv, u, w, 12);
        lemma_comb_units(u, w, 12);
        assert(w < 4096u16 ==> w & sub(1u16 << 12u16, 1u16) == w) by (bit_vector);
        if comb(img, w, 12) == 0 {
            lemma_comb_zero(inv, 12);
        }
    }
}

/// Does inv undo img on the twelve unit vectors?  Then img keeps nonzero vectors nonzero.
pub fn linv_check(img: &[u16; 12], inv: &[u16; 12]) -> (ok: bool)
    ensures
        ok ==> nz_ok(img@),
{
    let mut y: usize = 0;
    while y < 12
        invariant
            y <= 12,
            forall|y2: int| 0 <= y2 < y ==> #[trigger] img[y2] < 4096,
            forall|y2: int| 0 <= y2 < y ==> comb(inv@, #[trigger] img[y2], 12) == (1u16 << (y2 as u16)),
        decreases 12 - y,
    {
        if img[y] >= 4096 {
            return false;
        }
        if comb12(inv, img[y]) != (1u16 << (y as u16)) {
            return false;
        }
        y = y + 1;
    }
    proof {
        lemma_left_inverse(img@, inv@);
    }
    true
}

/// The inverse of a 4 x 4 matrix with the rows s (Gauss-Jordan, as ccore's setup); false when a pivot is missing.
/// Nothing is proved of the result: `linv_check` tests it.
fn inv4(s: &[u16; 4]) -> (out: (bool, [u16; 4]))
    requires
        forall|k: int| 0 <= k < 4 ==> #[trigger] s[k] < 16,
    ensures
        forall|k: int| 0 <= k < 4 ==> #[trigger] out.1[k] < 16,
{
    let mut a = *s;
    let mut e = [1u16, 2, 4, 8];
    let mut col: usize = 0;
    while col < 4
        invariant
            col <= 4,
            forall|k: int| 0 <= k < 4 ==> #[trigger] a[k] < 16,
            forall|k: int| 0 <= k < 4 ==> #[trigger] e[k] < 16,
        decreases 4 - col,
    {
        let mut pv = col;
        while pv < 4 && (a[pv] >> (col as u16)) & 1 == 0
            invariant
                col <= pv <= 4,
            decreases 4 - pv,
        {
            pv = pv + 1;
        }
        if pv == 4 {
            return (false, e);
        }
        let ta = a[col];
        let te = e[col];
        a[col] = a[pv];
        e[col] = e[pv];
        a[pv] = ta;
        e[pv] = te;
        let mut r: usize = 0;
        while r < 4
            invariant
                r <= 4,
                col < 4,
                forall|k: int| 0 <= k < 4 ==> #[trigger] a[k] < 16,
                forall|k: int| 0 <= k < 4 ==> #[trigger] e[k] < 16,
            decreases 4 - r,
        {
            if r != col && (a[r] >> (col as u16)) & 1 == 1 {
                let (x1, x2, y1, y2) = (a[r], a[col], e[r], e[col]);
                proof {
                    assert(x1 < 16u16 && x2 < 16u16 ==> (x1 ^ x2) < 16u16) by (bit_vector);
                    assert(y1 < 16u16 && y2 < 16u16 ==> (y1 ^ y2) < 16u16) by (bit_vector);
                }
                a[r] = x1 ^ x2;
                e[r] = y1 ^ y2;
            }
            r = r + 1;
        }
        col = col + 1;
    }
    (true, e)
}

/// The images of the twelve unit vectors under b -> b M for the rows m of M (ccore's mul_b(1 << y, M)): the unit
/// vector y = 4 j + k is row j with the bit k, and its image has row k of M in row j.
fn b_images(m: &[u16; 4]) -> (img: [u16; 12])
    requires
        forall|k: int| 0 <= k < 4 ==> #[trigger] m[k] < 16,
    ensures
        forall|y: int| 0 <= y < 12 ==> #[trigger] img[y] < 4096,
{
    let mut img = [0u16; 12];
    let mut y: usize = 0;
    while y < 12
        invariant
            y <= 12,
            forall|k: int| 0 <= k < 4 ==> #[trigger] m[k] < 16,
            forall|y2: int| 0 <= y2 < y ==> #[trigger] img[y2] < 4096,
        decreases 12 - y,
    {
        let row = m[y % 4];
        let sh = (4 * (y / 4)) as u16;
        proof {
            assert(m[(y % 4) as int] < 16);
            assert(y / 4 <= 2);
            assert(row < 16u16 && sh <= 8u16 ==> (row << sh) < 4096u16) by (bit_vector);
        }
        img[y] = row << sh;
        y = y + 1;
    }
    img
}

/// The images of the twelve unit vectors under c -> M c for the rows m of M (ccore's act_c with e = m): the unit
/// vector z = 3 k + i is row k with the bit i, and its image has the bit i in every row rr with M[rr][k] = 1.
fn c_images(m: &[u16; 4]) -> (img: [u16; 12])
    ensures
        forall|z: int| 0 <= z < 12 ==> #[trigger] img[z] < 4096,
{
    let mut img = [0u16; 12];
    let mut z: usize = 0;
    while z < 12
        invariant
            z <= 12,
            forall|z2: int| 0 <= z2 < z ==> #[trigger] img[z2] < 4096,
        decreases 12 - z,
    {
        let k = (z / 3) as u16;
        let i = (z % 3) as u16;
        let mut v: u16 = 0;
        let mut rr: u16 = 0;
        while rr < 4
            invariant
                rr <= 4,
                i < 3,
                k < 4,
                v < 4096,
            decreases 4 - rr,
        {
            if (m[rr as usize] >> k) & 1 == 1 {
                let sh = 3 * rr + i;
                let ghost v0 = v;
                proof {
                    assert(v0 < 4096u16 && sh <= 11u16 ==> (v0 | (1u16 << sh)) < 4096u16) by (bit_vector);
                }
                v = v | (1u16 << sh);
            }
            rr = rr + 1;
        }
        img[z] = v;
        z = z + 1;
    }
    img
}

/// Bit c of a table of 4,096 bits.
pub open spec fn cbit(m: Seq<u64>, c: int) -> bool {
    (m[c / 64] >> ((c % 64) as u64)) & 1u64 == 1u64
}

#[inline(always)]
pub fn cbit_exec(m: &[u64; 64], c: u16) -> (r: bool)
    requires
        c < 4096,
    ensures
        r == cbit(m@, c as int),
{
    proof {
        assert(c < 4096u16 ==> (c >> 6u16) == c / 64u16 && (c & 63u16) == c % 64u16) by (bit_vector);
    }
    (m[(c >> 6) as usize] >> ((c & 63) as u64)) & 1 == 1
}

/// Some element lowers the second factor b.
pub open spec fn lowers_b(gb: Seq<[u16; 12]>, b: u16) -> bool {
    exists|g: int| 0 <= g < gb.len() && comb(#[trigger] gb[g]@, b, 12) < b
}

/// Some element fixes the second factor b and lowers the third factor c.
pub open spec fn lowers_c(gb: Seq<[u16; 12]>, gc: Seq<[u16; 12]>, b: u16, c: u16) -> bool {
    exists|g: int| 0 <= g < gb.len() && comb(#[trigger] gb[g]@, b, 12) == b && comb(gc[g]@, c, 12) < c
}

/// The elements: every 4 x 4 matrix with nonzero rows that has an inverse, in ccore's order, with the checks that
/// its two maps keep nonzero vectors nonzero.
fn gl4_elements() -> (out: (Vec<[u16; 12]>, Vec<[u16; 12]>))
    ensures
        out.0.len() == out.1.len(),
        out.0.len() <= 65536,
        forall|g: int| 0 <= g < out.0.len() ==> nz_ok(#[trigger] out.0[g]@) && nz_ok(out.1[g]@),
{
    let mut gb: Vec<[u16; 12]> = Vec::new();
    let mut gc: Vec<[u16; 12]> = Vec::new();
    let mut code: u32 = 0;
    while code < 65536
        invariant
            code <= 65536,
            gb.len() == gc.len(),
            gb.len() <= code,
            forall|g: int| 0 <= g < gb.len() ==> nz_ok(#[trigger] gb[g]@) && nz_ok(gc[g]@),
        decreases 65536 - code,
    {
        proof {
            assert(((code >> 12u32) & 15u32) < 16u32 && ((code >> 8u32) & 15u32) < 16u32 && ((code >> 4u32) & 15u32) < 16u32
                && (code & 15u32) < 16u32) by (bit_vector);
        }
        let s = [((code >> 12) & 15) as u16, ((code >> 8) & 15) as u16, ((code >> 4) & 15) as u16, (code & 15) as u16];
        if s[0] != 0 && s[1] != 0 && s[2] != 0 && s[3] != 0 {
            let (has, e) = inv4(&s);
            if has {
                let b1 = b_images(&s);
                let c1 = c_images(&e);
                let b2 = b_images(&e);
                let c2 = c_images(&s);
                if linv_check(&b1, &b2) && linv_check(&c1, &c2) {
                    let ghost gb0 = gb@;
                    let ghost gc0 = gc@;
                    gb.push(b1);
                    gc.push(c1);
                    proof {
                        assert forall|g: int| 0 <= g < gb.len() implies nz_ok(#[trigger] gb[g]@) && nz_ok(gc[g]@) by {
                            if g < gb0.len() {
                                assert(gb[g] == gb0[g]);
                                assert(gc[g] == gc0[g]);
                            }
                        }
                    }
                }
            }
        }
        code = code + 1;
    }
    (gb, gc)
}

/// For every second factor b the elements that fix it: stab_g[off[b] .. off[b + 1]].  An element fixes b when it
/// fixes its three rows; `fix` holds, per element, the row vectors v (4 bits) with v S = v.  Nothing is proved of
/// the lists but that they hold elements.
fn stab_tables(gb: &Vec<[u16; 12]>) -> (out: (Vec<usize>, Vec<u32>))
    requires
        gb.len() <= 65536,
    ensures
        out.0.len() == 4097,
        forall|b: int| 0 <= b < 4096 ==> #[trigger] out.0[b] <= out.0[b + 1] <= out.1.len(),
        forall|i: int| 0 <= i < out.1.len() ==> (#[trigger] out.1[i] as int) < gb.len(),
{
    let n = gb.len();
    let mut fix: Vec<u16> = Vec::new();
    let mut g: usize = 0;
    while g < n
        invariant
            g <= n,
            n == gb.len(),
            fix.len() == g,
        decreases n - g,
    {
        let mut m: u16 = 0;
        let mut v: u16 = 0;
        while v < 16
            invariant
                v <= 16,
                g < n,
                n == gb.len(),
            decreases 16 - v,
        {
            if comb12(&gb[g], v) == v {
                m = m | (1u16 << v);
            }
            v = v + 1;
        }
        fix.push(m);
        g = g + 1;
    }
    let mut stab_off: Vec<usize> = Vec::new();
    let mut stab_g: Vec<u32> = Vec::new();
    let mut b: usize = 0;
    while b < 4096
        invariant
            b <= 4096,
            n == gb.len(),
            n <= 65536,
            fix.len() == n,
            stab_off.len() == b,
            b > 0 ==> stab_off[b - 1] <= stab_g.len(),
            forall|b2: int| 0 <= b2 < b - 1 ==> #[trigger] stab_off[b2] <= stab_off[b2 + 1] <= stab_g.len(),
            forall|i: int| 0 <= i < stab_g.len() ==> (#[trigger] stab_g[i] as int) < n,
        decreases 4096 - b,
    {
        let ghost off0 = stab_off@;
        let ghost len0 = stab_g.len();
        stab_off.push(stab_g.len());
        let r0 = (b & 15) as u16;
        let r1 = ((b >> 4) & 15) as u16;
        let r2 = ((b >> 8) & 15) as u16;
        proof {
            assert((b & 15usize) < 16usize && ((b >> 4usize) & 15usize) < 16usize && ((b >> 8usize) & 15usize) < 16usize)
                by (bit_vector);
        }
        let mut g: usize = 0;
        while g < n
            invariant
                g <= n,
                n == gb.len(),
                n <= 65536,
                fix.len() == n,
                r0 < 16 && r1 < 16 && r2 < 16,
                stab_g.len() >= len0,
                forall|i: int| 0 <= i < stab_g.len() ==> (#[trigger] stab_g[i] as int) < n,
            decreases n - g,
        {
            let f = fix[g];
            if (f >> r0) & (f >> r1) & (f >> r2) & 1 == 1 {
                stab_g.push(g as u32);
            }
            g = g + 1;
        }
        proof {
            assert forall|b2: int| 0 <= b2 < b implies #[trigger] stab_off[b2] <= stab_off[b2 + 1] <= stab_g.len() by {
                if b2 < b - 1 {
                    assert(stab_off[b2] == off0[b2] && stab_off[b2 + 1] == off0[b2 + 1]);
                } else {
                    assert(stab_off[b2] == off0[b2]);
                }
            }
        }
        b = b + 1;
    }
    let ghost off1 = stab_off@;
    stab_off.push(stab_g.len());
    proof {
        assert forall|b2: int| 0 <= b2 < 4096 implies #[trigger] stab_off[b2] <= stab_off[b2 + 1] <= stab_g.len() by {
            if b2 < 4095 {
                assert(off1[b2] <= off1[b2 + 1] <= stab_g.len());
                assert(stab_off[b2] == off1[b2] && stab_off[b2 + 1] == off1[b2 + 1]);
            } else {
                assert(stab_off[b2] == off1[b2]);
            }
        }
    }
    (stab_off, stab_g)
}

/// What the tables of the least second factors say for the second factors below n.
pub open spec fn omin_ok(gb: Seq<[u16; 12]>, omin: Seq<u16>, oidx: Seq<u8>, n: int) -> bool {
    forall|b: int|
        1 <= b < n ==> (if (#[trigger] oidx[b]) == 255 {
            lowers_b(gb, b as u16)
        } else {
            oidx[b] < omin.len() && omin[oidx[b] as int] == b
        })
}

/// The nonzero second factors that no element lowers, and the place of every second factor in that list.  None
/// when there are more than 16.
fn omin_tables(gb: &Vec<[u16; 12]>) -> (out: Option<(Vec<u16>, Vec<u8>)>)
    ensures
        out matches Some((omin, oidx)) ==> {
            &&& oidx.len() == 4096
            &&& omin.len() <= 16
            &&& forall|i: int| 0 <= i < omin.len() ==> 1 <= #[trigger] omin[i] < 4096
            &&& omin_ok(gb@, omin@, oidx@, 4096)
        },
{
    let n = gb.len();
    let mut omin: Vec<u16> = Vec::new();
    let mut oidx: Vec<u8> = Vec::new();
    oidx.push(255);
    let mut b: u16 = 1;
    while b < 4096
        invariant
            1 <= b <= 4096,
            n == gb.len(),
            oidx.len() == b,
            omin.len() <= 16,
            forall|i: int| 0 <= i < omin.len() ==> 1 <= #[trigger] omin[i] < 4096,
            omin_ok(gb@, omin@, oidx@, b as int),
        decreases 4096 - b,
    {
        let mut low = false;
        let mut g: usize = 0;
        while g < n && !low
            invariant
                g <= n,
                n == gb.len(),
                low ==> lowers_b(gb@, b),
            decreases n - g,
        {
            if comb12(&gb[g], b) < b {
                low = true;
                proof {
                    assert(comb(gb@[g as int]@, b, 12) < b);
                }
            }
            g = g + 1;
        }
        let ghost oidx0 = oidx@;
        let ghost omin0 = omin@;
        if low {
            oidx.push(255);
        } else {
            if omin.len() >= 16 {
                return None;
            }
            let i = omin.len() as u8;
            omin.push(b);
            oidx.push(i);
        }
        proof {
            assert forall|b2: int| 1 <= b2 < b + 1 implies (if (#[trigger] oidx@[b2]) == 255 {
                lowers_b(gb@, b2 as u16)
            } else {
                oidx@[b2] < omin@.len() && omin@[oidx@[b2] as int] == b2
            }) by {
                if b2 < b {
                    assert(oidx@[b2] == oidx0[b2]);
                    if oidx0[b2] != 255 {
                        assert(omin@[oidx0[b2] as int] == omin0[oidx0[b2] as int]);
                    }
                }
            }
            assert forall|i: int| 0 <= i < omin.len() implies 1 <= #[trigger] omin[i] < 4096 by {
                if i < omin0.len() {
                    assert(omin[i] == omin0[i]);
                }
            }
        }
        b = b + 1;
    }
    Some((omin, oidx))
}

/// For the second factor bo: the third factors that no element of the list of bo lowers.  A clear bit has an
/// element that fixes bo and lowers the third factor.
fn cmin_row(gb: &Vec<[u16; 12]>, gc: &Vec<[u16; 12]>, stab_off: &Vec<usize>, stab_g: &Vec<u32>, bo: u16) -> (m: [u64; 64])
    requires
        gb.len() == gc.len(),
        stab_off.len() == 4097,
        forall|b: int| 0 <= b < 4096 ==> #[trigger] stab_off[b] <= stab_off[b + 1] <= stab_g.len(),
        forall|i: int| 0 <= i < stab_g.len() ==> (#[trigger] stab_g[i] as int) < gb.len(),
        bo < 4096,
    ensures
        forall|c: int| 0 <= c < 4096 && !#[trigger] cbit(m@, c) ==> lowers_c(gb@, gc@, bo, c as u16),
{
    let n = gb.len();
    proof {
        assert(stab_off[bo as int] <= stab_off[bo as int + 1] <= stab_g.len());
    }
    // the elements of the list of bo that fix bo
    let mut hs: Vec<u32> = Vec::new();
    let lo = stab_off[bo as usize];
    let hi = stab_off[bo as usize + 1];
    let mut k: usize = lo;
    while k < hi
        invariant
            lo <= k <= hi,
            hi <= stab_g.len(),
            n == gb.len(),
            forall|i: int| 0 <= i < stab_g.len() ==> (#[trigger] stab_g[i] as int) < gb.len(),
            forall|j: int| 0 <= j < hs.len() ==> (#[trigger] hs[j] as int) < n && comb(gb@[hs[j] as int]@, bo, 12) == bo,
        decreases hi - k,
    {
        let g = stab_g[k];
        proof {
            assert((stab_g[k as int] as int) < n);
        }
        if comb12(&gb[g as usize], bo) == bo {
            let ghost hs0 = hs@;
            hs.push(g);
            proof {
                assert forall|j: int| 0 <= j < hs.len() implies (#[trigger] hs[j] as int) < n && comb(gb@[hs[j] as int]@, bo, 12)
                    == bo by {
                    if j < hs0.len() {
                        assert(hs[j] == hs0[j]);
                    }
                }
            }
        }
        k = k + 1;
    }
    let mut m = [0u64; 64];
    let mut c: u16 = 0;
    proof {
        assert forall|c2: int| 0 <= c2 < 4096 implies !#[trigger] cbit(m@, c2) by {
            let sh = (c2 % 64) as u64;
            assert(m@[c2 / 64] == 0u64);
            assert((0u64 >> sh) & 1u64 != 1u64) by (bit_vector);
        }
    }
    while c < 4096
        invariant
            c <= 4096,
            n == gb.len(),
            gb.len() == gc.len(),
            forall|j: int| 0 <= j < hs.len() ==> (#[trigger] hs[j] as int) < n && comb(gb@[hs[j] as int]@, bo, 12) == bo,
            forall|c2: int| 0 <= c2 < c && !#[trigger] cbit(m@, c2) ==> lowers_c(gb@, gc@, bo, c2 as u16),
        decreases 4096 - c,
    {
        let mut low = false;
        let mut j: usize = 0;
        while j < hs.len() && !low
            invariant
                j <= hs.len(),
                n == gb.len(),
                gb.len() == gc.len(),
                forall|j2: int| 0 <= j2 < hs.len() ==> (#[trigger] hs[j2] as int) < n && comb(gb@[hs[j2] as int]@, bo, 12) == bo,
                low ==> lowers_c(gb@, gc@, bo, c),
            decreases hs.len() - j,
        {
            let g = hs[j] as usize;
            proof {
                assert((hs[j as int] as int) < n && comb(gb@[hs[j as int] as int]@, bo, 12) == bo);
            }
            if comb12(&gc[g], c) < c {
                low = true;
                proof {
                    assert(comb(gb@[g as int]@, bo, 12) == bo && comb(gc@[g as int]@, c, 12) < c);
                }
            }
            j = j + 1;
        }
        let ghost m0 = m@;
        if !low {
            let wi = (c >> 6) as usize;
            let sh = (c & 63) as u64;
            proof {
                assert(c < 4096u16 ==> (c >> 6u16) < 64u16 && (c & 63u16) < 64u16) by (bit_vector);
            }
            let w0 = m[wi];
            m[wi] = w0 | (1u64 << sh);
            proof {
                assert forall|c2: int| 0 <= c2 < 4096 && !#[trigger] cbit(m@, c2) implies !cbit(m0, c2) by {
                    let s2 = (c2 % 64) as u64;
                    if c2 / 64 == wi as int {
                        assert(s2 < 64 && sh < 64 && !(((w0 | (1u64 << sh)) >> s2) & 1u64 == 1u64) ==> !((w0 >> s2) & 1u64 == 1u64))
                            by (bit_vector);
                    } else {
                        assert(m@[c2 / 64] == m0[c2 / 64]);
                    }
                }
            }
        }
        proof {
            assert forall|c2: int| 0 <= c2 < c + 1 && !#[trigger] cbit(m@, c2) implies lowers_c(gb@, gc@, bo, c2 as u16) by {
                if c2 < c {
                    assert(!cbit(m0, c2));
                } else {
                    // the bit of c is set when no element lowers c
                    if !low {
                        let sh = (c & 63u16) as u64;
                        let w0 = m0[(c >> 6u16) as int];
                        assert(c < 4096u16 ==> (c >> 6u16) == c / 64u16 && (c & 63u16) == c % 64u16) by (bit_vector);
                        assert(sh < 64 ==> ((w0 | (1u64 << sh)) >> sh) & 1u64 == 1u64) by (bit_vector);
                    }
                }
            }
        }
        c = c + 1;
    }
    m
}

/// The tables of GL4.
pub struct Gl4 {
    /// Per element: the images of the unit vectors under b -> b S and under c -> S^-1 c.
    pub gb: Vec<[u16; 12]>,
    pub gc: Vec<[u16; 12]>,
    /// The elements that fix the second factor b are stab_g[stab_off[b] .. stab_off[b + 1]].
    pub stab_off: Vec<usize>,
    pub stab_g: Vec<u32>,
    /// The nonzero second factors that no element lowers, the place of each second factor in that list (255: not
    /// in it), and for each place the third factors that no element fixing the second factor lowers.
    pub omin: Vec<u16>,
    pub oidx: Vec<u8>,
    pub cmin: Vec<[u64; 64]>,
}

impl Gl4 {
    pub open spec fn wf(&self) -> bool {
        &&& self.gb.len() == self.gc.len()
        &&& forall|g: int| 0 <= g < self.gb.len() ==> nz_ok(#[trigger] self.gb[g]@) && nz_ok(self.gc[g]@)
        &&& self.stab_off.len() == 4097
        &&& forall|b: int| 0 <= b < 4096 ==> #[trigger] self.stab_off[b] <= self.stab_off[b + 1] <= self.stab_g.len()
        &&& forall|i: int| 0 <= i < self.stab_g.len() ==> (#[trigger] self.stab_g[i] as int) < self.gb.len()
        &&& self.oidx.len() == 4096
        &&& self.omin.len() <= 16
        &&& self.cmin.len() == self.omin.len()
        &&& forall|i: int| 0 <= i < self.omin.len() ==> 1 <= #[trigger] self.omin[i] < 4096
        &&& omin_ok(self.gb@, self.omin@, self.oidx@, 4096)
        &&& forall|i: int, c: int|
            0 <= i < self.omin.len() && 0 <= c < 4096 && !#[trigger] cbit(self.cmin[i]@, c) ==> lowers_c(
                self.gb@,
                self.gc@,
                self.omin[i],
                c as u16,
            )
    }

    /// The list of the elements that fix the second factor b lies in the table.
    pub proof fn lemma_stab_range(&self, b: int)
        requires
            self.wf(),
            0 <= b < 4096,
        ensures
            self.stab_off[b] <= self.stab_off[b + 1] <= self.stab_g.len(),
    {
    }

    /// Every element keeps the target ts.
    pub open spec fn inv_for(&self, ts: Seq<u16>) -> bool {
        forall|g: int| 0 <= g < self.gb.len() ==> #[trigger] inv_ok(ts, self.gb[g]@, self.gc[g]@)
    }

    /// The tables.  None when a table does not fit its bounds (more than 16 second factors that no element lowers).
    pub fn new() -> (res: Option<Gl4>)
        ensures
            res matches Some(sy) ==> sy.wf(),
    {
        let (gb, gc) = gl4_elements();
        let (stab_off, stab_g) = stab_tables(&gb);
        let (omin, oidx) = match omin_tables(&gb) {
            Some(t) => t,
            None => {
                return None;
            },
        };
        let no = omin.len();
        let mut cmin: Vec<[u64; 64]> = Vec::new();
        let mut i: usize = 0;
        while i < no
            invariant
                i <= no,
                no == omin.len(),
                gb.len() == gc.len(),
                stab_off.len() == 4097,
                forall|b: int| 0 <= b < 4096 ==> #[trigger] stab_off[b] <= stab_off[b + 1] <= stab_g.len(),
                forall|i2: int| 0 <= i2 < stab_g.len() ==> (#[trigger] stab_g[i2] as int) < gb.len(),
                forall|i2: int| 0 <= i2 < omin.len() ==> 1 <= #[trigger] omin[i2] < 4096,
                cmin.len() == i,
                forall|i2: int, c: int|
                    0 <= i2 < i && 0 <= c < 4096 && !#[trigger] cbit(cmin[i2]@, c) ==> lowers_c(gb@, gc@, omin[i2], c as u16),
            decreases no - i,
        {
            let bo = omin[i];
            proof {
                assert(1 <= omin[i as int] < 4096);
            }
            let m = cmin_row(&gb, &gc, &stab_off, &stab_g, bo);
            let ghost cmin0 = cmin@;
            cmin.push(m);
            proof {
                assert forall|i2: int, c: int| 0 <= i2 < i + 1 && 0 <= c < 4096 && !#[trigger] cbit(cmin[i2]@, c) implies lowers_c(
                    gb@,
                    gc@,
                    omin[i2],
                    c as u16,
                ) by {
                    if i2 < i {
                        assert(cmin[i2] == cmin0[i2]);
                    }
                }
            }
            i = i + 1;
        }
        Some(Gl4 { gb, gc, stab_off, stab_g, omin, oidx, cmin })
    }
}

/// Column y2 of the images as a mask.
pub fn colm_exec(bs: &[u16; 12], y2: u16) -> (m: u16)
    requires
        y2 < 16,
    ensures
        m == colm(bs@, y2 as int),
{
    let mut m: u16 = 0;
    let mut y: usize = 0;
    while y < 12
        invariant
            y <= 12,
            y2 < 16,
            m == mask_of(colf(bs@, y2 as int), 0, y as int),
        decreases 12 - y,
    {
        let ghost m0 = m;
        if (bs[y] >> y2) & 1 == 1 {
            m = m ^ (1u16 << (y as u16));
        } else {
            proof {
                assert(m0 ^ 0u16 == m0) by (bit_vector);
            }
        }
        y = y + 1;
    }
    m
}

/// The rows of slice x as an array.
fn slice_rows(srow: &Vec<u16>, x: usize, Ghost(ts): Ghost<Seq<u16>>) -> (sl: [u16; 12])
    requires
        srow@ == ts,
        ts.len() == 108,
        x < 9,
    ensures
        sl@ == slice(ts, x as int),
{
    let mut sl = [0u16; 12];
    let mut y: usize = 0;
    while y < 12
        invariant
            y <= 12,
            srow@ == ts,
            ts.len() == 108,
            x < 9,
            forall|y2: int| 0 <= y2 < y ==> #[trigger] sl[y2] == ts[12 * x + y2],
        decreases 12 - y,
    {
        sl[y] = srow[12 * x + y];
        y = y + 1;
    }
    proof {
        assert(sl@ =~= slice(ts, x as int));
    }
    sl
}

/// Is the target invariant under the action with images bs and cs?  Row by row, as the sum of rows that inv_ok
/// names.
#[verifier::loop_isolation(false)]
pub fn inv_check(srow: &Vec<u16>, bs: &[u16; 12], cs: &[u16; 12], Ghost(ts): Ghost<Seq<u16>>) -> (ok: bool)
    requires
        srow@ == ts,
        ts.len() == 108,
    ensures
        ok ==> inv_ok(ts, bs@, cs@),
{
    let mut x: usize = 0;
    while x < 9
        invariant
            x <= 9,
            forall|x2: int, y2: int|
                0 <= x2 < x && 0 <= y2 < 12 ==> #[trigger] ts[12 * x2 + y2] == comb(cs@, comb(slice(ts, x2), colm(bs@, y2), 12), 12),
        decreases 9 - x,
    {
        let sl = slice_rows(srow, x, Ghost(ts));
        let mut y2: usize = 0;
        while y2 < 12
            invariant
                y2 <= 12,
                x < 9,
                sl@ == slice(ts, x as int),
                forall|y3: int|
                    0 <= y3 < y2 ==> #[trigger] ts[12 * x + y3] == comb(cs@, comb(slice(ts, x as int), colm(bs@, y3), 12), 12),
            decreases 12 - y2,
        {
            let m = colm_exec(bs, y2 as u16);
            let v = comb12(&sl, m);
            let w = comb12(cs, v);
            if w != srow[12 * x + y2] {
                return false;
            }
            y2 = y2 + 1;
        }
        x = x + 1;
    }
    true
}

/// The products of b with the vectors of the left kernel: bit k is b . lker[k].
pub fn lk_products(inf: &Info, b: u16, Ghost(res): Ghost<Seq<u16>>, Ghost(rest): Ghost<Seq<u16>>) -> (m: u16)
    requires
        info_ok(*inf, res, rest),
    ensures
        mrel(*inf, m, b),
{
    let nlk = inf.nlk as usize;
    let mut m: u16 = 0;
    let mut k: usize = 0;
    proof {
        assert forall|k2: int| 0 <= k2 < 16 implies !#[trigger] bit(0u16, k2) by {
            lemma_bit_xor(0u16, 0u16, k2);
        }
    }
    while k < nlk
        invariant
            k <= nlk,
            nlk == inf.nlk,
            nlk <= 12,
            info_ok(*inf, res, rest),
            forall|k2: int| 0 <= k2 < 16 ==> #[trigger] bit(m, k2) == (k2 < k && dotn(b, inf.lker[k2], 12)),
        decreases nlk - k,
    {
        let kv = inf.lker[k];
        proof {
            assert(kv < 4096);
        }
        let d = dot12(b, kv);
        let ghost m0 = m;
        if d {
            m = m | (1u16 << (k as u16));
        }
        proof {
            let tk = k as u16;
            assert forall|k2: int| 0 <= k2 < 16 implies #[trigger] bit(m, k2) == (k2 < k + 1 && dotn(b, inf.lker[k2], 12)) by {
                let t2 = k2 as u16;
                assert(bit(m0, k2) == (k2 < k && dotn(b, inf.lker[k2], 12)));
                assert(tk < 16 && t2 < 16 ==> ((((m0 | (1u16 << tk)) >> t2) & 1u16 == 1u16) == (((m0 >> t2) & 1u16 == 1u16) || t2
                    == tk))) by (bit_vector);
                if k2 == k as int {
                    assert(!bit(m0, k2));
                }
            }
        }
        k = k + 1;
    }
    m
}

/// No vector x with T(X) x = b (ccore's NOCOL).
pub const NOCOL: u16 = 0xffff;

/// The tables of the root for the target of a class.
/// Every element of the tables keeps the target full (the full target of the lift mode, stage S9b).
pub fn keeps_full(sy: &Gl4, full: &Vec<u16>) -> (ok: bool)
    requires
        full.len() == 108,
        sy.wf(),
    ensures
        ok ==> sy.inv_for(full@),
{
    let n = sy.gb.len();
    let mut g: usize = 0;
    while g < n
        invariant
            g <= n,
            n == sy.gb.len(),
            n == sy.gc.len(),
            full.len() == 108,
            forall|g2: int| 0 <= g2 < g ==> #[trigger] inv_ok(full@, sy.gb[g2]@, sy.gc[g2]@),
        decreases n - g,
    {
        if !inv_check(full, &sy.gb[g], &sy.gc[g], Ghost(full@)) {
            return false;
        }
        g = g + 1;
    }
    true
}

pub struct KRoot {
    /// Per functional X and place i in omin: the vector x with T(X) x = omin[i], or NOCOL.
    pub xcol: Vec<[u16; 16]>,
    /// Per functional X and place i in omin: the products of omin[i] with the left kernel of T(X).
    pub mcol: Vec<[u16; 16]>,
}

impl KRoot {
    pub open spec fn ok(&self, tb: &KTab, sy: &Gl4) -> bool {
        &&& sy.inv_for(tb.ts@)
        &&& self.xcol.len() == tb.xl
        &&& self.mcol.len() == tb.xl
        &&& forall|x: int, i: int|
            1 <= x < tb.xl && 0 <= i < sy.omin.len() && (#[trigger] self.xcol[x][i]) != NOCOL ==> self.xcol[x][i] < 4096 && comb(
                tb.txt[x]@,
                self.xcol[x][i],
                12,
            ) == sy.omin[i]
        &&& forall|x: int, i: int|
            1 <= x < tb.xl && 0 <= i < sy.omin.len() ==> mrel(tb.inf[x], #[trigger] self.mcol[x][i], sy.omin[i])
    }

    /// The tables, after the check that every element of the group keeps the target.  None when one does not.
    #[verifier::loop_isolation(false)]
    pub fn new(tb: &KTab, sy: &Gl4) -> (res: Option<KRoot>)
        requires
            tb.tab_ok(),
            sy.wf(),
        ensures
            res matches Some(rt) ==> rt.ok(tb, sy),
    {
        let n = sy.gb.len();
        let mut g: usize = 0;
        while g < n
            invariant
                g <= n,
                n == sy.gb.len(),
                forall|g2: int| 0 <= g2 < g ==> #[trigger] inv_ok(tb.ts@, sy.gb[g2]@, sy.gc[g2]@),
            decreases n - g,
        {
            if !inv_check(&tb.ts, &sy.gb[g], &sy.gc[g], Ghost(tb.ts@)) {
                return None;
            }
            g = g + 1;
        }
        let xl = tb.xl;
        let no = sy.omin.len();
        let mut xcol: Vec<[u16; 16]> = Vec::new();
        let mut mcol: Vec<[u16; 16]> = Vec::new();
        xcol.push([NOCOL; 16]);
        mcol.push([0u16; 16]);
        let mut x: usize = 1;
        while x < xl
            invariant
                1 <= x <= xl,
                xl == tb.xl,
                no == sy.omin.len(),
                xcol.len() == x,
                mcol.len() == x,
                forall|x2: int, i: int|
                    1 <= x2 < x && 0 <= i < no && (#[trigger] xcol[x2][i]) != NOCOL ==> xcol[x2][i] < 4096 && comb(
                        tb.txt[x2]@,
                        xcol[x2][i],
                        12,
                    ) == sy.omin[i],
                forall|x2: int, i: int| 1 <= x2 < x && 0 <= i < no ==> mrel(tb.inf[x2], #[trigger] mcol[x2][i], sy.omin[i]),
            decreases xl - x,
        {
            proof {
                assert(x0_good(tb.ts@, tb.tx@, tb.txt@, tb.inf@, x as int));
            }
            let mut xr = [NOCOL; 16];
            let mut mr = [0u16; 16];
            let mut i: usize = 0;
            while i < no
                invariant
                    i <= no,
                    no == sy.omin.len(),
                    no <= 16,
                    1 <= x < xl,
                    xl == tb.xl,
                    info_ok(tb.inf[x as int], tb.tx[x as int]@, tb.txt[x as int]@),
                    forall|i2: int|
                        0 <= i2 < i && (#[trigger] xr[i2]) != NOCOL ==> xr[i2] < 4096 && comb(tb.txt[x as int]@, xr[i2], 12)
                            == sy.omin[i2],
                    forall|i2: int| 0 <= i2 < i ==> mrel(tb.inf[x as int], #[trigger] mr[i2], sy.omin[i2]),
                decreases no - i,
            {
                let b = sy.omin[i];
                let (xv, rest) = info_pre_xa(&tb.inf[x], b, Ghost(tb.tx[x as int]@), Ghost(tb.txt[x as int]@));
                proof {
                    assert(b ^ 0u16 == b) by (bit_vector);
                }
                if rest == 0 {
                    xr[i] = xv;
                } else {
                    xr[i] = NOCOL;
                }
                let m = lk_products(&tb.inf[x], b, Ghost(tb.tx[x as int]@), Ghost(tb.txt[x as int]@));
                mr[i] = m;
                i = i + 1;
            }
            let ghost xcol0 = xcol@;
            let ghost mcol0 = mcol@;
            xcol.push(xr);
            mcol.push(mr);
            proof {
                assert forall|x2: int, i2: int| 1 <= x2 < x + 1 && 0 <= i2 < no && (#[trigger] xcol[x2][i2]) != NOCOL implies xcol[x2][i2]
                    < 4096 && comb(tb.txt[x2]@, xcol[x2][i2], 12) == sy.omin[i2] by {
                    if x2 < x {
                        assert(xcol[x2] == xcol0[x2]);
                    }
                }
                assert forall|x2: int, i2: int| 1 <= x2 < x + 1 && 0 <= i2 < no implies mrel(
                    tb.inf[x2],
                    #[trigger] mcol[x2][i2],
                    sy.omin[i2],
                ) by {
                    if x2 < x {
                        assert(mcol[x2] == mcol0[x2]);
                    }
                }
            }
            x = x + 1;
        }
        Some(KRoot { xcol, mcol })
    }
}

} // verus!
