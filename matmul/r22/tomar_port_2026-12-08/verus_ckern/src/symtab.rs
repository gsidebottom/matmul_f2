//! The tables of the symmetry (full ckern, stage 6): ckern's GL3, mul_b, mul_c, inverse and orbit_min, and the checks
//! that give the facts the proof uses: for every S, its action keeps nonzero vectors nonzero and the target
//! invariant; every nonzero b has an S that takes it into orbit_min.  The checks are new; when one fails, the
//! symmetry is off.

use vstd::prelude::*;
use crate::bits::*;
use crate::linalg::*;
use crate::sym::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::mask_of;

verus! {

/// ckern's mul_b: the rows of b (three rows of 3 bits) times S.
pub fn mul_b(b: u16, s: &[u16; 3]) -> u16 {
    let mut r = 0u16;
    for j in 0..3u16 {
        let row = (b >> (3 * j)) & 7;
        let mut o = 0u16;
        for k in 0..3u16 {
            if (row >> k) & 1 == 1 {
                o = o ^ s[k as usize];
            }
        }
        r = r | (o << (3 * j));
    }
    r
}

/// ckern's mul_c: S^-1 times c, with si = S^-1.
#[verifier::loop_isolation(false)]
pub fn mul_c(c: u16, si: &[u16; 3]) -> u16 {
    let mut r = 0u16;
    for rr in 0..3u16 {
        let mut o = 0u16;
        for k in 0..3u16 {
            if (si[rr as usize] >> k) & 1 == 1 {
                o = o ^ ((c >> (3 * k)) & 7);
            }
        }
        r = r | (o << (3 * rr));
    }
    r
}

/// ckern's GL3: the 3 x 3 matrices with rows in [1, 8) and rank 3, in its order.
#[verifier::loop_isolation(false)]
pub fn make_gl3() -> (gl3: Vec<[u16; 3]>) {
    let mut gl3: Vec<[u16; 3]> = Vec::new();
    for r0 in 1..8u16 {
        for r1 in 1..8u16 {
            for r2 in 1..8u16 {
                let m = [r0, r1, r2];
                let mut bas = [0u16; 3];
                let mut rk = 0usize;
                for i in 0..3usize
                    invariant
                        rk <= i,
                        forall|h: int| 0 <= h < 3 ==> bas[h] == 0 || (bas[h] >> (h as u16)) == 1u16,
                        forall|j: int| 0 <= j < 3 ==> m[j] < 8,
                {
                    let mut v = m[i];
                    let mut placed = false;
                    while v != 0 && !placed
                        invariant
                            v < 8,
                            i < 3,
                            !placed ==> rk <= i,
                            placed ==> rk <= i + 1,
                            forall|h: int| 0 <= h < 3 ==> bas[h] == 0 || (bas[h] >> (h as u16)) == 1u16,
                        decreases v + (if placed { 0int } else { 1int }),
                    {
                        proof {
                            vstd::std_specs::bits::axiom_u16_leading_zeros(v);
                        }
                        let lz = v.leading_zeros();
                        proof {
                            let t = sub(15u16, lz as u16);
                            assert(lz < 16);
                            assert(v < 8u16 && (v >> t) & 1u16 != 0u16 ==> t < 3u16) by (bit_vector);
                            assert((v >> t) & 1u16 != 0u16 && v >> sub(16, lz as u16) == 0 && lz < 16 ==> (v >> t)
                                == 1u16) by (bit_vector)
                                requires
                                    t == sub(15u16, lz as u16),
                            ;
                        }
                        let h = (15 - lz) as usize;
                        if bas[h] == 0 {
                            bas[h] = v;
                            rk = rk + 1;
                            placed = true;
                        } else {
                            let w = bas[h];
                            let hh = h as u16;
                            proof {
                                assert((v >> hh) == 1u16 && (w >> hh) == 1u16 && hh < 3 && v < 8 ==> (v ^ w) < v && (v ^ w)
                                    < 8) by (bit_vector);
                            }
                            v = v ^ w;
                        }
                    }
                }
                if rk == 3 {
                    gl3.push(m);
                }
            }
        }
    }
    gl3
}

/// ckern's inverse search: the first t in gl3 with S t = I (row r of the product is 1 << r).
#[verifier::loop_isolation(false)]
pub fn inverse(gl3: &Vec<[u16; 3]>, s: &[u16; 3]) -> (out: (bool, [u16; 3])) {
    let n = gl3.len();
    for i in 0..n {
        let t = gl3[i];
        let mut id = true;
        for r in 0..3usize {
            let mut row = 0u16;
            for k in 0..3u16 {
                if (s[r] >> k) & 1 == 1 {
                    row = row ^ t[k as usize];
                }
            }
            if row != (1u16 << (r as u16)) {
                id = false;
            }
        }
        if id {
            return (true, t);
        }
    }
    (false, [0u16; 3])
}

/// comb(v, k, 9), bit by bit.
pub fn comb9(v: &[u16; 9], k: u16) -> (r: u16)
    ensures
        r == comb(v@, k, 9),
{
    let mut acc: u16 = 0;
    for y in 0..9usize
        invariant
            acc == comb(v@, k, y as int),
    {
        let ghost a0 = acc;
        if (k >> (y as u16)) & 1 == 1 {
            acc = acc ^ v[y];
        } else {
            proof {
                assert(a0 ^ 0u16 == a0) by (bit_vector);
            }
        }
    }
    acc
}

/// The images of the nine unit vectors under b -> b S (ckern's mul_b(1 << y, S)).
pub fn bimg(s: &[u16; 3]) -> (bs: [u16; 9]) {
    let mut bs = [0u16; 9];
    for y in 0..9usize {
        bs[y] = mul_b(1u16 << (y as u16), s);
    }
    bs
}

/// The images of the nine unit vectors under c -> si c (ckern's mul_c(1 << z)).
pub fn cimg(si: &[u16; 3]) -> (cs: [u16; 9]) {
    let mut cs = [0u16; 9];
    for z in 0..9usize {
        cs[z] = mul_c(1u16 << (z as u16), si);
    }
    cs
}

/// Does the action keep every nonzero 9-bit vector nonzero and below 512?
pub fn nz_check(img: &[u16; 9]) -> (ok: bool)
    ensures
        ok ==> nz_ok(img@),
{
    let mut w: u16 = 1;
    while w < 512
        invariant
            1 <= w <= 512,
            forall|w2: u16| 1 <= w2 < w ==> 1 <= #[trigger] comb(img@, w2, 9) < 512,
        decreases 512 - w,
    {
        let v = comb9(img, w);
        if v == 0 || v >= 512 {
            return false;
        }
        w = w + 1;
    }
    true
}

/// Column y2 of the images as a mask.
pub fn colm_exec(bs: &[u16; 9], y2: u16) -> (m: u16)
    requires
        y2 < 16,
    ensures
        m == colm(bs@, y2 as int),
{
    let mut m: u16 = 0;
    for y in 0..9usize
        invariant
            y2 < 16,
            m == mask_of(colf(bs@, y2 as int), 0, y as int),
    {
        let ghost m0 = m;
        if (bs[y] >> y2) & 1 == 1 {
            m = m ^ (1u16 << (y as u16));
        } else {
            proof {
                assert(m0 ^ 0u16 == m0) by (bit_vector);
            }
        }
    }
    m
}

/// The rows of slice x as an array.
fn slice_rows(srow: &Vec<u16>, x: usize, Ghost(ts): Ghost<Seq<u16>>) -> (sl: [u16; 9])
    requires
        srow@ == ts,
        ts.len() == 81,
        x < 9,
    ensures
        sl@ == slice(ts, x as int),
{
    let mut sl = [0u16; 9];
    for y in 0..9usize
        invariant
            srow@ == ts,
            ts.len() == 81,
            x < 9,
            forall|y2: int| 0 <= y2 < y ==> #[trigger] sl[y2] == ts[9 * x + y2],
    {
        sl[y] = srow[9 * x + y];
    }
    proof {
        assert(sl@ =~= slice(ts, x as int));
    }
    sl
}

/// Is the target invariant under the action with images bs and cs?  Change: ckern compares the image of each slice
/// entry by entry; this compares it row by row, as the sum of rows that inv_ok names.
pub fn inv_check(srow: &Vec<u16>, bs: &[u16; 9], cs: &[u16; 9], Ghost(ts): Ghost<Seq<u16>>) -> (ok: bool)
    requires
        srow@ == ts,
        ts.len() == 81,
    ensures
        ok ==> inv_ok(ts, bs@, cs@),
{
    for x in 0..9usize
        invariant
            srow@ == ts,
            ts.len() == 81,
            forall|x2: int, y2: int| 0 <= x2 < x && 0 <= y2 < 9 ==> #[trigger] ts[9 * x2 + y2] == comb(
                cs@,
                comb(slice(ts, x2), colm(bs@, y2), 9),
                9,
            ),
    {
        let sl = slice_rows(srow, x, Ghost(ts));
        for y2 in 0..9usize
            invariant
                srow@ == ts,
                ts.len() == 81,
                x < 9,
                sl@ == slice(ts, x as int),
                forall|x2: int, y3: int| 0 <= x2 < x && 0 <= y3 < 9 ==> #[trigger] ts[9 * x2 + y3] == comb(
                    cs@,
                    comb(slice(ts, x2), colm(bs@, y3), 9),
                    9,
                ),
                forall|y3: int| 0 <= y3 < y2 ==> #[trigger] ts[9 * x + y3] == comb(
                    cs@,
                    comb(slice(ts, x as int), colm(bs@, y3), 9),
                    9,
                ),
        {
            let m = colm_exec(bs, y2 as u16);
            let v = comb9(&sl, m);
            let w = comb9(cs, v);
            if w != srow[9 * x + y2] {
                return false;
            }
        }
    }
    true
}

/// Some image list takes v into om.
pub open spec fn wit_in(bimgs: Seq<[u16; 9]>, om: M512, v: int) -> bool {
    exists|i: int| 0 <= i < bimgs.len() && #[trigger] mbit(om, comb(bimgs[i]@, v as u16, 9) as int)
}

/// Does every nonzero b have an S (images bimgs[i]) that takes it into om?
fn wit_check(bimgs: &Vec<[u16; 9]>, om: &M512) -> (ok: bool)
    ensures
        ok ==> forall|v: int| 1 <= v < 512 ==> #[trigger] wit_in(bimgs@, *om, v),
{
    let n = bimgs.len();
    let mut v: u16 = 1;
    while v < 512
        invariant
            1 <= v <= 512,
            n == bimgs.len(),
            forall|v2: int| 1 <= v2 < v ==> #[trigger] wit_in(bimgs@, *om, v2),
        decreases 512 - v,
    {
        let mut found = false;
        let mut i: usize = 0;
        while i < n && !found
            invariant
                i <= n,
                n == bimgs.len(),
                found ==> wit_in(bimgs@, *om, v as int),
            decreases n - i,
        {
            let w = comb9(&bimgs[i], v);
            if w < 512 && m_tst(om, w as usize) {
                found = true;
                proof {
                    assert(mbit(*om, comb(bimgs@[i as int]@, (v as int) as u16, 9) as int));
                }
            }
            i = i + 1;
        }
        if !found {
            return false;
        }
        v = v + 1;
    }
    true
}

/// ckern's orbit_min and the symmetry flag: orbit_min holds the b with b S >= b for every S in GL3 (as ckern computes
/// it); the flag is on only when want_sym and every check passes, and then every nonzero b has a symmetry that takes
/// it into orbit_min.
pub fn sym_tables(srow: &Vec<u16>, Ghost(ts): Ghost<Seq<u16>>, want_sym: bool) -> (out: (bool, M512))
    requires
        srow@ == ts,
        ts.len() == 81,
    ensures
        out.0 ==> sym_ok(ts, out.1),
{
    let gl3 = make_gl3();
    let n = gl3.len();
    let mut om = m_none();
    for b in 0..512u16
        invariant
            n == gl3.len(),
    {
        let mut all = true;
        for i in 0..n
            invariant
                n == gl3.len(),
        {
            if mul_b(b, &gl3[i]) < b {
                all = false;
            }
        }
        if all {
            m_set(&mut om, b as usize);
        }
    }
    let mut sym = want_sym;
    if sym {
        let mut bimgs: Vec<[u16; 9]> = Vec::new();
        let ghost mut cimgs: Seq<Seq<u16>> = Seq::empty();
        for i in 0..n
            invariant
                srow@ == ts,
                ts.len() == 81,
                n == gl3.len(),
                bimgs.len() == i,
                cimgs.len() == i,
                sym ==> forall|j: int| 0 <= j < i ==> #[trigger] sym_pair(ts, bimgs[j]@, cimgs[j]),
        {
            let s = gl3[i];
            let bs = bimg(&s);
            let (has, si) = inverse(&gl3, &s);
            let cs = cimg(&si);
            let ok = has && nz_check(&bs) && nz_check(&cs) && inv_check(srow, &bs, &cs, Ghost(ts));
            if !ok {
                sym = false;
            }
            let ghost b0 = bimgs@;
            bimgs.push(bs);
            proof {
                let c0 = cimgs;
                cimgs = cimgs.push(cs@);
                if sym {
                    assert forall|j: int| 0 <= j < i + 1 implies #[trigger] sym_pair(ts, bimgs[j]@, cimgs[j]) by {
                        if j < i {
                            assert(bimgs[j] == b0[j]);
                            assert(cimgs[j] == c0[j]);
                        }
                    }
                }
            }
        }
        if sym {
            let ok = wit_check(&bimgs, &om);
            if !ok {
                sym = false;
            }
            proof {
                if sym {
                    assert forall|v: int| 1 <= v < 512 implies #[trigger] has_wit(ts, om, v) by {
                        assert(wit_in(bimgs@, om, v));
                        let i = choose|i: int| 0 <= i < bimgs.len() && #[trigger] mbit(om, comb(bimgs@[i]@, v as u16, 9) as int);
                        assert(sym_pair(ts, bimgs[i]@, cimgs[i]));
                    }
                }
            }
        }
    }
    (sym, om)
}

} // verus!
