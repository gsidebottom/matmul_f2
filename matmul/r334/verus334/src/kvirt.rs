//! The information of a functional of a child, derived from its parent's (stage S7 of PLAN_334.md; part c of
//! ../ccore.rs commit 30d90e0: VInfo, update_virtual, lker_of, rker_of, solve_of).
//!
//! When the child assigns the pair (b, c) to a term that reaches the functional X, the residual of X becomes
//! M' = M + b c^T, M the parent's.  The parent's information (its kernels and families) gives the kernels of M' in
//! five cases: b outside or inside the column space of M (a vector y0 of the left kernel with y0 . b = 1, or b = M v),
//! c outside or inside its row space (k0 of the right kernel with c . k0 = 1, or c^T = w^T M), and when both are
//! inside, c . v.  Every vector of the left kernel of M with y . b = 0 stays, the others become y + y0, and so on.
//! No vector is taken on trust: each one is checked against M' when it is made (`push_checked`), so the information
//! has the facts that the search needs (`info_kok`) by the checks alone.  The rank is that of an elimination of the
//! rows of M' (`rank12`).  The families stay the parent's: a solution of M' x = bq is made from them as the case
//! says (`solve_v`), and the count checks it when it reads it.  Mathematically every check passes when the parent's
//! information is exact, so the counts are those of an elimination.

use vstd::prelude::*;
use crate::linalg::*;
use crate::info::*;
use crate::ksym::comb12;
use crate::lsys::dot12;
#[cfg(verus_keep_ghost)]
use crate::resid::add_outer;
#[cfg(verus_keep_ghost)]
use crate::rank1::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dotn, lemma_dotn_comm};

verus! {

/// The parity of a . b on 12 bits (not proved; the derivation only chooses vectors with it).
#[inline]
pub fn par12(a: u16, b: u16) -> (p: bool) {
    let x = a & b & 0xfffu16;
    (x.count_ones() & 1) == 1
}

/// A vector x with M x = b from the family of the columns, and what is left of b (0 when b is in its span); the
/// algorithm of `pre_xa`, not proved.
pub fn solve_rem(inf: &Info, b: u16) -> (out: (u16, u16)) {
    let n: usize = if inf.ncb <= 12 { inf.ncb as usize } else { 12 };
    let mut a = b;
    let mut x: u16 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n <= 12,
        decreases n - i,
    {
        let c8 = inf.ch[i] & 15u8;
        proof {
            let cc8 = inf.ch[i as int];
            assert((cc8 & 15u8) < 16u8) by (bit_vector);
        }
        let p = c8 as u16;
        let m = 0u16.wrapping_sub((a >> p) & 1);
        a = a ^ (inf.cb[i] & m);
        x = x ^ (inf.cc[i] & m);
        i = i + 1;
    }
    (x, a)
}

/// A vector w with w^T M = c from the family of the rows, and what is left of c; not proved.
pub fn solve_row(inf: &Info, c: u16) -> (out: (u16, u16)) {
    let n: usize = if inf.nrb <= 12 { inf.nrb as usize } else { 12 };
    let mut a = c;
    let mut w: u16 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n <= 12,
        decreases n - i,
    {
        let c8 = inf.rh[i] & 15u8;
        proof {
            let cc8 = inf.rh[i as int];
            assert((cc8 & 15u8) < 16u8) by (bit_vector);
        }
        let p = c8 as u16;
        let m = 0u16.wrapping_sub((a >> p) & 1);
        a = a ^ (inf.rb[i] & m);
        w = w ^ (inf.rc[i] & m);
        i = i + 1;
    }
    (w, a)
}

/// The solution of M' x = bq that the information gives: from the families for an information of an elimination
/// (vcase 0), with the correction of its case for a derived one (ccore's solve_of).  Not proved: the count checks it.
pub fn solve_v(inf: &Info, bq: u16) -> (x: u16) {
    if inf.vcase == 1 {
        let beta = par12(inf.vy0, bq);
        let (x0, _r) = solve_rem(inf, if beta { bq ^ inf.vpb } else { bq });
        if beta != par12(inf.vpc, x0) {
            x0 ^ inf.vk0
        } else {
            x0
        }
    } else if inf.vcase == 2 || inf.vcase == 4 {
        let (x0, _r) = solve_rem(inf, bq);
        if par12(inf.vpc, x0) {
            x0 ^ inf.vv
        } else {
            x0
        }
    } else if inf.vcase == 3 {
        let (x0, r0) = solve_rem(inf, bq);
        if r0 == 0 {
            x0
        } else {
            solve_rem(inf, bq ^ inf.vpb).0
        }
    } else {
        solve_rem(inf, bq).0
    }
}

/// y at the end of the list (of n vectors) when it is a vector of 12 bits in the kernel of mat (comb(mat, y) = 0).
pub fn push_checked(lst: &mut [u16; 12], n: usize, y: u16, mat: &[u16; 12]) -> (m: usize)
    requires
        n <= 12,
        forall|i: int| 0 <= i < n ==> comb(mat@, #[trigger] old(lst)[i], 12) == 0u16 && old(lst)[i] < 4096,
    ensures
        n <= m <= 12,
        forall|i: int| 0 <= i < m ==> comb(mat@, #[trigger] final(lst)[i], 12) == 0u16 && final(lst)[i] < 4096,
{
    if n < 12 && y < 4096 && comb12(mat, y) == 0 {
        lst[n] = y;
        n + 1
    } else {
        n
    }
}

/// comb(M, y) for M = M' + b c^T, M' with the rows mr (the rows of the parent's residual from the child's).
pub fn comb_m(mr: &[u16; 12], b: u16, c: u16, y: u16) -> (r: u16)
    requires
        b < 4096,
    ensures
        r == comb(add_outer(mr@, b, c), y, 12),
{
    let base = comb12(mr, y);
    let d = dot12(y, b);
    proof {
        lemma_comb_outer(mr@, b, c, y, 12);
    }
    if d {
        base ^ c
    } else {
        base ^ 0u16
    }
}

/// **The case of the rank-one rule** for M = M' + b c^T, M' the child's residual (rows res, columns rest), from the
/// parent's information p, with its certificates (y0, k0, v, w), each checked against M; 0 when a check fails (then
/// nothing is claimed).
pub fn find_case(p: &Info, res: &[u16; 12], rest: &[u16; 12], b: u16, c: u16) -> (out: (u8, u16, u16, u16, u16))
    requires
        b < 4096,
        c < 4096,
    ensures
        out.0 <= 5,
        out.0 != 0 ==> case_ok(add_outer(res@, b, c), add_outer(rest@, c, b), b, c, out.0, out.1, out.2, out.3, out.4),
{
    let nlk: usize = if p.nlk <= 12 { p.nlk as usize } else { 12 };
    let nrk: usize = if p.nrk <= 12 { p.nrk as usize } else { 12 };
    // y0: the first vector of the parent's left kernel with y0 . b = 1
    let mut y0: u16 = 0;
    let mut has_y0 = false;
    let mut k: usize = 0;
    while k < nlk
        invariant
            k <= nlk,
            nlk <= 12,
            has_y0 ==> dotn(y0, b, 12),
            b < 4096,
        decreases nlk - k,
    {
        let y = p.lker[k];
        if dot12(y, b) {
            y0 = y;
            has_y0 = true;
            break;
        }
        k = k + 1;
    }
    // k0: the first vector of its right kernel with c . k0 = 1
    let mut k0: u16 = 0;
    let mut has_k0 = false;
    let mut k: usize = 0;
    while k < nrk
        invariant
            k <= nrk,
            nrk <= 12,
            has_k0 ==> dotn(c, k0, 12),
            c < 4096,
        decreases nrk - k,
    {
        let z = p.rker[k];
        if dot12(z, c) {
            proof {
                lemma_dotn_comm(z, c, 12);
            }
            k0 = z;
            has_k0 = true;
            break;
        }
        k = k + 1;
    }
    if has_y0 && comb_m(res, b, c, y0) != 0 {
        return (0, 0, 0, 0, 0);
    }
    if has_k0 && comb_m(rest, c, b, k0) != 0 {
        return (0, 0, 0, 0, 0);
    }
    if has_y0 && has_k0 {
        return (1, y0, k0, 0, 0);
    }
    if has_y0 {
        // case 3: w^T M = c, with w . b = 1
        let mut w = solve_row(p, c).0;
        if !dot12(w, b) {
            w = w ^ y0;
        }
        if comb_m(res, b, c, w) != c {
            return (0, 0, 0, 0, 0);
        }
        return (3, y0, 0, 0, w);
    }
    // b in the column space: M v = b
    let mut v = solve_rem(p, b).0;
    if has_k0 {
        // case 2, with c . v = 0 (M (v + k0) = b still)
        if dot12(v, c) {
            v = v ^ k0;
        }
        if comb_m(rest, c, b, v) != b {
            return (0, 0, 0, 0, 0);
        }
        return (2, 0, k0, v, 0);
    }
    if comb_m(rest, c, b, v) != b {
        return (0, 0, 0, 0, 0);
    }
    let cv = dot12(v, c);
    proof {
        lemma_dotn_comm(v, c, 12);
    }
    if !cv {
        return (4, 0, 0, v, 0);
    }
    // case 5: w^T M = c
    let w = solve_row(p, c).0;
    if comb_m(res, b, c, w) != c {
        return (0, 0, 0, 0, 0);
    }
    (5, 0, 0, v, w)
}

/// **The information of M' (rows res, columns rest) derived from p, the information of M = M' + b c^T**, in the
/// case of the rank-one rule (from `find_case`, or 0: then the kernels of p are only checked), with the rank rk of M'.
pub fn derive_info(p: &Info, res: &[u16; 12], rest: &[u16; 12], b: u16, c: u16, rk: u8, case: u8, y0: u16, k0: u16, v: u16, w: u16) -> (out: Info)
    ensures
        out.rk == rk,
        info_kok(out, res@, rest@),
{
    let nlk: usize = if p.nlk <= 12 { p.nlk as usize } else { 12 };
    let nrk: usize = if p.nrk <= 12 { p.nrk as usize } else { 12 };
    // the left kernel of M'
    let mut lk = [0u16; 12];
    let mut nl: usize = 0;
    let mut first = true;
    let mut k: usize = 0;
    while k < nlk
        invariant
            k <= nlk,
            nlk <= 12,
            nl <= 12,
            forall|i: int| 0 <= i < nl ==> comb(res@, #[trigger] lk[i], 12) == 0u16 && lk[i] < 4096,
        decreases nlk - k,
    {
        let y = p.lker[k];
        if case == 1 || case == 3 {
            if !par12(y, b) {
                nl = push_checked(&mut lk, nl, y, res);
            } else if first {
                first = false;
            } else {
                nl = push_checked(&mut lk, nl, y ^ y0, res);
            }
        } else {
            nl = push_checked(&mut lk, nl, y, res);
        }
        k = k + 1;
    }
    if case == 3 || case == 5 {
        nl = push_checked(&mut lk, nl, w, res);
    }
    // the right kernel of M'
    let mut rkv = [0u16; 12];
    let mut nr: usize = 0;
    let mut first = true;
    let mut k: usize = 0;
    while k < nrk
        invariant
            k <= nrk,
            nrk <= 12,
            nr <= 12,
            forall|i: int| 0 <= i < nr ==> comb(rest@, #[trigger] rkv[i], 12) == 0u16 && rkv[i] < 4096,
        decreases nrk - k,
    {
        let z = p.rker[k];
        if case == 1 {
            if !par12(z, c) {
                nr = push_checked(&mut rkv, nr, z, rest);
            } else if first {
                first = false;
            } else {
                nr = push_checked(&mut rkv, nr, z ^ k0, rest);
            }
        } else if case == 2 {
            nr = push_checked(&mut rkv, nr, if par12(z, c) { z ^ v } else { z }, rest);
        } else {
            nr = push_checked(&mut rkv, nr, z, rest);
        }
        k = k + 1;
    }
    if case == 5 {
        nr = push_checked(&mut rkv, nr, v, rest);
    }
    Info {
        rk,
        ncb: p.ncb,
        nrb: p.nrb,
        nlk: nl as u8,
        nrk: nr as u8,
        cb: p.cb,
        cc: p.cc,
        ch: p.ch,
        rb: p.rb,
        rc: p.rc,
        rh: p.rh,
        lker: lk,
        rker: rkv,
        vcase: case,
        vv: v,
        vk0: k0,
        vy0: y0,
        vpb: b,
        vpc: c,
        kf: 0,
    }
}

} // verus!
