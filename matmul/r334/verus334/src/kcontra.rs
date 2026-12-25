//! A contradiction among the equations of the tight functionals (stage S7 of PLAN_334.md; part d of ../ccore.rs
//! commit 30d90e0, "the equations c . x_X(b) = 1 of the tight functionals X reduced once as bilinear forms").
//!
//! In `count`, every b is a combination of the null basis of its system (b = comb(basis, sel)), and for a tight
//! functional X at place q the vector x_q(b) = comb(xb row q, sel) solves R x = b (`prep`).  The rules ask
//! c . x_q(b) = 1 for every such q, and c orthogonal to the right kernels of the tight functionals: c is a
//! combination of the null basis cbas of the system base.  Take a set S of places, odd in number, such that for
//! every basis vector j the sum over S of the rows' vectors, V_j = sum_{q in S} xb[q][j], is orthogonal to every
//! vector of cbas.  Then the sum over S of c . x_q(b) is c . comb(V, sel) = 0, while the rules make it |S| mod 2 = 1:
//! no pair obeys the rules (`lemma_contra`).  `find_contra` looks for such a set by an elimination of the forms
//! (j, k) -> cbas_k . xb[q][j]; it needs no proof, since `check_contra` checks the set it returns.

use vstd::prelude::*;
use crate::linalg::*;
use crate::lsys::*;
use crate::kstate::*;
use crate::kcand::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::dotn;
#[cfg(verus_keep_ghost)]
use crate::quo::lemma_dotn_xor;
#[cfg(verus_keep_ghost)]
use crate::tensor::lemma_dotn_comm;
#[cfg(verus_keep_ghost)]
use crate::dim::{below, lemma_comb_compose};
#[cfg(verus_keep_ghost)]
use crate::info::lemma_comb_lt4096;
#[cfg(verus_keep_ghost)]
use crate::qmap::lemma_dotn_agree;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u64_trailing_zeros, u64_trailing_zeros};

verus! {

/// Bit q of a mask of 64 bits.
pub open spec fn bit64(s: u64, q: int) -> bool {
    0 <= q < 64 && (s >> (q as u64)) & 1u64 == 1u64
}

/// The XOR of xb[q * 12 + j] over the places q < n of the mask s.
pub open spec fn sxor(xb: Seq<u16>, s: u64, n: int, j: int) -> u16
    decreases n,
{
    if n <= 0 {
        0u16
    } else {
        sxor(xb, s, n - 1, j) ^ (if bit64(s, n - 1) {
            xb[(n - 1) * 12 + j]
        } else {
            0u16
        })
    }
}

/// The parity of the number of places q < n of the mask s.
pub open spec fn spar(s: u64, n: int) -> bool
    decreases n,
{
    if n <= 0 {
        false
    } else {
        spar(s, n - 1) != bit64(s, n - 1)
    }
}

/// Row q of the table xb: its vectors for the first nf basis vectors.
pub open spec fn xrow(xb: Seq<u16>, q: int, nf: int) -> Seq<u16> {
    Seq::new(nf as nat, |j: int| xb[q * 12 + j])
}

/// The sums V_j over the places of s below n.
pub open spec fn vrow(xb: Seq<u16>, s: u64, n: int, nf: int) -> Seq<u16> {
    Seq::new(nf as nat, |j: int| sxor(xb, s, n, j))
}

/// The XOR of comb(xrow q, sel) over the places q < n of s.
pub open spec fn xsum(xb: Seq<u16>, s: u64, n: int, nf: int, sel: u16) -> u16
    decreases n,
{
    if n <= 0 {
        0u16
    } else {
        xsum(xb, s, n - 1, nf, sel) ^ (if bit64(s, n - 1) {
            comb(xrow(xb, n - 1, nf), sel, nf)
        } else {
            0u16
        })
    }
}

/// comb is linear in its vectors.
pub proof fn lemma_comb_vxor(a: Seq<u16>, b: Seq<u16>, d: Seq<u16>, sel: u16, n: int)
    requires
        0 <= n,
        n <= a.len(),
        n <= b.len(),
        n <= d.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] d[j] == a[j] ^ b[j],
    ensures
        comb(d, sel, n) == comb(a, sel, n) ^ comb(b, sel, n),
    decreases n,
{
    if n > 0 {
        lemma_comb_vxor(a, b, d, sel, n - 1);
        let ca = comb(a, sel, n - 1);
        let cb = comb(b, sel, n - 1);
        let x = a[n - 1];
        let y = b[n - 1];
        assert(d[n - 1] == x ^ y);
        assert((ca ^ cb) ^ (x ^ y) == (ca ^ x) ^ (cb ^ y)) by (bit_vector);
        assert((ca ^ cb) ^ 0u16 == (ca ^ 0u16) ^ (cb ^ 0u16)) by (bit_vector);
    } else {
        assert(0u16 == 0u16 ^ 0u16) by (bit_vector);
    }
}

/// A combination of zero vectors is 0.
pub proof fn lemma_comb_zeros(z: Seq<u16>, sel: u16, n: int)
    requires
        0 <= n,
        n <= z.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] z[j] == 0u16,
    ensures
        comb(z, sel, n) == 0u16,
    decreases n,
{
    if n > 0 {
        lemma_comb_zeros(z, sel, n - 1);
        assert(0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
}

/// The XOR of the combinations of the rows is the combination of the sums.
pub proof fn lemma_xsum_vrow(xb: Seq<u16>, s: u64, n: int, nf: int, sel: u16)
    requires
        0 <= nf,
    ensures
        xsum(xb, s, n, nf, sel) == comb(vrow(xb, s, n, nf), sel, nf),
    decreases n,
{
    if n <= 0 {
        lemma_comb_zeros(vrow(xb, s, n, nf), sel, nf);
    } else {
        lemma_xsum_vrow(xb, s, n - 1, nf, sel);
        let t = if bit64(s, n - 1) {
            xrow(xb, n - 1, nf)
        } else {
            Seq::new(nf as nat, |j: int| 0u16)
        };
        assert forall|j: int| 0 <= j < nf implies #[trigger] vrow(xb, s, n, nf)[j] == vrow(xb, s, n - 1, nf)[j] ^ t[j] by {}
        lemma_comb_vxor(vrow(xb, s, n - 1, nf), t, vrow(xb, s, n, nf), sel, nf);
        if !bit64(s, n - 1) {
            lemma_comb_zeros(t, sel, nf);
        }
    }
}

/// When every row of s has a combination with an odd product with v, the product of the XOR is the parity of s.
pub proof fn lemma_xsum_dot(xb: Seq<u16>, s: u64, n: int, nf: int, sel: u16, v: u16)
    requires
        forall|q: int| 0 <= q < n && bit64(s, q) ==> #[trigger] dotn(comb(xrow(xb, q, nf), sel, nf), v, 12),
    ensures
        dotn(xsum(xb, s, n, nf, sel), v, 12) == spar(s, n),
    decreases n,
{
    if n <= 0 {
        lemma_dotn_zero_first(v);
    } else {
        lemma_xsum_dot(xb, s, n - 1, nf, sel, v);
        let p = xsum(xb, s, n - 1, nf, sel);
        if bit64(s, n - 1) {
            let y = comb(xrow(xb, n - 1, nf), sel, nf);
            lemma_dotn_xor(p, y, v, 12);
        } else {
            lemma_dotn_xor(p, 0u16, v, 12);
            lemma_dotn_zero_first(v);
        }
    }
}

/// The zero vector has the product 0 with every vector.
pub proof fn lemma_dotn_zero_first(v: u16)
    ensures
        !dotn(0u16, v, 12),
{
    crate::quo::lemma_dotn_zero(v, 12);
}

/// c and its low 12 bits have the same products.
pub proof fn lemma_dotn_low12(c: u16, v: u16)
    ensures
        dotn(c, v, 12) == dotn(c & 0xfffu16, v, 12),
        (c & 0xfffu16) < 4096,
{
    assert forall|i: int| 0 <= i < 12 implies #[trigger] bit(c, i) == bit(c & 0xfffu16, i) by {
        let ti = i as u16;
        assert(ti < 12 ==> ((c >> ti) & 1u16 == 1u16) == (((c & 0xfffu16) >> ti) & 1u16 == 1u16)) by (bit_vector);
    }
    assert forall|i: int| 0 <= i < 12 implies #[trigger] bit(v, i) == bit(v, i) by {}
    lemma_dotn_agree(c, c & 0xfffu16, v, v, 12);
    assert((c & 0xfffu16) < 4096u16) by (bit_vector);
}

impl Kern {
    /// The rules read the low 12 bits of c only.
    pub proof fn lemma_rules_low12(&self, l: int, b: u16, c: u16)
        requires
            self.rules(l, b, c),
        ensures
            self.rules(l, b, c & 0xfffu16),
    {
        let c12 = c & 0xfffu16;
        assert forall|x: int| #[trigger] self.reach(l, x) implies {
            &&& (self.u[x] as int == self.inf[x].rk ==> {
                &&& kern_ok(self.inf[x], true, b)
                &&& kern_ok(self.inf[x], false, c12)
                &&& forall|xv: u16| comb(self.rest[x]@, xv, 12) == b ==> #[trigger] dotn(c12, xv, 12)
            })
            &&& (self.u[x] as int == self.inf[x].rk + 1 ==> (!kern_ok(self.inf[x], true, b) ==> kern_ok(self.inf[x], false, c12)))
        } by {
            let inf = self.inf[x];
            if (self.u[x] as int == inf.rk) || (self.u[x] as int == inf.rk + 1 && !kern_ok(inf, true, b)) {
                assert(kern_ok(inf, false, c));
                assert forall|k2: int| 0 <= k2 < knum(inf, false) implies !dotn(c12, #[trigger] kvec(inf, false, k2), 12) by {
                    lemma_dotn_low12(c, kvec(inf, false, k2));
                    assert(!dotn(c, kvec(inf, false, k2), 12));
                }
                assert(kern_ok(inf, false, c12));
            }
            if self.u[x] as int == inf.rk {
                assert forall|xv: u16| comb(self.rest[x]@, xv, 12) == b implies #[trigger] dotn(c12, xv, 12) by {
                    lemma_dotn_low12(c, xv);
                    assert(dotn(c, xv, 12));
                }
            }
        }
    }

    /// **No pair obeys the rules when the set s gives a contradiction** (see the head of this file).
    pub proof fn lemma_contra(
        &self,
        l: int,
        tight: Seq<u16>,
        nt: int,
        tok: Seq<bool>,
        xb: Seq<u16>,
        basis: Seq<u16>,
        nf: int,
        sel: u16,
        cbas: Seq<u16>,
        nc: int,
        gamma: u16,
        s: u64,
        b: u16,
        c: u16,
    )
        requires
            0 <= nt <= 64,
            0 <= nf <= 12,
            0 <= nc <= 12,
            xb.len() == 768,
            tok.len() == 64,
            basis.len() >= nf,
            cbas.len() >= nc,
            forall|q: int| 0 <= q < nt && bit64(s, q) ==> #[trigger] tok[q],
            spar(s, nt),
            forall|j: int, k: int| 0 <= j < nf && 0 <= k < nc ==> !dotn(#[trigger] sxor(xb, s, nt, j), #[trigger] cbas[k], 12),
            forall|q: int, j: int| 0 <= q < nt && 0 <= j < nf ==> #[trigger] self.xb_ok(tight, q, xb, j, tok, basis[j]),
            forall|q: int| 0 <= q < nt ==> self.is_tight(l, #[trigger] tight[q] as int),
            b == comb(basis, sel, nf),
            c == comb(cbas, gamma, nc),
            self.rules(l, b, c),
        ensures
            false,
    {
        // every row of s: its combination solves R x = b, so the rules give it an odd product with c
        assert forall|q: int| 0 <= q < nt && bit64(s, q) implies #[trigger] dotn(comb(xrow(xb, q, nf), sel, nf), c, 12) by {
            let x = tight[q] as int;
            let g = xrow(xb, q, nf);
            assert(tok[q]);
            assert forall|h: int| 0 <= h < nf implies #[trigger] basis[h] == comb(self.rest[x]@, g[h], 12) by {
                assert(self.xb_ok(tight, q, xb, h, tok, basis[h]));
            }
            lemma_comb_compose(basis, g, self.rest[x]@, sel, nf, 12);
            assert forall|h: int| 0 <= h < nf implies #[trigger] g[h] < 4096 by {
                assert(self.xb_ok(tight, q, xb, h, tok, basis[h]));
            }
            lemma_comb_lt4096(g, sel, nf);
            let xv = comb(g, sel, nf);
            assert(comb(self.rest[x]@, xv, 12) == b);
            assert(self.is_tight(l, x));
            assert(self.reach(l, x));
            assert(dotn(c, xv, 12));
            lemma_dotn_comm(c, xv, 12);
        }
        lemma_xsum_dot(xb, s, nt, nf, sel, c);
        lemma_xsum_vrow(xb, s, nt, nf, sel);
        // every sum V_j is orthogonal to c, a combination of cbas
        let vr = vrow(xb, s, nt, nf);
        assert forall|j: int| 0 <= j < nf implies !dotn(#[trigger] vr[j], c, 12) by {
            assert forall|k: int| 0 <= k < nc implies !dotn(#[trigger] cbas[k], vr[j], 12) by {
                assert(!dotn(sxor(xb, s, nt, j), cbas[k], 12));
                lemma_dotn_comm(sxor(xb, s, nt, j), cbas[k], 12);
            }
            lemma_dotn_comb_zero(cbas, gamma, nc, vr[j]);
            lemma_dotn_comm(c, vr[j], 12);
        }
        lemma_dotn_comb_zero(vr, sel, nf, c);
    }
}

/// The parity of the places q < n of s, computed.
pub fn spar_exec(s: u64, n: usize) -> (p: bool)
    requires
        n <= 64,
    ensures
        p == spar(s, n as int),
{
    let mut p = false;
    let mut q: usize = 0;
    while q < n
        invariant
            q <= n,
            n <= 64,
            p == spar(s, q as int),
        decreases n - q,
    {
        let bq = (s >> (q as u64)) & 1u64 == 1u64;
        p = p != bq;
        q = q + 1;
    }
    p
}

/// **The check of a set s**: every place of s below nt is ok, their number is odd, and every sum V_j is orthogonal
/// to every vector of cbas.  True gives the premises of `lemma_contra` on s.
pub fn check_contra(xb: &[u16; 768], tok: &[bool; 64], nt: usize, nf: usize, cbas: &[u16; 12], nc: usize, s: u64) -> (ok: bool)
    requires
        nt <= 64,
        nf <= 12,
        nc <= 12,
        forall|k: int| 0 <= k < nc ==> #[trigger] cbas[k] < 4096,
    ensures
        ok ==> forall|q: int| 0 <= q < nt && bit64(s, q) ==> #[trigger] tok[q],
        ok ==> spar(s, nt as int),
        ok ==> forall|j: int, k: int| 0 <= j < nf && 0 <= k < nc ==> !dotn(#[trigger] sxor(xb@, s, nt as int, j), #[trigger] cbas[k], 12),
{
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            nt <= 64,
            forall|q2: int| 0 <= q2 < q && bit64(s, q2) ==> #[trigger] tok[q2],
        decreases nt - q,
    {
        if (s >> (q as u64)) & 1u64 == 1u64 && !tok[q] {
            return false;
        }
        q = q + 1;
    }
    if !spar_exec(s, nt) {
        return false;
    }
    let mut j: usize = 0;
    while j < nf
        invariant
            j <= nf,
            nf <= 12,
            nt <= 64,
            nc <= 12,
            forall|j2: int, k: int| 0 <= j2 < j && 0 <= k < nc ==> !dotn(#[trigger] sxor(xb@, s, nt as int, j2), #[trigger] cbas[k], 12),
            forall|k2: int| 0 <= k2 < nc ==> #[trigger] cbas[k2] < 4096,
        decreases nf - j,
    {
        // V_j
        let mut v: u16 = 0;
        let mut q: usize = 0;
        while q < nt
            invariant
                q <= nt,
                nt <= 64,
                j < 12,
                v == sxor(xb@, s, q as int, j as int),
            decreases nt - q,
        {
            proof {
                assert(q * 12 + j < 768) by (nonlinear_arith)
                    requires
                        q < 64,
                        j < 12,
                ;
            }
            if (s >> (q as u64)) & 1u64 == 1u64 {
                v = v ^ xb[q * 12 + j];
            } else {
                proof {
                    assert(v ^ 0u16 == v) by (bit_vector);
                }
            }
            q = q + 1;
        }
        let mut k: usize = 0;
        while k < nc
            invariant
                k <= nc,
                nc <= 12,
                j < nf,
                v == sxor(xb@, s, nt as int, j as int),
                forall|j2: int, k2: int| 0 <= j2 < j && 0 <= k2 < nc ==> !dotn(#[trigger] sxor(xb@, s, nt as int, j2), #[trigger] cbas[k2], 12),
                forall|k2: int| 0 <= k2 < k ==> !dotn(v, #[trigger] cbas[k2], 12),
                forall|k2: int| 0 <= k2 < nc ==> #[trigger] cbas[k2] < 4096,
            decreases nc - k,
        {
            if dot12(v, cbas[k]) {
                return false;
            }
            k = k + 1;
        }
        j = j + 1;
    }
    true
}

/// **The search for a set**: the forms of the tight places q < nt with tok, as rows of nf * nc bits (bit j * nc + k
/// is cbas_k . xb[q][j]), reduced by an elimination with a right side 1 for each row and the set of rows it sums;
/// a row that becomes 0 with the right side 1 gives its set.  0: none found.  Not trusted: `check_contra` checks it.
pub fn find_contra(xb: &[u16; 768], tok: &[bool; 64], nt: usize, nf: usize, cbas: &[u16; 12], nc: usize) -> (s: u64)
    requires
        nt <= 64,
        nf <= 12,
        nc <= 12,
{
    // per bit i of a vector: the products of e_i with cbas_0 .. cbas_{nc-1}, as nc bits (a product of x is the XOR
    // of the entries of its bits)
    let mut colk: [u16; 12] = [0u16; 12];
    let mut i: usize = 0;
    while i < 12
        invariant
            i <= 12,
            nc <= 12,
        decreases 12 - i,
    {
        let mut e: u16 = 0;
        let mut k: usize = 0;
        while k < nc
            invariant
                k <= nc,
                nc <= 12,
                i < 12,
            decreases nc - k,
        {
            if (cbas[k] >> (i as u16)) & 1u16 == 1u16 {
                e = e | (1u16 << (k as u16));
            }
            k = k + 1;
        }
        colk[i] = e;
        i = i + 1;
    }
    let mut prow: [[u64; 3]; 64] = [[0u64; 3]; 64];
    let mut prhs: [bool; 64] = [false; 64];
    let mut pset: [u64; 64] = [0u64; 64];
    let mut piv: [u8; 192] = [255u8; 192];
    let mut np: usize = 0;
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            nt <= 64,
            nf <= 12,
            nc <= 12,
            np <= q,
            forall|h: int| 0 <= h < 192 ==> (#[trigger] piv[h] == 255u8 || (piv[h] as int) < np),
        decreases nt - q,
    {
        if tok[q] {
            // the form of row q
            let mut w: [u64; 3] = [0u64; 3];
            let mut j: usize = 0;
            while j < nf
                invariant
                    j <= nf,
                    nf <= 12,
                    nc <= 12,
                    q < 64,
                decreases nf - j,
            {
                proof {
                    assert(q * 12 + j < 768) by (nonlinear_arith)
                        requires
                            q < 64,
                            j < 12,
                    ;
                }
                let xv = xb[q * 12 + j];
                let mut ent: u16 = 0;
                let mut i: usize = 0;
                while i < 12
                    invariant
                        i <= 12,
                    decreases 12 - i,
                {
                    if (xv >> (i as u16)) & 1u16 == 1u16 {
                        ent = ent ^ colk[i];
                    }
                    i = i + 1;
                }
                // the nc bits of the entry at bit j * nc (at most 144 bits in three words)
                proof {
                    assert(j * nc < 144) by (nonlinear_arith)
                        requires
                            j < 12,
                            nc <= 12,
                    ;
                }
                let pos = j * nc;
                let e64 = ent as u64 & 0xfffu64;
                let wi = pos / 64;
                let sh = (pos % 64) as u64;
                w[wi] = w[wi] | (e64 << sh);
                if sh > 52 && wi < 2 {
                    w[wi + 1] = w[wi + 1] | (e64 >> (64u64 - sh));
                }
                j = j + 1;
            }
            let mut rhs = true;
            let mut set: u64 = 1u64 << (q as u64);
            // reduce by the pivots, the lowest bit first; each step raises the lowest bit, so 192 steps suffice
            let mut fuel: usize = 193;
            let mut placed = false;
            while fuel > 0 && !placed
                invariant
                    !placed ==> np <= q,
                    placed ==> np <= q + 1,
                    q < 64,
                    forall|h: int| 0 <= h < 192 ==> (#[trigger] piv[h] == 255u8 || (piv[h] as int) < np),
                decreases fuel,
            {
                fuel = fuel - 1;
                let wk: usize = if w[0] != 0 { 0 } else if w[1] != 0 { 1 } else if w[2] != 0 { 2 } else { 3 };
                if wk == 3 {
                    if rhs {
                        return set;
                    }
                    placed = true;
                } else {
                    let word = w[wk];
                    proof {
                        axiom_u64_trailing_zeros(word);
                    }
                    let tz = word.trailing_zeros() as usize;
                    let h = 64 * wk + tz;
                    let p = piv[h];
                    if p == 255u8 {
                        prow[np] = w;
                        prhs[np] = rhs;
                        pset[np] = set;
                        piv[h] = np as u8;
                        np = np + 1;
                        placed = true;
                    } else {
                        let pi = p as usize;
                        w[0] = w[0] ^ prow[pi][0];
                        w[1] = w[1] ^ prow[pi][1];
                        w[2] = w[2] ^ prow[pi][2];
                        rhs = rhs != prhs[pi];
                        set = set ^ pset[pi];
                    }
                }
            }
        }
        q = q + 1;
    }
    0u64
}

} // verus!
