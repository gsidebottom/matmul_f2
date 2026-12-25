//! `count` and `list` of ../ccore.rs for a node below the root (stage S2 of PLAN_334.md), on the pieces of kcand.rs.
//!
//! - `Kern::count(l, cap)` walks the second factors b of term l (the nonzero solutions of the system of the tight
//!   functionals, by the Gray code over its null basis) and adds, for each b whose system of third factors has a
//!   solution, the number of its solutions; it stops when the sum passes cap.  It returns 0 only when no pair
//!   (b, c) with b not 0 obeys the rules of the term.
//! - `Kern::list(l, out)` makes the same walk and writes every pair (b, c), b and c not 0, with c a solution of
//!   the system of b.  Every pair that obeys the rules is in the list.
//! The proof of both: a b that obeys the rules solves the first system, so it is a combination of the null basis
//! (`lemma_null_complete`), and the Gray walk meets every nonzero combination (`lemma_gray_onto`).
//! The rules here are `grules` of kgauge.rs: with the rule for equal first factors on, and for a term whose group
//! has more than one term, the first system also has an equation b_h = 0 for each bit that the rule takes from b
//! (`add_bits`), and the walk passes over the b whose leading bit is at a place that the rule does not allow.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::info::*;
use crate::kstate::*;
use crate::kinf::*;
use crate::kcand::*;
use crate::kgauge::*;
use crate::ksym::cbit_exec;
#[cfg(verus_keep_ghost)]
use crate::ksym::cbit;
use crate::lsys::*;
use crate::kcontra::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u16_trailing_zeros, u16_trailing_zeros};
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn};
#[cfg(verus_keep_ghost)]
use crate::dim::below;
#[cfg(verus_keep_ghost)]
use crate::sym::lemma_bit_xor;
#[cfg(verus_keep_ghost)]
use crate::gauge::hb;

verus! {

/// The equations v_h = 0 for the bits h of z, added to a system (the bits that the rule for equal first factors
/// takes from the second factors, in ccore's systems).
#[verifier::loop_isolation(false)]
pub fn add_bits(s: &mut Sys, z: u16)
    requires
        old(s).wf(),
        old(s).hom(),
    ensures
        final(s).wf(),
        final(s).hom(),
        forall|v: u16| old(s).sat(v) && v & z == 0 ==> #[trigger] final(s).sat(v),
{
    let mut h: u16 = 0;
    while h < 12
        invariant
            h <= 12,
            s.wf(),
            s.hom(),
            forall|v: u16| old(s).sat(v) && v & z == 0 ==> #[trigger] s.sat(v),
        decreases 12 - h,
    {
        if (z >> h) & 1 == 1 {
            let ghost s0 = *s;
            proof {
                assert(h < 12u16 ==> (1u16 << h) < 4096u16) by (bit_vector);
            }
            s.add(1u16 << h, 0);
            proof {
                assert forall|v: u16| old(s).sat(v) && v & z == 0 implies #[trigger] s.sat(v) by {
                    assert(s0.sat(v));
                    lemma_dotn_unit(v, h as int, 12);
                    assert(v & z == 0u16 && (z >> h) & 1u16 == 1u16 ==> !((v >> h) & 1u16 == 1u16)) by (bit_vector);
                }
            }
        }
        h = h + 1;
    }
}

/// The two vectors of a pair are nonzero vectors of 12 bits.
pub open spec fn pair_rng(p: (u16, u16)) -> bool {
    1 <= p.0 < 4096 && 1 <= p.1 < 4096
}

/// The number of trailing zeros of a step g of a Gray walk over n vectors, with the facts of `lemma_gray_step`.
#[inline(always)]
pub fn gray_bit(g: u16, n: usize) -> (j: usize)
    requires
        n <= 12,
        1 <= g,
        g < (1u16 << (n as u16)),
    ensures
        j < n,
        gray(g) == gray((g - 1) as u16) ^ (1u16 << (j as u16)),
{
    proof {
        lemma_gray_step(g, n as int);
    }
    g.trailing_zeros() as usize
}

/// 2^n for n up to 12.
#[inline(always)]
pub fn pow2(n: usize) -> (lim: u16)
    requires
        n <= 12,
    ensures
        lim == (1u16 << (n as u16)),
        1 <= lim <= 4096,
{
    proof {
        let tn = n as u16;
        assert(tn <= 12 ==> (1u16 << tn) >= 1u16 && (1u16 << tn) <= 4096u16) by (bit_vector);
    }
    1u16 << (n as u16)
}

/// Every nonzero solution c of the system s, as a pair (b, c), at the end of out (ccore's loop over `solutions`;
/// here a particular solution plus the Gray walk over the null basis).  With use_m only the solutions whose bit is
/// set in the table m (the third factors that the symmetry keeps at the root).
#[verifier::loop_isolation(false)]
pub fn push_solutions(s: &Sys, b: u16, out: &mut Vec<(u16, u16)>, m: &[u64; 64], use_m: bool)
    requires
        s.wf(),
        !s.bad,
        1 <= b < 4096,
        forall|i: int| 0 <= i < old(out).len() ==> pair_rng(#[trigger] old(out)[i]),
    ensures
        forall|b2: u16, c2: u16| has_pair(old(out)@, b2, c2) ==> #[trigger] has_pair(final(out)@, b2, c2),
        forall|c: u16| 1 <= c < 4096 && s.sat(c) && (use_m ==> cbit(m@, c as int)) ==> #[trigger] has_pair(final(out)@, b, c),
        forall|i: int| 0 <= i < final(out).len() ==> pair_rng(#[trigger] final(out)[i]),
{
    let ghost out0 = out@;
    proof {
        assert forall|h: int| 0 <= h < 12 && (#[trigger] s.m[h]) != 0 implies !bit(0u16, h) by {
            lemma_bit_xor(0u16, 0u16, h);
        }
    }
    let p = s.back_sub(0, false);
    let mut cb = [0u16; 12];
    let (nf, Ghost(fr)) = s.null_basis(&mut cb);
    let mut c = p;
    proof {
        lemma_comb_zero(cb@, nf as int);
        assert(p ^ 0u16 == p) by (bit_vector);
        assert(gray(0u16) == 0u16) by (bit_vector);
    }
    if c != 0 && (!use_m || cbit_exec(m, c)) {
        let ghost prev = out@;
        out.push((b, c));
        proof {
            assert forall|b2: u16, c2: u16| has_pair(prev, b2, c2) implies #[trigger] has_pair(out@, b2, c2) by {
                lemma_has_pair_push(prev, (b, c), b2, c2);
            }
            lemma_has_pair_push(prev, (b, c), b, c);
        }
    }
    let lim = pow2(nf);
    let mut g: u16 = 1;
    while g < lim
        invariant
            1 <= g <= lim,
            lim == (1u16 << (nf as u16)),
            nf <= 12,
            s.null_ok(cb@, nf as int, fr, 12),
            c == p ^ comb(cb@, gray((g - 1) as u16), nf as int),
            c < 4096,
            forall|b2: u16, c2: u16| has_pair(out0, b2, c2) ==> #[trigger] has_pair(out@, b2, c2),
            forall|g2: u16|
                g2 < g && (p ^ #[trigger] comb(cb@, gray(g2), nf as int)) != 0 && (use_m ==> cbit(
                    m@,
                    (p ^ comb(cb@, gray(g2), nf as int)) as int,
                )) ==> has_pair(out@, b, p ^ comb(cb@, gray(g2), nf as int)),
            forall|i: int| 0 <= i < out.len() ==> pair_rng(#[trigger] out[i]),
        decreases lim - g,
    {
        let j = gray_bit(g, nf);
        let ghost c0 = c;
        let ghost sel0 = gray((g - 1) as u16);
        c = c ^ cb[j];
        proof {
            let cj = cb@[j as int];
            lemma_comb_xor(cb@, sel0, 1u16 << (j as u16), nf as int);
            lemma_comb_single(cb@, j as int, nf as int);
            let k0 = comb(cb@, sel0, nf as int);
            assert((p ^ k0) ^ cj == p ^ (k0 ^ cj)) by (bit_vector);
            assert(c0 < 4096u16 && cj < 4096u16 ==> (c0 ^ cj) < 4096u16) by (bit_vector);
            assert(c == p ^ comb(cb@, gray(g), nf as int));
        }
        if c != 0 && (!use_m || cbit_exec(m, c)) {
            let ghost prev = out@;
            out.push((b, c));
            proof {
                assert forall|b2: u16, c2: u16| has_pair(prev, b2, c2) implies #[trigger] has_pair(out@, b2, c2) by {
                    lemma_has_pair_push(prev, (b, c), b2, c2);
                }
                lemma_has_pair_push(prev, (b, c), b, c);
            }
        }
        g = g + 1;
    }
    proof {
        assert forall|c1: u16| 1 <= c1 < 4096 && s.sat(c1) && (use_m ==> cbit(m@, c1 as int)) implies #[trigger] has_pair(out@, b, c1) by {
            let z = c1 ^ p;
            assert(c1 < 4096u16 && p < 4096u16 ==> (c1 ^ p) < 4096u16) by (bit_vector);
            s.lemma_sum(c1, p, false, false);
            let sel = s.lemma_null_complete(cb@, nf as int, fr, z);
            let g2 = lemma_gray_onto(sel, nf as int);
            assert(p ^ (c1 ^ p) == c1) by (bit_vector);
            assert((p ^ comb(cb@, gray(g2), nf as int)) == c1);
        }
    }
}

impl Kern {
    /// The start of the walk: the vector 0, with x = 0 for every tight functional and no product.
    pub proof fn lemma_walk_zero(&self, tight: Seq<u16>, nt: int, s1: Seq<u16>, ns: int, tok: Seq<bool>, z: Seq<u16>)
        requires
            z.len() == 64,
            forall|q: int| 0 <= q < 64 ==> #[trigger] z[q] == 0,
            0 <= nt <= 64,
            0 <= ns <= 64,
        ensures
            self.walk_ok(tight, nt, s1, ns, tok, z, z, 0u16),
    {
        assert forall|q: int| 0 <= q < nt && tok[q] implies self.xrel(tight[q] as int, #[trigger] z[q], 0u16) by {
            lemma_comb_zero(self.rest[tight[q] as int]@, 12);
        }
        assert forall|q: int| 0 <= q < ns implies mrel(self.inf[s1[q] as int], #[trigger] z[q], 0u16) by {
            lemma_mrel_zero(self.inf[s1[q] as int]);
        }
    }

    /// A second factor that obeys the rules solves the system of the tight functionals.
    pub proof fn lemma_rules_b(&self, l: int, tight: Seq<u16>, nta: int, b: u16, c: u16)
        requires
            self.rules(l, b, c),
            forall|i: int| 0 <= i < nta ==> self.is_tight(l, #[trigger] tight[i] as int),
        ensures
            self.tights_ok(tight, nta, true, b),
    {
        assert forall|i: int| 0 <= i < nta implies kern_ok(self.inf[#[trigger] tight[i] as int], true, b) by {
            assert(self.is_tight(l, tight[i] as int));
            assert(self.reach(l, tight[i] as int));
        }
    }

    /// The switch of the rule for equal first factors for term l (ccore's gz), with the two masks of `gauge_of`.
    /// When the first value is false the masks are not used.
    pub fn gz_of(&self, l: usize) -> (out: (bool, u16, u16))
        requires
            self.state_ok(),
            l < self.r,
        ensures
            out.0 ==> self.opt.gauge,
            out.0 ==> out.1 == gz_zero(self.a@, self.assigned, self.bsel@, l as int, self.r as int),
            out.0 ==> forall|b: u16| 1 <= b < 4096 && self.grule(l as int, b) ==> b & out.1 == 0 && #[trigger] bit(out.2, hb(b)),
    {
        proof {
            assert(self.grp[l as int] < 32);
            assert(grp_ok(self.a@, self.grp@, l as int));
        }
        if self.opt.gauge && self.gsz[self.grp[l] as usize] > 1 {
            let (z, al) = self.gauge_of(l);
            proof {
                assert forall|b: u16| 1 <= b < 4096 && self.grule(l as int, b) implies b & z == 0 && #[trigger] bit(al, hb(b)) by {
                    crate::gauge::lemma_hb(b);
                }
            }
            (true, z, al)
        } else {
            (false, 0, 0)
        }
    }

    /// The number of candidate pairs of term l as ccore's count gives it for a node below the root: exact up to cap,
    /// else some number above cap.  **0 only when no pair with a nonzero second factor obeys the rules.**
    #[verifier::loop_isolation(false)]
    pub fn count(&self, l: usize, cap: u64) -> (n: u64)
        requires
            self.state_ok(),
            self.infs_ok_for(l as int),
            l < self.r,
            !abit(self.assigned, l as int),
        ensures
            n == 0 ==> forall|b: u16, c: u16| 1 <= b < 4096 ==> !#[trigger] self.grules(l as int, b, c),
    {
        let mut tight = [0u16; 512];
        let mut s1 = [0u16; 512];
        let (nta, nsa) = self.classify(l, &mut tight, &mut s1);
        let mut bs = self.mk_sys(l, &tight, nta, true);
        let (gz, zero, allowed) = self.gz_of(l);
        let ghost bs0 = bs;
        if gz {
            if allowed == 0 {
                proof {
                    assert forall|b: u16, c: u16| 1 <= b < 4096 implies !#[trigger] self.grules(l as int, b, c) by {
                        if self.grules(l as int, b, c) {
                            crate::gauge::lemma_hb(b);
                            assert(bit(allowed, hb(b)));
                            lemma_bit_xor(0u16, 0u16, hb(b));
                        }
                    }
                }
                return 0;
            }
            add_bits(&mut bs, zero);
        }
        let mut basis = [0u16; 12];
        let (nf, Ghost(fr)) = bs.null_basis(&mut basis);
        // no b at all: 0 before anything else is built (ccore of 2026-12-24)
        if nf == 0 {
            proof {
                assert forall|b1: u16, c: u16| 1 <= b1 < 4096 implies !#[trigger] self.grules(l as int, b1, c) by {
                    if self.grules(l as int, b1, c) {
                        self.lemma_rules_b(l as int, tight@, nta as int, b1, c);
                        assert(bs0.sat(b1));
                        assert(bs.sat(b1));
                        bs.lemma_hom_sat(b1);
                        let sel = bs.lemma_null_complete(basis@, nf as int, fr, b1);
                        lemma_comb_zero(basis@, nf as int);
                    }
                }
            }
            return 0;
        }
        let base = self.mk_sys(l, &tight, nta, false);
        let nt = if nta < 64 { nta } else { 64 };
        let ns = if nsa < 64 { nsa } else { 64 };
        let mut xb = [0u16; 768];
        let mut mb = [0u16; 768];
        let mut tok = [true; 64];
        self.prep_x(l, &tight, nt, &basis, nf, &mut xb, &mut tok);
        // a contradiction among the equations of the tight functionals as bilinear forms (kcontra.rs): 0 for every b
        if nt > 0 && nf >= 3 {
            let mut cbas = [0u16; 12];
            let (nc, Ghost(frc)) = base.null_basis(&mut cbas);
            let sm = find_contra(&xb, &tok, nt, nf, &cbas, nc);
            if sm != 0 && check_contra(&xb, &tok, nt, nf, &cbas, nc, sm) {
                proof {
                    assert forall|b1: u16, c: u16| 1 <= b1 < 4096 implies !#[trigger] self.grules(l as int, b1, c) by {
                        if self.grules(l as int, b1, c) {
                            self.lemma_rules_b(l as int, tight@, nta as int, b1, c);
                            assert(bs0.sat(b1));
                            assert(bs.sat(b1));
                            bs.lemma_hom_sat(b1);
                            let sel = bs.lemma_null_complete(basis@, nf as int, fr, b1);
                            // c and its low 12 bits obey the same rules; the latter is a combination of cbas
                            let c12 = c & 0xfffu16;
                            assert((c & 0xfffu16) < 4096u16) by (bit_vector);
                            self.lemma_rules_low12(l as int, b1, c);
                            assert forall|i: int| 0 <= i < nta implies kern_ok(self.inf[#[trigger] tight@[i] as int], false, c12) by {
                                assert(self.is_tight(l as int, tight[i] as int));
                                assert(self.reach(l as int, tight[i] as int));
                            }
                            assert(self.tights_ok(tight@, nta as int, false, c12));
                            assert(base.sat(c12));
                            base.lemma_hom_sat(c12);
                            let gamma = base.lemma_null_complete(cbas@, nc as int, frc, c12);
                            assert forall|q: int| 0 <= q < nt implies self.is_tight(l as int, #[trigger] tight@[q] as int) by {}
                            self.lemma_contra(l as int, tight@, nt as int, tok@, xb@, basis@, nf as int, sel, cbas@, nc as int, gamma, sm, b1, c12);
                        }
                    }
                }
                return 0;
            }
        }
        self.prep_m(l, &s1, ns, &basis, nf, &mut mb);
        let mut xcur = [0u16; 64];
        let mut mcur = [0u16; 64];
        let mut b: u16 = 0;
        let mut tot: u64 = 0;
        proof {
            self.lemma_walk_zero(tight@, nt as int, s1@, ns as int, tok@, xcur@);
            assert(xcur@ =~= mcur@);
            lemma_comb_zero(basis@, nf as int);
            assert(gray(0u16) == 0u16) by (bit_vector);
        }
        let lim = pow2(nf);
        let mut g: u16 = 1;
        while g < lim
            invariant
                1 <= g <= lim,
                lim == (1u16 << (nf as u16)),
                nf <= 12,
                b == comb(basis@, gray((g - 1) as u16), nf as int),
                b < 4096,
                self.walk_ok(tight@, nt as int, s1@, ns as int, tok@, xcur@, mcur@, b),
                tot <= 4096 * (g - 1),
                tot == 0 ==> forall|g2: u16, c: u16|
                    1 <= g2 < g && comb(basis@, gray(g2), nf as int) != 0 ==> !#[trigger] self.grules(
                        l as int,
                        comb(basis@, gray(g2), nf as int),
                        c,
                    ),
            decreases lim - g,
        {
            let j = gray_bit(g, nf);
            let ghost b0 = b;
            let ghost sel0 = gray((g - 1) as u16);
            let bj = basis[j];
            b = b ^ bj;
            proof {
                lemma_comb_xor(basis@, sel0, 1u16 << (j as u16), nf as int);
                lemma_comb_single(basis@, j as int, nf as int);
                assert(b == comb(basis@, gray(g), nf as int));
                assert(b0 < 4096u16 && bj < 4096u16 ==> (b0 ^ bj) < 4096u16) by (bit_vector);
                assert forall|q: int| 0 <= q < nt implies #[trigger] self.xb_ok(tight@, q, xb@, j as int, tok@, bj) by {
                    assert(self.xb_ok(tight@, q, xb@, j as int, tok@, basis[j as int]));
                }
            }
            self.walk_step(&tight, nt, &s1, ns, &tok, &xb, &mb, j, &mut xcur, &mut mcur, Ghost(b0), Ghost(bj));
            // the rule for equal first factors: the leading bit of b is at an allowed place
            let skip = gz && (b == 0 || (allowed >> hb_exec(b)) & 1 == 0);
            if skip {
                proof {
                    assert forall|c: u16| b != 0 implies !#[trigger] self.grules(l as int, b, c) by {
                        if self.grules(l as int, b, c) {
                            assert(bit(allowed, hb(b)));
                        }
                    }
                }
            } else {
                let s = self.csys(l, &base, &tight, nt, &s1, ns, &tok, &xcur, &mcur, Ghost(nta as int), Ghost(b));
                if !s.bad {
                    let rk = s.rank();
                    proof {
                        let sh = (12 - rk) as u64;
                        assert(sh <= 12 ==> (1u64 << sh) <= 4096u64 && (1u64 << sh) >= 1u64) by (bit_vector);
                    }
                    tot = tot + (1u64 << ((12 - rk) as u64));
                    if tot > cap {
                        return tot;
                    }
                } else {
                    proof {
                        assert forall|c: u16| !#[trigger] self.grules(l as int, b, c) by {
                            if self.grules(l as int, b, c) {
                                assert(s.sat(c));
                            }
                        }
                    }
                }
            }
            g = g + 1;
        }
        proof {
            if tot == 0 {
                assert forall|b1: u16, c: u16| 1 <= b1 < 4096 implies !#[trigger] self.grules(l as int, b1, c) by {
                    if self.grules(l as int, b1, c) {
                        self.lemma_rules_b(l as int, tight@, nta as int, b1, c);
                        assert(bs0.sat(b1));
                        assert(bs.sat(b1));
                        bs.lemma_hom_sat(b1);
                        let sel = bs.lemma_null_complete(basis@, nf as int, fr, b1);
                        if sel == 0 {
                            lemma_comb_zero(basis@, nf as int);
                        }
                        let g2 = lemma_gray_onto(sel, nf as int);
                        assert(!self.grules(l as int, comb(basis@, gray(g2), nf as int), c));
                    }
                }
            }
        }
        tot
    }

    /// The candidate pairs of term l (ccore's list for a node below the root, without its sort): **every pair of
    /// nonzero vectors that obeys the rules is in the list.**
    #[verifier::loop_isolation(false)]
    pub fn list(&self, l: usize, out: &mut Vec<(u16, u16)>)
        requires
            self.state_ok(),
            self.infs_ok(),
            l < self.r,
            !abit(self.assigned, l as int),
        ensures
            forall|b: u16, c: u16| 1 <= b < 4096 && 1 <= c < 4096 && self.grules(l as int, b, c) ==> #[trigger] has_pair(final(out)@, b, c),
            forall|i: int| 0 <= i < final(out).len() ==> pair_rng(#[trigger] final(out)[i]),
    {
        out.clear();
        let mut tight = [0u16; 512];
        let mut s1 = [0u16; 512];
        let (nta, nsa) = self.classify(l, &mut tight, &mut s1);
        let mut bs = self.mk_sys(l, &tight, nta, true);
        let base = self.mk_sys(l, &tight, nta, false);
        let (gz, zero, allowed) = self.gz_of(l);
        let ghost bs0 = bs;
        if gz {
            add_bits(&mut bs, zero);
        }
        let mut basis = [0u16; 12];
        let (nf, Ghost(fr)) = bs.null_basis(&mut basis);
        let nt = if nta < 64 { nta } else { 64 };
        let ns = if nsa < 64 { nsa } else { 64 };
        let mut xb = [0u16; 768];
        let mut mb = [0u16; 768];
        let mut tok = [true; 64];
        self.prep(l, &tight, nt, &s1, ns, &basis, nf, &mut xb, &mut mb, &mut tok);
        let mut xcur = [0u16; 64];
        let mut mcur = [0u16; 64];
        let mut b: u16 = 0;
        proof {
            self.lemma_walk_zero(tight@, nt as int, s1@, ns as int, tok@, xcur@);
            assert(xcur@ =~= mcur@);
            lemma_comb_zero(basis@, nf as int);
            assert(gray(0u16) == 0u16) by (bit_vector);
        }
        let lim = pow2(nf);
        let zm = [0u64; 64];
        let mut g: u16 = 1;
        while g < lim
            invariant
                1 <= g <= lim,
                lim == (1u16 << (nf as u16)),
                nf <= 12,
                b == comb(basis@, gray((g - 1) as u16), nf as int),
                b < 4096,
                self.walk_ok(tight@, nt as int, s1@, ns as int, tok@, xcur@, mcur@, b),
                forall|i: int| 0 <= i < out.len() ==> pair_rng(#[trigger] out[i]),
                forall|g2: u16, c: u16|
                    1 <= g2 < g && 1 <= c < 4096 && comb(basis@, gray(g2), nf as int) != 0 && #[trigger] self.grules(
                        l as int,
                        comb(basis@, gray(g2), nf as int),
                        c,
                    ) ==> has_pair(out@, comb(basis@, gray(g2), nf as int), c),
            decreases lim - g,
        {
            let j = gray_bit(g, nf);
            let ghost b0 = b;
            let ghost sel0 = gray((g - 1) as u16);
            let bj = basis[j];
            b = b ^ bj;
            proof {
                lemma_comb_xor(basis@, sel0, 1u16 << (j as u16), nf as int);
                lemma_comb_single(basis@, j as int, nf as int);
                assert(b == comb(basis@, gray(g), nf as int));
                assert(b0 < 4096u16 && bj < 4096u16 ==> (b0 ^ bj) < 4096u16) by (bit_vector);
                assert forall|q: int| 0 <= q < nt implies #[trigger] self.xb_ok(tight@, q, xb@, j as int, tok@, bj) by {
                    assert(self.xb_ok(tight@, q, xb@, j as int, tok@, basis[j as int]));
                }
            }
            self.walk_step(&tight, nt, &s1, ns, &tok, &xb, &mb, j, &mut xcur, &mut mcur, Ghost(b0), Ghost(bj));
            let ghost prev = out@;
            let skip = b == 0 || (gz && (allowed >> hb_exec(b)) & 1 == 0);
            if skip {
                proof {
                    assert forall|c: u16| b != 0 implies !#[trigger] self.grules(l as int, b, c) by {
                        if self.grules(l as int, b, c) {
                            assert(bit(allowed, hb(b)));
                        }
                    }
                }
            } else {
                let s = self.csys(l, &base, &tight, nt, &s1, ns, &tok, &xcur, &mcur, Ghost(nta as int), Ghost(b));
                if !s.bad {
                    push_solutions(&s, b, out, &zm, false);
                }
                proof {
                    assert forall|c: u16| 1 <= c < 4096 && #[trigger] self.grules(l as int, b, c) implies has_pair(out@, b, c) by {
                        assert(s.sat(c));
                    }
                }
            }
            proof {
                assert forall|g2: u16, c: u16|
                    1 <= g2 < g + 1 && 1 <= c < 4096 && comb(basis@, gray(g2), nf as int) != 0 && #[trigger] self.grules(
                        l as int,
                        comb(basis@, gray(g2), nf as int),
                        c,
                    ) implies has_pair(out@, comb(basis@, gray(g2), nf as int), c) by {
                    let bg = comb(basis@, gray(g2), nf as int);
                    if g2 < g {
                        assert(has_pair(prev, bg, c));
                    } else {
                        assert(bg == b);
                    }
                }
            }
            g = g + 1;
        }
        proof {
            assert forall|b1: u16, c: u16| 1 <= b1 < 4096 && 1 <= c < 4096 && self.grules(l as int, b1, c) implies #[trigger] has_pair(
                out@,
                b1,
                c,
            ) by {
                self.lemma_rules_b(l as int, tight@, nta as int, b1, c);
                assert(bs0.sat(b1));
                assert(bs.sat(b1));
                bs.lemma_hom_sat(b1);
                let sel = bs.lemma_null_complete(basis@, nf as int, fr, b1);
                if sel == 0 {
                    lemma_comb_zero(basis@, nf as int);
                }
                let g2 = lemma_gray_onto(sel, nf as int);
                assert(self.grules(l as int, comb(basis@, gray(g2), nf as int), c));
            }
        }
    }
}

} // verus!
