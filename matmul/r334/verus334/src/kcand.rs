//! The candidate pairs of a term (stage S2 of PLAN_334.md): the pieces of `systems`, `count` and `list` of
//! ../ccore.rs for Tomar's rules.  kcount.rs builds `count` and `list` from them and adds the rule for equal first
//! factors (kgauge.rs); kroot.rs has the counts and the list of the root.
//!
//! For an unassigned term l and a functional X that l reaches (`reach`), a completion (b, c) of the assigned terms
//! obeys Tomar's rules (`rules`, proved from filters.rs by `lemma_rules`):
//! - X tight (u = rank): b is orthogonal to the left kernel of the residual, c to its right kernel, and c . x = 1
//!   for every x with R x = b;
//! - X with slack 1 (u = rank + 1): if b is not orthogonal to the left kernel, c is orthogonal to the right kernel.
//! The search tests them as ccore does: the b are the solutions of a linear system (the left kernels of the tight
//! functionals), walked by the Gray code over its null basis; along the walk the vector x of each tight functional
//! and the products of b with the left kernel of each functional with slack 1 change by one xor; for each b the c
//! are the solutions of a second system.  `count` returns 0 only when no pair obeys the rules, and `list` holds
//! every pair that obeys them (in the order of the walk, not sorted as in ccore: a leaf without a completion has
//! the same nodes in any order).

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::filters::*;
use crate::info::*;
use crate::ktab::*;
use crate::kstate::*;
use crate::kinf::*;
use crate::lsys::*;
use crate::ksym::comb12;
use crate::kvirt::solve_v;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u16_trailing_zeros, u16_trailing_zeros};
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, lemma_u16_ext, lemma_dotn_comm};
#[cfg(verus_keep_ghost)]
use crate::dim::below;
#[cfg(verus_keep_ghost)]
use crate::quo::{lemma_dotn_xor, lemma_dotn_zero};
#[cfg(verus_keep_ghost)]
use crate::sym::lemma_bit_xor;

verus! {

/// A list holds the pair (b, c).
pub open spec fn has_pair(s: Seq<(u16, u16)>, b: u16, c: u16) -> bool {
    exists|i: int| 0 <= i < s.len() && s[i] == (b, c)
}

pub proof fn lemma_has_pair_push(s: Seq<(u16, u16)>, p: (u16, u16), b: u16, c: u16)
    ensures
        has_pair(s, b, c) ==> has_pair(s.push(p), b, c),
        has_pair(s.push(p), p.0, p.1),
{
    if has_pair(s, b, c) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == (b, c);
        assert(s.push(p)[i] == (b, c));
    }
    assert(s.push(p)[s.len() as int] == p);
}

/// Vector k of a kernel that the information holds: the left kernel (left) or the right kernel.
pub open spec fn kvec(inf: Info, left: bool, k: int) -> u16 {
    if left {
        inf.lker[k]
    } else {
        inf.rker[k]
    }
}

pub open spec fn knum(inf: Info, left: bool) -> int {
    if left {
        inf.nlk as int
    } else {
        inf.nrk as int
    }
}

/// v is orthogonal to the first k vectors of the kernel.
pub open spec fn kern_upto(inf: Info, left: bool, v: u16, k: int) -> bool {
    forall|k2: int| 0 <= k2 < k ==> !dotn(v, #[trigger] kvec(inf, left, k2), 12)
}

/// v is orthogonal to the kernel (`col_ok` and `row_ok` of filters.rs, in one predicate).
pub open spec fn kern_ok(inf: Info, left: bool, v: u16) -> bool {
    kern_upto(inf, left, v, knum(inf, left))
}

pub proof fn lemma_kern_ok(inf: Info, v: u16)
    ensures
        kern_ok(inf, true, v) == col_ok(inf, v),
        kern_ok(inf, false, v) == row_ok(inf, v),
{
    if col_ok(inf, v) {
        assert forall|k2: int| 0 <= k2 < inf.nlk implies !dotn(v, #[trigger] kvec(inf, true, k2), 12) by {
            assert(!dotn(v, inf.lker[k2], 12));
        }
    }
    if kern_ok(inf, true, v) {
        assert forall|i: int| 0 <= i < inf.nlk implies !dotn(v, #[trigger] inf.lker[i], 12) by {
            assert(!dotn(v, kvec(inf, true, i), 12));
        }
    }
    if row_ok(inf, v) {
        assert forall|k2: int| 0 <= k2 < inf.nrk implies !dotn(v, #[trigger] kvec(inf, false, k2), 12) by {
            assert(!dotn(v, inf.rker[k2], 12));
        }
    }
    if kern_ok(inf, false, v) {
        assert forall|i: int| 0 <= i < inf.nrk implies !dotn(v, #[trigger] inf.rker[i], 12) by {
            assert(!dotn(v, kvec(inf, false, i), 12));
        }
    }
}

/// m holds the products of b with the vectors of the left kernel: bit k is b . lker[k].
pub open spec fn mrel(inf: Info, m: u16, b: u16) -> bool {
    forall|k: int| 0 <= k < 16 ==> #[trigger] bit(m, k) == (k < inf.nlk && dotn(b, inf.lker[k], 12))
}

pub proof fn lemma_mrel_xor(inf: Info, m1: u16, b1: u16, m2: u16, b2: u16)
    requires
        mrel(inf, m1, b1),
        mrel(inf, m2, b2),
    ensures
        mrel(inf, m1 ^ m2, b1 ^ b2),
{
    assert forall|k: int| 0 <= k < 16 implies #[trigger] bit(m1 ^ m2, k) == (k < inf.nlk && dotn(b1 ^ b2, inf.lker[k], 12)) by {
        lemma_bit_xor(m1, m2, k);
        assert(bit(m1, k) == (k < inf.nlk && dotn(b1, inf.lker[k], 12)));
        assert(bit(m2, k) == (k < inf.nlk && dotn(b2, inf.lker[k], 12)));
        lemma_dotn_xor(b1, b2, inf.lker[k], 12);
    }
}

pub proof fn lemma_mrel_zero(inf: Info)
    ensures
        mrel(inf, 0u16, 0u16),
{
    assert forall|k: int| 0 <= k < 16 implies #[trigger] bit(0u16, k) == (k < inf.nlk && dotn(0u16, inf.lker[k], 12)) by {
        lemma_bit_xor(0u16, 0u16, k);
        lemma_dotn_zero(inf.lker[k], 12);
    }
}

/// With a nonzero m, b is not orthogonal to the left kernel.
pub proof fn lemma_mrel_nz(inf: Info, m: u16, b: u16)
    requires
        mrel(inf, m, b),
        m != 0,
    ensures
        !kern_ok(inf, true, b),
{
    if forall|k: int| 0 <= k < 16 ==> !#[trigger] bit(m, k) {
        assert forall|k: int| 0 <= k < 16 implies #[trigger] bit(m, k) == bit(0u16, k) by {
            lemma_bit_xor(0u16, 0u16, k);
        }
        lemma_u16_ext(m, 0u16);
    }
    let k = choose|k: int| 0 <= k < 16 && #[trigger] bit(m, k);
    assert(k < inf.nlk && dotn(b, inf.lker[k], 12));
    assert(dotn(b, kvec(inf, true, k), 12));
}

impl Kern {
    /// Term l reaches the functional X.
    pub open spec fn reach(&self, l: int, x: int) -> bool {
        1 <= x < self.tb.xl && dot(self.a[l], x as u16)
    }

    pub open spec fn is_tight(&self, l: int, x: int) -> bool {
        self.reach(l, x) && self.u[x] as int == self.inf[x].rk
    }

    pub open spec fn is_slack1(&self, l: int, x: int) -> bool {
        self.reach(l, x) && self.u[x] as int == self.inf[x].rk + 1
    }

    /// x is a vector with R x = b for the residual R of X (by its columns).
    pub open spec fn xrel(&self, x: int, xv: u16, b: u16) -> bool {
        xv < 4096 && comb(self.rest[x]@, xv, 12) == b
    }

    /// **The rules of term l** for the pair (b, c), over every functional that l reaches.
    pub open spec fn rules(&self, l: int, b: u16, c: u16) -> bool {
        forall|x: int| #[trigger]
            self.reach(l, x) ==> {
                &&& (self.u[x] as int == self.inf[x].rk ==> {
                    &&& kern_ok(self.inf[x], true, b)
                    &&& kern_ok(self.inf[x], false, c)
                    &&& forall|xv: u16| comb(self.rest[x]@, xv, 12) == b ==> #[trigger] dotn(c, xv, 12)
                })
                &&& (self.u[x] as int == self.inf[x].rk + 1 ==> (!kern_ok(self.inf[x], true, b) ==> kern_ok(
                    self.inf[x],
                    false,
                    c,
                )))
            }
    }

    /// The pair of term l in a decomposition that completes the assigned terms obeys the rules.
    pub proof fn lemma_rules(&self, l: int, b2: Seq<u16>, c2: Seq<u16>)
        requires
            self.state_ok(),
            self.infs_ok_for(l),
            0 <= l < self.r,
            !abit(self.assigned, l),
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int),
            is_decomp32(self.tb.ts@, self.a@, b2, c2, self.r as int),
        ensures
            self.rules(l, b2[l], c2[l]),
    {
        assert forall|x: int| #[trigger] self.reach(l, x) implies {
            &&& (self.u[x] as int == self.inf[x].rk ==> {
                &&& kern_ok(self.inf[x], true, b2[l])
                &&& kern_ok(self.inf[x], false, c2[l])
                &&& forall|xv: u16| comb(self.rest[x]@, xv, 12) == b2[l] ==> #[trigger] dotn(c2[l], xv, 12)
            })
            &&& (self.u[x] as int == self.inf[x].rk + 1 ==> (!kern_ok(self.inf[x], true, b2[l]) ==> kern_ok(
                self.inf[x],
                false,
                c2[l],
            )))
        } by {
            let xx = x as u16;
            self.lemma_u_pos(l, x);
            assert(self.x_ok(x));
            assert(self.inf_ok(x));
            let p = reaches(self.a@, self.assigned, xx);
            assert(p(l));
            let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger]
                rank_witness(self.res[x]@, bas, gk, gr, self.inf[x].rk as nat);
            lemma_kern_ok(self.inf[x], b2[l]);
            lemma_kern_ok(self.inf[x], c2[l]);
            if self.u[x] as int == self.inf[x].rk {
                lemma_filter_tight(self.tb.ts@, self.a@, self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int, xx,
                    self.res[x]@, self.rest[x]@, self.inf[x], bas, gk, gr, l);
            }
            if self.u[x] as int == self.inf[x].rk + 1 {
                lemma_filter_slack(self.tb.ts@, self.a@, self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int, xx,
                    self.res[x]@, self.rest[x]@, self.inf[x], bas, gk, gr, l);
            }
        }
    }

    /// The tight functionals of term l and those with slack 1, in the order of the list of its functionals (the
    /// first part of ccore's systems).
    #[verifier::loop_isolation(false)]
    pub fn classify(&self, l: usize, tight: &mut [u16; 512], s1: &mut [u16; 512]) -> (res: (usize, usize))
        requires
            self.state_ok(),
            l < self.r,
        ensures
            res.0 <= 512,
            res.1 <= 512,
            forall|i: int| 0 <= i < res.0 ==> self.is_tight(l as int, #[trigger] final(tight)[i] as int),
            forall|i: int| 0 <= i < res.1 ==> self.is_slack1(l as int, #[trigger] final(s1)[i] as int),
    {
        let v = self.a[l] as usize;
        proof {
            assert(1 <= self.a[l as int] < self.tb.xl);
        }
        let n = self.tb.xs[v].len();
        let mut nt: usize = 0;
        let mut ns: usize = 0;
        let mut i: usize = 0;
        while i < n && i < 512
            invariant
                i <= n,
                i <= 512,
                nt <= i,
                ns <= i,
                n == self.tb.xs[v as int].len(),
                forall|i2: int| 0 <= i2 < nt ==> self.is_tight(l as int, #[trigger] tight[i2] as int),
                forall|i2: int| 0 <= i2 < ns ==> self.is_slack1(l as int, #[trigger] s1[i2] as int),
            decreases n - i,
        {
            let x = self.tb.xs[v][i];
            proof {
                assert(1 <= self.tb.xs[v as int][i as int] < self.tb.xl && dot(v as u16, self.tb.xs[v as int][i as int]));
                assert(self.reach(l as int, x as int));
            }
            let s = (self.u[x as usize] as i32) - (self.inf[x as usize].rk as i32);
            if s == 0 {
                tight[nt] = x;
                nt = nt + 1;
            } else if s == 1 {
                s1[ns] = x;
                ns = ns + 1;
            }
            i = i + 1;
        }
        (nt, ns)
    }

    /// v is orthogonal to the kernels (left or right) of the first nt listed functionals.
    pub open spec fn tights_ok(&self, tight: Seq<u16>, nt: int, left: bool, v: u16) -> bool {
        forall|i: int| 0 <= i < nt ==> kern_ok(self.inf[#[trigger] tight[i] as int], left, v)
    }

    /// The system of the vectors that are orthogonal to the left kernels (left) or to the right kernels of the tight
    /// functionals (ccore's bs without the bits of the rule for equal first factors, and its base).
    #[verifier::loop_isolation(false)]
    pub fn mk_sys(&self, l: usize, tight: &[u16; 512], nt: usize, left: bool) -> (s: Sys)
        requires
            self.state_ok(),
            self.infs_ok_for(l as int),
            l < self.r,
            !abit(self.assigned, l as int),
            nt <= 512,
            forall|i: int| 0 <= i < nt ==> self.is_tight(l as int, #[trigger] tight[i] as int),
        ensures
            s.wf(),
            s.hom(),
            forall|v: u16| self.tights_ok(tight@, nt as int, left, v) ==> #[trigger] s.sat(v),
    {
        let mut s = Sys::new();
        let mut q: usize = 0;
        while q < nt
            invariant
                q <= nt,
                s.wf(),
                s.hom(),
                forall|v: u16| self.tights_ok(tight@, q as int, left, v) ==> #[trigger] s.sat(v),
            decreases nt - q,
        {
            let x = tight[q] as usize;
            proof {
                assert(self.is_tight(l as int, tight[q as int] as int));
                self.lemma_u_pos(l as int, x as int);
                assert(self.inf_ok(x as int));
            }
            let inf = &self.inf[x];
            let n = if left { inf.nlk } else { inf.nrk } as usize;
            let ghost sq = s;
            let mut k: usize = 0;
            while k < n
                invariant
                    k <= n,
                    n == knum(*inf, left),
                    n <= 12,
                    s.wf(),
                    s.hom(),
                    info_kok(*inf, self.res[x as int]@, self.rest[x as int]@),
                    forall|v: u16| sq.sat(v) && kern_upto(*inf, left, v, k as int) ==> #[trigger] s.sat(v),
                decreases n - k,
            {
                let kv = if left { inf.lker[k] } else { inf.rker[k] };
                let ghost sk = s;
                proof {
                    assert(kv == kvec(*inf, left, k as int));
                    assert(kv < 4096);
                }
                s.add(kv, 0);
                proof {
                    assert forall|v: u16| sq.sat(v) && kern_upto(*inf, left, v, k + 1) implies #[trigger] s.sat(v) by {
                        assert(kern_upto(*inf, left, v, k as int));
                        assert(sk.sat(v));
                        assert(!dotn(v, kvec(*inf, left, k as int), 12));
                    }
                }
                k = k + 1;
            }
            proof {
                assert forall|v: u16| self.tights_ok(tight@, q + 1, left, v) implies #[trigger] s.sat(v) by {
                    assert(self.tights_ok(tight@, q as int, left, v));
                    assert(kern_ok(self.inf[tight@[q as int] as int], left, v));
                }
            }
            q = q + 1;
        }
        s
    }

    /// What `prep` computes for the tight functional at place q and the basis vector j.
    pub open spec fn xb_ok(&self, tight: Seq<u16>, q: int, xb: Seq<u16>, j: int, tok: Seq<bool>, bj: u16) -> bool {
        tok[q] ==> self.xrel(tight[q] as int, xb[q * 12 + j], bj)
    }

    /// For each vector of the null basis of the b-system: the vector x with R x = it for the first nt tight
    /// functionals (tok[q] false when the reduction of some basis vector leaves a rest: then q gives no equation),
    /// and its products with the left kernel of the first ns functionals with slack 1 (the tables xb and mb of
    /// ccore's count and list).
    pub fn prep(
        &self,
        l: usize,
        tight: &[u16; 512],
        nt: usize,
        s1: &[u16; 512],
        ns: usize,
        basis: &[u16; 12],
        nf: usize,
        xb: &mut [u16; 768],
        mb: &mut [u16; 768],
        tok: &mut [bool; 64],
    )
        requires
            self.state_ok(),
            self.infs_ok_for(l as int),
            l < self.r,
            !abit(self.assigned, l as int),
            nt <= 64,
            ns <= 64,
            nf <= 12,
            forall|i: int| 0 <= i < nt ==> self.is_tight(l as int, #[trigger] tight[i] as int),
            forall|i: int| 0 <= i < ns ==> self.is_slack1(l as int, #[trigger] s1[i] as int),
            forall|j: int| 0 <= j < nf ==> #[trigger] basis[j] < 4096,
        ensures
            forall|q: int, j: int|
                0 <= q < nt && 0 <= j < nf ==> #[trigger] self.xb_ok(tight@, q, final(xb)@, j, final(tok)@, basis[j]),
            forall|q: int, j: int|
                0 <= q < ns && 0 <= j < nf ==> mrel(self.inf[s1[q] as int], #[trigger] final(mb)[q * 12 + j], basis[j]),
    {
        self.prep_x(l, tight, nt, basis, nf, xb, tok);
        self.prep_m(l, s1, ns, basis, nf, mb);
    }

    /// The first part of `prep`: the table xb and tok of the tight functionals.
    #[verifier::loop_isolation(false)]
    pub fn prep_x(&self, l: usize, tight: &[u16; 512], nt: usize, basis: &[u16; 12], nf: usize, xb: &mut [u16; 768], tok: &mut [bool; 64])
        requires
            self.state_ok(),
            self.infs_ok_for(l as int),
            l < self.r,
            !abit(self.assigned, l as int),
            nt <= 64,
            nf <= 12,
            forall|i: int| 0 <= i < nt ==> self.is_tight(l as int, #[trigger] tight[i] as int),
            forall|j: int| 0 <= j < nf ==> #[trigger] basis[j] < 4096,
        ensures
            forall|q: int, j: int|
                0 <= q < nt && 0 <= j < nf ==> #[trigger] self.xb_ok(tight@, q, final(xb)@, j, final(tok)@, basis[j]),
    {
        let mut q: usize = 0;
        while q < nt
            invariant
                q <= nt,
                forall|q2: int, j: int| 0 <= q2 < q && 0 <= j < nf ==> #[trigger] self.xb_ok(tight@, q2, xb@, j, tok@, basis[j]),
            decreases nt - q,
        {
            let x = tight[q] as usize;
            proof {
                assert(self.is_tight(l as int, tight[q as int] as int));
                self.lemma_u_pos(l as int, x as int);
                assert(self.inf_ok(x as int));
                assert(self.x_ok(x as int));
            }
            let inf = &self.inf[x];
            let colv = self.rest[x];
            let mut ok = true;
            let mut j: usize = 0;
            let ghost xb0 = xb@;
            let ghost tok0 = tok@;
            while j < nf
                invariant
                    j <= nf,
                    colv@ == self.rest[x as int]@,
                    forall|i: int| 0 <= i < 768 && !(q * 12 <= i < q * 12 + 12) ==> xb@[i] == xb0[i],
                    tok@ == tok0,
                    ok ==> forall|j2: int| 0 <= j2 < j ==> self.xrel(x as int, #[trigger] xb@[q * 12 + j2], basis[j2]),
                decreases nf - j,
            {
                let bj = basis[j];
                // the solution as ccore's in_col makes it from the family of the columns, checked here: the proof
                // asks nothing of the family (stage S7)
                let xv = solve_v(inf, bj);
                if xv >= 4096 || comb12(&colv, xv) != bj {
                    ok = false;
                }
                xb[q * 12 + j] = xv;
                j = j + 1;
            }
            let ghost tok1 = tok@;
            tok[q] = ok;
            proof {
                assert forall|q2: int, j2: int| 0 <= q2 < q + 1 && 0 <= j2 < nf implies #[trigger] self.xb_ok(
                    tight@,
                    q2,
                    xb@,
                    j2,
                    tok@,
                    basis[j2],
                ) by {
                    if q2 < q {
                        assert(self.xb_ok(tight@, q2, xb0, j2, tok0, basis[j2]));
                        assert(q2 * 12 + j2 < q * 12) by (nonlinear_arith)
                            requires
                                q2 < q,
                                0 <= j2 < 12,
                        ;
                        assert(xb@[q2 * 12 + j2] == xb0[q2 * 12 + j2]);
                        assert(tok@[q2] == tok0[q2]);
                    }
                }
            }
            q = q + 1;
        }
    }

    /// The second part of `prep`: the table mb of the functionals with slack 1.
    #[verifier::loop_isolation(false)]
    pub fn prep_m(&self, l: usize, s1: &[u16; 512], ns: usize, basis: &[u16; 12], nf: usize, mb: &mut [u16; 768])
        requires
            self.state_ok(),
            self.infs_ok_for(l as int),
            l < self.r,
            !abit(self.assigned, l as int),
            ns <= 64,
            nf <= 12,
            forall|i: int| 0 <= i < ns ==> self.is_slack1(l as int, #[trigger] s1[i] as int),
            forall|j: int| 0 <= j < nf ==> #[trigger] basis[j] < 4096,
        ensures
            forall|q: int, j: int|
                0 <= q < ns && 0 <= j < nf ==> mrel(self.inf[s1[q] as int], #[trigger] final(mb)[q * 12 + j], basis[j]),
    {
        let mut q: usize = 0;
        while q < ns
            invariant
                q <= ns,
                forall|q2: int, j: int| 0 <= q2 < q && 0 <= j < nf ==> mrel(self.inf[s1[q2] as int], #[trigger] mb@[q2 * 12 + j], basis[j]),
            decreases ns - q,
        {
            let x = s1[q] as usize;
            proof {
                assert(self.is_slack1(l as int, s1[q as int] as int));
                self.lemma_u_pos(l as int, x as int);
                assert(self.inf_ok(x as int));
            }
            let inf = &self.inf[x];
            let ghost mb0 = mb@;
            let mut j: usize = 0;
            while j < nf
                invariant
                    j <= nf,
                    info_kok(*inf, self.res[x as int]@, self.rest[x as int]@),
                    forall|i: int| 0 <= i < 768 && !(q * 12 <= i < q * 12 + 12) ==> mb@[i] == mb0[i],
                    forall|j2: int| 0 <= j2 < j ==> mrel(*inf, #[trigger] mb@[q * 12 + j2], basis[j2]),
                decreases nf - j,
            {
                let bj = basis[j];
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
                        info_kok(*inf, self.res[x as int]@, self.rest[x as int]@),
                        forall|k2: int| 0 <= k2 < 16 ==> #[trigger] bit(m, k2) == (k2 < k && dotn(bj, inf.lker[k2], 12)),
                    decreases nlk - k,
                {
                    let kv = inf.lker[k];
                    proof {
                        assert(kv < 4096);
                    }
                    let d = dot12(bj, kv);
                    let ghost m0 = m;
                    if d {
                        m = m | (1u16 << (k as u16));
                    }
                    proof {
                        let tk = k as u16;
                        assert forall|k2: int| 0 <= k2 < 16 implies #[trigger] bit(m, k2) == (k2 < k + 1 && dotn(bj, inf.lker[k2], 12)) by {
                            let t2 = k2 as u16;
                            assert(bit(m0, k2) == (k2 < k && dotn(bj, inf.lker[k2], 12)));
                            assert(tk < 16 && t2 < 16 ==> ((((m0 | (1u16 << tk)) >> t2) & 1u16 == 1u16) == (((m0 >> t2) & 1u16 == 1u16)
                                || t2 == tk))) by (bit_vector);
                            if k2 == k as int {
                                assert(!bit(m0, k2));
                            }
                        }
                    }
                    k = k + 1;
                }
                mb[q * 12 + j] = m;
                j = j + 1;
            }
            proof {
                assert forall|q2: int, j2: int| 0 <= q2 < q + 1 && 0 <= j2 < nf implies mrel(
                    self.inf[s1[q2] as int],
                    #[trigger] mb@[q2 * 12 + j2],
                    basis[j2],
                ) by {
                    if q2 < q {
                        assert(q2 * 12 + j2 < q * 12) by (nonlinear_arith)
                            requires
                                q2 < q,
                                0 <= j2 < 12,
                        ;
                        assert(mb@[q2 * 12 + j2] == mb0[q2 * 12 + j2]);
                        assert(mrel(self.inf[s1[q2] as int], mb0[q2 * 12 + j2], basis[j2]));
                    }
                }
            }
            q = q + 1;
        }
    }

    /// The state of the walk at the vector b: for each of the first nt tight functionals the vector x with R x = b
    /// (when tok), and for each of the first ns functionals with slack 1 the products of b with its left kernel
    /// (ccore's xcur and mcur).
    pub open spec fn walk_ok(
        &self,
        tight: Seq<u16>,
        nt: int,
        s1: Seq<u16>,
        ns: int,
        tok: Seq<bool>,
        xcur: Seq<u16>,
        mcur: Seq<u16>,
        b: u16,
    ) -> bool {
        &&& forall|q: int| 0 <= q < nt && tok[q] ==> self.xrel(tight[q] as int, #[trigger] xcur[q], b)
        &&& forall|q: int| 0 <= q < ns ==> mrel(self.inf[s1[q] as int], #[trigger] mcur[q], b)
    }

    pub proof fn lemma_xrel_xor(&self, x: int, v1: u16, b1: u16, v2: u16, b2: u16)
        requires
            self.xrel(x, v1, b1),
            self.xrel(x, v2, b2),
        ensures
            self.xrel(x, v1 ^ v2, b1 ^ b2),
    {
        lemma_comb_xor(self.rest[x]@, v1, v2, 12);
        assert(v1 < 4096u16 && v2 < 4096u16 ==> (v1 ^ v2) < 4096u16) by (bit_vector);
    }

    /// One step of the walk: xcur and mcur for the vector b + bj, where bj is the basis vector j.
    #[verifier::loop_isolation(false)]
    pub fn walk_step(
        &self,
        tight: &[u16; 512],
        nt: usize,
        s1: &[u16; 512],
        ns: usize,
        tok: &[bool; 64],
        xb: &[u16; 768],
        mb: &[u16; 768],
        j: usize,
        xcur: &mut [u16; 64],
        mcur: &mut [u16; 64],
        Ghost(b): Ghost<u16>,
        Ghost(bj): Ghost<u16>,
    )
        requires
            nt <= 64,
            ns <= 64,
            j < 12,
            self.walk_ok(tight@, nt as int, s1@, ns as int, tok@, old(xcur)@, old(mcur)@, b),
            forall|q: int| 0 <= q < nt ==> #[trigger] self.xb_ok(tight@, q, xb@, j as int, tok@, bj),
            forall|q: int| 0 <= q < ns ==> mrel(self.inf[s1[q] as int], #[trigger] mb[q * 12 + j], bj),
        ensures
            self.walk_ok(tight@, nt as int, s1@, ns as int, tok@, final(xcur)@, final(mcur)@, b ^ bj),
    {
        let ghost x0 = xcur@;
        let ghost m0 = mcur@;
        let mut q: usize = 0;
        while q < nt
            invariant
                q <= nt,
                mcur@ == m0,
                forall|q2: int| q <= q2 < 64 ==> xcur@[q2] == x0[q2],
                forall|q2: int| 0 <= q2 < q && tok[q2] ==> self.xrel(tight[q2] as int, #[trigger] xcur[q2], b ^ bj),
            decreases nt - q,
        {
            let v = xcur[q] ^ xb[q * 12 + j];
            proof {
                if tok[q as int] {
                    assert(self.xb_ok(tight@, q as int, xb@, j as int, tok@, bj));
                    assert(self.xrel(tight[q as int] as int, x0[q as int], b));
                    self.lemma_xrel_xor(tight[q as int] as int, xcur[q as int], b, xb[q * 12 + j], bj);
                }
            }
            xcur[q] = v;
            q = q + 1;
        }
        let mut q: usize = 0;
        while q < ns
            invariant
                q <= ns,
                forall|q2: int| q <= q2 < 64 ==> mcur@[q2] == m0[q2],
                forall|q2: int| 0 <= q2 < q ==> mrel(self.inf[s1[q2] as int], #[trigger] mcur[q2], b ^ bj),
                forall|q2: int| 0 <= q2 < nt && tok[q2] ==> self.xrel(tight[q2] as int, #[trigger] xcur[q2], b ^ bj),
            decreases ns - q,
        {
            let v = mcur[q] ^ mb[q * 12 + j];
            proof {
                assert(mrel(self.inf[s1[q as int] as int], m0[q as int], b));
                lemma_mrel_xor(self.inf[s1[q as int] as int], mcur[q as int], b, mb[q * 12 + j], bj);
            }
            mcur[q] = v;
            q = q + 1;
        }
    }

    /// The system of the third factors c that go with the second factor b of the walk (ccore: s = base, then
    /// c . x = 1 for each tight functional, and the right kernel of each functional with slack 1 whose left kernel
    /// is not orthogonal to b).  Every c that obeys the rules with b solves it.
    #[verifier::loop_isolation(false)]
    pub fn csys(
        &self,
        l: usize,
        base: &Sys,
        tight: &[u16; 512],
        nt: usize,
        s1: &[u16; 512],
        ns: usize,
        tok: &[bool; 64],
        xcur: &[u16; 64],
        mcur: &[u16; 64],
        Ghost(nta): Ghost<int>,
        Ghost(b): Ghost<u16>,
    ) -> (s: Sys)
        requires
            self.state_ok(),
            self.infs_ok_for(l as int),
            l < self.r,
            !abit(self.assigned, l as int),
            nt <= 64,
            ns <= 64,
            nt <= nta <= 512,
            forall|i: int| 0 <= i < nta ==> self.is_tight(l as int, #[trigger] tight[i] as int),
            forall|i: int| 0 <= i < ns ==> self.is_slack1(l as int, #[trigger] s1[i] as int),
            base.wf(),
            forall|c: u16| self.tights_ok(tight@, nta, false, c) ==> #[trigger] base.sat(c),
            self.walk_ok(tight@, nt as int, s1@, ns as int, tok@, xcur@, mcur@, b),
        ensures
            s.wf(),
            forall|c: u16| self.rules(l as int, b, c) ==> #[trigger] s.sat(c),
    {
        let mut s = *base;
        proof {
            assert forall|c: u16| self.rules(l as int, b, c) implies #[trigger] s.sat(c) by {
                assert forall|i: int| 0 <= i < nta implies kern_ok(self.inf[#[trigger] tight@[i] as int], false, c) by {
                    assert(self.is_tight(l as int, tight[i] as int));
                    assert(self.reach(l as int, tight[i] as int));
                }
                assert(self.tights_ok(tight@, nta, false, c));
            }
        }
        let mut q: usize = 0;
        while q < nt && !s.bad
            invariant
                q <= nt,
                s.wf(),
                forall|c: u16| self.rules(l as int, b, c) ==> #[trigger] s.sat(c),
            decreases nt - q,
        {
            if tok[q] {
                let xv = xcur[q];
                let ghost sp = s;
                proof {
                    assert(self.xrel(tight[q as int] as int, xcur[q as int], b));
                }
                s.add(xv, 1);
                proof {
                    assert forall|c: u16| self.rules(l as int, b, c) implies #[trigger] s.sat(c) by {
                        assert(sp.sat(c));
                        assert(self.is_tight(l as int, tight[q as int] as int));
                        assert(self.reach(l as int, tight[q as int] as int));
                        assert(dotn(c, xv, 12));
                    }
                }
            }
            q = q + 1;
        }
        if !s.bad {
            let mut q: usize = 0;
            while q < ns && !s.bad
                invariant
                    q <= ns,
                    s.wf(),
                    forall|c: u16| self.rules(l as int, b, c) ==> #[trigger] s.sat(c),
                decreases ns - q,
            {
                if mcur[q] != 0 {
                    let x = s1[q] as usize;
                    proof {
                        assert(self.is_slack1(l as int, s1[q as int] as int));
                        self.lemma_u_pos(l as int, x as int);
                        assert(self.inf_ok(x as int));
                        assert(mrel(self.inf[x as int], mcur[q as int], b));
                        lemma_mrel_nz(self.inf[x as int], mcur[q as int], b);
                    }
                    let inf = &self.inf[x];
                    let n = inf.nrk as usize;
                    let ghost sq = s;
                    let mut k: usize = 0;
                    while k < n
                        invariant
                            k <= n,
                            n == inf.nrk,
                            n <= 12,
                            s.wf(),
                            info_kok(*inf, self.res[x as int]@, self.rest[x as int]@),
                            forall|c: u16| sq.sat(c) && kern_upto(*inf, false, c, k as int) ==> #[trigger] s.sat(c),
                        decreases n - k,
                    {
                        let kv = inf.rker[k];
                        let ghost sk = s;
                        proof {
                            assert(kv == kvec(*inf, false, k as int));
                            assert(kv < 4096);
                        }
                        s.add(kv, 0);
                        proof {
                            assert forall|c: u16| sq.sat(c) && kern_upto(*inf, false, c, k + 1) implies #[trigger] s.sat(c) by {
                                assert(kern_upto(*inf, false, c, k as int));
                                assert(sk.sat(c));
                                assert(!dotn(c, kvec(*inf, false, k as int), 12));
                            }
                        }
                        k = k + 1;
                    }
                    proof {
                        assert forall|c: u16| self.rules(l as int, b, c) implies #[trigger] s.sat(c) by {
                            assert(sq.sat(c));
                            assert(self.reach(l as int, x as int));
                            assert(kern_ok(self.inf[x as int], false, c));
                        }
                    }
                }
                q = q + 1;
            }
        }
        s
    }
}

} // verus!
