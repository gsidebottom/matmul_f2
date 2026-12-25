//! The map modulo a subspace E, checked, and the way back from the quotient target (2026-12-25).
//!
//! quo.rs builds the functionals fx[0..k) of the map modulo E and proves one direction: a decomposition modulo E
//! gives a decomposition of the quotient target with the images of the first factors (`lemma_quotient_mod`).  The
//! raise needs the other direction twice:
//!
//! - the rule for equal first factors of the completion search has the premise that no instance with fewer first
//!   factors has a completion on the quotient target (`short_free`, gauge.rs).  The ladder holds the bound of E as a
//!   statement about decompositions modulo E (`lb_ok`);
//! - the rows of an IP are kept by the first factors of a decomposition modulo E (the semantic rows of ip_sem.rs),
//!   and the search knows its solutions only as instances on the quotient target.
//!
//! `lemma_unquotient` is that direction: a decomposition of the quotient target is, with any first factors that
//! have the right images, a decomposition modulo E.  It needs that the functionals span everything that kills E
//! (`spans_ann`).  `QMap::new` checks this at run time, functional by functional (512 of them), and builds a
//! table of preimages (`lift`), so that every nonzero value of the map is the image of a vector outside E.
//!
//! The first part of the file is from raise.rs of the <3,3,3> crate: the nonzero elements of a span (`span_list`).

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::quot::*;
use crate::quo::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, tx, trow, tcol, lemma_comb_low_bits, lemma_dotn_comm, lemma_u16_ext};
#[cfg(verus_keep_ghost)]
use crate::top::{completion_of, has_completion};
#[cfg(verus_keep_ghost)]
use crate::gauge::short_free;

verus! {

// ---------------------------------------------------------------- the elements of a span

/// v is a combination of the vectors of e.
pub open spec fn is_comb(e: Seq<u16>, v: u16) -> bool {
    exists|m: u16| v == #[trigger] comb(e, m, e.len() as int)
}

/// elist holds the nonzero elements of the span of e: every entry is a combination of e, and every nonzero
/// combination of e is an entry.
pub open spec fn span_list(e: Seq<u16>, elist: Seq<u16>) -> bool {
    let n = e.len() as int;
    &&& e.len() <= 9
    &&& forall|j: int| 0 <= j < e.len() ==> #[trigger] e[j] < 512
    &&& forall|j: int| 0 <= j < elist.len() ==> 1 <= #[trigger] elist[j] < 512 && is_comb(e, elist[j])
    &&& forall|m: u16| #[trigger] comb(e, m, n) != 0u16 ==> elist.contains(comb(e, m, n))
}

/// A combination of at most nine vectors reads only the nine low bits of the selection.
pub proof fn lemma_comb_low9(e: Seq<u16>, m: u16, n: int)
    requires
        0 <= n <= 9,
    ensures
        comb(e, m, n) == comb(e, m & 511u16, n),
{
    assert forall|l: int| 0 <= l < n implies #[trigger] bit(m, l) == bit(m & 511u16, l) by {
        let tl = l as u16;
        assert(tl < 9 ==> (((m & 511u16) >> tl) & 1u16) == ((m >> tl) & 1u16)) by (bit_vector);
    }
    lemma_comb_low_bits(e, m, m & 511u16, n);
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

/// comb(v, m, n) for the first n vectors of v, bit by bit.
pub fn comb_n_exec(v: &Vec<u16>, m: u16, n: usize) -> (r: u16)
    requires
        n <= v.len(),
        n <= 16,
    ensures
        r == comb(v@, m, n as int),
{
    let mut acc: u16 = 0;
    for j in 0..n
        invariant
            n <= v.len(),
            n <= 16,
            acc == comb(v@, m, j as int),
    {
        let ghost a0 = acc;
        if (m >> (j as u16)) & 1 == 1 {
            acc = acc ^ v[j];
        } else {
            proof {
                assert(a0 ^ 0u16 == a0) by (bit_vector);
            }
        }
    }
    acc
}

/// comb(e, m, n) for the n vectors of e.
pub fn comb_exec(e: &Vec<u16>, m: u16) -> (r: u16)
    requires
        e.len() <= 16,
    ensures
        r == comb(e@, m, e.len() as int),
{
    comb_n_exec(e, m, e.len())
}

/// v is in the list.
pub fn has_elem(list: &Vec<u16>, v: u16) -> (r: bool)
    ensures
        r == list@.contains(v),
{
    for j in 0..list.len()
        invariant
            forall|j2: int| 0 <= j2 < j ==> list@[j2] != v,
    {
        if list[j] == v {
            assert(list@[j as int] == v);
            return true;
        }
    }
    false
}

/// The nonzero combinations of e, each once: `span_list`.  None when e has more than nine vectors or a vector
/// that is not a 9-bit vector.
pub fn span_exec(e: &Vec<u16>) -> (res: Option<Vec<u16>>)
    ensures
        res matches Some(elist) ==> span_list(e@, elist@),
{
    if e.len() > 9 {
        return None;
    }
    for j in 0..e.len()
        invariant
            forall|j2: int| 0 <= j2 < j ==> #[trigger] e@[j2] < 512,
    {
        if e[j] >= 512 {
            return None;
        }
    }
    let n = e.len();
    let mut elist: Vec<u16> = Vec::new();
    let mut m: u16 = 0;
    while m < 512
        invariant
            n == e.len() <= 9,
            forall|j2: int| 0 <= j2 < n ==> #[trigger] e@[j2] < 512,
            forall|j: int| 0 <= j < elist.len() ==> 1 <= #[trigger] elist@[j] < 512 && is_comb(e@, elist@[j]),
            forall|m2: u16| m2 < m && #[trigger] comb(e@, m2, n as int) != 0u16 ==> elist@.contains(comb(e@, m2, n as int)),
        decreases 512 - m,
    {
        let v = comb_exec(e, m);
        if v != 0 && !has_elem(&elist, v) {
            proof {
                lemma_comb_lt512(e@, m, n as int);
            }
            let ghost old_list = elist@;
            elist.push(v);
            proof {
                assert(elist@[old_list.len() as int] == comb(e@, m, n as int));
                assert(is_comb(e@, elist@[old_list.len() as int]));
                assert forall|m2: u16| m2 < m + 1 && #[trigger] comb(e@, m2, n as int) != 0u16 implies elist@.contains(
                    comb(e@, m2, n as int),
                ) by {
                    if m2 < m {
                        let j = choose|j: int| 0 <= j < old_list.len() && old_list[j] == comb(e@, m2, n as int);
                        assert(elist@[j] == comb(e@, m2, n as int));
                    }
                }
            }
        }
        m = m + 1;
    }
    proof {
        assert forall|m2: u16| #[trigger] comb(e@, m2, n as int) != 0u16 implies elist@.contains(comb(e@, m2, n as int)) by {
            lemma_comb_low9(e@, m2, n as int);
            assert((m2 & 511u16) < 512) by (bit_vector);
            assert(comb(e@, m2 & 511u16, n as int) != 0u16);
            assert(elist@.contains(comb(e@, m2 & 511u16, n as int)));
        }
    }
    Some(elist)
}

// ---------------------------------------------------------------- bits that a product reads

/// dotn reads the bits below n of both vectors.
pub proof fn lemma_dotn_agree(a1: u16, a2: u16, x1: u16, x2: u16, n: int)
    requires
        0 <= n,
        forall|i: int| 0 <= i < n ==> #[trigger] bit(a1, i) == bit(a2, i),
        forall|i: int| 0 <= i < n ==> #[trigger] bit(x1, i) == bit(x2, i),
    ensures
        dotn(a1, x1, n) == dotn(a2, x2, n),
    decreases n,
{
    if n > 0 {
        lemma_dotn_agree(a1, a2, x1, x2, n - 1);
        assert(bit(a1, n - 1) == bit(a2, n - 1));
        assert(bit(x1, n - 1) == bit(x2, n - 1));
    }
}

/// A first vector without bits in [k, n): dotn over n is dotn over k.
pub proof fn lemma_dotn_tail(a: u16, xx: u16, k: int, n: int)
    requires
        0 <= k <= n,
        forall|j: int| k <= j < n ==> !#[trigger] bit(a, j),
    ensures
        dotn(a, xx, n) == dotn(a, xx, k),
    decreases n,
{
    if n > k {
        lemma_dotn_tail(a, xx, k, n - 1);
        assert(!bit(a, n - 1));
    }
}

/// dot reads the nine low bits of the functional.
pub proof fn lemma_dot_low9(a: u16, xx: u16)
    ensures
        dot(a, xx) == dot(a, xx & 511u16),
{
    assert forall|l: int| 0 <= l < 9 implies #[trigger] bit(xx, l) == bit(xx & 511u16, l) by {
        let tl = l as u16;
        assert(tl < 9 ==> (((xx & 511u16) >> tl) & 1u16) == ((xx >> tl) & 1u16)) by (bit_vector);
    }
    lemma_dotn_agree(a, a, xx, xx & 511u16, 9);
}

/// Vectors that are zero from k on do not enter a combination.
pub proof fn lemma_comb_tail_zero(v: Seq<u16>, sel: u16, k: int, n: int)
    requires
        0 <= k <= n,
        forall|j: int| k <= j < n ==> #[trigger] v[j] == 0u16,
    ensures
        comb(v, sel, n) == comb(v, sel, k),
    decreases n,
{
    if n > k {
        lemma_comb_tail_zero(v, sel, k, n - 1);
        let c = comb(v, sel, n - 1);
        assert(v[n - 1] == 0u16);
        assert(c ^ 0u16 == c) by (bit_vector);
    }
}

/// A vector that the map sends to zero has the image 0.
pub proof fn lemma_kills_qval0(fx: Seq<u16>, k: int, v: u16)
    requires
        0 <= k <= 16,
        kills(fx, k, v),
    ensures
        qval(fx, k, v) == 0u16,
{
    let q = qval(fx, k, v);
    assert forall|l: int| 0 <= l < 16 implies #[trigger] bit(q, l) == bit(0u16, l) by {
        lemma_qval_bit(fx, k, v, l);
        let tl = l as u16;
        assert((0u16 >> tl) & 1u16 == 0u16) by (bit_vector);
    }
    lemma_u16_ext(q, 0u16);
}

// ---------------------------------------------------------------- back from the quotient

/// Every functional that kills s is, on its nine low bits, a combination of the functionals fx[0..k).
pub open spec fn spans_ann(s: Seq<u16>, fx: Seq<u16>, k: int) -> bool {
    forall|xx: u16| #[trigger] kills_all(s, xx) ==> exists|m: u16| (xx & 511u16) == #[trigger] comb(fx, m, k)
}

/// **The quotient of a decomposition, back.**  tq is the quotient of ts by the functionals fx[0..k), which span
/// everything that kills s.  A decomposition of tq whose first factors are the images of a is, with the first
/// factors a, a decomposition of ts modulo s.
pub proof fn lemma_unquotient(ts: Seq<u16>, s: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int, fx: Seq<u16>, k: int, tq: Seq<u16>)
    requires
        ts.len() == 108,
        0 <= r <= a.len(),
        0 <= k <= 9,
        fx.len() == 9,
        is_quot(ts, fx, k, tq),
        is_decomp32(tq, qseq(fx, k, a), b, c, r),
        spans_ann(s, fx, k),
    ensures
        decomp_mod(ts, s, a, b, c, r),
{
    let qa = qseq(fx, k, a);
    assert forall|xx: u16, y: int| kills_all(s, xx) && 0 <= y < 12 implies #[trigger] tx(ts, xx, y) == tsum(fterm(a, b, c, xx, y), 0, r) by {
        let m = choose|m: u16| (xx & 511u16) == #[trigger] comb(fx, m, k);
        let x9 = xx & 511u16;
        // T(X) reads the nine low bits of X
        lemma_comb_low9(tcol(ts, y), xx, 9);
        assert(tx(ts, xx, y) == tx(ts, x9, y));
        // the slice of the quotient for the functional m is T(comb(fx, m))
        let q = tcol(tq, y);
        assert forall|i: int| 0 <= i < 9 implies #[trigger] q[i] == qrow(ts, fx, k, i, y) by {
            assert(q[i] == trow(tq, i, y));
        }
        assert forall|i: int| 0 <= i < k implies #[trigger] q[i] == tx(ts, fx[i], y) by {
            assert(q[i] == qrow(ts, fx, k, i, y));
        }
        lemma_tx_comb(ts, fx, q, m, y, k);
        assert forall|j: int| k <= j < 9 implies #[trigger] q[j] == 0u16 by {
            assert(q[j] == qrow(ts, fx, k, j, y));
        }
        lemma_comb_tail_zero(q, m, k, 9);
        assert(tx(tq, m, y) == tx(ts, x9, y));
        // the decomposition of the quotient, contracted with m
        lemma_contract32(tq, qa, b, c, r, m, y);
        let f = xterm(qa, b, c, m, y, 9);
        let g = fterm(a, b, c, xx, y);
        assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == g(t) by {
            let v = a[t];
            assert(qa[t] == qval(fx, k, v));
            let qk = qval(fx, k, v);
            let q9 = qval(fx, 9, v);
            lemma_adjoint(fx, v, m, k);
            assert(dotn(v, x9, 9) == dotn(q9, m, k));
            assert forall|i: int| 0 <= i < k implies #[trigger] bit(q9, i) == bit(qk, i) by {
                lemma_qval_bit(fx, 9, v, i);
                lemma_qval_bit(fx, k, v, i);
            }
            lemma_dotn_agree(q9, qk, m, m, k);
            assert forall|j: int| k <= j < 9 implies !#[trigger] bit(qk, j) by {
                lemma_qval_bit(fx, k, v, j);
            }
            lemma_dotn_tail(qk, m, k, 9);
            lemma_dot_low9(v, xx);
            assert(dotn(qk, m, 9) == dot(v, xx));
        }
        lemma_tsum_agree(f, g, 0, r);
    }
}

/// **The premise of the rule for equal first factors, from the bound of the subspace.**  When every value q in
/// [1, n) of the map is the image of a nonzero vector lift[q], the subspace with the nonzero elements s is sent to
/// zero, and s has the bound l, no instance with fewer than l first factors in [1, n) has a completion on the
/// quotient target.
pub proof fn lemma_short_free(ts: Seq<u16>, s: Seq<u16>, fx: Seq<u16>, k: int, tq: Seq<u16>, lift: Seq<u16>, l: int)
    requires
        ts.len() == 108,
        0 <= k <= 9,
        fx.len() == 9,
        is_quot(ts, fx, k, tq),
        spans_ann(s, fx, k),
        forall|j: int| 0 <= j < s.len() ==> kills(fx, k, #[trigger] s[j]),
        forall|q: int| 1 <= q < lift.len() ==> 1 <= #[trigger] lift[q] < 512 && qval(fx, k, lift[q]) as int == q,
        lb_ok(ts, s, l),
    ensures
        short_free(tq, lift.len() as int, l),
{
    assert forall|inst: Seq<u16>|
        inst.len() < l && (forall|t: int| 0 <= t < inst.len() ==> 1 <= #[trigger] inst[t] < lift.len()) implies !#[trigger] has_completion(
            tq,
            inst,
        ) by {
        if has_completion(tq, inst) {
            let (b, c) = choose|b: Seq<u16>, c: Seq<u16>| completion_of(tq, inst, b, c);
            let r = inst.len() as int;
            let a = Seq::new(inst.len(), |t: int| lift[inst[t] as int]);
            assert(qseq(fx, k, a) =~= inst) by {
                assert forall|t: int| 0 <= t < r implies #[trigger] qseq(fx, k, a)[t] == inst[t] by {
                    assert(1 <= inst[t] < lift.len());
                    assert(a[t] == lift[inst[t] as int]);
                    assert(qval(fx, k, lift[inst[t] as int]) as int == inst[t] as int);
                }
            }
            lemma_unquotient(ts, s, a, b, c, r, fx, k, tq);
            assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] a[t] < 512 && !s.contains(a[t]) by {
                assert(1 <= inst[t] < lift.len());
                assert(a[t] == lift[inst[t] as int]);
                if s.contains(a[t]) {
                    let j = choose|j: int| 0 <= j < s.len() && s[j] == a[t];
                    assert(kills(fx, k, s[j]));
                    lemma_kills_qval0(fx, k, a[t]);
                    assert(qval(fx, k, a[t]) as int == inst[t] as int);
                }
            }
            assert(avoid(s, a, r));
            assert(nz_pairs(b, c, r));
            assert(decomp_mod(ts, s, a, b, c, r) && avoid(s, a, r) && nz_pairs(b, c, r));
        }
    }
}

// ---------------------------------------------------------------- the map, checked

/// The map modulo the span E of e: its functionals fx[0..k), the nonzero elements of E, and a preimage of every
/// value.
pub struct QMap {
    pub fx: Vec<u16>,
    pub k: usize,
    pub lift: Vec<u16>,
    pub elist: Vec<u16>,
}

impl QMap {
    pub open spec fn ok(&self, e: Seq<u16>) -> bool {
        &&& 1 <= self.k <= 9
        &&& self.fx.len() == 9
        &&& span_list(e, self.elist@)
        &&& forall|j: int| 0 <= j < self.elist.len() ==> kills(self.fx@, self.k as int, #[trigger] self.elist[j])
        &&& spans_ann(self.elist@, self.fx@, self.k as int)
        &&& 2 <= self.lift.len() <= 512
        &&& forall|q: int|
            1 <= q < self.lift.len() ==> 1 <= #[trigger] self.lift[q] < 512 && qval(self.fx@, self.k as int, self.lift[q]) as int
                == q
    }

    /// The map of quo.rs with the checks that the proofs need.  None when a check fails (a vector of e that is not
    /// a 9-bit vector, more than nine vectors, a span that is everything).
    #[verifier::loop_isolation(false)]
    pub fn new(e: &Vec<u16>) -> (res: Option<QMap>)
        ensures
            res matches Some(qm) ==> qm.ok(e@),
    {
        let elist = match span_exec(e) {
            Some(l) => l,
            None => {
                return None;
            },
        };
        let (fx, k) = quot_functionals(e);
        if k == 0 || k > 9 {
            return None;
        }
        // E is sent to zero
        let mut j: usize = 0;
        while j < elist.len()
            invariant
                j <= elist.len(),
                forall|j2: int| 0 <= j2 < j ==> kills(fx@, k as int, #[trigger] elist[j2]),
            decreases elist.len() - j,
        {
            if !kills_exec(&fx, k, elist[j]) {
                return None;
            }
            j = j + 1;
        }
        // every functional that kills E is a combination of the functionals
        let mut xx: u16 = 0;
        while xx < 512
            invariant
                xx <= 512,
                forall|x2: u16| x2 < xx && #[trigger] kills_all(elist@, x2) ==> exists|m: u16| x2 == #[trigger] comb(fx@, m, k as int),
            decreases 512 - xx,
        {
            let mut kill = true;
            let mut j2: usize = 0;
            while j2 < elist.len() && kill
                invariant
                    j2 <= elist.len(),
                    kill ==> forall|j3: int| 0 <= j3 < j2 ==> !dot(#[trigger] elist[j3], xx),
                    !kill ==> !kills_all(elist@, xx),
                decreases elist.len() - j2,
            {
                if dot_exec(elist[j2], xx) {
                    kill = false;
                    proof {
                        assert(dot(elist@[j2 as int], xx));
                    }
                }
                j2 = j2 + 1;
            }
            if kill {
                let mut found = false;
                let mut m: u16 = 0;
                while m < 512 && !found
                    invariant
                        m <= 512,
                        found ==> exists|m2: u16| xx == #[trigger] comb(fx@, m2, k as int),
                    decreases 512 - m,
                {
                    if comb_n_exec(&fx, m, k) == xx {
                        found = true;
                    }
                    m = m + 1;
                }
                if !found {
                    return None;
                }
            }
            xx = xx + 1;
        }
        proof {
            assert forall|x2: u16| #[trigger] kills_all(elist@, x2) implies exists|m: u16| (x2 & 511u16) == #[trigger] comb(fx@, m, k as int) by {
                let x9 = x2 & 511u16;
                assert(x9 < 512) by (bit_vector)
                    requires
                        x9 == x2 & 511u16,
                ;
                assert forall|j3: int| 0 <= j3 < elist.len() implies !dot(#[trigger] elist@[j3], x9) by {
                    lemma_dot_low9(elist@[j3], x2);
                }
                assert(kills_all(elist@, x9));
            }
        }
        // a preimage of every value
        let n: usize = 1usize << k;
        proof {
            assert(1usize << k >= 2 && 1usize << k <= 512) by (bit_vector)
                requires
                    1 <= k <= 9,
            ;
        }
        let mut lift: Vec<u16> = Vec::new();
        let mut q: usize = 0;
        while q < n
            invariant
                q <= n,
                lift.len() == q,
            decreases n - q,
        {
            lift.push(0xFFFFu16);
            q = q + 1;
        }
        let mut v: u16 = 1;
        while v < 512
            invariant
                lift.len() == n,
            decreases 512 - v,
        {
            let qv = qval_exec(&fx, k, v) as usize;
            if qv < n && lift[qv] == 0xFFFF {
                lift.set(qv, v);
            }
            v = v + 1;
        }
        let mut q2: usize = 1;
        while q2 < n
            invariant
                1 <= q2 <= n,
                lift.len() == n,
                n <= 512,
                forall|q3: int|
                    1 <= q3 < q2 ==> 1 <= #[trigger] lift[q3] < 512 && qval(fx@, k as int, lift[q3]) as int == q3,
            decreases n - q2,
        {
            let w = lift[q2];
            if w == 0 || w >= 512 {
                return None;
            }
            if qval_exec(&fx, k, w) as usize != q2 {
                return None;
            }
            q2 = q2 + 1;
        }
        Some(QMap { fx, k, lift, elist })
    }
}

} // verus!
