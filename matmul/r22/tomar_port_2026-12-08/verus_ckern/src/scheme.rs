//! The schemes that the verified search finds (ipenum_v --schemes-out).
//!
//! The kernel finds a scheme at a leaf when the instance of the leaf has a completion on the quotient target: the found
//! side of `solve_noroot` (kload.rs).  The leaf keeps the kernel's second and third factors (`IpLeaf::found_set`,
//! `found_b` and `found_c`, ip_leaf.rs).  The driver writes the scheme with the vectors of the labels as its first
//! factors.  Before it writes a scheme, `check_scheme` checks the written terms at run time, with a proof in Verus: on
//! the target <3,3,3>, the r terms are a decomposition modulo the subspace E (`decomp_mod` of quot.rs), their first
//! factors are nonzero 9-bit vectors outside E (`avoid`), and their other factors are nonzero 9-bit vectors
//! (`nz_pairs`).  So E has no bound r + 1: `lb_ok(ts, elist, r + 1)` fails, that is Tomar's R(E) <= r.  A raise
//! (raise.rs) proves the other side, R(E) >= l; for <2,2,3>, the quotient of <3,3,3> by the span of the five matrix
//! units outside the upper left 2x2 block, both sides give 11.
//!
//! The check reads only the terms: it does not trust the kernel, the leaf or the driver.  It tries the 512
//! functionals X of nine bits.  For each X that kills E and each row y it compares T(X) with the sum of the terms
//! with dot(a_t, X) = 1 (`fsum_exec`).  Only the nine low bits of X count (`lemma_dot_low9`), so this covers every
//! u16.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::quot::*;
use crate::raise::*;
use crate::search::dot_exec;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, tx, tcol};
#[cfg(verus_keep_ghost)]
use crate::top::is_mm3;

verus! {

// ---------------------------------------------------------------- the nine low bits

/// dotn over n reads only the bits below n of the functional.
pub proof fn lemma_dotn_low_bits(v: u16, k1: u16, k2: u16, n: int)
    requires
        forall|l: int| 0 <= l < n ==> #[trigger] bit(k1, l) == bit(k2, l),
    ensures
        dotn(v, k1, n) == dotn(v, k2, n),
    decreases n,
{
    if n > 0 {
        lemma_dotn_low_bits(v, k1, k2, n - 1);
        assert(bit(k1, n - 1) == bit(k2, n - 1));
    }
}

/// dot reads only the nine low bits of the functional.
pub proof fn lemma_dot_low9(v: u16, xx: u16)
    ensures
        dot(v, xx) == dot(v, xx & 511u16),
{
    assert forall|l: int| 0 <= l < 9 implies #[trigger] bit(xx, l) == bit(xx & 511u16, l) by {
        let tl = l as u16;
        assert(tl < 9 ==> (((xx & 511u16) >> tl) & 1u16) == ((xx >> tl) & 1u16)) by (bit_vector);
    }
    lemma_dotn_low_bits(v, xx, xx & 511u16, 9);
}

// ---------------------------------------------------------------- the check at run time

/// The sum of the terms with dot(a_t, X) = 1 at row y, computed: row y of the sum of the terms applied to X.
pub fn fsum_exec(a: &Vec<u16>, b: &Vec<u16>, c: &Vec<u16>, xx: u16, y: usize) -> (s: u16)
    requires
        b.len() == a.len(),
        c.len() == a.len(),
        y < 9,
    ensures
        s == tsum(fterm(a@, b@, c@, xx, y as int), 0, a.len() as int),
{
    let mut acc: u16 = 0;
    for t in 0..a.len()
        invariant
            b.len() == a.len(),
            c.len() == a.len(),
            y < 9,
            acc == tsum(fterm(a@, b@, c@, xx, y as int), 0, t as int),
    {
        let ghost a0 = acc;
        if dot_exec(a[t], xx) && (b[t] >> (y as u16)) & 1 == 1 {
            acc = acc ^ c[t];
        } else {
            proof {
                assert(a0 ^ 0u16 == a0) by (bit_vector);
            }
        }
    }
    acc
}

/// X kills every vector of s, computed.
pub fn kills_exec(s: &Vec<u16>, xx: u16) -> (r: bool)
    ensures
        r == kills_all(s@, xx),
{
    for j in 0..s.len()
        invariant
            forall|j2: int| 0 <= j2 < j ==> !dot(#[trigger] s@[j2], xx),
    {
        if dot_exec(s[j], xx) {
            assert(dot(s@[j as int], xx));
            return false;
        }
    }
    true
}

/// **The check of a found scheme.**  Some(elist), the nonzero elements of the span of e, when on the target <3,3,3>
/// the r = a.len() terms (a, b, c) are a decomposition modulo E (`decomp_mod`), the first factors are nonzero 9-bit
/// vectors outside E (`avoid`) and the second and third factors are nonzero 9-bit vectors (`nz_pairs`).  Then E has
/// no bound r + 1 (`lb_ok` fails): Tomar's R(E) <= r.
#[verifier::loop_isolation(false)]
pub fn check_scheme(e: &Vec<u16>, a: &Vec<u16>, b: &Vec<u16>, c: &Vec<u16>) -> (res: Option<Vec<u16>>)
    ensures
        res matches Some(elist) ==> {
            &&& span_list(e@, elist@)
            &&& b.len() == a.len()
            &&& c.len() == a.len()
            &&& avoid(elist@, a@, a.len() as int)
            &&& nz_pairs(b@, c@, a.len() as int)
            &&& forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> decomp_mod(ts, elist@, a@, b@, c@, a.len() as int)
            &&& forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> !lb_ok(ts, elist@, a.len() + 1)
        },
{
    let r = a.len();
    if b.len() != r || c.len() != r {
        return None;
    }
    let elist = match span_exec(e) {
        Some(l) => l,
        None => {
            return None;
        },
    };
    // the factors
    for t in 0..r
        invariant
            r == a.len(),
            b.len() == r,
            c.len() == r,
            forall|t2: int| 0 <= t2 < t ==> 1 <= #[trigger] a@[t2] < 512 && !elist@.contains(a@[t2]),
            forall|t2: int| 0 <= t2 < t ==> 1 <= #[trigger] b@[t2] < 512 && 1 <= c@[t2] < 512,
    {
        if a[t] == 0 || a[t] >= 512 || has_elem(&elist, a[t]) || b[t] == 0 || b[t] >= 512 || c[t] == 0 || c[t] >= 512 {
            return None;
        }
    }
    let ghost rr = r as int;
    assert(avoid(elist@, a@, rr));
    assert(nz_pairs(b@, c@, rr));
    // the decomposition modulo E, on the 512 functionals of nine bits
    let ts = mm3_rows();
    let mut xx: u16 = 0;
    while xx < 512
        invariant
            ts.len() == 81,
            is_mm3(ts@),
            r == a.len(),
            b.len() == r,
            c.len() == r,
            xx <= 512,
            forall|x2: u16, y: int|
                x2 < xx && kills_all(elist@, x2) && 0 <= y < 9 ==> #[trigger] tx(ts@, x2, y) == tsum(
                    fterm(a@, b@, c@, x2, y),
                    0,
                    rr,
                ),
        decreases 512 - xx,
    {
        if kills_exec(&elist, xx) {
            for y in 0..9usize
                invariant
                    ts.len() == 81,
                    r == a.len(),
                    b.len() == r,
                    c.len() == r,
                    forall|y2: int|
                        0 <= y2 < y ==> #[trigger] tx(ts@, xx, y2) == tsum(fterm(a@, b@, c@, xx, y2), 0, rr),
            {
                if tx_exec(&ts, xx, y) != fsum_exec(a, b, c, xx, y) {
                    return None;
                }
            }
        }
        assert forall|x2: u16, y: int| x2 < xx + 1 && kills_all(elist@, x2) && 0 <= y < 9 implies #[trigger] tx(
            ts@,
            x2,
            y,
        ) == tsum(fterm(a@, b@, c@, x2, y), 0, rr) by {
            if x2 == xx {
                assert(kills_all(elist@, xx));
            }
        }
        xx = xx + 1;
    }
    proof {
        // every functional of 16 bits: only its nine low bits count
        assert forall|x2: u16, y: int| kills_all(elist@, x2) && 0 <= y < 9 implies #[trigger] tx(ts@, x2, y) == tsum(
            fterm(a@, b@, c@, x2, y),
            0,
            rr,
        ) by {
            let lo = x2 & 511u16;
            assert((x2 & 511u16) < 512u16) by (bit_vector);
            assert forall|j: int| 0 <= j < elist@.len() implies !dot(#[trigger] elist@[j], lo) by {
                lemma_dot_low9(elist@[j], x2);
            }
            assert(kills_all(elist@, lo));
            assert(tx(ts@, lo, y) == tsum(fterm(a@, b@, c@, lo, y), 0, rr));
            lemma_comb_low9(tcol(ts@, y), x2, 9);
            assert(tx(ts@, x2, y) == tx(ts@, lo, y));
            assert forall|t: int| 0 <= t < rr implies #[trigger] fterm(a@, b@, c@, x2, y)(t) == fterm(
                a@,
                b@,
                c@,
                lo,
                y,
            )(t) by {
                lemma_dot_low9(a@[t], x2);
            }
            lemma_tsum_agree(fterm(a@, b@, c@, x2, y), fterm(a@, b@, c@, lo, y), 0, rr);
        }
        assert(decomp_mod(ts@, elist@, a@, b@, c@, rr));
        assert forall|ts2: Seq<u16>| #[trigger] is_mm3(ts2) implies decomp_mod(ts2, elist@, a@, b@, c@, rr) by {
            lemma_mm3_unique(ts@, ts2);
        }
        assert forall|ts2: Seq<u16>| #[trigger] is_mm3(ts2) implies !lb_ok(ts2, elist@, rr + 1) by {
            lemma_mm3_unique(ts@, ts2);
            if lb_ok(ts2, elist@, rr + 1) {
                assert(decomp_mod(ts2, elist@, a@, b@, c@, rr));
                assert(avoid(elist@, a@, rr) && nz_pairs(b@, c@, rr));
                assert(rr >= rr + 1);
            }
        }
    }
    Some(elist)
}

} // verus!
