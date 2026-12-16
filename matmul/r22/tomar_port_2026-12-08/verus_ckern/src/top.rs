//! The theorem of the route (2026-12-12): the 3x3 matrix multiplication tensor <3,3,3> over F2 has no decomposition
//! with 22 terms or fewer, proved from two named premises.  The premises hold what this crate does not yet prove.
//!
//! - `reduction` (open): every decomposition of <3,3,3> with at most 22 terms, none with a zero factor, gives a
//!   completion of an instance of one of the five parts of the route.  It holds the mathematics of Tomar's paper and
//!   the completeness of the enumerations of the route's programs.  Since 2026-12-15, reduce.rs proves the rank
//!   bound from smaller premises in its place (`theorem_reduction`; stages R1 to R4 of PLAN_reduction.md): the
//!   table of Rudich and Rousseau, the types that Tomar's Corollary 4.6 excludes, the completeness of the search
//!   for the admissible sets, and premise 2 for the sets that the search lists.
//! - `refuted`, one for each part (open for the programs, proved for each instance): no instance of the part has a
//!   completion.  `Kern::solve` proves it for each instance it refutes, and `refute_all` for a list of instances.
//!   That the programs gave every instance of a part to the kernel is not proved.  For parts 2 to 4, whose instances
//!   are those of the solutions of IPs, the verified ipenum proves it for each IP at run time (stage 7 of
//!   PLAN_ipenum.md, ip_orbit.rs): `ip_theorem_run` returns true only when no solution over the labels of the IP has
//!   an instance with a completion, and `lemma_ip_refuted` turns that into `refuted` for the IP's instances.  The
//!   entry point `ip_prove` (ip_entry.rs) does every step for an IP in one call with no precondition, on one thread
//!   or on threads (ip_threads.rs).
//!
//! Proved here: the theorem from the premises (`theorem_rank_ge_23`); a decomposition with a zero factor gives one
//! with fewer terms and no zero factor (`lemma_drop_zero_terms`); `check_mm3` tests at run time that the entries of a
//! target are those of <3,3,3>, and then the target's rows are those of the theorem (`lemma_target_mm3`);
//! `refute_all`.

use vstd::prelude::*;
use crate::kern::*;
use crate::target::Target;
#[cfg(verus_keep_ghost)]
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::trow;
#[cfg(verus_keep_ghost)]
use crate::linalg::bit;
#[cfg(verus_keep_ghost)]
use crate::target::rows_of;

verus! {

// ---------------------------------------------------------------- the statement

/// Row y of slice x of <3,3,3>, as ckern builds it: slice x = 3 i + j, row y = 3 j + k, bit z = 3 k + i, for
/// i, j, k < 3.  The row is nonzero when x and y share j, and then it holds the one bit 3 k + i.
pub open spec fn mm3_row(x: int, y: int) -> u16 {
    if x % 3 == y / 3 {
        unit16(3 * (y % 3) + x / 3)
    } else {
        0u16
    }
}

/// ts is <3,3,3> over F2, in the kernel's rows (row 9 x + y holds the bits z).
pub open spec fn is_mm3(ts: Seq<u16>) -> bool {
    &&& ts.len() == 81
    &&& forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 9 ==> #[trigger] trow(ts, x, y) == mm3_row(x, y)
}

/// (a, b, c) is a decomposition of ts into r terms a_t (x) b_t (x) c_t; each factor is a 9-bit vector, a 3x3 matrix
/// over F2.  Zero factors are allowed.
pub open spec fn decomp_of(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    &&& 0 <= r
    &&& a.len() == r
    &&& b.len() == r
    &&& c.len() == r
    &&& forall|t: int| 0 <= t < r ==> #[trigger] a[t] < 512 && b[t] < 512 && c[t] < 512
    &&& is_decomp32(ts, a, b, c, r)
}

/// ts has a decomposition into r terms.
pub open spec fn rank_le(ts: Seq<u16>, r: int) -> bool {
    exists|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| #[trigger] decomp_of(ts, a, b, c, r)
}

/// **The theorem**: <3,3,3> over F2 has no decomposition into 22 terms or fewer, so its rank is at least 23.
pub open spec fn rank_ge_23() -> bool {
    forall|ts: Seq<u16>, r: int| is_mm3(ts) && 0 <= r <= 22 ==> !#[trigger] rank_le(ts, r)
}

/// No factor of the r terms is zero.
pub open spec fn nonzero_terms(a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    forall|t: int| 0 <= t < r ==> #[trigger] a[t] != 0 && b[t] != 0 && c[t] != 0
}

/// b and c complete the first factors a of an instance with target ts: nonzero 9-bit vectors with (a, b, c) a
/// decomposition of ts.
pub open spec fn completion_of(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>) -> bool {
    &&& b.len() == a.len()
    &&& c.len() == a.len()
    &&& forall|t: int| 0 <= t < a.len() ==> 1 <= #[trigger] b[t] < 512 && 1 <= c[t] < 512
    &&& is_decomp32(ts, a, b, c, a.len() as int)
}

/// The instance (ts, a) has a completion.  `Kern::solve` proves that it has none when it returns 0, 1 or 2.
pub open spec fn has_completion(ts: Seq<u16>, a: Seq<u16>) -> bool {
    exists|b: Seq<u16>, c: Seq<u16>| #[trigger] completion_of(ts, a, b, c)
}

// ---------------------------------------------------------------- the premises

/// The parts of the route, numbered as in README.md of the repository ("What is here").  parts(p) is the set of
/// instances (target, first factors) that the programs of part p give to the completion search:
/// 0: case II without the line cap (admis; 470,028,396 final sets on the target <3,3,3>);
/// 1: cases I and I' (admis; 3,580 and 146,319 admissible sets);
/// 2: the point, Tomar's Theorem 3.1 (point/ipenum; 7,409,768 coset profiles);
/// 3: the class raises of 21 large classes (classes/ipenum; 6,180,960,325 leaves);
/// 4: the class raises of 66 small classes (decode_lean_ip.py and ipenum; 16,528,928 leaves).
pub open spec fn nparts() -> int {
    5
}

/// **Premise 1, the reduction** (open): every decomposition of <3,3,3> into at most 22 terms with no zero factor
/// gives a completion of an instance of some part.  This premise holds the mathematics of Tomar's paper: the classes
/// of Rudich and Rousseau's table with their lower bounds, the capacities those bounds give, and the cases I, I' and
/// II.  His Lean development checks it for his route, with the line cap and the L479 tier
/// (R22B.FinalRun.rankGe23_of); this route searches case II without the line cap and uses no L479 tier.  Its search
/// of case II does use the types of his Corollary 4.6 (admis --typecut): it drops a set with 14 or more matrices of
/// rank one whose numbers of matrices of rank two and three have an excluded type.  This route does not prove that
/// corollary again; reduce.rs names it as the premise `types_ok`.  The premise also holds the completeness of the
/// enumerations of admis, the two ipenum programs and decode_lean_ip.py.
pub open spec fn reduction(parts: spec_fn(int) -> Set<(Seq<u16>, Seq<u16>)>) -> bool {
    forall|ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int|
        is_mm3(ts) && 0 <= r <= 22 && #[trigger] decomp_of(ts, a, b, c, r) && nonzero_terms(a, b, c, r) ==> exists|
            p: int,
            i: (Seq<u16>, Seq<u16>),
        | 0 <= p < nparts() && #[trigger] parts(p).contains(i) && has_completion(i.0, i.1)
}

/// **Premise 2, for one part** (open for the programs; proved for each instance that the kernel refutes, and for
/// the instances of an IP of parts 2 to 4 by ip_orbit.rs at run time): no instance of the part has a completion.
pub open spec fn refuted(insts: Set<(Seq<u16>, Seq<u16>)>) -> bool {
    forall|i: (Seq<u16>, Seq<u16>)| #[trigger] insts.contains(i) ==> !has_completion(i.0, i.1)
}

// ---------------------------------------------------------------- the proof

/// **The theorem from the premises.**
pub proof fn theorem_rank_ge_23(parts: spec_fn(int) -> Set<(Seq<u16>, Seq<u16>)>)
    requires
        reduction(parts),
        forall|p: int| 0 <= p < nparts() ==> #[trigger] refuted(parts(p)),
    ensures
        rank_ge_23(),
{
    assert forall|ts: Seq<u16>, r: int| is_mm3(ts) && 0 <= r <= 22 implies !#[trigger] rank_le(ts, r) by {
        if rank_le(ts, r) {
            let (a, b, c) = choose|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| decomp_of(ts, a, b, c, r);
            let out = lemma_drop_zero_terms(ts, a, b, c, r);
            let a2 = out.0;
            let b2 = out.1;
            let c2 = out.2;
            let r2 = out.3;
            assert(decomp_of(ts, a2, b2, c2, r2));
            assert(nonzero_terms(a2, b2, c2, r2));
            let (p, i) = choose|p: int, i: (Seq<u16>, Seq<u16>)|
                0 <= p < nparts() && #[trigger] parts(p).contains(i) && has_completion(i.0, i.1);
            assert(refuted(parts(p)));
        }
    }
}

/// Removing a term that adds zero keeps the sum; the terms after t move down by one.
pub proof fn lemma_tsum_remove(f: spec_fn(int) -> u16, g: spec_fn(int) -> u16, t: int, r: int)
    requires
        0 <= t < r,
        f(t) == 0u16,
        forall|s: int| 0 <= s < r - 1 ==> #[trigger] g(s) == (if s < t {
            f(s)
        } else {
            f(s + 1)
        }),
    ensures
        tsum(f, 0, r) == tsum(g, 0, r - 1),
    decreases r,
{
    if t == r - 1 {
        assert forall|s: int| 0 <= s < r - 1 implies #[trigger] f(s) == g(s) by {
        }
        lemma_tsum_agree(f, g, 0, r - 1);
        let p = tsum(f, 0, r - 1);
        assert(p ^ 0u16 == p) by (bit_vector);
    } else {
        lemma_tsum_remove(f, g, t, r - 1);
        assert(g(r - 2) == f(r - 1));
    }
}

/// A decomposition with a zero factor gives one with fewer terms and no zero factor: a term with a zero factor is
/// the zero tensor.
pub proof fn lemma_drop_zero_terms(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> (out: (
    Seq<u16>,
    Seq<u16>,
    Seq<u16>,
    int,
))
    requires
        decomp_of(ts, a, b, c, r),
    ensures
        0 <= out.3 <= r,
        decomp_of(ts, out.0, out.1, out.2, out.3),
        nonzero_terms(out.0, out.1, out.2, out.3),
    decreases r,
{
    if exists|t: int| 0 <= t < r && (a[t] == 0 || b[t] == 0 || c[t] == 0) {
        let t = choose|t: int| 0 <= t < r && (a[t] == 0 || b[t] == 0 || c[t] == 0);
        let a2 = a.remove(t);
        let b2 = b.remove(t);
        let c2 = c.remove(t);
        assert forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 9 implies #[trigger] trow(ts, x, y) == tsum(
            sterm(a2, b2, c2, x, y),
            0,
            r - 1,
        ) by {
            let f = sterm(a, b, c, x, y);
            let g = sterm(a2, b2, c2, x, y);
            let xu = x as u16;
            let yu = y as u16;
            assert((0u16 >> xu) & 1u16 != 1u16) by (bit_vector);
            assert((0u16 >> yu) & 1u16 != 1u16) by (bit_vector);
            assert(f(t) == 0u16);
            assert forall|s: int| 0 <= s < r - 1 implies #[trigger] g(s) == (if s < t {
                f(s)
            } else {
                f(s + 1)
            }) by {
            }
            lemma_tsum_remove(f, g, t, r);
        }
        assert(decomp_of(ts, a2, b2, c2, r - 1));
        lemma_drop_zero_terms(ts, a2, b2, c2, r - 1)
    } else {
        (a, b, c, r)
    }
}

// ---------------------------------------------------------------- the target <3,3,3> at run time

/// Bit z of the unit vector of i.
pub proof fn lemma_bit_unit(i: int, z: int)
    requires
        0 <= i < 16,
        0 <= z < 16,
    ensures
        bit(unit16(i), z) == (i == z),
{
    let iu = i as u16;
    let zu = z as u16;
    assert(iu < 16 && zu < 16 ==> ((((1u16 << iu) >> zu) & 1u16 == 1u16) <==> iu == zu)) by (bit_vector);
}

/// Two 9-bit values with the same bits are equal.
pub proof fn lemma_eq_bits9(p: u16, q: u16)
    requires
        p < 512,
        q < 512,
        forall|z: int| 0 <= z < 9 ==> #[trigger] bit(p, z) == bit(q, z),
    ensures
        p == q,
{
    assert(bit(p, 0) == bit(q, 0));
    assert(bit(p, 1) == bit(q, 1));
    assert(bit(p, 2) == bit(q, 2));
    assert(bit(p, 3) == bit(q, 3));
    assert(bit(p, 4) == bit(q, 4));
    assert(bit(p, 5) == bit(q, 5));
    assert(bit(p, 6) == bit(q, 6));
    assert(bit(p, 7) == bit(q, 7));
    assert(bit(p, 8) == bit(q, 8));
    assert(p < 512 && q < 512 && ((p >> 0u16) & 1u16 == 1u16) == ((q >> 0u16) & 1u16 == 1u16) && ((p >> 1u16) & 1u16
        == 1u16) == ((q >> 1u16) & 1u16 == 1u16) && ((p >> 2u16) & 1u16 == 1u16) == ((q >> 2u16) & 1u16 == 1u16) && ((p
        >> 3u16) & 1u16 == 1u16) == ((q >> 3u16) & 1u16 == 1u16) && ((p >> 4u16) & 1u16 == 1u16) == ((q >> 4u16) & 1u16
        == 1u16) && ((p >> 5u16) & 1u16 == 1u16) == ((q >> 5u16) & 1u16 == 1u16) && ((p >> 6u16) & 1u16 == 1u16) == ((q
        >> 6u16) & 1u16 == 1u16) && ((p >> 7u16) & 1u16 == 1u16) == ((q >> 7u16) & 1u16 == 1u16) && ((p >> 8u16) & 1u16
        == 1u16) == ((q >> 8u16) & 1u16 == 1u16) ==> p == q) by (bit_vector);
}

/// Entry (x, y, z) of tt (ckern's 729 entries, entry 81 x + 9 y + z) is that of <3,3,3>.
pub open spec fn tt_mm3_at(tt: Seq<u8>, x: int, y: int, z: int) -> bool {
    &&& tt[81 * x + 9 * y + z] <= 1u8
    &&& (tt[81 * x + 9 * y + z] == 1u8) == bit(mm3_row(x, y), z)
}

/// Tests at run time that tt holds 0 and 1 only and is <3,3,3>, entry by entry.
#[verifier::loop_isolation(false)]
pub fn check_mm3(tt: &Vec<u8>) -> (ok: bool)
    requires
        tt.len() == 729,
    ensures
        ok ==> forall|i: int| 0 <= i < 729 ==> #[trigger] tt[i] <= 1,
        ok ==> forall|x: int, y: int, z: int| 0 <= x < 9 && 0 <= y < 9 && 0 <= z < 9 ==> #[trigger] tt_mm3_at(tt@, x, y, z),
{
    let mut i: usize = 0;
    while i < 729
        invariant
            i <= 729,
            forall|j: int| 0 <= j < i ==> #[trigger] tt[j] <= 1,
        decreases 729 - i,
    {
        if tt[i] > 1 {
            return false;
        }
        i = i + 1;
    }
    let mut x: usize = 0;
    while x < 9
        invariant
            x <= 9,
            forall|x2: int, y2: int, z2: int| 0 <= x2 < x && 0 <= y2 < 9 && 0 <= z2 < 9 ==> #[trigger] tt_mm3_at(
                tt@,
                x2,
                y2,
                z2,
            ),
        decreases 9 - x,
    {
        let mut y: usize = 0;
        while y < 9
            invariant
                x < 9,
                y <= 9,
                forall|x2: int, y2: int, z2: int| 0 <= x2 < x && 0 <= y2 < 9 && 0 <= z2 < 9 ==> #[trigger] tt_mm3_at(
                    tt@,
                    x2,
                    y2,
                    z2,
                ),
                forall|y2: int, z2: int| 0 <= y2 < y && 0 <= z2 < 9 ==> #[trigger] tt_mm3_at(tt@, x as int, y2, z2),
            decreases 9 - y,
        {
            let mut z: usize = 0;
            while z < 9
                invariant
                    x < 9,
                    y < 9,
                    z <= 9,
                    forall|z2: int| 0 <= z2 < z ==> #[trigger] tt_mm3_at(tt@, x as int, y as int, z2),
                decreases 9 - z,
            {
                let on = x % 3 == y / 3 && z == 3 * (y % 3) + x / 3;
                let e = tt[81 * x + 9 * y + z];
                proof {
                    if x % 3 == y / 3 {
                        lemma_bit_unit(3 * (y % 3) + x / 3, z as int);
                    } else {
                        let zu = z as u16;
                        assert((0u16 >> zu) & 1u16 != 1u16) by (bit_vector);
                    }
                }
                if (e == 1) != on {
                    return false;
                }
                z = z + 1;
            }
            proof {
                assert forall|y2: int, z2: int| 0 <= y2 < y + 1 && 0 <= z2 < 9 implies #[trigger] tt_mm3_at(
                    tt@,
                    x as int,
                    y2,
                    z2,
                ) by {
                    if y2 < y {
                    }
                }
            }
            y = y + 1;
        }
        proof {
            assert forall|x2: int, y2: int, z2: int| 0 <= x2 < x + 1 && 0 <= y2 < 9 && 0 <= z2 < 9 implies #[trigger] tt_mm3_at(
                tt@,
                x2,
                y2,
                z2,
            ) by {
                if x2 < x {
                }
            }
        }
        x = x + 1;
    }
    true
}

/// The rows that Target::new forms from a tt that passed check_mm3 are those of <3,3,3>.
pub proof fn lemma_target_mm3(tt: Seq<u8>, ts: Seq<u16>)
    requires
        rows_of(tt, ts),
        forall|x: int, y: int, z: int| 0 <= x < 9 && 0 <= y < 9 && 0 <= z < 9 ==> #[trigger] tt_mm3_at(tt, x, y, z),
    ensures
        is_mm3(ts),
{
    assert forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 9 implies #[trigger] trow(ts, x, y) == mm3_row(x, y) by {
        let i = 3 * (y % 3) + x / 3;
        let iu = i as u16;
        assert(iu < 9 ==> (1u16 << iu) < 512u16) by (bit_vector);
        assert(mm3_row(x, y) < 512);
        assert(ts[9 * x + y] < 512);
        assert forall|z: int| 0 <= z < 9 implies #[trigger] bit(ts[9 * x + y], z) == bit(mm3_row(x, y), z) by {
            assert(tt_mm3_at(tt, x, y, z));
        }
        lemma_eq_bits9(ts[9 * x + y], mm3_row(x, y));
    }
}

// ---------------------------------------------------------------- premise 2 for a list of instances

/// Runs the kernel on every instance of a list, all on the kernel's target.  When it returns true, no instance of
/// the list has a completion: Kern::solve gave each one the verdict 0, 1 or 2.  It returns false at the first
/// instance that the kernel does not refute, or that has more than 32 first factors or one outside [1, xl).
#[verifier::loop_isolation(false)]
pub fn refute_all(k: &mut Kern, insts: &Vec<Vec<u16>>) -> (ok: bool)
    requires
        old(k).tg.target_ok(),
        old(k).res.len() == old(k).tg.xl,
        old(k).rest.len() == old(k).tg.xl,
        old(k).u.len() == old(k).tg.xl,
        old(k).killer.len() == 33,
        old(k).cache_root(),
    ensures
        final(k).tg == old(k).tg,
        ok ==> forall|i: int| 0 <= i < insts.len() ==> !#[trigger] has_completion(old(k).tg.ts@, insts[i]@),
{
    let ghost tg0 = k.tg;
    let mut i: usize = 0;
    while i < insts.len()
        invariant
            k.tg == tg0,
            k.tg.target_ok(),
            k.res.len() == k.tg.xl,
            k.rest.len() == k.tg.xl,
            k.u.len() == k.tg.xl,
            k.killer.len() == 33,
            k.cache_root(),
            i <= insts.len(),
            forall|j: int| 0 <= j < i ==> !#[trigger] has_completion(tg0.ts@, insts[j]@),
        decreases insts.len() - i,
    {
        let inst = &insts[i];
        if inst.len() > 32 {
            return false;
        }
        let mut l: usize = 0;
        while l < inst.len()
            invariant
                l <= inst.len(),
                forall|l2: int| 0 <= l2 < l ==> 1 <= #[trigger] inst[l2] < k.tg.xl,
            decreases inst.len() - l,
        {
            if inst[l] == 0 || inst[l] as usize >= k.tg.xl {
                return false;
            }
            l = l + 1;
        }
        let v = k.solve(inst);
        if v > 2 {
            return false;
        }
        proof {
            if has_completion(tg0.ts@, insts[i as int]@) {
                let (b, c) = choose|b: Seq<u16>, c: Seq<u16>| completion_of(tg0.ts@, insts[i as int]@, b, c);
                assert(is_decomp32(tg0.ts@, inst@, b, c, inst.len() as int));
            }
        }
        i = i + 1;
    }
    true
}

/// For a list of instances on the target <3,3,3>: true means that tt is <3,3,3> and that no instance of the list
/// has a completion on it.
pub fn refute_all_mm3(tt: &Vec<u8>, insts: &Vec<Vec<u16>>) -> (ok: bool)
    requires
        tt.len() == 729,
    ensures
        ok ==> exists|ts: Seq<u16>| #[trigger] is_mm3(ts) && forall|i: int| 0 <= i < insts.len() ==> !#[trigger] has_completion(ts, insts[i]@),
{
    if !check_mm3(tt) {
        return false;
    }
    let t = Target::new(tt, 512, true);
    let ghost ts0 = t.ts@;
    proof {
        lemma_target_mm3(tt@, ts0);
    }
    let mut k = Kern::new(t);
    let ok = refute_all(&mut k, insts);
    proof {
        if ok {
            assert(is_mm3(ts0) && forall|i: int| 0 <= i < insts.len() ==> !#[trigger] has_completion(ts0, insts[i]@));
        }
    }
    ok
}

} // verus!
