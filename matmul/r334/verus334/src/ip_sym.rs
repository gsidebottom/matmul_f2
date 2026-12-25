//! The symmetries of the quotient target (stage 7 of PLAN_ipenum.md).
//!
//! Each permutation of the labels of an IP comes from a symmetry of <3,3,3> that fixes E.  On the kernel's target T
//! of the leaves, the quotient of <3,3,3> by E, the symmetry has three maps:
//! - P on the first factor, by its functionals prow[0..k): bit i of P(a) is dot(a, prow[i]) (`qval` of ip_leaf.rs);
//! - Q and R on the second and third factors, by the images bs and cs of the unit vectors (`act` of sym.rs);
//! - with swap, the second factor of the image comes from the third factor and the third from the second (the
//!   transpose: X -> X^T, Y -> Z^T, Z -> Y^T).
//! `sym_wit` holds when the maps send T to itself: the quotient of T by prow (`is_quot`), swapped when swap, and then
//! the images under Q and R give T again (`inv2_ok`); and Q and R keep nonzero vectors nonzero.
//!
//! The lemmas:
//! - `lemma_sym_completion`: the images under P of the first factors of an instance with a completion have a
//!   completion too;
//! - `lemma_tsum_perm`: a sum keeps its value when its terms are put in another order, and so an instance whose terms
//!   are put in another order keeps its completions (`lemma_completion_perm`).
//! `check_sym` tests `sym_wit` at run time.

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
use crate::sym::*;
use crate::tensor::*;
use crate::quo::*;

#[cfg(verus_keep_ghost)]
use crate::top::{completion_of, has_completion};

verus! {

// ---------------------------------------------------------------- the bits of a sum

/// The xor of the booleans f(t) over t in [lo, hi).
pub open spec fn bxor(f: spec_fn(int) -> bool, lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi <= lo {
        false
    } else {
        bxor(f, lo, hi - 1) != f(hi - 1)
    }
}

/// Bit z of a sum is the xor of the bits z of its terms.
pub proof fn lemma_tsum_bit(f: spec_fn(int) -> u16, lo: int, hi: int, z: int)
    requires
        0 <= z < 16,
    ensures
        bit(tsum(f, lo, hi), z) == bxor(|t: int| bit(f(t), z), lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_tsum_bit(f, lo, hi - 1, z);
        lemma_bit_xor(tsum(f, lo, hi - 1), f(hi - 1), z);
    } else {
        lemma_bit_xor(0u16, 0u16, z);
    }
}

pub proof fn lemma_bxor_agree(f: spec_fn(int) -> bool, g: spec_fn(int) -> bool, lo: int, hi: int)
    requires
        forall|t: int| lo <= t < hi ==> #[trigger] f(t) == g(t),
    ensures
        bxor(f, lo, hi) == bxor(g, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_bxor_agree(f, g, lo, hi - 1);
    }
}

pub proof fn lemma_bxor_false(f: spec_fn(int) -> bool, lo: int, hi: int)
    requires
        forall|t: int| lo <= t < hi ==> !#[trigger] f(t),
    ensures
        !bxor(f, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_bxor_false(f, lo, hi - 1);
    }
}

/// A vector below 4096 has no bit from 12 on.
pub proof fn lemma_high_bits(v: u16, z: int)
    requires
        v < 4096,
        12 <= z < 16,
    ensures
        !bit(v, z),
{
    let tz = z as u16;
    assert(v < 4096 && 12 <= tz && tz < 16 ==> (v >> tz) & 1u16 == 0u16) by (bit_vector);
}

/// Bit z of a selected term.
pub proof fn lemma_sel_bit(p: bool, v: u16, z: int)
    requires
        0 <= z < 16,
    ensures
        bit(if p { v } else { 0u16 }, z) == (p && bit(v, z)),
{
    lemma_bit_xor(0u16, 0u16, z);
}

// ---------------------------------------------------------------- the swap of the second and third factors

/// Row z of slice x of the swap of ts: bit y is bit z of row y of slice x.
pub open spec fn swrow(ts: Seq<u16>, x: int, z: int) -> u16 {
    mask_of(|y: int| bit(ts[12 * x + y], z), 0, 12)
}

/// The target with its second and third factors swapped.
pub open spec fn tswap(ts: Seq<u16>) -> Seq<u16> {
    Seq::new(108, |i: int| swrow(ts, i / 12, i % 12))
}

/// A decomposition (a, b, c) of ts gives the decomposition (a, c, b) of its swap.
pub proof fn lemma_swap(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int)
    requires
        is_decomp32(ts, a, b, c, r),
        0 <= r,
        forall|t: int| 0 <= t < r ==> #[trigger] b[t] < 4096,
    ensures
        is_decomp32(tswap(ts), a, c, b, r),
{
    let t2 = tswap(ts);
    assert forall|x: int, z: int| 0 <= x < 9 && 0 <= z < 12 implies #[trigger] trow(t2, x, z) == tsum(
        sterm(a, c, b, x, z),
        0,
        r,
    ) by {
        let lhs = trow(t2, x, z);
        let rhs = tsum(sterm(a, c, b, x, z), 0, r);
        assert((12 * x + z) / 12 == x && (12 * x + z) % 12 == z);
        assert(lhs == swrow(ts, x, z));
        assert forall|y: int| 0 <= y < 16 implies #[trigger] bit(lhs, y) == bit(rhs, y) by {
            lemma_mask_of_bit(|y2: int| bit(ts[12 * x + y2], z), 0, 12, y);
            lemma_tsum_bit(sterm(a, c, b, x, z), 0, r, y);
            let gr = |t: int| bit(sterm(a, c, b, x, z)(t), y);
            if y < 12 {
                lemma_tsum_bit(sterm(a, b, c, x, y), 0, r, z);
                assert(trow(ts, x, y) == tsum(sterm(a, b, c, x, y), 0, r));
                let gl = |t: int| bit(sterm(a, b, c, x, y)(t), z);
                assert forall|t: int| 0 <= t < r implies #[trigger] gl(t) == gr(t) by {
                    lemma_sel_bit(bit(a[t], x) && bit(b[t], y), c[t], z);
                    lemma_sel_bit(bit(a[t], x) && bit(c[t], z), b[t], y);
                }
                lemma_bxor_agree(gl, gr, 0, r);
            } else {
                assert forall|t: int| 0 <= t < r implies !#[trigger] gr(t) by {
                    lemma_sel_bit(bit(a[t], x) && bit(c[t], z), b[t], y);
                    lemma_high_bits(b[t], y);
                }
                lemma_bxor_false(gr, 0, r);
            }
        }
        lemma_u16_ext(lhs, rhs);
    }
}

// ---------------------------------------------------------------- the maps on the second and third factors

/// The maps with images bs and cs send tin to tout: row y2 of slice x of tout is the image under cs of the sum of the
/// rows y of slice x of tin whose bit y2 of bs[y] is set (inv_ok of sym.rs, with two targets).
pub open spec fn inv2_ok(tin: Seq<u16>, tout: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>) -> bool {
    forall|x: int, y2: int| 0 <= x < 9 && 0 <= y2 < 12 ==> #[trigger] tout[12 * x + y2] == comb(
        cs,
        comb(slice(tin, x), colm(bs, y2), 12),
        12,
    )
}

/// The maps send a decomposition of tin to one of tout with the same first factors (lemma_sym_transform of sym.rs,
/// with two targets).
pub proof fn lemma_sym_transform2(
    tin: Seq<u16>,
    tout: Seq<u16>,
    a: Seq<u16>,
    b: Seq<u16>,
    c: Seq<u16>,
    r: int,
    bs: Seq<u16>,
    cs: Seq<u16>,
)
    requires
        0 <= r <= 32,
        r <= a.len(),
        b.len() == r,
        c.len() == r,
        is_decomp32(tin, a, b, c, r),
        inv2_ok(tin, tout, bs, cs),
        bs.len() == 12,
        tout.len() == 108,
    ensures
        is_decomp32(tout, a, act(bs, b), act(cs, c), r),
{
    let b1 = act(bs, b);
    let c1 = act(cs, c);
    assert forall|x: int, y2: int| 0 <= x < 9 && 0 <= y2 < 12 implies #[trigger] trow(tout, x, y2) == tsum(
        sterm(a, b1, c1, x, y2),
        0,
        r,
    ) by {
        let m = colm(bs, y2);
        let g = |t: int| if bit(a[t], x) && dotn(b[t], m, 12) { c[t] } else { 0u16 };
        let s1 = sterm(a, b1, c1, x, y2);
        assert forall|t: int| 0 <= t < r implies #[trigger] s1(t) == comb(cs, g(t), 12) by {
            lemma_img_bit(bs, b[t], y2, 12);
            lemma_comb_zero(cs, 12);
        }
        lemma_img_sum(cs, g, s1, r);
        lemma_contract_y(tin, a, b, c, r, x, m, 12);
        assert(tout[12 * x + y2] == comb(cs, comb(slice(tin, x), m, 12), 12));
    }
}

// ---------------------------------------------------------------- the symmetry of the quotient target

/// The quotient of ts by the functionals prow[0..k) (rows qrow).
pub open spec fn qtarget(ts: Seq<u16>, prow: Seq<u16>, k: int) -> Seq<u16> {
    Seq::new(108, |j: int| qrow(ts, prow, k, j / 12, j % 12))
}

/// The symmetry (prow, bs, cs, swap) sends the target ts to itself.
pub open spec fn sym_wit(ts: Seq<u16>, k: int, prow: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>, sw: bool) -> bool {
    &&& ts.len() == 108
    &&& 0 <= k <= 9
    &&& prow.len() == 9
    &&& nz_ok(bs)
    &&& nz_ok(cs)
    &&& inv2_ok(if sw { tswap(qtarget(ts, prow, k)) } else { qtarget(ts, prow, k) }, ts, bs, cs)
}

/// The images under P of the first factors of an instance with a completion have a completion too.
pub proof fn lemma_sym_completion(ts: Seq<u16>, a: Seq<u16>, k: int, prow: Seq<u16>, bs: Seq<u16>, cs: Seq<u16>, sw: bool)
    requires
        sym_wit(ts, k, prow, bs, cs, sw),
        has_completion(ts, a),
        a.len() <= 32,
    ensures
        has_completion(ts, qseq(prow, k, a)),
{
    let (b, c) = choose|b: Seq<u16>, c: Seq<u16>| completion_of(ts, a, b, c);
    let r = a.len() as int;
    let t1 = qtarget(ts, prow, k);
    assert forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 12 implies #[trigger] trow(t1, i, y) == qrow(ts, prow, k, i, y) by {
        assert((12 * i + y) / 12 == i && (12 * i + y) % 12 == y);
    }
    assert(is_quot(ts, prow, k, t1));
    lemma_quotient(ts, a, b, c, r, prow, k, t1);
    let qa = qseq(prow, k, a);
    assert forall|t: int| 0 <= t < c.len() implies 1 <= #[trigger] c[t] < 4096 by {
        assert(1 <= b[t] < 4096);
    }
    if sw {
        lemma_swap(t1, qa, b, c, r);
        lemma_sym_transform2(tswap(t1), ts, qa, c, b, r, bs, cs);
        lemma_act_range(bs, c);
        lemma_act_range(cs, b);
        assert(completion_of(ts, qa, act(bs, c), act(cs, b)));
    } else {
        lemma_sym_transform2(t1, ts, qa, b, c, r, bs, cs);
        lemma_act_range(bs, b);
        lemma_act_range(cs, c);
        assert(completion_of(ts, qa, act(bs, b), act(cs, c)));
    }
}

// ---------------------------------------------------------------- terms in another order

/// Changing one term of a sum changes the sum by the old and the new term.
pub proof fn lemma_tsum_one(f: spec_fn(int) -> u16, g: spec_fn(int) -> u16, lo: int, hi: int, j: int)
    requires
        lo <= j < hi,
        forall|t: int| lo <= t < hi && t != j ==> #[trigger] f(t) == g(t),
    ensures
        tsum(g, lo, hi) == tsum(f, lo, hi) ^ f(j) ^ g(j),
    decreases hi - lo,
{
    let p = tsum(f, lo, hi - 1);
    if hi - 1 == j {
        lemma_tsum_agree(f, g, lo, hi - 1);
        let x = f(j);
        let y = g(j);
        assert(p ^ y == ((p ^ x) ^ x) ^ y) by (bit_vector);
    } else {
        lemma_tsum_one(f, g, lo, hi - 1, j);
        let x = f(j);
        let y = g(j);
        let z = f(hi - 1);
        assert(((p ^ x) ^ y) ^ z == ((p ^ z) ^ x) ^ y) by (bit_vector);
    }
}

/// A sum keeps its value when its terms are put in another order: s is a permutation of [0, n) with inverse si.
pub proof fn lemma_tsum_perm(f: spec_fn(int) -> u16, s: spec_fn(int) -> int, si: spec_fn(int) -> int, n: int)
    requires
        0 <= n,
        forall|t: int| 0 <= t < n ==> 0 <= #[trigger] s(t) < n && si(s(t)) == t,
        forall|u: int| 0 <= u < n ==> 0 <= #[trigger] si(u) < n && s(si(u)) == u,
    ensures
        tsum(|t: int| f(s(t)), 0, n) == tsum(f, 0, n),
    decreases n,
{
    if n > 0 {
        let j = si(n - 1);
        let s2 = |t: int| if t == j { s(n - 1) } else { s(t) };
        let si2 = |u: int| if si(u) == n - 1 { j } else { si(u) };
        assert forall|t: int| 0 <= t < n - 1 implies 0 <= #[trigger] s2(t) < n - 1 && si2(s2(t)) == t by {
            if t == j {
                assert(s(n - 1) != n - 1) by {
                    if s(n - 1) == n - 1 {
                        assert(si(s(n - 1)) == n - 1);
                    }
                }
            } else {
                assert(s(t) != n - 1) by {
                    if s(t) == n - 1 {
                        assert(si(s(t)) == t);
                    }
                }
            }
        }
        assert forall|u: int| 0 <= u < n - 1 implies 0 <= #[trigger] si2(u) < n - 1 && s2(si2(u)) == u by {
            if si(u) == n - 1 {
                assert(s(si(u)) == u);
                assert(j != n - 1) by {
                    if j == n - 1 {
                        assert(s(j) == n - 1);
                    }
                }
            } else {
                assert(si(u) != j) by {
                    if si(u) == j {
                        assert(s(si(u)) == u && s(si(n - 1)) == n - 1);
                    }
                }
            }
        }
        lemma_tsum_perm(f, s2, si2, n - 1);
        let fs = |t: int| f(s(t));
        let fs2 = |t: int| f(s2(t));
        lemma_tsum_agree(|t: int| f(s2(t)), fs2, 0, n - 1);
        if j < n - 1 {
            assert forall|t: int| 0 <= t < n - 1 && t != j implies #[trigger] fs(t) == fs2(t) by {
            }
            lemma_tsum_one(fs, fs2, 0, n - 1, j);
            let a = tsum(fs, 0, n - 1);
            let x = f(n - 1);
            let y = f(s(n - 1));
            assert(s(j) == n - 1);
            assert(fs(j) == x && fs2(j) == y);
            assert((a ^ y) == (((a ^ x) ^ y) ^ x)) by (bit_vector);
        } else {
            assert(s(n - 1) == n - 1);
            assert forall|t: int| 0 <= t < n - 1 implies #[trigger] fs(t) == fs2(t) by {
            }
            lemma_tsum_agree(fs, fs2, 0, n - 1);
        }
    }
}

/// An instance whose terms are put in another order keeps its completions: a2[u] = a[s(u)].
pub proof fn lemma_completion_perm(ts: Seq<u16>, a: Seq<u16>, a2: Seq<u16>, s: spec_fn(int) -> int, si: spec_fn(int) -> int)
    requires
        has_completion(ts, a),
        a2.len() == a.len(),
        forall|t: int| 0 <= t < a.len() ==> 0 <= #[trigger] s(t) < a.len() && si(s(t)) == t,
        forall|u: int| 0 <= u < a.len() ==> 0 <= #[trigger] si(u) < a.len() && s(si(u)) == u,
        forall|u: int| 0 <= u < a.len() ==> #[trigger] a2[u] == a[s(u)],
    ensures
        has_completion(ts, a2),
{
    let (b, c) = choose|b: Seq<u16>, c: Seq<u16>| completion_of(ts, a, b, c);
    let n = a.len() as int;
    let b2 = Seq::new(n as nat, |u: int| b[s(u)]);
    let c2 = Seq::new(n as nat, |u: int| c[s(u)]);
    assert forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 12 implies #[trigger] trow(ts, x, y) == tsum(
        sterm(a2, b2, c2, x, y),
        0,
        n,
    ) by {
        let f = sterm(a, b, c, x, y);
        assert(trow(ts, x, y) == tsum(f, 0, n));
        lemma_tsum_perm(f, s, si, n);
        assert forall|u: int| 0 <= u < n implies #[trigger] sterm(a2, b2, c2, x, y)(u) == (|t: int| f(s(t)))(u) by {
        }
        lemma_tsum_agree(sterm(a2, b2, c2, x, y), |t: int| f(s(t)), 0, n);
    }
    assert forall|u: int| 0 <= u < n implies 1 <= #[trigger] b2[u] < 4096 && 1 <= c2[u] < 4096 by {
        assert(1 <= b[s(u)] < 4096 && 1 <= c[s(u)] < 4096);
    }
    assert(completion_of(ts, a2, b2, c2));
}

// ---------------------------------------------------------------- the check at run time

/// Row y of the contraction of slice rows by the functional f: the sum of trows[12 x + y] over the bits x of f.
fn contract_exec(trows: &Vec<u16>, f: u16, y: usize) -> (v: u16)
    requires
        trows.len() == 108,
        y < 12,
    ensures
        v == tx(trows@, f, y as int),
{
    let mut v: u16 = 0;
    for x in 0..9usize
        invariant
            trows.len() == 108,
            y < 12,
            v == comb(tcol(trows@, y as int), f, x as int),
    {
        if (f >> (x as u16)) & 1 == 1 {
            v = v ^ trows[12 * x + y];
        } else {
            proof {
                assert(v ^ 0u16 == v) by (bit_vector);
            }
        }
    }
    v
}

/// The image of k under the images img: the sum of img[j] over the bits j of k (comb over 12).
fn comb12_exec(img: &Vec<u16>, k: u16) -> (v: u16)
    requires
        img.len() == 12,
    ensures
        v == comb(img@, k, 12),
{
    let mut v: u16 = 0;
    for j in 0..12usize
        invariant
            img.len() == 12,
            v == comb(img@, k, j as int),
    {
        if (k >> (j as u16)) & 1 == 1 {
            v = v ^ img[j];
        } else {
            proof {
                assert(v ^ 0u16 == v) by (bit_vector);
            }
        }
    }
    v
}

/// Do the images keep every nonzero 12-bit vector nonzero and below 4096?
fn nz_exec(img: &Vec<u16>) -> (ok: bool)
    requires
        img.len() == 12,
    ensures
        ok ==> nz_ok(img@),
{
    for w in 1..4096u16
        invariant
            img.len() == 12,
            forall|w2: u16| 1 <= w2 < w ==> 1 <= #[trigger] comb(img@, w2, 12) < 4096,
    {
        let v = comb12_exec(img, w);
        if v == 0 || v >= 4096 {
            return false;
        }
    }
    true
}

/// Is (prow, bs, cs, swap) a symmetry of the target with rows trows (sym_wit)?
#[verifier::loop_isolation(false)]
pub fn check_sym(trows: &Vec<u16>, k: usize, prow: &Vec<u16>, bs: &Vec<u16>, cs: &Vec<u16>, sw: bool) -> (ok: bool)
    requires
        trows.len() == 108,
    ensures
        ok ==> sym_wit(trows@, k as int, prow@, bs@, cs@, sw),
{
    if k > 9 || prow.len() != 9 || bs.len() != 12 || cs.len() != 12 {
        return false;
    }
    if !nz_exec(bs) || !nz_exec(cs) {
        return false;
    }
    // the quotient of the target by prow
    let ghost t1 = qtarget(trows@, prow@, k as int);
    let mut q: Vec<u16> = Vec::new();
    for j in 0..108usize
        invariant
            trows.len() == 108,
            prow.len() == 9,
            k <= 9,
            q.len() == j,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] q[j2] == t1[j2],
    {
        let i = j / 12;
        let y = j % 12;
        let v = if i < k { contract_exec(trows, prow[i], y) } else { 0u16 };
        proof {
            assert(t1[j as int] == qrow(trows@, prow@, k as int, i as int, y as int));
        }
        q.push(v);
    }
    // swapped when sw
    let ghost t2 = if sw { tswap(t1) } else { t1 };
    let mut q2: Vec<u16> = Vec::new();
    for j in 0..108usize
        invariant
            q.len() == 108,
            q@ == t1,
            q2.len() == j,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] q2[j2] == t2[j2],
    {
        let v = if sw {
            let x = j / 12;
            let z = j % 12;
            let mut m: u16 = 0;
            for y in 0..12usize
                invariant
                    q.len() == 108,
                    x < 9,
                    m == mask_of(|y2: int| bit(t1[12 * x + y2], z as int), 0, y as int),
            {
                if (q[12 * x + y] >> (z as u16)) & 1 == 1 {
                    m = m ^ (1u16 << (y as u16));
                } else {
                    proof {
                        assert(m ^ 0u16 == m) by (bit_vector);
                    }
                }
            }
            proof {
                assert(tswap(t1)[j as int] == swrow(t1, x as int, z as int));
            }
            m
        } else {
            q[j]
        };
        q2.push(v);
    }
    proof {
        assert(q2@ =~= t2);
    }
    // the images under Q and R give the target again
    for x in 0..9usize
        invariant
            trows.len() == 108,
            q2@ == t2,
            q2.len() == 108,
            bs.len() == 12,
            cs.len() == 12,
            forall|x2: int, y2: int| 0 <= x2 < x && 0 <= y2 < 12 ==> #[trigger] trows@[12 * x2 + y2] == comb(
                cs@,
                comb(slice(t2, x2), colm(bs@, y2), 12),
                12,
            ),
    {
        for y2 in 0..12usize
            invariant
                trows.len() == 108,
                q2@ == t2,
                q2.len() == 108,
                bs.len() == 12,
                cs.len() == 12,
                x < 9,
                forall|x3: int, y3: int| 0 <= x3 < x && 0 <= y3 < 12 ==> #[trigger] trows@[12 * x3 + y3] == comb(
                    cs@,
                    comb(slice(t2, x3), colm(bs@, y3), 12),
                    12,
                ),
                forall|y3: int| 0 <= y3 < y2 ==> #[trigger] trows@[12 * x + y3] == comb(
                    cs@,
                    comb(slice(t2, x as int), colm(bs@, y3), 12),
                    12,
                ),
        {
            // column y2 of the images bs, then the sum of the rows of slice x it selects
            let mut col: u16 = 0;
            for y in 0..12usize
                invariant
                    bs.len() == 12,
                    y2 < 12,
                    col == mask_of(colf(bs@, y2 as int), 0, y as int),
            {
                if (bs[y] >> (y2 as u16)) & 1 == 1 {
                    col = col ^ (1u16 << (y as u16));
                } else {
                    proof {
                        assert(col ^ 0u16 == col) by (bit_vector);
                    }
                }
            }
            let mut s: u16 = 0;
            for y in 0..12usize
                invariant
                    q2.len() == 108,
                    q2@ == t2,
                    x < 9,
                    s == comb(slice(t2, x as int), col, y as int),
            {
                proof {
                    assert(slice(t2, x as int)[y as int] == t2[12 * x + y]);
                }
                if (col >> (y as u16)) & 1 == 1 {
                    s = s ^ q2[12 * x + y];
                } else {
                    proof {
                        assert(s ^ 0u16 == s) by (bit_vector);
                    }
                }
            }
            let v = comb12_exec(cs, s);
            if v != trows[12 * x + y2] {
                return false;
            }
        }
    }
    proof {
        assert(inv2_ok(t2, trows@, bs@, cs@));
    }
    true
}

/// Is P(value of x) the value of g(x) for every element x: qval(prow, k, vals[x]) == vals[img[x]]?
#[verifier::loop_isolation(false)]
pub fn check_values(vals: &Vec<u16>, img: &Vec<u16>, k: usize, prow: &Vec<u16>) -> (ok: bool)
    requires
        prow.len() == 9,
        k <= 9,
    ensures
        ok ==> img.len() == vals.len(),
        ok ==> forall|x: int| 0 <= x < vals.len() ==> (#[trigger] img[x] as int) < vals.len() && qval(prow@, k as int, vals[x])
            == vals[img[x] as int],
{
    if img.len() != vals.len() {
        return false;
    }
    let n = vals.len();
    for x in 0..n
        invariant
            n == vals.len(),
            img.len() == n,
            prow.len() == 9,
            k <= 9,
            forall|x2: int| 0 <= x2 < x ==> (#[trigger] img[x2] as int) < n && qval(prow@, k as int, vals[x2]) == vals[img[x2] as int],
    {
        let g = img[x] as usize;
        if g >= n {
            return false;
        }
        let q = qval_exec(prow, k, vals[x]);
        if q != vals[g] {
            return false;
        }
    }
    true
}

} // verus!
