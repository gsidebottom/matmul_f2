//! The leaves of ipenum (stage 5 of PLAN_ipenum.md).
//!
//! With `--complete --E`, ipenum gives every leaf to the completion kernel.  The target is <3,3,3> with its first
//! factor taken modulo E, the span of the given vectors.  The instance is the vectors of the leaf's labels, taken
//! modulo E.  Here:
//! - the map modulo E is given by k functionals fx[0..k): bit i of the image of a is dot(a, fx[i]) (`qval`), so the
//!   map is linear; `IpLeaf::new` computes the functionals as ipenum computes its table lt, and checks at run time
//!   that the map sends every vector of E to 0;
//! - the quotient of a target: row y of slice i is T(fx[i]) for i < k, and zero above (`is_quot`); `quot_tt` builds
//!   the quotient of <3,3,3>;
//! - `lemma_quotient`: a decomposition (a, b, c) of a target gives the decomposition (qval(a), b, c) of its
//!   quotient; `lemma_coset`: two vectors that differ by an element of the span of E have the same image;
//! - `IpLeaf::leaf`: the instance of the leaf, the verified kernel (`Kern::solve_noroot`: as ipenum calls ckern,
//!   without the root test), and the hard list.  The kernel refutes the instance (no completion), or the leaf goes
//!   to the hard list;
//! - `run_search`: the search from the root; `theorem_leaves`: for every solution over the labels whose elements
//!   are canonical, the instance has no completion, or the elements are in the hard list.
//!
//! Stage 6 adds the other end of a search: with ipenum's --split D, the search stops at the nodes of depth D and
//! lists them as jobs (`IpLeaf::job`).  `leaves_done` then also says that every leaf extends a job.  The leaf also
//! keeps ipenum's check value (`hash`), a statistic.

use vstd::prelude::*;
use vstd::iset::*;
use crate::linalg::*;
use crate::kern::Kern;
use crate::target::Target;
use crate::search::dot_exec;
use crate::ip_spec::*;
use crate::ip_canon::IpCanon;
use crate::ip_search::IpSearch;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, trow, tcol, tx, mask_of, lemma_mask_of_bit, lemma_u16_ext};
#[cfg(verus_keep_ghost)]
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use crate::top::{mm3_row, is_mm3, completion_of, has_completion, lemma_eq_bits9};
#[cfg(verus_keep_ghost)]
use crate::target::rows_of;
#[cfg(verus_keep_ghost)]
use crate::info::lemma_comb_lt512;
#[cfg(verus_keep_ghost)]
use crate::ip_canon::canonical;
#[cfg(verus_keep_ghost)]
use crate::ip_build::{IpFile, IpBuilt, build_ok, eseq, theorem_lfeasible};

verus! {

// ---------------------------------------------------------------- the map modulo E

/// The bits of the image of a: bit i is dot(a, fx[i]).
pub open spec fn qbits(fx: Seq<u16>, a: u16) -> spec_fn(int) -> bool {
    |i: int| dot(a, fx[i])
}

/// The image of the 9-bit vector a under the map with the functionals fx[0..k): bit i is dot(a, fx[i]), i < k.
pub open spec fn qval(fx: Seq<u16>, k: int, a: u16) -> u16 {
    mask_of(qbits(fx, a), 0, k)
}

/// The images of the first factors a.
pub open spec fn qseq(fx: Seq<u16>, k: int, a: Seq<u16>) -> Seq<u16> {
    Seq::new(a.len(), |t: int| qval(fx, k, a[t]))
}

/// The map sends e to 0.
pub open spec fn kills(fx: Seq<u16>, k: int, e: u16) -> bool {
    forall|i: int| 0 <= i < k ==> !#[trigger] dot(e, fx[i])
}

/// Row y of slice i of the quotient of the target ts: T(fx[i]) for i < k, zero above.
pub open spec fn qrow(ts: Seq<u16>, fx: Seq<u16>, k: int, i: int, y: int) -> u16 {
    if i < k {
        tx(ts, fx[i], y)
    } else {
        0u16
    }
}

/// ts2 is the quotient of ts by the map with the functionals fx[0..k).
pub open spec fn is_quot(ts: Seq<u16>, fx: Seq<u16>, k: int, ts2: Seq<u16>) -> bool {
    &&& ts2.len() == 81
    &&& forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 9 ==> #[trigger] trow(ts2, i, y) == qrow(ts, fx, k, i, y)
}

/// Rows y of the nine slices of <3,3,3>.
pub open spec fn mm3_col(y: int) -> Seq<u16> {
    Seq::new(9, |x: int| mm3_row(x, y))
}

/// Row y of slice i of the quotient of <3,3,3>.
pub open spec fn qmm3_row(fx: Seq<u16>, k: int, i: int, y: int) -> u16 {
    if i < k {
        comb(mm3_col(y), fx[i], 9)
    } else {
        0u16
    }
}

/// Entry (i, y, z) of tt (entry 81 i + 9 y + z, as ckern's) is that of the quotient of <3,3,3>.
pub open spec fn qtt_at(tt: Seq<u8>, fx: Seq<u16>, k: int, i: int, y: int, z: int) -> bool {
    &&& tt[81 * i + 9 * y + z] <= 1u8
    &&& (tt[81 * i + 9 * y + z] == 1u8) == bit(qmm3_row(fx, k, i, y), z)
}

pub proof fn lemma_qval_bit(fx: Seq<u16>, k: int, a: u16, i: int)
    requires
        0 <= k <= 16,
        0 <= i < 16,
    ensures
        bit(qval(fx, k, a), i) == (i < k && dot(a, fx[i])),
{
    lemma_mask_of_bit(qbits(fx, a), 0, k, i);
}

/// **The quotient of a decomposition**: a decomposition (a, b, c) of ts gives the decomposition (qval(a), b, c) of
/// the quotient of ts.
pub proof fn lemma_quotient(
    ts: Seq<u16>,
    a: Seq<u16>,
    b: Seq<u16>,
    c: Seq<u16>,
    r: int,
    fx: Seq<u16>,
    k: int,
    ts2: Seq<u16>,
)
    requires
        is_decomp32(ts, a, b, c, r),
        0 <= r,
        0 <= k <= 9,
        is_quot(ts, fx, k, ts2),
    ensures
        is_decomp32(ts2, qseq(fx, k, a), b, c, r),
{
    let qa = qseq(fx, k, a);
    assert forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 9 implies #[trigger] trow(ts2, i, y) == tsum(
        sterm(qa, b, c, i, y),
        0,
        r,
    ) by {
        if i < k {
            lemma_contract32(ts, a, b, c, r, fx[i], y);
            assert forall|t: int| 0 <= t < r implies #[trigger] sterm(qa, b, c, i, y)(t) == xterm(a, b, c, fx[i], y, 9)(
                t,
            ) by {
                lemma_qval_bit(fx, k, a[t], i);
            }
            lemma_tsum_agree(sterm(qa, b, c, i, y), xterm(a, b, c, fx[i], y, 9), 0, r);
        } else {
            assert forall|t: int| 0 <= t < r implies #[trigger] sterm(qa, b, c, i, y)(t) == 0u16 by {
                lemma_qval_bit(fx, k, a[t], i);
            }
            lemma_tsum_zero(sterm(qa, b, c, i, y), 0, r);
        }
    }
}

/// The dot product is linear in its first factor.
pub proof fn lemma_dotn_xor(p: u16, q: u16, xx: u16, n: int)
    requires
        0 <= n <= 16,
    ensures
        dotn(p ^ q, xx, n) == (dotn(p, xx, n) != dotn(q, xx, n)),
    decreases n,
{
    if n > 0 {
        lemma_dotn_xor(p, q, xx, n - 1);
        let s = (n - 1) as u16;
        assert((((p ^ q) >> s) & 1u16 == 1u16) == (((p >> s) & 1u16 == 1u16) != ((q >> s) & 1u16 == 1u16)))
            by (bit_vector);
    }
}

pub proof fn lemma_dotn_zero(xx: u16, n: int)
    requires
        0 <= n,
    ensures
        !dotn(0u16, xx, n),
    decreases n,
{
    if n > 0 {
        lemma_dotn_zero(xx, n - 1);
        let s = (n - 1) as u16;
        assert(((0u16 >> s) & 1u16) == 0u16) by (bit_vector);
    }
}

/// A functional that sees none of the vectors e[0..n) sees none of their combinations.
pub proof fn lemma_dot_span(e: Seq<u16>, m: u16, n: int, xx: u16)
    requires
        0 <= n <= e.len(),
        n <= 16,
        forall|j: int| 0 <= j < n ==> !dot(#[trigger] e[j], xx),
    ensures
        !dot(comb(e, m, n), xx),
    decreases n,
{
    if n > 0 {
        lemma_dot_span(e, m, n - 1, xx);
        let cc = comb(e, m, n - 1);
        let s = if bit(m, n - 1) {
            e[n - 1]
        } else {
            0u16
        };
        lemma_dotn_xor(cc, s, xx, 9);
        lemma_dotn_zero(xx, 9);
    } else {
        lemma_dotn_zero(xx, 9);
    }
}

/// **Cosets**: when the map sends every vector of e to 0, two vectors that differ by an element of their span (a
/// combination comb(e, m, n)) have the same image.
pub proof fn lemma_coset(fx: Seq<u16>, k: int, e: Seq<u16>, m: u16, n: int, a: u16)
    requires
        0 <= k <= 9,
        0 <= n <= e.len(),
        n <= 16,
        forall|j: int| 0 <= j < n ==> kills(fx, k, #[trigger] e[j]),
    ensures
        qval(fx, k, a ^ comb(e, m, n)) == qval(fx, k, a),
{
    let a2 = a ^ comb(e, m, n);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] bit(qval(fx, k, a2), i) == bit(qval(fx, k, a), i) by {
        lemma_qval_bit(fx, k, a2, i);
        lemma_qval_bit(fx, k, a, i);
        if i < k {
            assert forall|j: int| 0 <= j < n implies !dot(#[trigger] e[j], fx[i]) by {
                assert(kills(fx, k, e[j]));
                assert(!dot(e[j], fx[i]));
            }
            lemma_dot_span(e, m, n, fx[i]);
            lemma_dotn_xor(a, comb(e, m, n), fx[i], 9);
        }
    }
    lemma_u16_ext(qval(fx, k, a2), qval(fx, k, a));
}

proof fn lemma_mm3_row_lt512(x: int, y: int)
    requires
        0 <= x < 9,
        0 <= y < 9,
    ensures
        mm3_row(x, y) < 512,
{
    if x % 3 == y / 3 {
        let s = (3 * (y % 3) + x / 3) as u16;
        assert(s <= 8);
        assert(s <= 8 ==> (1u16 << s) < 512u16) by (bit_vector);
    }
}

/// For <3,3,3>, the rows of the quotient are qmm3_row.
pub proof fn lemma_mm3_quot(ts: Seq<u16>, fx: Seq<u16>, k: int, i: int, y: int)
    requires
        is_mm3(ts),
        0 <= i < 9,
        0 <= y < 9,
    ensures
        qrow(ts, fx, k, i, y) == qmm3_row(fx, k, i, y),
{
    if i < k {
        assert(tcol(ts, y) =~= mm3_col(y)) by {
            assert forall|x: int| 0 <= x < 9 implies #[trigger] tcol(ts, y)[x] == mm3_col(y)[x] by {
                assert(trow(ts, x, y) == mm3_row(x, y));
            }
        }
    }
}

/// The rows that Target::new forms from the entries of quot_tt are the quotient of <3,3,3>.
pub proof fn lemma_quot_target(tt: Seq<u8>, fx: Seq<u16>, k: int, ts2: Seq<u16>)
    requires
        tt.len() == 729,
        0 <= k <= 9,
        fx.len() == 9,
        forall|i: int, y: int, z: int| 0 <= i < 9 && 0 <= y < 9 && 0 <= z < 9 ==> #[trigger] qtt_at(tt, fx, k, i, y, z),
        rows_of(tt, ts2),
    ensures
        forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> is_quot(ts, fx, k, ts2),
{
    assert forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 9 implies #[trigger] trow(ts2, i, y) == qmm3_row(fx, k, i, y) by {
        if i < k {
            assert forall|x: int| 0 <= x < 9 implies #[trigger] mm3_col(y)[x] < 512 by {
                lemma_mm3_row_lt512(x, y);
            }
            lemma_comb_lt512(mm3_col(y), fx[i], 9);
        }
        assert forall|z: int| 0 <= z < 9 implies #[trigger] bit(trow(ts2, i, y), z) == bit(qmm3_row(fx, k, i, y), z) by {
            assert(qtt_at(tt, fx, k, i, y, z));
            assert(bit(ts2[9 * i + y], z) == (tt[81 * i + 9 * y + z] == 1u8));
        }
        assert(ts2[9 * i + y] < 512);
        lemma_eq_bits9(trow(ts2, i, y), qmm3_row(fx, k, i, y));
    }
    assert forall|ts: Seq<u16>| #[trigger] is_mm3(ts) implies is_quot(ts, fx, k, ts2) by {
        assert forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 9 implies #[trigger] trow(ts2, i, y) == qrow(ts, fx, k, i, y) by {
            lemma_mm3_quot(ts, fx, k, i, y);
        }
    }
}

/// One more entry of the quotient keeps the entries before it.
proof fn lemma_qtt_push(tt: Seq<u8>, v: u8, fx: Seq<u16>, k: int, i: int, y: int, z: int)
    requires
        0 <= i < 9,
        0 <= y < 9,
        0 <= z < 9,
        tt.len() == 81 * i + 9 * y + z,
        forall|i2: int, y2: int, z2: int|
            0 <= i2 < 9 && 0 <= y2 < 9 && 0 <= z2 < 9 && 81 * i2 + 9 * y2 + z2 < tt.len() ==> #[trigger] qtt_at(
                tt,
                fx,
                k,
                i2,
                y2,
                z2,
            ),
        v <= 1u8,
        (v == 1u8) == bit(qmm3_row(fx, k, i, y), z),
    ensures
        forall|i2: int, y2: int, z2: int|
            0 <= i2 < 9 && 0 <= y2 < 9 && 0 <= z2 < 9 && 81 * i2 + 9 * y2 + z2 < tt.len() + 1 ==> #[trigger] qtt_at(
                tt.push(v),
                fx,
                k,
                i2,
                y2,
                z2,
            ),
{
    assert forall|i2: int, y2: int, z2: int|
        0 <= i2 < 9 && 0 <= y2 < 9 && 0 <= z2 < 9 && 81 * i2 + 9 * y2 + z2 < tt.len() + 1 implies #[trigger] qtt_at(
        tt.push(v),
        fx,
        k,
        i2,
        y2,
        z2,
    ) by {
        if 81 * i2 + 9 * y2 + z2 < tt.len() {
            assert(qtt_at(tt, fx, k, i2, y2, z2));
            assert(tt.push(v)[81 * i2 + 9 * y2 + z2] == tt[81 * i2 + 9 * y2 + z2]);
        } else {
            assert(i2 == i && y2 == y && z2 == z);
        }
    }
}

// ---------------------------------------------------------------- the exec code of the map and the target

/// Row y of slice x of <3,3,3>.
fn mm3_row_exec(x: usize, y: usize) -> (v: u16)
    requires
        x < 9,
        y < 9,
    ensures
        v == mm3_row(x as int, y as int),
{
    if x % 3 == y / 3 {
        let s = (3 * (y % 3) + x / 3) as u16;
        1u16 << s
    } else {
        0u16
    }
}

/// The 729 entries of the quotient of <3,3,3> (ipenum's tt with --E).
#[verifier::loop_isolation(false)]
pub fn quot_tt(fx: &Vec<u16>, k: usize) -> (tt: Vec<u8>)
    requires
        fx.len() == 9,
        k <= 9,
    ensures
        tt.len() == 729,
        forall|j: int| 0 <= j < 729 ==> #[trigger] tt[j] <= 1u8,
        forall|i: int, y: int, z: int|
            0 <= i < 9 && 0 <= y < 9 && 0 <= z < 9 ==> #[trigger] qtt_at(tt@, fx@, k as int, i, y, z),
{
    let mut tt: Vec<u8> = Vec::new();
    for i in 0..9usize
        invariant
            fx.len() == 9,
            k <= 9,
            tt.len() == 81 * i,
            forall|j: int| 0 <= j < tt.len() ==> #[trigger] tt[j] <= 1u8,
            forall|i2: int, y2: int, z2: int|
                0 <= i2 < 9 && 0 <= y2 < 9 && 0 <= z2 < 9 && 81 * i2 + 9 * y2 + z2 < tt.len() ==> #[trigger] qtt_at(
                    tt@,
                    fx@,
                    k as int,
                    i2,
                    y2,
                    z2,
                ),
    {
        for y in 0..9usize
            invariant
                fx.len() == 9,
                k <= 9,
                i < 9,
                tt.len() == 81 * i + 9 * y,
                forall|j: int| 0 <= j < tt.len() ==> #[trigger] tt[j] <= 1u8,
                forall|i2: int, y2: int, z2: int|
                    0 <= i2 < 9 && 0 <= y2 < 9 && 0 <= z2 < 9 && 81 * i2 + 9 * y2 + z2 < tt.len() ==> #[trigger] qtt_at(
                        tt@,
                        fx@,
                        k as int,
                        i2,
                        y2,
                        z2,
                    ),
        {
            let mut row: u16 = 0;
            if i < k {
                let f = fx[i];
                for x in 0..9usize
                    invariant
                        y < 9,
                        row == comb(mm3_col(y as int), f, x as int),
                {
                    if (f >> (x as u16)) & 1 == 1 {
                        row = row ^ mm3_row_exec(x, y);
                    } else {
                        proof {
                            assert(row ^ 0u16 == row) by (bit_vector);
                        }
                    }
                }
            }
            assert(row == qmm3_row(fx@, k as int, i as int, y as int));
            for z in 0..9usize
                invariant
                    fx.len() == 9,
                    k <= 9,
                    i < 9,
                    y < 9,
                    row == qmm3_row(fx@, k as int, i as int, y as int),
                    tt.len() == 81 * i + 9 * y + z,
                    forall|j: int| 0 <= j < tt.len() ==> #[trigger] tt[j] <= 1u8,
                    forall|i2: int, y2: int, z2: int|
                        0 <= i2 < 9 && 0 <= y2 < 9 && 0 <= z2 < 9 && 81 * i2 + 9 * y2 + z2 < tt.len() ==> #[trigger] qtt_at(
                            tt@,
                            fx@,
                            k as int,
                            i2,
                            y2,
                            z2,
                        ),
            {
                let zz = z as u16;
                let v = ((row >> zz) & 1) as u8;
                proof {
                    assert(((row >> zz) & 1u16) <= 1u16) by (bit_vector);
                    lemma_qtt_push(tt@, v, fx@, k as int, i as int, y as int, z as int);
                }
                tt.push(v);
            }
        }
    }
    tt
}

/// ipenum's map modulo E (classes/ipenum.rs, main): a reduced basis of E, the coordinates outside its pivots, and
/// lt(a) = the coordinates outside the pivots of a reduced by the basis.  It returns the functionals of lt, fx[i]
/// with bit x when bit i of lt(e_x) is set, and their number k.  Nothing is proved of them here: `IpLeaf::new`
/// checks the property that the proofs need.
#[verifier::loop_isolation(false)]
fn quot_functionals(e: &Vec<u16>) -> (out: (Vec<u16>, usize))
    requires
        forall|j: int| 0 <= j < e.len() ==> #[trigger] e[j] < 512,
    ensures
        out.0.len() == 9,
        out.1 <= 9,
{
    // the reduced basis: pivot bp[t] and vector bv[t]
    let mut bp: Vec<u16> = Vec::new();
    let mut bv: Vec<u16> = Vec::new();
    for j in 0..e.len()
        invariant
            bp.len() == bv.len(),
            forall|j2: int| 0 <= j2 < e.len() ==> #[trigger] e[j2] < 512,
            forall|t: int| 0 <= t < bp.len() ==> #[trigger] bp[t] < 9,
            forall|t: int| 0 <= t < bv.len() ==> #[trigger] bv[t] < 512,
    {
        let mut v = e[j];
        let nb = bv.len();
        for t in 0..nb
            invariant
                nb == bv.len(),
                bp.len() == bv.len(),
                v < 512,
                forall|t2: int| 0 <= t2 < bp.len() ==> #[trigger] bp[t2] < 9,
                forall|t2: int| 0 <= t2 < bv.len() ==> #[trigger] bv[t2] < 512,
        {
            if (v >> bp[t]) & 1 == 1 {
                let w = bv[t];
                proof {
                    assert(v < 512u16 && w < 512u16 ==> (v ^ w) < 512u16) by (bit_vector);
                }
                v = v ^ w;
            }
        }
        if v != 0 {
            // the pivot: the highest bit of v (ipenum: 15 - leading_zeros)
            let mut p: u16 = 0;
            for x in 0..9u16
                invariant
                    p < 9,
            {
                if (v >> x) & 1 == 1 {
                    p = x;
                }
            }
            for t in 0..nb
                invariant
                    nb == bv.len(),
                    bp.len() == bv.len(),
                    v < 512,
                    p < 9,
                    forall|t2: int| 0 <= t2 < bp.len() ==> #[trigger] bp[t2] < 9,
                    forall|t2: int| 0 <= t2 < bv.len() ==> #[trigger] bv[t2] < 512,
            {
                let w = bv[t];
                if (w >> p) & 1 == 1 {
                    proof {
                        assert(v < 512u16 && w < 512u16 ==> (w ^ v) < 512u16) by (bit_vector);
                    }
                    bv.set(t, w ^ v);
                }
            }
            bp.push(p);
            bv.push(v);
        }
    }
    // the coordinates outside the pivots, in increasing order
    let mut comp: Vec<u16> = Vec::new();
    for x in 0..9u16
        invariant
            comp.len() <= x,
            forall|i: int| 0 <= i < comp.len() ==> #[trigger] comp[i] < 9,
    {
        let mut piv = false;
        for t in 0..bp.len() {
            if bp[t] == x {
                piv = true;
            }
        }
        if !piv {
            comp.push(x);
        }
    }
    let k = comp.len();
    // fx[i] has bit x when bit i of lt(e_x) is set
    let mut fx: Vec<u16> = Vec::new();
    for i in 0..9usize
        invariant
            fx.len() == i,
    {
        fx.push(0u16);
    }
    for x in 0..9u16
        invariant
            fx.len() == 9,
            k == comp.len(),
            k <= 9,
            bp.len() == bv.len(),
            forall|t: int| 0 <= t < bp.len() ==> #[trigger] bp[t] < 9,
            forall|i: int| 0 <= i < comp.len() ==> #[trigger] comp[i] < 9,
    {
        let mut r: u16 = 1u16 << x;
        for t in 0..bv.len()
            invariant
                bp.len() == bv.len(),
                forall|t2: int| 0 <= t2 < bp.len() ==> #[trigger] bp[t2] < 9,
        {
            if (r >> bp[t]) & 1 == 1 {
                r = r ^ bv[t];
            }
        }
        for i in 0..k
            invariant
                fx.len() == 9,
                k == comp.len(),
                k <= 9,
                x < 9,
                forall|i2: int| 0 <= i2 < comp.len() ==> #[trigger] comp[i2] < 9,
        {
            if (r >> comp[i]) & 1 == 1 {
                let f = fx[i];
                fx.set(i, f | (1u16 << x));
            }
        }
    }
    (fx, k)
}

/// The image of a, computed by its bits.
#[verifier::loop_isolation(false)]
pub fn qval_exec(fx: &Vec<u16>, k: usize, a: u16) -> (q: u16)
    requires
        fx.len() == 9,
        k <= 9,
    ensures
        q == qval(fx@, k as int, a),
{
    let mut q: u16 = 0;
    for i in 0..k
        invariant
            fx.len() == 9,
            k <= 9,
            q == mask_of(qbits(fx@, a), 0, i as int),
    {
        if dot_exec(a, fx[i]) {
            q = q ^ (1u16 << (i as u16));
        } else {
            proof {
                assert(q ^ 0u16 == q) by (bit_vector);
            }
        }
    }
    q
}

/// Does the map send e to 0?
#[verifier::loop_isolation(false)]
fn kills_exec(fx: &Vec<u16>, k: usize, e: u16) -> (ok: bool)
    requires
        fx.len() == 9,
        k <= 9,
    ensures
        ok == kills(fx@, k as int, e),
{
    for i in 0..k
        invariant
            fx.len() == 9,
            k <= 9,
            forall|i2: int| 0 <= i2 < i ==> !#[trigger] dot(e, fx@[i2]),
    {
        if dot_exec(e, fx[i]) {
            assert(dot(e, fx@[i as int]));
            return false;
        }
    }
    true
}

/// The rows of the 0/1 entries tt: bit z of row 9 x + y is entry (x, y, z) (as Target::new makes them).
#[verifier::loop_isolation(false)]
pub fn rows_from_tt(tt: &Vec<u8>) -> (rows: Vec<u16>)
    requires
        tt.len() == 729,
        forall|i: int| 0 <= i < 729 ==> #[trigger] tt[i] <= 1,
    ensures
        forall|ts: Seq<u16>| #[trigger] rows_of(tt@, ts) ==> rows@ == ts,
{
    let mut rows: Vec<u16> = Vec::new();
    for j in 0..81usize
        invariant
            tt.len() == 729,
            rows.len() == j,
            forall|j2: int, z: int| 0 <= j2 < j && 0 <= z < 9 ==> #[trigger] bit(rows[j2], z) == (tt[9 * j2 + z] == 1u8),
            forall|j2: int| 0 <= j2 < j ==> #[trigger] rows[j2] < 512,
    {
        let mut v: u16 = 0;
        proof {
            assert(0u16 < (1u16 << 0u16)) by (bit_vector);
        }
        for z in 0..9usize
            invariant
                tt.len() == 729,
                j < 81,
                v < (1u16 << (z as u16)),
                forall|z2: int| 0 <= z2 < z ==> #[trigger] bit(v, z2) == (tt[9 * j + z2] == 1u8),
        {
            let ghost v0 = v;
            let zz = z as u16;
            if tt[9 * j + z] == 1 {
                v = v | (1u16 << zz);
            }
            proof {
                assert(zz < 9 && v0 < (1u16 << zz) ==> ((v0 | (1u16 << zz)) < (1u16 << (zz + 1)) && v0 < (1u16 << (zz + 1)))) by (bit_vector);
                assert(zz < 9 ==> (((v0 | (1u16 << zz)) >> zz) & 1u16 == 1u16)) by (bit_vector);
                assert(zz < 9 && v0 < (1u16 << zz) ==> ((v0 >> zz) & 1u16 == 0u16)) by (bit_vector);
                assert forall|z2: int| 0 <= z2 < z implies #[trigger] bit(v, z2) == (tt[9 * j + z2] == 1u8) by {
                    let t2 = z2 as u16;
                    assert(t2 < zz && zz < 9 ==> (((v0 | (1u16 << zz)) >> t2) & 1u16 == (v0 >> t2) & 1u16)) by (bit_vector);
                    assert(bit(v0, z2) == (tt[9 * j + z2] == 1u8));
                }
            }
        }
        proof {
            assert(v < (1u16 << 9u16) ==> v < 512) by (bit_vector);
        }
        rows.push(v);
    }
    proof {
        assert forall|ts: Seq<u16>| #[trigger] rows_of(tt@, ts) implies rows@ == ts by {
            assert forall|i: int| 0 <= i < 81 implies rows@[i] == ts[i] by {
                let x = i / 9;
                let y = i % 9;
                assert(i == 9 * x + y);
                assert forall|z: int| 0 <= z < 16 implies #[trigger] bit(rows@[i], z) == bit(ts[i], z) by {
                    if z < 9 {
                        assert(bit(ts[9 * x + y], z) == (tt@[81 * x + 9 * y + z] == 1u8));
                        assert(81 * x + 9 * y + z == 9 * i + z);
                    } else {
                        let p = rows@[i];
                        let q = ts[i];
                        let tz = z as u16;
                        assert(p < 512 && 9 <= tz && tz < 16 ==> (p >> tz) & 1u16 == 0u16) by (bit_vector);
                        assert(q < 512 && 9 <= tz && tz < 16 ==> (q >> tz) & 1u16 == 0u16) by (bit_vector);
                    }
                }
                lemma_u16_ext(rows@[i], ts[i]);
            }
            assert(rows@ =~= ts);
        }
    }
    rows
}

// ---------------------------------------------------------------- the leaf

/// The instance of a leaf: the value of each of its elements.
pub open spec fn inst_of(ival: Seq<u16>, s: Seq<int>) -> Seq<u16> {
    Seq::new(s.len(), |t: int| ival[s[t]])
}

/// What ipenum's leaf needs with --complete: the kernel on the quotient target, the value of each element in the
/// instance, the hard list and the statistics.
pub struct IpLeaf {
    /// The verified kernel on the quotient of <3,3,3>.
    pub kern: Kern,
    /// The value of each element in the instance: the image modulo E of the vector of its label.
    pub ival: Vec<u16>,
    /// The instance of the current leaf.
    pub inst: Vec<u16>,
    /// The leaves that the kernel did not refute (a scheme found, or over the node limit), as their elements.
    pub hard: Vec<Vec<u16>>,
    /// The completion search runs at the leaves (ipenum's --complete).
    pub complete: bool,
    /// ipenum's statistics: refuted, completed, over the node limit, the kernel's nodes, leaves with at most one
    /// node of the kernel.
    pub n_unsat: u64,
    pub n_sat: u64,
    pub n_abort: u64,
    pub kn_nodes: u64,
    pub n_le1: u64,
    /// The functionals of the map modulo E, and their number.
    pub fx: Ghost<Seq<u16>>,
    pub k: Ghost<int>,
    /// The leaves of the hard list.
    pub hset: Ghost<Set<Seq<int>>>,
    /// ipenum's check value: the sum over the leaves of the FNV-1a hash of the vectors of their labels.
    pub hash: u64,
    /// The vector of the label of each element, for the check value.
    pub evec: Vec<u32>,
    /// ipenum's --split D (0: none): the search stops at the nodes of depth D and lists them as jobs.
    pub split: usize,
    /// The nodes of depth D, as their elements, in the order of the search.
    pub jobs: Vec<Vec<u16>>,
    /// The jobs, as a set.
    pub jset: Ghost<Set<Seq<int>>>,
    /// The rows of the kernel's target (stage 7: the check of the symmetries reads them).
    pub trows: Vec<u16>,
    /// The schemes that the kernel found (ipenum_v --schemes-out), the first `keep` of them: scheme i is the leaf
    /// found_set[i] as its elements, with the kernel's second and third factors found_b[i] and found_c[i] in the order
    /// of the elements.  Data only: the driver checks each scheme with `check_scheme` (scheme.rs) before it writes
    /// it.  (Three lists of the type of `hard`: with one list of triples, a proof in main_search.rs failed.)
    pub found_set: Vec<Vec<u16>>,
    pub found_b: Vec<Vec<u16>>,
    pub found_c: Vec<Vec<u16>>,
    /// The most schemes to keep (0, the default: none).
    pub keep: usize,
}

/// s is in the hard list.
pub open spec fn hard_has(hard: Seq<Vec<u16>>, s: Seq<int>) -> bool {
    exists|i: int| 0 <= i < hard.len() && as_ints(#[trigger] hard[i]@) == s
}

/// s is in the list of jobs.
pub open spec fn jobs_has(jobs: Seq<Vec<u16>>, s: Seq<int>) -> bool {
    exists|i: int| 0 <= i < jobs.len() && as_ints(#[trigger] jobs[i]@) == s
}

impl IpLeaf {
    /// The kernel ready for an instance, the values of the elements, and the hard list.  Opaque: the search only
    /// passes it on.
    #[verifier::opaque]
    pub open spec fn inv(&self, md: &IpModel) -> bool {
        &&& self.kern.tg.target_ok()
        &&& self.kern.res.len() == self.kern.tg.xl
        &&& self.kern.rest.len() == self.kern.tg.xl
        &&& self.kern.u.len() == self.kern.tg.xl
        &&& self.kern.killer.len() == 33
        &&& self.kern.cache_root()
        &&& self.ival.len() == md.nx
        &&& forall|x: int| 0 <= x < md.nx ==> 1 <= #[trigger] self.ival[x] < self.kern.tg.xl
        &&& self.complete ==> md.r <= 32
        &&& forall|s: Seq<int>| #[trigger] self.hset@.contains(s) ==> hard_has(self.hard@, s)
        &&& self.evec.len() == md.nx
        &&& self.split > 0 ==> !self.complete
        &&& forall|s: Seq<int>| #[trigger] self.jset@.contains(s) ==> jobs_has(self.jobs@, s)
        &&& self.trows@ == self.kern.tg.ts@
    }

    /// The parts that the search keeps; the hard list only grows.  Opaque, as inv.
    #[verifier::opaque]
    pub open spec fn same(&self, o: &IpLeaf) -> bool {
        &&& self.kern.tg == o.kern.tg
        &&& self.ival@ == o.ival@
        &&& self.complete == o.complete
        &&& self.fx@ == o.fx@
        &&& self.k@ == o.k@
        &&& o.hset@.subset_of(self.hset@)
        &&& self.split == o.split
        &&& o.jset@.subset_of(self.jset@)
    }

    /// The instance of s has no completion on the kernel's target, or s is in the hard list.
    pub open spec fn done(&self, s: Seq<int>) -> bool {
        !has_completion(self.kern.tg.ts@, inst_of(self.ival@, s)) || self.hset@.contains(s)
    }

    /// With a split: the first D elements of s are a job.
    pub open spec fn in_job(&self, s: Seq<int>) -> bool {
        &&& self.split <= s.len()
        &&& self.jset@.contains(s.subrange(0, self.split as int))
    }

    /// The map, the target and the values as `new` makes them, from the labels of the elements (elab), the vectors
    /// of the labels (vecs) and the vectors e spanning E.
    pub open spec fn meaning(&self, elab: Seq<u16>, vecs: Seq<u32>, e: Seq<u16>) -> bool {
        &&& 1 <= self.k@ <= 9
        &&& self.fx@.len() == 9
        &&& forall|j: int| 0 <= j < e.len() ==> kills(self.fx@, self.k@, #[trigger] e[j])
        &&& forall|ts: Seq<u16>| #[trigger] is_mm3(ts) ==> is_quot(ts, self.fx@, self.k@, self.kern.tg.ts@)
        &&& forall|x: int| 0 <= x < self.ival.len() ==> (#[trigger] elab[x] as int) < vecs.len() && vecs[elab[x] as int] < 512
        &&& forall|x: int| 0 <= x < self.ival.len() ==> #[trigger] self.ival[x] == qval(
            self.fx@,
            self.k@,
            vecs[elab[x] as int] as u16,
        )
    }

    /// ipenum's --complete --E: the map modulo E, the quotient of <3,3,3> as the kernel's target (with the
    /// symmetry, as ipenum), the node limit, and the value of every element.  None when a vector of E or of a label
    /// is 0 or not below 512, when the map does not send every vector of E to 0, when E spans every coordinate,
    /// when an element's value is 0 (its label lies in E), or when r is above 32.
    #[verifier::loop_isolation(false)]
    pub fn new(md: &IpModel, elab: &Vec<u16>, vecs: &Vec<u32>, e: &Vec<u16>, maxnodes: u64) -> (res: Option<IpLeaf>)
        requires
            elab.len() == md.nx,
        ensures
            res matches Some(lf) ==> {
                &&& lf.inv(md)
                &&& lf.complete
                &&& lf.hard.len() == 0
                &&& lf.hset@ == Set::<Seq<int>>::empty()
                &&& lf.meaning(elab@, vecs@, e@)
                &&& lf.split == 0
            },
    {
        if md.r > 32 {
            return None;
        }
        for j in 0..e.len()
            invariant
                forall|j2: int| 0 <= j2 < j ==> #[trigger] e[j2] < 512,
        {
            if e[j] >= 512 {
                return None;
            }
        }
        let (fx, k) = quot_functionals(e);
        if k == 0 {
            return None;
        }
        for j in 0..e.len()
            invariant
                fx.len() == 9,
                k <= 9,
                forall|j2: int| 0 <= j2 < j ==> kills(fx@, k as int, #[trigger] e[j2]),
        {
            if !kills_exec(&fx, k, e[j]) {
                return None;
            }
        }
        // the values of the elements
        let xl: usize = 1usize << (k as usize);
        proof {
            assert(1 <= k <= 9 ==> 2 <= (1usize << (k as usize)) <= 512) by (bit_vector);
        }
        let nx = md.nx;
        let mut ival: Vec<u16> = Vec::new();
        let mut evec: Vec<u32> = Vec::new();
        for x in 0..nx
            invariant
                nx == md.nx,
                elab.len() == nx,
                fx.len() == 9,
                1 <= k <= 9,
                2 <= xl <= 512,
                ival.len() == x,
                evec.len() == x,
                forall|x2: int| 0 <= x2 < x ==> 1 <= #[trigger] ival[x2] < xl,
                forall|x2: int| 0 <= x2 < x ==> (#[trigger] elab@[x2] as int) < vecs@.len() && vecs[elab[x2] as int] < 512,
                forall|x2: int| 0 <= x2 < x ==> #[trigger] ival[x2] == qval(fx@, k as int, vecs[elab[x2] as int] as u16),
        {
            let l = elab[x] as usize;
            if l >= vecs.len() {
                return None;
            }
            let v = vecs[l];
            if v == 0 || v >= 512 {
                return None;
            }
            let q = qval_exec(&fx, k, v as u16);
            if q == 0 || q as usize >= xl {
                return None;
            }
            let ghost ival0 = ival@;
            ival.push(q);
            evec.push(v);
            proof {
                assert(v == vecs@[elab@[x as int] as int]);
                assert forall|x2: int| 0 <= x2 < x + 1 implies #[trigger] ival[x2] == qval(
                    fx@,
                    k as int,
                    vecs[elab[x2] as int] as u16,
                ) by {
                    if x2 < x {
                        assert(ival[x2] == ival0[x2]);
                    }
                }
            }
        }
        // the quotient target and the kernel
        let tt = quot_tt(&fx, k);
        let trows = rows_from_tt(&tt);
        let t = Target::new(&tt, xl, true);
        proof {
            lemma_quot_target(tt@, fx@, k as int, t.ts@);
        }
        let mut kern = Kern::new(t);
        let ghost k0 = kern;
        kern.maxnodes = maxnodes;
        proof {
            k0.lemma_cache_same(&kern);
        }
        let lf = IpLeaf {
            kern,
            ival,
            inst: Vec::new(),
            hard: Vec::new(),
            complete: true,
            n_unsat: 0,
            n_sat: 0,
            n_abort: 0,
            kn_nodes: 0,
            n_le1: 0,
            fx: Ghost(fx@),
            k: Ghost(k as int),
            hset: Ghost(Set::empty()),
            hash: 0,
            evec,
            split: 0,
            jobs: Vec::new(),
            jset: Ghost(Set::empty()),
            trows,
            found_set: Vec::new(),
            found_b: Vec::new(),
            found_c: Vec::new(),
            keep: 0,
        };
        proof {
            reveal(IpLeaf::inv);
            assert(lf.kern.tg == t);
            assert(lf.inv(md));
            assert(lf.meaning(elab@, vecs@, e@));
        }
        Some(lf)
    }

    /// A leaf on given target rows and values (the threads of the theorem run: each builds its own kernel on the
    /// target of the main leaf).  None when the rows, the values, xl or r break a rule of the kernel.
    #[verifier::loop_isolation(false)]
    pub fn from_parts(md: &IpModel, trows: &Vec<u16>, ival: &Vec<u16>, evec: &Vec<u32>, xl: usize, maxnodes: u64) -> (res: Option<IpLeaf>)
        ensures
            res matches Some(lf) ==> {
                &&& lf.inv(md)
                &&& lf.complete
                &&& lf.split == 0
                &&& lf.kern.tg.ts@ == trows@
                &&& lf.ival@ == ival@
                &&& lf.hard.len() == 0
                &&& lf.hset@ == Set::<Seq<int>>::empty()
            },
    {
        if md.r > 32 || trows.len() != 81 || xl < 2 || xl > 512 || ival.len() != md.nx || evec.len() != md.nx {
            return None;
        }
        for i in 0..81usize
            invariant
                trows.len() == 81,
                forall|i2: int| 0 <= i2 < i ==> #[trigger] trows[i2] < 512,
        {
            if trows[i] >= 512 {
                return None;
            }
        }
        let nx = md.nx;
        for x in 0..nx
            invariant
                nx == md.nx,
                ival.len() == nx,
                forall|x2: int| 0 <= x2 < x ==> 1 <= #[trigger] ival[x2] < xl,
        {
            if ival[x] == 0 || ival[x] as usize >= xl {
                return None;
            }
        }
        // the entries: tt[81 x + 9 y + z] is bit z of row 9 x + y
        let mut tt: Vec<u8> = Vec::new();
        for i in 0..729usize
            invariant
                trows.len() == 81,
                tt.len() == i,
                forall|i2: int| 0 <= i2 < i ==> #[trigger] tt[i2] <= 1u8,
                forall|i2: int| 0 <= i2 < i ==> (#[trigger] tt[i2] == 1u8) == bit(trows[i2 / 9], i2 % 9),
        {
            let row = trows[i / 9];
            let z = (i % 9) as u16;
            let v: u8 = if (row >> z) & 1 == 1 { 1 } else { 0 };
            tt.push(v);
        }
        proof {
            assert forall|x: int, y: int, z: int| 0 <= x < 9 && 0 <= y < 9 && 0 <= z < 9 implies #[trigger] bit(trows@[9 * x + y], z)
                == (tt@[81 * x + 9 * y + z] == 1u8) by {
                let i = 81 * x + 9 * y + z;
                assert(i / 9 == 9 * x + y && i % 9 == z);
            }
            assert(rows_of(tt@, trows@));
        }
        let rows = rows_from_tt(&tt);
        let t = Target::new(&tt, xl, true);
        proof {
            assert(rows@ == t.ts@);
            assert(rows@ == trows@);
        }
        let mut kern = Kern::new(t);
        let ghost k0 = kern;
        kern.maxnodes = maxnodes;
        proof {
            k0.lemma_cache_same(&kern);
        }
        let lf = IpLeaf {
            kern,
            ival: ival.clone(),
            inst: Vec::new(),
            hard: Vec::new(),
            complete: true,
            n_unsat: 0,
            n_sat: 0,
            n_abort: 0,
            kn_nodes: 0,
            n_le1: 0,
            fx: Ghost(Seq::empty()),
            k: Ghost(0),
            hset: Ghost(Set::empty()),
            hash: 0,
            evec: evec.clone(),
            split: 0,
            jobs: Vec::new(),
            jset: Ghost(Set::empty()),
            trows: rows,
            found_set: Vec::new(),
            found_b: Vec::new(),
            found_c: Vec::new(),
            keep: 0,
        };
        proof {
            reveal(IpLeaf::inv);
        }
        Some(lf)
    }

    /// Without --complete: the leaves are only counted.  The kernel is that of a trivial target and is not called.
    #[verifier::loop_isolation(false)]
    pub fn counting(md: &IpModel, elab: &Vec<u16>, vecs: &Vec<u32>) -> (lf: IpLeaf)
        requires
            elab.len() == md.nx,
        ensures
            lf.inv(md),
            !lf.complete,
            lf.hard.len() == 0,
            lf.split == 0,
            lf.jobs.len() == 0,
    {
        let mut tt: Vec<u8> = Vec::new();
        for j in 0..729usize
            invariant
                tt.len() == j,
                forall|j2: int| 0 <= j2 < j ==> #[trigger] tt[j2] <= 1u8,
        {
            tt.push(0u8);
        }
        let trows = rows_from_tt(&tt);
        let t = Target::new(&tt, 2, false);
        let kern = Kern::new(t);
        let nx = md.nx;
        let mut ival: Vec<u16> = Vec::new();
        for x in 0..nx
            invariant
                ival.len() == x,
                forall|x2: int| 0 <= x2 < x ==> #[trigger] ival[x2] == 1u16,
        {
            ival.push(1u16);
        }
        let mut evec: Vec<u32> = Vec::new();
        for x in 0..nx
            invariant
                nx == md.nx,
                elab.len() == nx,
                evec.len() == x,
        {
            let l = elab[x] as usize;
            evec.push(if l < vecs.len() { vecs[l] } else { 0 });
        }
        let lf = IpLeaf {
            kern,
            ival,
            inst: Vec::new(),
            hard: Vec::new(),
            complete: false,
            n_unsat: 0,
            n_sat: 0,
            n_abort: 0,
            kn_nodes: 0,
            n_le1: 0,
            fx: Ghost(Seq::empty()),
            k: Ghost(0),
            hset: Ghost(Set::empty()),
            hash: 0,
            evec,
            split: 0,
            jobs: Vec::new(),
            jset: Ghost(Set::empty()),
            trows,
            found_set: Vec::new(),
            found_b: Vec::new(),
            found_c: Vec::new(),
            keep: 0,
        };
        proof {
            reveal(IpLeaf::inv);
        }
        lf
    }

    /// The top search of ipenum's --split D, for 0 < D < r: the leaves are not reached, the nodes of depth D are
    /// listed as jobs.
    pub fn splitter(md: &IpModel, elab: &Vec<u16>, vecs: &Vec<u32>, split: usize) -> (lf: IpLeaf)
        requires
            elab.len() == md.nx,
            0 < split < md.r,
        ensures
            lf.inv(md),
            !lf.complete,
            lf.split == split,
            lf.jobs.len() == 0,
    {
        let mut lf = IpLeaf::counting(md, elab, vecs);
        proof {
            reveal(IpLeaf::inv);
        }
        lf.split = split;
        proof {
            reveal(IpLeaf::inv);
        }
        lf
    }

    /// A node of depth D (ipenum's split): its prefix goes to the jobs.
    #[verifier::loop_isolation(false)]
    pub fn job(&mut self, md: &IpModel, set: &Vec<u16>)
        requires
            old(self).inv(md),
            old(self).split > 0,
            set.len() == old(self).split,
        ensures
            final(self).inv(md),
            final(self).same(old(self)),
            final(self).split == old(self).split,
            !final(self).complete,
            final(self).jset@.contains(as_ints(set@)),
    {
        proof {
            reveal(IpLeaf::inv);
            reveal(IpLeaf::same);
        }
        let ghost s = as_ints(set@);
        let ghost jset0 = self.jset@;
        let ghost jobs0 = self.jobs@;
        let n = set.len();
        let mut h: Vec<u16> = Vec::new();
        for t in 0..n
            invariant
                n == set.len(),
                h@ == set@.subrange(0, t as int),
        {
            h.push(set[t]);
            proof {
                assert(h@ =~= set@.subrange(0, t + 1));
            }
        }
        self.jobs.push(h);
        proof {
            assert(h@ =~= set@);
            let n0 = jobs0.len() as int;
            assert(self.jobs@ == jobs0.push(h));
            assert(as_ints(self.jobs@[n0]@) == s);
            assert(jobs_has(self.jobs@, s));
            assert forall|s2: Seq<int>| #[trigger] jset0.insert(s).contains(s2) implies jobs_has(self.jobs@, s2) by {
                if s2 != s {
                    assert(jset0.contains(s2));
                    assert(jobs_has(jobs0, s2));
                    let i = choose|i: int| 0 <= i < jobs0.len() && as_ints(#[trigger] jobs0[i]@) == s2;
                    assert(self.jobs@[i] == jobs0[i]);
                }
            }
            self.jset = Ghost(jset0.insert(s));
        }
    }

    /// ipenum's leaf with --complete: the instance of the leaf (the value of each of its elements), the verified
    /// kernel, the statistics.  A leaf that the kernel does not refute goes to the hard list.
    #[verifier::loop_isolation(false)]
    pub fn leaf(&mut self, md: &IpModel, set: &Vec<u16>)
        requires
            old(self).inv(md),
            set.len() == md.r,
            forall|t: int| 0 <= t < set.len() ==> (#[trigger] set[t] as int) < md.nx,
        ensures
            final(self).inv(md),
            final(self).same(old(self)),
            final(self).split == old(self).split,
            final(self).complete ==> final(self).done(as_ints(set@)),
    {
        proof {
            reveal(IpLeaf::inv);
            reveal(IpLeaf::same);
        }
        // ipenum's check value: FNV-1a over the vectors of the labels
        let mut hv: u64 = 0xcbf29ce484222325;
        for t in 0..set.len()
            invariant
                self.evec.len() == md.nx,
                forall|t2: int| 0 <= t2 < set.len() ==> (#[trigger] set[t2] as int) < md.nx,
        {
            hv = (hv ^ self.evec[set[t] as usize] as u64).wrapping_mul(0x100000001b3);
        }
        self.hash = self.hash.wrapping_add(hv);
        if !self.complete {
            return;
        }
        let ghost s = as_ints(set@);
        let ghost hset0 = self.hset@;
        let ghost hard0 = self.hard@;
        let r = set.len();
        // the instance, in the vector of the last leaf
        let mut inst: Vec<u16> = Vec::new();
        std::mem::swap(&mut inst, &mut self.inst);
        inst.clear();
        for t in 0..r
            invariant
                r == set.len(),
                inst.len() == t,
                forall|t2: int| 0 <= t2 < t ==> #[trigger] inst[t2] == self.ival[set[t2] as int],
        {
            let v = self.ival[set[t] as usize];
            inst.push(v);
        }
        proof {
            assert(inst@ =~= inst_of(self.ival@, s));
            assert forall|l: int| 0 <= l < inst.len() implies 1 <= #[trigger] inst[l] < self.kern.tg.xl by {
                assert(inst[l] == self.ival[set[l] as int]);
            }
        }
        let ghost ts0 = self.kern.tg.ts@;
        let ghost inst0 = inst@;
        let v = self.kern.solve_noroot(&inst);
        std::mem::swap(&mut inst, &mut self.inst);
        self.kn_nodes = self.kn_nodes.wrapping_add(self.kern.nodes);
        if self.kern.nodes <= 1 {
            self.n_le1 = self.n_le1.wrapping_add(1);
        }
        if v <= 2 {
            self.n_unsat = self.n_unsat.wrapping_add(1);
            proof {
                if has_completion(ts0, inst0) {
                    let (b, c) = choose|b: Seq<u16>, c: Seq<u16>| completion_of(ts0, inst0, b, c);
                    assert(is_decomp32(ts0, inst0, b, c, inst0.len() as int));
                }
                assert(self.hset@ == hset0 && self.hard@ == hard0);
            }
        } else {
            if v == 3 {
                self.n_sat = self.n_sat.wrapping_add(1);
                if self.found_set.len() < self.keep {
                    let sb = self.kern.sol_b.clone();
                    let sc = self.kern.sol_c.clone();
                    self.found_set.push(set.clone());
                    self.found_b.push(sb);
                    self.found_c.push(sc);
                }
            } else {
                self.n_abort = self.n_abort.wrapping_add(1);
            }
            let mut h: Vec<u16> = Vec::new();
            for t in 0..r
                invariant
                    r == set.len(),
                    h@ == set@.subrange(0, t as int),
            {
                h.push(set[t]);
                proof {
                    assert(h@ =~= set@.subrange(0, t + 1));
                }
            }
            self.hard.push(h);
            proof {
                assert(h@ =~= set@);
                let n0 = hard0.len() as int;
                assert(self.hard@ == hard0.push(h));
                assert(as_ints(self.hard@[n0]@) == s);
                assert(hard_has(self.hard@, s));
                assert forall|s2: Seq<int>| #[trigger] hset0.insert(s).contains(s2) implies hard_has(self.hard@, s2) by {
                    if s2 != s {
                        assert(hset0.contains(s2));
                        assert(hard_has(hard0, s2));
                        let i = choose|i: int| 0 <= i < hard0.len() && as_ints(#[trigger] hard0[i]@) == s2;
                        assert(self.hard@[i] == hard0[i]);
                    }
                }
                self.hset = Ghost(hset0.insert(s));
            }
        }
    }
}

/// With the completion search, every leaf reached is refuted or in the hard list; with a split, every leaf extends a
/// job.  Opaque, as IpLeaf::inv.
#[verifier::opaque]
pub open spec fn leaves_done(leaves: ISet<Seq<int>>, lf: &IpLeaf) -> bool {
    &&& lf.complete ==> forall|s: Seq<int>| #[trigger] leaves.contains(s) ==> lf.done(s)
    &&& lf.split > 0 ==> forall|s: Seq<int>| #[trigger] leaves.contains(s) ==> lf.in_job(s)
}

pub proof fn lemma_same_refl(a: &IpLeaf)
    ensures
        a.same(a),
{
    reveal(IpLeaf::same);
}

pub proof fn lemma_same_trans(a: &IpLeaf, b: &IpLeaf, c: &IpLeaf)
    requires
        b.same(a),
        c.same(b),
    ensures
        c.same(a),
{
    reveal(IpLeaf::same);
}

pub proof fn lemma_done_empty(lf: &IpLeaf)
    ensures
        leaves_done(ISet::<Seq<int>>::empty(), lf),
{
    reveal(leaves_done);
}

/// One more leaf, refuted or in the hard list.
pub proof fn lemma_done_insert(leaves: ISet<Seq<int>>, p: Seq<int>, lf: &IpLeaf)
    requires
        leaves_done(leaves, lf),
        lf.complete ==> lf.done(p),
        lf.split > 0 ==> lf.in_job(p),
    ensures
        leaves_done(leaves.insert(p), lf),
{
    reveal(leaves_done);
    if lf.complete {
        assert forall|s: Seq<int>| #[trigger] leaves.insert(p).contains(s) implies lf.done(s) by {
            if s != p {
                assert(leaves.contains(s));
            }
        }
    }
    if lf.split > 0 {
        assert forall|s: Seq<int>| #[trigger] leaves.insert(p).contains(s) implies lf.in_job(s) by {
            if s != p {
                assert(leaves.contains(s));
            }
        }
    }
}

/// The sequences that extend p.
pub open spec fn ext(p: Seq<int>) -> ISet<Seq<int>> {
    ISet::new(|f: Seq<int>| extends(f, p))
}

/// A job: every sequence that extends it counts as reached, and extends a job.
pub proof fn lemma_done_job(leaves: ISet<Seq<int>>, p: Seq<int>, lf0: &IpLeaf, lf1: &IpLeaf)
    requires
        leaves_done(leaves, lf0),
        lf1.same(lf0),
        lf1.split > 0,
        !lf1.complete,
        p.len() == lf1.split,
        lf1.jset@.contains(p),
    ensures
        leaves_done(leaves.union(ext(p)), lf1),
{
    reveal(leaves_done);
    reveal(IpLeaf::same);
    assert forall|s: Seq<int>| #[trigger] leaves.union(ext(p)).contains(s) implies lf1.in_job(s) by {
        if leaves.contains(s) {
            assert(lf0.in_job(s));
        } else {
            assert(ext(p).contains(s));
            assert(extends(s, p));
        }
    }
}

/// A leaf of an earlier state stays done: the target and the values are kept, and the hard list only grows.
pub proof fn lemma_done_mono(leaves: ISet<Seq<int>>, lf0: &IpLeaf, lf1: &IpLeaf)
    requires
        leaves_done(leaves, lf0),
        lf1.same(lf0),
    ensures
        leaves_done(leaves, lf1),
{
    reveal(leaves_done);
    reveal(IpLeaf::same);
    if lf1.complete {
        assert forall|s: Seq<int>| #[trigger] leaves.contains(s) implies lf1.done(s) by {
            assert(lf0.done(s));
            if lf0.hset@.contains(s) {
                assert(lf1.hset@.contains(s));
            }
        }
    }
    if lf1.split > 0 {
        assert forall|s: Seq<int>| #[trigger] leaves.contains(s) implies lf1.in_job(s) by {
            assert(lf0.in_job(s));
        }
    }
}

// ---------------------------------------------------------------- the search with its leaves

/// The search from the root (ipenum's search without jobs): every feasible canonical sequence of elements is a
/// leaf, and with the completion search it is refuted or in the hard list.
pub fn run_search(md: &IpModel, lf: &mut IpLeaf) -> (s: IpSearch)
    requires
        md.model_ok(),
        md.group_ok(),
        old(lf).inv(md),
        old(lf).split == 0,
    ensures
        final(lf).inv(md),
        final(lf).same(old(lf)),
        forall|f: Seq<int>| md.feasible(f) && canonical(md, f) ==> #[trigger] s.leaves@.contains(f),
        final(lf).complete ==> forall|f: Seq<int>| md.feasible(f) && canonical(md, f) ==> #[trigger] final(lf).done(f),
{
    let mut s = IpSearch::new(md);
    let mut cn = IpCanon::new(md);
    proof {
        assert(s.prefix() =~= Seq::<int>::empty());
        lemma_done_empty(lf);
    }
    s.dfs(md, &mut cn, lf, 0);
    proof {
        reveal(leaves_done);
        assert forall|f: Seq<int>| md.feasible(f) && canonical(md, f) implies #[trigger] s.leaves@.contains(f) by {
            assert(f.subrange(0, 0) =~= Seq::<int>::empty());
            assert(extends(f, Seq::<int>::empty()));
        }
        if lf.complete {
            assert forall|f: Seq<int>| md.feasible(f) && canonical(md, f) implies #[trigger] lf.done(f) by {
                assert(s.leaves@.contains(f));
            }
        }
    }
    s
}

/// **The leaves.**  After the search from the root with the completion search, take a solution c over the labels
/// of the IP file (c[l] copies of label l, r in all, every row of the file within its capacity) whose elements
/// eseq(c) are canonical.  Its instance, the images modulo E of the vectors of its labels in the order of the
/// elements (`IpLeaf::meaning`), has no completion on the quotient of <3,3,3>, or eseq(c) is in the hard list.
pub proof fn theorem_leaves(ip: &IpFile, b: &IpBuilt, lf: &IpLeaf, c: Seq<int>)
    requires
        build_ok(ip, b),
        ip.lfeasible(c),
        canonical(&b.md, eseq(&b.md, &b.lay, c)),
        lf.complete,
        forall|f: Seq<int>| b.md.feasible(f) && canonical(&b.md, f) ==> #[trigger] lf.done(f),
    ensures
        lf.done(eseq(&b.md, &b.lay, c)),
{
    theorem_lfeasible(ip, b, c);
}

} // verus!
