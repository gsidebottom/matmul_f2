//! The map modulo a subspace E of the first factors, and the quotient of a target (from ip_leaf.rs of the <3,3,3>
//! crate).
//!
//! - The map modulo E is given by k functionals fx[0..k): bit i of the image of a is dot(a, fx[i]) (`qval`), so the
//!   map is linear.  `quot_functionals` computes the functionals from vectors that span E, as Tomar's mkcompS9 and
//!   ../leafq.py compute the coset coordinates of a label (a reduced basis of E with its pivots at the highest bits,
//!   and the coordinates outside the pivots, in increasing order).
//! - The quotient of a target: row y of slice i is T(fx[i]) for i < k, and zero above (`is_quot`); `quot_rows` builds
//!   the quotient of <3,3,4>.
//! - `lemma_quotient`: a decomposition (a, b, c) of a target gives the decomposition (qval(a), b, c) of its
//!   quotient; `lemma_coset`: two vectors that differ by an element of the span of E have the same image.

use vstd::prelude::*;
use crate::linalg::*;
use crate::top::mm334_row_exec;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, trow, tcol, tx, mask_of, lemma_mask_of_bit, lemma_u16_ext};
#[cfg(verus_keep_ghost)]
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use crate::top::{mm334_row, is_mm334, lemma_mm334_row_lt};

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
    &&& ts2.len() == 108
    &&& forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 12 ==> #[trigger] trow(ts2, i, y) == qrow(ts, fx, k, i, y)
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
    assert forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 12 implies #[trigger] trow(ts2, i, y) == tsum(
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
/// The map modulo E (mkcompS9 of Tomar's archive, ../leafq.py, and ipenum of the <3,3,3> route): a reduced basis of E, the coordinates outside its pivots, and
/// lt(a) = the coordinates outside the pivots of a reduced by the basis.  It returns the functionals of lt, fx[i]
/// with bit x when bit i of lt(e_x) is set, and their number k.  Nothing is proved of them here: `QuotMap::new`
/// checks the properties that the proofs need.
#[verifier::loop_isolation(false)]
pub fn quot_functionals(e: &Vec<u16>) -> (out: (Vec<u16>, usize))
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
pub fn kills_exec(fx: &Vec<u16>, k: usize, e: u16) -> (ok: bool)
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

// ---------------------------------------------------------------- the quotient of <3,3,4>

/// dot(a, X), bit by bit.
pub fn dot_exec(a: u16, xx: u16) -> (r: bool)
    ensures
        r == dot(a, xx),
{
    let mut acc = false;
    for x in 0..9
        invariant
            acc == dotn(a, xx, x as int),
    {
        let ba = (a >> (x as u16)) & 1 == 1;
        let bx = (xx >> (x as u16)) & 1 == 1;
        acc = acc != (ba && bx);
    }
    acc
}

/// Rows y of the nine slices of <3,3,4>.
pub open spec fn mm334_col(y: int) -> Seq<u16> {
    Seq::new(9, |x: int| mm334_row(x, y))
}

/// Row y of slice i of the quotient of <3,3,4>.
pub open spec fn qmm_row(fx: Seq<u16>, k: int, i: int, y: int) -> u16 {
    if i < k {
        comb(mm334_col(y), fx[i], 9)
    } else {
        0u16
    }
}

/// On <3,3,4> the rows of the quotient are those of `qmm_row`.
pub proof fn lemma_mm334_quot(ts: Seq<u16>, fx: Seq<u16>, k: int, i: int, y: int)
    requires
        is_mm334(ts),
        0 <= i < 9,
        0 <= y < 12,
    ensures
        qrow(ts, fx, k, i, y) == qmm_row(fx, k, i, y),
{
    if i < k {
        assert forall|x: int| 0 <= x < 9 implies #[trigger] tcol(ts, y)[x] == mm334_col(y)[x] by {
            assert(trow(ts, x, y) == mm334_row(x, y));
        }
        crate::tight::lemma_comb_agree(tcol(ts, y), mm334_col(y), fx[i], 9);
    }
}

/// The 108 rows of the quotient of <3,3,4> by the map with the functionals fx[0..k).
#[verifier::loop_isolation(false)]
pub fn quot_rows(fx: &Vec<u16>, k: usize) -> (rows: Vec<u16>)
    requires
        fx.len() == 9,
        k <= 9,
    ensures
        rows.len() == 108,
        forall|j: int| 0 <= j < 108 ==> #[trigger] rows[j] < 4096,
        forall|i: int, y: int| 0 <= i < 9 && 0 <= y < 12 ==> #[trigger] trow(rows@, i, y) == qmm_row(fx@, k as int, i, y),
        forall|ts: Seq<u16>| #[trigger] is_mm334(ts) ==> is_quot(ts, fx@, k as int, rows@),
{
    let mut rows: Vec<u16> = Vec::new();
    let mut i: usize = 0;
    while i < 9
        invariant
            i <= 9,
            rows.len() == 12 * i,
            forall|j: int| 0 <= j < rows.len() ==> #[trigger] rows[j] < 4096,
            forall|i2: int, y2: int|
                0 <= i2 < i && 0 <= y2 < 12 ==> #[trigger] rows@[12 * i2 + y2] == qmm_row(fx@, k as int, i2, y2),
        decreases 9 - i,
    {
        let mut y: usize = 0;
        while y < 12
            invariant
                i < 9,
                y <= 12,
                rows.len() == 12 * i + y,
                forall|j: int| 0 <= j < rows.len() ==> #[trigger] rows[j] < 4096,
                forall|i2: int, y2: int|
                    0 <= i2 < i && 0 <= y2 < 12 ==> #[trigger] rows@[12 * i2 + y2] == qmm_row(fx@, k as int, i2, y2),
                forall|y2: int| 0 <= y2 < y ==> #[trigger] rows@[12 * i + y2] == qmm_row(fx@, k as int, i as int, y2),
            decreases 12 - y,
        {
            let mut v: u16 = 0;
            if i < k {
                let f = fx[i];
                let mut x: usize = 0;
                while x < 9
                    invariant
                        x <= 9,
                        y < 12,
                        v == comb(mm334_col(y as int), f, x as int),
                        v < 4096,
                    decreases 9 - x,
                {
                    let w = mm334_row_exec(x, y);
                    if (f >> (x as u16)) & 1 == 1 {
                        proof {
                            assert(v < 4096u16 && w < 4096u16 ==> (v ^ w) < 4096u16) by (bit_vector);
                        }
                        v = v ^ w;
                    } else {
                        proof {
                            assert(v ^ 0u16 == v) by (bit_vector);
                        }
                    }
                    x = x + 1;
                }
            }
            rows.push(v);
            y = y + 1;
        }
        proof {
            assert forall|i2: int, y2: int| 0 <= i2 < i + 1 && 0 <= y2 < 12 implies #[trigger] rows@[12 * i2 + y2]
                == qmm_row(fx@, k as int, i2, y2) by {
                if i2 < i {
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|i2: int, y2: int| 0 <= i2 < 9 && 0 <= y2 < 12 implies #[trigger] trow(rows@, i2, y2) == qmm_row(
            fx@,
            k as int,
            i2,
            y2,
        ) by {
            assert(rows@[12 * i2 + y2] == qmm_row(fx@, k as int, i2, y2));
        }
        assert forall|ts: Seq<u16>| #[trigger] is_mm334(ts) implies is_quot(ts, fx@, k as int, rows@) by {
            assert forall|i2: int, y2: int| 0 <= i2 < 9 && 0 <= y2 < 12 implies #[trigger] trow(rows@, i2, y2) == qrow(
                ts,
                fx@,
                k as int,
                i2,
                y2,
            ) by {
                lemma_mm334_quot(ts, fx@, k as int, i2, y2);
            }
        }
    }
    rows
}

} // verus!
