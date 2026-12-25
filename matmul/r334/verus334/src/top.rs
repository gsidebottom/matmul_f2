//! The statement of the route: the matrix multiplication tensor <3,3,4> over F2 has no decomposition with 27 terms
//! or fewer.
//!
//! <3,3,4> is the tensor of the product of a 3x3 matrix and a 3x4 matrix: the sum over i < 3, j < 3, k < 4 of
//! e_ij (x) e_jk (x) e_ki.  A first factor is a 3x3 matrix, a 9-bit vector: bit 3 i + j is its entry (i, j).  A second
//! factor is a 3x4 matrix, a 12-bit vector: bit 4 j + k is its entry (j, k).  A third factor is a 4x3 matrix, a 12-bit
//! vector: bit 3 k + i is its entry (k, i).  These are the coordinates of Tomar's programs and of ../ccore.rs
//! (x = 3 i + j, y = 4 j + k, z = 3 k + i).
//!
//! The target of a search is 108 rows of 12 bits (tensor.rs): row 12 x + y is row y of slice x, a vector over z.
//!
//! Here: `is_mm334`, `decomp_of`, `rank_le`, the theorem's statement `rank_ge_28`, completions of an instance, and
//! two facts about decompositions: a term with a zero factor can be dropped (`lemma_drop_zero_terms`), and the rows
//! of <3,3,4> at run time (`mm334_rows`).

use vstd::prelude::*;
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::trow;
#[cfg(verus_keep_ghost)]
use crate::linalg::bit;

verus! {

// ---------------------------------------------------------------- the statement

/// Row y of slice x of <3,3,4>: slice x = 3 i + j, row y = 4 j + k, bit z = 3 k + i, for i, j < 3 and k < 4.  The
/// row is nonzero when x and y share j, and then it holds the one bit 3 k + i.
pub open spec fn mm334_row(x: int, y: int) -> u16 {
    if x % 3 == y / 4 {
        unit16(3 * (y % 4) + x / 3)
    } else {
        0u16
    }
}

/// ts is <3,3,4> over F2, in the rows of a target (row 12 x + y holds the bits z).
pub open spec fn is_mm334(ts: Seq<u16>) -> bool {
    &&& ts.len() == 108
    &&& forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 12 ==> #[trigger] trow(ts, x, y) == mm334_row(x, y)
}

/// (a, b, c) is a decomposition of ts into r terms a_t (x) b_t (x) c_t; a first factor is a 9-bit vector, a second
/// or third factor a 12-bit vector.  Zero factors are allowed.
pub open spec fn decomp_of(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    &&& 0 <= r
    &&& a.len() == r
    &&& b.len() == r
    &&& c.len() == r
    &&& forall|t: int| 0 <= t < r ==> #[trigger] a[t] < 512 && b[t] < 4096 && c[t] < 4096
    &&& is_decomp32(ts, a, b, c, r)
}

/// ts has a decomposition into r terms.
pub open spec fn rank_le(ts: Seq<u16>, r: int) -> bool {
    exists|a: Seq<u16>, b: Seq<u16>, c: Seq<u16>| #[trigger] decomp_of(ts, a, b, c, r)
}

/// **The theorem**: <3,3,4> over F2 has no decomposition into 27 terms or fewer, so its rank is at least 28.
pub open spec fn rank_ge_28() -> bool {
    forall|ts: Seq<u16>, r: int| is_mm334(ts) && 0 <= r <= 27 ==> !#[trigger] rank_le(ts, r)
}

/// No factor of the r terms is zero.
pub open spec fn nonzero_terms(a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    forall|t: int| 0 <= t < r ==> #[trigger] a[t] != 0 && b[t] != 0 && c[t] != 0
}

/// b and c complete the first factors a of an instance with target ts: nonzero 12-bit vectors with (a, b, c) a
/// decomposition of ts.
pub open spec fn completion_of(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>) -> bool {
    &&& b.len() == a.len()
    &&& c.len() == a.len()
    &&& forall|t: int| 0 <= t < a.len() ==> 1 <= #[trigger] b[t] < 4096 && 1 <= c[t] < 4096
    &&& is_decomp32(ts, a, b, c, a.len() as int)
}

/// The instance (ts, a) has a completion.
pub open spec fn has_completion(ts: Seq<u16>, a: Seq<u16>) -> bool {
    exists|b: Seq<u16>, c: Seq<u16>| #[trigger] completion_of(ts, a, b, c)
}

// ---------------------------------------------------------------- terms with a zero factor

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
        assert forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 12 implies #[trigger] trow(ts, x, y) == tsum(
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

// ---------------------------------------------------------------- the rows of <3,3,4> at run time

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

/// A row of <3,3,4> is a 12-bit vector.
pub proof fn lemma_mm334_row_lt(x: int, y: int)
    requires
        0 <= x < 9,
        0 <= y < 12,
    ensures
        mm334_row(x, y) < 4096,
{
    if x % 3 == y / 4 {
        let s = (3 * (y % 4) + x / 3) as u16;
        assert(s <= 11 ==> (1u16 << s) < 4096u16) by (bit_vector);
    }
}

/// Row y of slice x of <3,3,4>, at run time.
pub fn mm334_row_exec(x: usize, y: usize) -> (v: u16)
    requires
        x < 9,
        y < 12,
    ensures
        v == mm334_row(x as int, y as int),
        v < 4096,
{
    proof {
        lemma_mm334_row_lt(x as int, y as int);
    }
    if x % 3 == y / 4 {
        1u16 << ((3 * (y % 4) + x / 3) as u16)
    } else {
        0u16
    }
}

/// The 108 rows of <3,3,4>.
pub fn mm334_rows() -> (ts: Vec<u16>)
    ensures
        is_mm334(ts@),
        forall|i: int| 0 <= i < 108 ==> #[trigger] ts[i] < 4096,
{
    let mut ts: Vec<u16> = Vec::new();
    let mut x: usize = 0;
    while x < 9
        invariant
            x <= 9,
            ts.len() == 12 * x,
            forall|x2: int, y2: int| 0 <= x2 < x && 0 <= y2 < 12 ==> #[trigger] ts@[12 * x2 + y2] == mm334_row(x2, y2),
            forall|i: int| 0 <= i < ts.len() ==> #[trigger] ts[i] < 4096,
        decreases 9 - x,
    {
        let mut y: usize = 0;
        while y < 12
            invariant
                x < 9,
                y <= 12,
                ts.len() == 12 * x + y,
                forall|x2: int, y2: int|
                    0 <= x2 < x && 0 <= y2 < 12 ==> #[trigger] ts@[12 * x2 + y2] == mm334_row(x2, y2),
                forall|y2: int| 0 <= y2 < y ==> #[trigger] ts@[12 * x + y2] == mm334_row(x as int, y2),
                forall|i: int| 0 <= i < ts.len() ==> #[trigger] ts[i] < 4096,
            decreases 12 - y,
        {
            let v = mm334_row_exec(x, y);
            ts.push(v);
            y = y + 1;
        }
        proof {
            assert forall|x2: int, y2: int| 0 <= x2 < x + 1 && 0 <= y2 < 12 implies #[trigger] ts@[12 * x2 + y2]
                == mm334_row(x2, y2) by {
                if x2 < x {
                }
            }
        }
        x = x + 1;
    }
    proof {
        assert forall|x2: int, y2: int| 0 <= x2 < 9 && 0 <= y2 < 12 implies #[trigger] trow(ts@, x2, y2) == mm334_row(
            x2,
            y2,
        ) by {
            assert(ts@[12 * x2 + y2] == mm334_row(x2, y2));
        }
    }
    ts
}

/// Two targets that are both <3,3,4> are equal.
pub proof fn lemma_mm334_unique(ts1: Seq<u16>, ts2: Seq<u16>)
    requires
        is_mm334(ts1),
        is_mm334(ts2),
    ensures
        ts1 == ts2,
{
    assert forall|i: int| 0 <= i < 108 implies ts1[i] == ts2[i] by {
        let x = i / 12;
        let y = i % 12;
        assert(i == 12 * x + y);
        assert(trow(ts1, x, y) == mm334_row(x, y));
        assert(trow(ts2, x, y) == mm334_row(x, y));
    }
    assert(ts1 =~= ts2);
}

} // verus!
