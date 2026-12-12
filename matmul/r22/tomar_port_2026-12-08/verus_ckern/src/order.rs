//! The order of terms with equal first factors (full ckern, stage 6): ckern keeps the pairs (b, c) of such terms
//! non-decreasing along the term index, by the key 512 b + c.  Swapping the pairs of two terms with equal first
//! factors keeps a decomposition, so every decomposition can be sorted (lemma_sort).

use vstd::prelude::*;
use crate::linalg::*;
use crate::kterm::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::trow;

verus! {

/// The key of term t: 512 b_t + c_t.
pub open spec fn key(b: Seq<u16>, c: Seq<u16>, t: int) -> int {
    512 * b[t] + c[t]
}

/// The pairs of terms with equal first factors are non-decreasing along the term index.
pub open spec fn sorted(a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> bool {
    forall|i: int, j: int| 0 <= i < j < r && a[i] == a[j] ==> #[trigger] key(b, c, i) <= #[trigger] key(b, c, j)
}

/// The pairs of terms i and j exchanged.
pub open spec fn swapped(s: Seq<u16>, i: int, j: int) -> Seq<u16> {
    s.update(i, s[j]).update(j, s[i])
}

/// The potential sum_{t < n} t key(t); it grows when an inverted pair is exchanged.
pub open spec fn pot(b: Seq<u16>, c: Seq<u16>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        pot(b, c, n - 1) + (n - 1) * key(b, c, n - 1)
    }
}

proof fn lemma_pot_swap(b: Seq<u16>, c: Seq<u16>, i: int, j: int, n: int)
    requires
        0 <= i < j,
        j < b.len(),
        j < c.len(),
        0 <= n <= b.len(),
        n <= c.len(),
    ensures
        pot(swapped(b, i, j), swapped(c, i, j), n) == pot(b, c, n) + (if i < n {
            i * (key(b, c, j) - key(b, c, i))
        } else {
            0
        }) + (if j < n {
            j * (key(b, c, i) - key(b, c, j))
        } else {
            0
        }),
    decreases n,
{
    if n > 0 {
        lemma_pot_swap(b, c, i, j, n - 1);
        let t = n - 1;
        let b1 = swapped(b, i, j);
        let c1 = swapped(c, i, j);
        if t == i {
            assert(key(b1, c1, t) == key(b, c, j));
            assert(t * key(b1, c1, t) == t * key(b, c, t) + i * (key(b, c, j) - key(b, c, i))) by (nonlinear_arith)
                requires
                    t == i,
                    key(b1, c1, t) == key(b, c, j),
            ;
        } else if t == j {
            assert(key(b1, c1, t) == key(b, c, i));
            assert(t * key(b1, c1, t) == t * key(b, c, t) + j * (key(b, c, i) - key(b, c, j))) by (nonlinear_arith)
                requires
                    t == j,
                    key(b1, c1, t) == key(b, c, i),
            ;
        } else {
            assert(key(b1, c1, t) == key(b, c, t));
        }
    }
}

proof fn lemma_pot_bound(b: Seq<u16>, c: Seq<u16>, n: int)
    requires
        0 <= n <= 32,
        n <= b.len(),
        n <= c.len(),
        forall|t: int| 0 <= t < n ==> #[trigger] b[t] < 512 && c[t] < 512,
    ensures
        0 <= pot(b, c, n) <= n * 0x80_0000,
    decreases n,
{
    if n > 0 {
        lemma_pot_bound(b, c, n - 1);
        let t = n - 1;
        let k = key(b, c, t);
        assert(b[t] < 512 && c[t] < 512);
        assert(0 <= k < 0x4_0000);
        assert(0 <= t * k <= 0x80_0000) by (nonlinear_arith)
            requires
                0 <= t < 32,
                0 <= k < 0x4_0000,
        ;
    }
}

/// The xor of a function that is zero except at two points with one value is zero.
proof fn lemma_tsum_pair(d: spec_fn(int) -> u16, i: int, j: int, s: u16, n: int)
    requires
        0 <= i < j < n,
        d(i) == s,
        d(j) == s,
        forall|t: int| t != i && t != j ==> #[trigger] d(t) == 0u16,
    ensures
        tsum(d, 0, n) == 0u16,
{
    let d1 = |t: int| if t == i { s } else { 0u16 };
    let d2 = |t: int| if t == j { s } else { 0u16 };
    assert forall|t: int| 0 <= t < n implies #[trigger] d(t) == d1(t) ^ d2(t) by {
        assert(s ^ 0u16 == s && 0u16 ^ s == s && 0u16 ^ 0u16 == 0u16) by (bit_vector);
    }
    lemma_tsum_xor(d1, d2, d, 0, n);
    crate::kern::lemma_tsum_point(d1, i, s, n);
    crate::kern::lemma_tsum_point(d2, j, s, n);
    assert(s ^ s == 0u16) by (bit_vector);
}

/// Exchanging the pairs of two terms with equal first factors keeps a decomposition.
proof fn lemma_decomp_swap(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, i: int, j: int, r: int)
    requires
        0 <= i < j < r,
        r <= a.len(),
        r <= b.len(),
        r <= c.len(),
        a[i] == a[j],
        is_decomp32(ts, a, b, c, r),
    ensures
        is_decomp32(ts, a, swapped(b, i, j), swapped(c, i, j), r),
{
    let b1 = swapped(b, i, j);
    let c1 = swapped(c, i, j);
    assert forall|x: int, y: int| 0 <= x < 9 && 0 <= y < 9 implies #[trigger] trow(ts, x, y) == tsum(
        sterm(a, b1, c1, x, y),
        0,
        r,
    ) by {
        let f = sterm(a, b, c, x, y);
        let g = sterm(a, b1, c1, x, y);
        let s = f(i) ^ f(j);
        let d = |t: int| if t == i || t == j { s } else { 0u16 };
        assert forall|t: int| 0 <= t < r implies #[trigger] g(t) == f(t) ^ d(t) by {
            let fi = f(i);
            let fj = f(j);
            let ft = f(t);
            assert(fi ^ (fi ^ fj) == fj && fj ^ (fi ^ fj) == fi && ft ^ 0u16 == ft) by (bit_vector);
            if t == i {
                assert(g(t) == f(j));
            } else if t == j {
                assert(g(t) == f(i));
            } else {
                assert(g(t) == f(t));
            }
        }
        lemma_tsum_xor(f, d, g, 0, r);
        lemma_tsum_pair(d, i, j, s, r);
        let p = tsum(f, 0, r);
        assert(p ^ 0u16 == p) by (bit_vector);
    }
}

/// Every decomposition with nonzero b and c can be sorted: a sorted decomposition with the same first factors
/// exists, and a term whose first factor no other term has keeps its pair.
pub proof fn lemma_sort(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, r: int) -> (out: (Seq<u16>, Seq<u16>))
    requires
        0 <= r <= 32,
        r <= a.len(),
        b.len() == r,
        c.len() == r,
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] b[t] < 512 && 1 <= c[t] < 512,
        is_decomp32(ts, a, b, c, r),
    ensures
        out.0.len() == r,
        out.1.len() == r,
        forall|t: int| 0 <= t < r ==> 1 <= #[trigger] out.0[t] < 512 && 1 <= out.1[t] < 512,
        is_decomp32(ts, a, out.0, out.1, r),
        sorted(a, out.0, out.1, r),
        forall|t: int| 0 <= t < r && (forall|t2: int| 0 <= t2 < r && t2 != t ==> a[t2] != a[t]) ==> #[trigger] out.0[t]
            == b[t] && out.1[t] == c[t],
    decreases 0x1000_0000 - pot(b, c, r),
{
    lemma_pot_bound(b, c, r);
    if sorted(a, b, c, r) {
        let out = (b, c);
        assert forall|t: int| 0 <= t < r && (forall|t2: int| 0 <= t2 < r && t2 != t ==> a[t2] != a[t]) implies #[trigger] out.0[t]
            == b[t] && out.1[t] == c[t] by {
        }
        out
    } else {
        let (i, j) = choose|i: int, j: int| 0 <= i < j < r && a[i] == a[j] && !(key(b, c, i) <= key(b, c, j));
        let b1 = swapped(b, i, j);
        let c1 = swapped(c, i, j);
        lemma_pot_swap(b, c, i, j, r);
        assert((j - i) * (key(b, c, i) - key(b, c, j)) > 0) by (nonlinear_arith)
            requires
                i < j,
                key(b, c, i) > key(b, c, j),
        ;
        assert(i * (key(b, c, j) - key(b, c, i)) + j * (key(b, c, i) - key(b, c, j)) == (j - i) * (key(b, c, i) - key(
            b,
            c,
            j,
        ))) by (nonlinear_arith);
        lemma_decomp_swap(ts, a, b, c, i, j, r);
        assert forall|t: int| 0 <= t < r implies 1 <= #[trigger] b1[t] < 512 && 1 <= c1[t] < 512 by {
            assert(1 <= b[i] < 512 && 1 <= c[i] < 512 && 1 <= b[j] < 512 && 1 <= c[j] < 512);
            assert(1 <= b[t] < 512 && 1 <= c[t] < 512);
        }
        lemma_pot_bound(b1, c1, r);
        let out = lemma_sort(ts, a, b1, c1, r);
        assert forall|t: int| 0 <= t < r && (forall|t2: int| 0 <= t2 < r && t2 != t ==> a[t2] != a[t]) implies #[trigger] out.0[t]
            == b[t] && out.1[t] == c[t] by {
            if t == i {
                assert(a[j] != a[i]);
            }
            if t == j {
                assert(a[i] != a[j]);
            }
            assert(t != i && t != j);
            assert(b1[t] == b[t] && c1[t] == c[t]);
            assert(out.0[t] == b1[t] && out.1[t] == c1[t]);
        }
        out
    }
}

} // verus!
