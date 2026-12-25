//! Bits of 64-bit words (from bits.rs of the <3,3,3> crate: the parts that the sets of elements use).

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u64_trailing_zeros, u64_trailing_zeros};

verus! {

/// Bit i of a 64-bit word.
pub open spec fn wbit(x: u64, i: int) -> bool {
    0 <= i < 64 && (x >> (i as u64)) & 1u64 == 1u64
}

/// v = 64 w + t splits into word w and bit t.
pub proof fn lemma_split64(w: int, t: int)
    requires
        0 <= w,
        0 <= t < 64,
    ensures
        (64 * w + t) / 64 == w,
        (64 * w + t) % 64 == t,
{
    let i = 64 * w + t;
    assert(i / 64 == w && i % 64 == t) by (nonlinear_arith)
        requires
            i == 64 * w + t,
            0 <= t < 64,
            0 <= w,
    ;
}

/// The bits of a and b.
pub proof fn lemma_wbit_and(a: u64, b: u64)
    ensures
        forall|i: int| #[trigger] wbit(a & b, i) == (wbit(a, i) && wbit(b, i)),
{
    assert forall|i: int| #[trigger] wbit(a & b, i) == (wbit(a, i) && wbit(b, i)) by {
        if 0 <= i < 64 {
            let s = i as u64;
            assert(s < 64 ==> ((((a & b) >> s) & 1u64 == 1u64) == (((a >> s) & 1u64 == 1u64) && ((b >> s) & 1u64 == 1u64))))
                by (bit_vector);
        }
    }
}

/// Two words that agree on the bits from k up agree shifted right by k.
pub proof fn lemma_u64_ext(x: u64, y: u64, k: u64)
    requires
        k <= 63,
        forall|t: u64| k <= t < 64 ==> #[trigger] ((x >> t) & 1u64) == ((y >> t) & 1u64),
    ensures
        (x >> k) == (y >> k),
    decreases 63 - k,
{
    if k == 63 {
        assert(((x >> 63u64) & 1u64) == ((y >> 63u64) & 1u64)) by {
            assert(((x >> 63u64) & 1u64) == ((y >> 63u64) & 1u64));
        }
        assert(((x >> 63u64) & 1u64) == ((y >> 63u64) & 1u64) ==> (x >> 63u64) == (y >> 63u64)) by (bit_vector);
    } else {
        lemma_u64_ext(x, y, (k + 1) as u64);
        let k1 = (k + 1) as u64;
        assert(((x >> k) & 1u64) == ((y >> k) & 1u64));
        assert(k < 63 && k1 == k + 1 && (x >> k1) == (y >> k1) && ((x >> k) & 1u64) == ((y >> k) & 1u64) ==> (x >> k)
            == (y >> k)) by (bit_vector);
    }
}

/// The lowest set bit of a nonzero word, and clearing it with x & (x - 1) (ckern's bit loops).
pub proof fn lemma_lowest(x: u64)
    requires
        x != 0,
    ensures
        u64_trailing_zeros(x) < 64,
        wbit(x, u64_trailing_zeros(x) as int),
        forall|i: int| #[trigger] wbit(x & sub(x, 1u64), i) == (wbit(x, i) && i != u64_trailing_zeros(x) as int),
        (x & sub(x, 1u64)) < x,
{
    axiom_u64_trailing_zeros(x);
    let t = u64_trailing_zeros(x) as u64;
    assert(t < 64);
    assert((x >> t) & 1u64 == 1u64);
    let m: u64 = sub(1u64 << t, 1u64);
    // the bits below t are zero
    assert forall|i: u64| 0 <= i < 64 implies #[trigger] (((x & m) >> i) & 1u64) == ((0u64 >> i) & 1u64) by {
        if i < t {
            assert((x >> i) & 1u64 == 0u64);
        }
        assert(t < 64 && i < 64 && m == sub(1u64 << t, 1u64) ==> (((x & m) >> i) & 1u64) == (if i < t {
            (x >> i) & 1u64
        } else {
            0u64
        }) && ((0u64 >> i) & 1u64) == 0u64) by (bit_vector);
    }
    lemma_u64_ext(x & m, 0u64, 0u64);
    assert((x & m) >> 0u64 == x & m && (0u64 >> 0u64) == 0u64) by (bit_vector);
    assert(x & m == 0u64);
    assert forall|i: int| #[trigger] wbit(x & sub(x, 1u64), i) == (wbit(x, i) && i != t as int) by {
        if 0 <= i < 64 {
            let iu = i as u64;
            assert(t < 64 && iu < 64 && m == sub(1u64 << t, 1u64) && (x & m) == 0u64 && (x >> t) & 1u64 == 1u64 ==> ((((x
                & sub(x, 1u64)) >> iu) & 1u64 == 1u64) == (((x >> iu) & 1u64 == 1u64) && iu != t))) by (bit_vector);
        }
    }
    assert(x != 0u64 ==> (x & sub(x, 1u64)) < x) by (bit_vector);
}

} // verus!
