//! The 512-bit sets of ckern (`M512`) and their operations, as in
//! `ckern_lib.rs` lines 2-36.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u16_count_ones, axiom_u64_count_ones, axiom_u64_trailing_zeros, u64_trailing_zeros};

verus! {

/// A set of the numbers 0 to 511: number i is bit i % 64 of word i / 64.
pub type M512 = [u64; 8];

/// Is i in the set m?
pub open spec fn mbit(m: M512, i: int) -> bool {
    0 <= i < 512 && ((m[i / 64] >> ((i % 64) as u64)) & 1u64) == 1u64
}

/// The set m has no element.
pub open spec fn m_empty(m: M512) -> bool {
    forall|i: int| 0 <= i < 512 ==> !mbit(m, i)
}

/// The number of one bits in the first n words of m (by vstd's specification of count_ones).
pub open spec fn pop_words(m: M512, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        pop_words(m, n - 1) + m[n - 1].count_ones() as nat
    }
}

proof fn lemma_and_bit(x: u64, y: u64, s: u64)
    requires
        s < 64,
    ensures
        (((x & y) >> s) & 1u64 == 1u64) <==> (((x >> s) & 1u64 == 1u64) && ((y >> s) & 1u64 == 1u64)),
{
    assert((((x & y) >> s) & 1u64 == 1u64) <==> (((x >> s) & 1u64 == 1u64) && ((y >> s) & 1u64
        == 1u64))) by (bit_vector)
        requires
            s < 64,
    ;
}

proof fn lemma_andn_bit(x: u64, y: u64, s: u64)
    requires
        s < 64,
    ensures
        (((x & !y) >> s) & 1u64 == 1u64) <==> (((x >> s) & 1u64 == 1u64) && !((y >> s) & 1u64 == 1u64)),
{
    assert((((x & !y) >> s) & 1u64 == 1u64) <==> (((x >> s) & 1u64 == 1u64) && !((y >> s) & 1u64
        == 1u64))) by (bit_vector)
        requires
            s < 64,
    ;
}

/// A word is zero exactly when none of its 64 bits is set.
proof fn lemma_word_zero(x: u64)
    ensures
        x == 0 <==> forall|s: u64| s < 64 ==> #[trigger] ((x >> s) & 1u64) != 1u64,
{
    if x == 0 {
        assert forall|s: u64| s < 64 implies #[trigger] ((x >> s) & 1u64) != 1u64 by {
            assert(x == 0 ==> (x >> s) & 1u64 == 0u64) by (bit_vector);
        }
    } else {
        axiom_u64_trailing_zeros(x);
        let t = u64_trailing_zeros(x) as u64;
        assert(t < 64);
        assert((x >> t) & 1u64 == 1u64);
    }
}

/// The set is empty exactly when its eight words are zero.
proof fn lemma_empty_words(m: M512)
    ensures
        m_empty(m) <==> (forall|k: int| 0 <= k < 8 ==> m[k] == 0),
{
    if forall|k: int| 0 <= k < 8 ==> m[k] == 0 {
        assert forall|i: int| 0 <= i < 512 implies !mbit(m, i) by {
            let k = i / 64;
            let s = (i % 64) as u64;
            lemma_word_zero(m[k]);
            assert(((m[k] >> s) & 1u64) != 1u64);
        }
    } else {
        let k = choose|k: int| 0 <= k < 8 && m[k] != 0;
        lemma_word_zero(m[k]);
        axiom_u64_trailing_zeros(m[k]);
        let t = u64_trailing_zeros(m[k]) as int;
        let i = 64 * k + t;
        assert(i / 64 == k && i % 64 == t) by (nonlinear_arith)
            requires
                i == 64 * k + t,
                0 <= t < 64,
        ;
        assert(mbit(m, i));
    }
}

/// a = a and b (ckern's m_and).
pub fn m_and(a: &mut M512, b: &M512)
    ensures
        forall|i: int| 0 <= i < 512 ==> (mbit(*final(a), i) <==> mbit(*old(a), i) && mbit(*b, i)),
{
    let ghost a0 = *a;
    for k in 0..8
        invariant
            forall|j: int| 0 <= j < k ==> a[j] == a0[j] & b[j],
            forall|j: int| k <= j < 8 ==> a[j] == a0[j],
    {
        a[k] = a[k] & b[k];
    }
    assert forall|i: int| 0 <= i < 512 implies (mbit(*a, i) <==> mbit(a0, i) && mbit(*b, i)) by {
        lemma_and_bit(a0[i / 64], b[i / 64], (i % 64) as u64);
    }
}

/// a = a and not b (ckern's m_andn).
pub fn m_andn(a: &mut M512, b: &M512)
    ensures
        forall|i: int|
            0 <= i < 512 ==> (mbit(*final(a), i) <==> mbit(*old(a), i) && !mbit(*b, i)),
{
    let ghost a0 = *a;
    for k in 0..8
        invariant
            forall|j: int| 0 <= j < k ==> a[j] == a0[j] & !b[j],
            forall|j: int| k <= j < 8 ==> a[j] == a0[j],
    {
        a[k] = a[k] & !b[k];
    }
    assert forall|i: int| 0 <= i < 512 implies (mbit(*a, i) <==> mbit(a0, i) && !mbit(*b, i)) by {
        lemma_andn_bit(a0[i / 64], b[i / 64], (i % 64) as u64);
    }
}

/// The number of elements, counted word by word (ckern's m_pop); it is 0 exactly for the empty set.
pub fn m_pop(a: &M512) -> (r: u32)
    ensures
        r as nat == pop_words(*a, 8),
        r == 0 <==> m_empty(*a),
{
    let mut s: u32 = 0;
    for k in 0..8
        invariant
            s as nat == pop_words(*a, k as int),
            s <= 64 * k,
            s == 0 <==> (forall|j: int| 0 <= j < k ==> a[j] == 0),
    {
        proof {
            axiom_u64_count_ones(a[k as int]);
        }
        s = s + a[k].count_ones();
        assert(pop_words(*a, (k + 1) as int) == pop_words(*a, k as int) + a[k as int].count_ones()
            as nat);
    }
    proof {
        lemma_empty_words(*a);
    }
    s
}

/// Is the set empty? (ckern's m_is_zero)
pub fn m_is_zero(a: &M512) -> (r: bool)
    ensures
        r <==> m_empty(*a),
{
    let x = a[0] | a[1] | a[2] | a[3] | a[4] | a[5] | a[6] | a[7];
    proof {
        let (a0, a1, a2, a3, a4, a5, a6, a7) = (a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
        assert((a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7) == 0 <==> (a0 == 0 && a1 == 0 && a2 == 0 && a3
            == 0 && a4 == 0 && a5 == 0 && a6 == 0 && a7 == 0)) by (bit_vector);
        lemma_empty_words(*a);
    }
    x == 0
}

/// Is i in the set? (ckern's m_tst)
pub fn m_tst(a: &M512, i: usize) -> (r: bool)
    requires
        i < 512,
    ensures
        r == mbit(*a, i as int),
{
    let iu = i as u64;
    proof {
        assert(iu < 512 ==> (iu >> 6u64) == iu / 64 && (iu & 63u64) == iu % 64) by (bit_vector);
    }
    let w = (iu >> 6) as usize;
    (a[w] >> (iu & 63)) & 1 == 1
}

/// The parity of the number of one bits of x (ckern's par16).
pub fn par16(x: u16) -> (r: u16)
    ensures
        r as u32 == x.count_ones() % 2,
{
    let c = x.count_ones();
    proof {
        axiom_u16_count_ones(x);
        assert(c & 1u32 == c % 2) by (bit_vector);
    }
    (c & 1) as u16
}

} // verus!
