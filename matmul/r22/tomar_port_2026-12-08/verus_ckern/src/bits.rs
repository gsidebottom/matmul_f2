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

/// Bit i of a 64-bit word.
pub open spec fn wbit(x: u64, i: int) -> bool {
    0 <= i < 64 && (x >> (i as u64)) & 1u64 == 1u64
}

/// Two words that agree on the bits from k up agree shifted right by k.
proof fn lemma_u64_ext(x: u64, y: u64, k: u64)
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

/// The set of all 512 numbers (ckern's ALL).
#[inline(always)]
pub fn m_all() -> (m: M512)
    ensures
        forall|v: int| 0 <= v < 512 ==> #[trigger] mbit(m, v),
{
    let m: M512 = [0xffff_ffff_ffff_ffffu64; 8];
    proof {
        assert forall|v: int| 0 <= v < 512 implies #[trigger] mbit(m, v) by {
            let s = (v % 64) as u64;
            assert(m[v / 64] == 0xffff_ffff_ffff_ffffu64);
            assert(s < 64 ==> ((0xffff_ffff_ffff_ffffu64 >> s) & 1u64) == 1u64) by (bit_vector);
        }
    }
    m
}

/// Remove 0 from the set (ckern's m[0] &= !1).
#[inline(always)]
pub fn m_clear0(m: &mut M512)
    ensures
        forall|v: int| 0 <= v < 512 ==> (#[trigger] mbit(*final(m), v) <==> mbit(*old(m), v) && v != 0),
{
    let ghost m0 = *m;
    m[0] = m[0] & !1u64;
    proof {
        assert forall|v: int| 0 <= v < 512 implies (#[trigger] mbit(*m, v) <==> mbit(m0, v) && v != 0) by {
            let s = (v % 64) as u64;
            let x = m0[0];
            if v / 64 == 0 {
                assert(v == s);
                assert(s < 64 ==> ((((x & !1u64) >> s) & 1u64) == 1u64 <==> (((x >> s) & 1u64) == 1u64 && s != 0)))
                    by (bit_vector);
            }
        }
    }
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

/// A loop over the elements of a set, word by word, is at word w with the bits left in bits: v is passed when it
/// lies in an earlier word, or in word w and is no longer among the bits.
pub open spec fn passed(v: int, w: int, bits: u64) -> bool {
    v / 64 < w || (v / 64 == w && !wbit(bits, v % 64))
}

/// One step of the loop: the lowest bit of bits is the element 64 w + t, and clearing it passes exactly that element.
pub proof fn lemma_passed_step(w: int, bits: u64)
    requires
        0 <= w,
        bits != 0,
    ensures
        u64_trailing_zeros(bits) < 64,
        wbit(bits, u64_trailing_zeros(bits) as int),
        (64 * w + u64_trailing_zeros(bits) as int) / 64 == w,
        (64 * w + u64_trailing_zeros(bits) as int) % 64 == u64_trailing_zeros(bits) as int,
        forall|v: int| 0 <= v ==> (#[trigger] passed(v, w, bits & sub(bits, 1u64)) == (passed(v, w, bits) || v == 64 * w
            + u64_trailing_zeros(bits) as int)),
        (bits & sub(bits, 1u64)) < bits,
{
    lemma_lowest(bits);
    let t = u64_trailing_zeros(bits) as int;
    lemma_split64(w, t);
    assert forall|v: int| 0 <= v implies (#[trigger] passed(v, w, bits & sub(bits, 1u64)) == (passed(v, w, bits) || v == 64
        * w + t)) by {
        assert(v == 64 * (v / 64) + v % 64);
        assert(wbit(bits & sub(bits, 1u64), v % 64) == (wbit(bits, v % 64) && v % 64 != t));
    }
}

/// At the start of word w, the elements of the set that are passed are those in earlier words; at its end, those up
/// to word w.
pub proof fn lemma_passed_word(m: M512, w: int, v: int)
    requires
        0 <= w < 8,
        mbit(m, v),
    ensures
        passed(v, w, m[w]) == (v / 64 < w),
        passed(v, w, 0u64) == (v / 64 < w + 1),
{
    assert(wbit(0u64, v % 64) == false) by {
        let s = (v % 64) as u64;
        assert((0u64 >> s) & 1u64 == 0u64) by (bit_vector);
    }
}

/// The empty set.
pub fn m_none() -> (m: M512)
    ensures
        forall|v: int| !#[trigger] mbit(m, v),
{
    let m: M512 = [0u64; 8];
    proof {
        assert forall|v: int| !#[trigger] mbit(m, v) by {
            if 0 <= v < 512 {
                let s = (v % 64) as u64;
                assert(m[v / 64] == 0u64);
                assert((0u64 >> s) & 1u64 == 0u64) by (bit_vector);
            }
        }
    }
    m
}

/// Add v to the set (ckern's m[v >> 6] |= 1 << (v & 63)).
#[inline(always)]
pub fn m_set(m: &mut M512, v: usize)
    requires
        v < 512,
    ensures
        forall|i: int| (#[trigger] mbit(*final(m), i) <==> mbit(*old(m), i) || i == v),
{
    let ghost m0 = *m;
    let w = v >> 6;
    let s = (v & 63) as u64;
    proof {
        assert(v < 512 ==> (v >> 6usize) < 8 && (v >> 6usize) == v / 64 && (v & 63usize) == v % 64) by (bit_vector);
    }
    m[w] = m[w] | (1u64 << s);
    proof {
        assert forall|i: int| (#[trigger] mbit(*m, i) <==> mbit(m0, i) || i == v) by {
            if 0 <= i < 512 {
                let wi = i / 64;
                let si = (i % 64) as u64;
                let x = m0[w as int];
                if wi == w {
                    assert(si < 64 && s < 64 ==> ((((x | (1u64 << s)) >> si) & 1u64 == 1u64) <==> (((x >> si) & 1u64
                        == 1u64) || si == s))) by (bit_vector);
                    assert(i == 64 * wi + (i % 64));
                    assert(v as int == 64 * (v as int / 64) + (v as int % 64));
                }
            }
        }
    }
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

/// a = a and b (ckern's m_and).
#[inline(always)]
pub fn m_and(a: &mut M512, b: &M512)
    ensures
        forall|i: int| 0 <= i < 512 ==> (#[trigger] mbit(*final(a), i) <==> mbit(*old(a), i) && mbit(*b, i)),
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
#[inline(always)]
pub fn m_andn(a: &mut M512, b: &M512)
    ensures
        forall|i: int|
            0 <= i < 512 ==> (#[trigger] mbit(*final(a), i) <==> mbit(*old(a), i) && !mbit(*b, i)),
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
#[inline(always)]
pub fn m_pop(a: &M512) -> (r: u32)
    ensures
        r as nat == pop_words(*a, 8),
        r == 0 <==> m_empty(*a),
        r <= 512,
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
#[inline(always)]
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
#[inline(always)]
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
