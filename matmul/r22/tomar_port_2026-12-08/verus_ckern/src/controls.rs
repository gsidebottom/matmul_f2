//! Positive controls: concrete instances that meet the preconditions of the
//! lemmas, so the lemmas are not true only because their preconditions
//! cannot hold.  Each quantified precondition is checked by a recursive spec
//! function that `compute_only` evaluates, and a lemma turns the check into
//! the quantifier.

use vstd::prelude::*;
use crate::linalg::*;
use crate::dim::*;
use crate::tight::*;

verus! {

spec fn ck_rows(rr: Seq<u16>, c: Seq<u16>, mk: Seq<u16>, u: int, n: int) -> bool
    decreases n,
{
    n <= 0 || (ck_rows(rr, c, mk, u, n - 1) && rr[n - 1] == comb(c, mk[n - 1], u))
}

proof fn lemma_ck_rows(rr: Seq<u16>, c: Seq<u16>, mk: Seq<u16>, u: int, n: int)
    requires
        ck_rows(rr, c, mk, u, n),
    ensures
        forall|y: int| 0 <= y < n ==> #[trigger] rr[y] == comb(c, mk[y], u),
    decreases n,
{
    if n > 0 {
        lemma_ck_rows(rr, c, mk, u, n - 1);
    }
}

spec fn ck_below(v: Seq<u16>, b: int, n: int) -> bool
    decreases n,
{
    n <= 0 || (ck_below(v, b, n - 1) && below(v[n - 1], b))
}

proof fn lemma_ck_below(v: Seq<u16>, b: int, n: int)
    requires
        ck_below(v, b, n),
    ensures
        forall|y: int| 0 <= y < n ==> below(#[trigger] v[y], b),
    decreases n,
{
    if n > 0 {
        lemma_ck_below(v, b, n - 1);
    }
}

spec fn ck_ech(bas: Seq<u16>, n: int) -> bool
    decreases n,
{
    n <= 0 || (ck_ech(bas, n - 1) && (bas[n - 1] == 0 || lead(bas[n - 1], n - 1)))
}

proof fn lemma_ck_ech(bas: Seq<u16>, n: int)
    requires
        ck_ech(bas, n),
    ensures
        forall|h: int| 0 <= h < n ==> (bas[h] == 0 || lead(bas[h], h)),
    decreases n,
{
    if n > 0 {
        lemma_ck_ech(bas, n - 1);
    }
}

spec fn ex_c() -> Seq<u16> {
    seq![1u16, 2u16]
}

spec fn ex_rows() -> Seq<u16> {
    seq![1u16, 2u16, 0u16, 0u16, 0u16, 0u16, 0u16, 0u16, 0u16]
}

/// R = b0 c0^T + b1 c1^T with b0 = e0, b1 = e1, c0 = e0, c1 = e1: rows 0 and 1 are c0 and c1, rank 2.  Here the
/// rows, the masks mk, the echelon family and both combination tables are the same nine numbers (ex_rows).
proof fn control_tight_row() {
    assert(ck_rows(ex_rows(), ex_c(), ex_rows(), 2, 9)) by (compute_only);
    lemma_ck_rows(ex_rows(), ex_c(), ex_rows(), 2, 9);
    assert(ck_below(ex_rows(), 2, 9)) by (compute_only);
    lemma_ck_below(ex_rows(), 2, 9);
    assert(ck_ech(ex_rows(), 9)) by (compute_only);
    lemma_ck_ech(ex_rows(), 9);
    assert(ck_rows(ex_rows(), ex_rows(), ex_rows(), 9, 9)) by (compute_only);
    lemma_ck_rows(ex_rows(), ex_rows(), ex_rows(), 9, 9);
    assert(count_nz(ex_rows(), 9) == 2) by (compute_only);
    assert(ex_rows().len() == 9 && ex_c().len() == 2) by (compute_only);
    assert(rank_witness(ex_rows(), ex_rows(), ex_rows(), ex_rows(), 2));
    lemma_tight_row(ex_rows(), ex_c(), 2, ex_rows(), ex_rows(), ex_rows(), ex_rows(), 0);
    lemma_tight_row(ex_rows(), ex_c(), 2, ex_rows(), ex_rows(), ex_rows(), ex_rows(), 1);
}

spec fn ex_k() -> Seq<u16> {
    seq![1u16, 2u16, 4u16]
}

/// The dimension lemma on three independent vectors below bit 3: e0, e1, e2.
proof fn control_indep() {
    let k = ex_k();
    assert(ck_below(ex_k(), 3, 3)) by (compute_only);
    lemma_ck_below(ex_k(), 3, 3);
    assert(ex_k().len() == 3 && ex_k()[0] == 1u16 && ex_k()[1] == 2u16 && ex_k()[2] == 4u16) by (compute_only);
    assert forall|sel: u16| #[trigger] comb(k, sel, 3) == 0u16 implies forall|t: int| 0 <= t < 3 ==> !bit(sel, t) by {
        reveal_with_fuel(comb, 4);
        let p0 = (sel >> 0u16) & 1u16 == 1u16;
        let p1 = (sel >> 1u16) & 1u16 == 1u16;
        let p2 = (sel >> 2u16) & 1u16 == 1u16;
        let s0 = if p0 { 1u16 } else { 0u16 };
        let s1 = if p1 { 2u16 } else { 0u16 };
        let s2 = if p2 { 4u16 } else { 0u16 };
        assert(comb(k, sel, 3) == ((0u16 ^ s0) ^ s1) ^ s2);
        assert(((0u16 ^ s0) ^ s1) ^ s2 == 0u16 ==> !p0 && !p1 && !p2) by (bit_vector)
            requires
                s0 == (if p0 { 1u16 } else { 0u16 }),
                s1 == (if p1 { 2u16 } else { 0u16 }),
                s2 == (if p2 { 4u16 } else { 0u16 }),
        ;
    }
    lemma_indep_le(k, 3, 3);
}

} // verus!
