//! A reduced completion search, proved complete (pilot 2).
//!
//! The search of ckern without its caches, without the choice of the next
//! term (terms go in order), without the symmetry at depth 0 and without the
//! candidate filters: for term d it tries every pair (b, c) of nonzero 9-bit
//! vectors.  It keeps ckern's residuals (one 9x9 matrix per functional X,
//! updated by flip) and ckern's count test (rank of the residual of X at
//! most the number of terms still to come that reach X).  The theorem: if
//! the search returns false, no b, c of nonzero 9-bit vectors complete the
//! first factors a to a decomposition of the target.

use vstd::prelude::*;
use crate::linalg::*;
use crate::resid::*;
use crate::tensor::*;
use crate::dimgen::*;

verus! {

/// The terms from d on that reach T(X).
pub open spec fn dreach(a: Seq<u16>, xx: u16) -> spec_fn(int) -> bool {
    |l: int| dot(a[l], xx)
}

pub open spec fn smask(a: Seq<u16>, xx: u16, d: int, r: int) -> u16 {
    mask_of(dreach(a, xx), d, r)
}

/// b2, c2 complete the first d terms of b, c with nonzero 9-bit vectors.
pub open spec fn completes(b: Seq<u16>, c: Seq<u16>, b2: Seq<u16>, c2: Seq<u16>, d: int, r: int) -> bool {
    &&& b2.len() == r
    &&& c2.len() == r
    &&& forall|l: int| 0 <= l < d ==> #[trigger] b2[l] == b[l]
    &&& forall|l: int| 0 <= l < d ==> #[trigger] c2[l] == c[l]
    &&& forall|l: int| d <= l < r ==> 1 <= #[trigger] b2[l] < 512
    &&& forall|l: int| d <= l < r ==> 1 <= #[trigger] c2[l] < 512
}

/// The residual store holds the residuals of the first d terms of b, c, all below 512.
pub open spec fn store_ok(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, res: Seq<[u16; 9]>, d: int) -> bool {
    &&& res.len() == 512
    &&& forall|xx: int, y: int|
        1 <= xx < 512 && 0 <= y < 9 ==> #[trigger] res[xx][y] == resid(ts, a, b, c, xx as u16, y, d)
    &&& forall|xx: int, y: int| 1 <= xx < 512 && 0 <= y < 9 ==> #[trigger] res[xx][y] < 512
}

pub proof fn lemma_nbits_add(m: u16, l: int, n: int)
    requires
        0 <= l < 16,
        0 <= n <= 16,
        !bit(m, l),
    ensures
        nbits(m ^ (1u16 << (l as u16)), n) == nbits(m, n) + (if l < n { 1nat } else { 0nat }),
    decreases n,
{
    if n > 0 {
        lemma_nbits_add(m, l, n - 1);
        let tl = l as u16;
        let tn = (n - 1) as u16;
        assert(tl < 16 && tn < 16 ==> ((((m ^ (1u16 << tl)) >> tn) & 1u16 == 1u16) == (((m >> tn) & 1u16
            == 1u16) != (tn == tl)))) by (bit_vector);
    }
}

pub proof fn lemma_within_bits(x: u16, s: u16)
    requires
        forall|l: int| 0 <= l < 16 && #[trigger] bit(x, l) ==> bit(s, l),
    ensures
        within(x, s),
{
    assert(bit(x, 0) ==> bit(s, 0));
    assert(bit(x, 1) ==> bit(s, 1));
    assert(bit(x, 2) ==> bit(s, 2));
    assert(bit(x, 3) ==> bit(s, 3));
    assert(bit(x, 4) ==> bit(s, 4));
    assert(bit(x, 5) ==> bit(s, 5));
    assert(bit(x, 6) ==> bit(s, 6));
    assert(bit(x, 7) ==> bit(s, 7));
    assert(bit(x, 8) ==> bit(s, 8));
    assert(bit(x, 9) ==> bit(s, 9));
    assert(bit(x, 10) ==> bit(s, 10));
    assert(bit(x, 11) ==> bit(s, 11));
    assert(bit(x, 12) ==> bit(s, 12));
    assert(bit(x, 13) ==> bit(s, 13));
    assert(bit(x, 14) ==> bit(s, 14));
    assert(bit(x, 15) ==> bit(s, 15));
    assert((((x >> 0u16) & 1u16 == 1u16) ==> ((s >> 0u16) & 1u16 == 1u16)) && (((x >> 1u16) & 1u16 == 1u16) ==> ((s
        >> 1u16) & 1u16 == 1u16)) && (((x >> 2u16) & 1u16 == 1u16) ==> ((s >> 2u16) & 1u16 == 1u16)) && (((x
        >> 3u16) & 1u16 == 1u16) ==> ((s >> 3u16) & 1u16 == 1u16)) && (((x >> 4u16) & 1u16 == 1u16) ==> ((s
        >> 4u16) & 1u16 == 1u16)) && (((x >> 5u16) & 1u16 == 1u16) ==> ((s >> 5u16) & 1u16 == 1u16)) && (((x
        >> 6u16) & 1u16 == 1u16) ==> ((s >> 6u16) & 1u16 == 1u16)) && (((x >> 7u16) & 1u16 == 1u16) ==> ((s
        >> 7u16) & 1u16 == 1u16)) && (((x >> 8u16) & 1u16 == 1u16) ==> ((s >> 8u16) & 1u16 == 1u16)) && (((x
        >> 9u16) & 1u16 == 1u16) ==> ((s >> 9u16) & 1u16 == 1u16)) && (((x >> 10u16) & 1u16 == 1u16) ==> ((s
        >> 10u16) & 1u16 == 1u16)) && (((x >> 11u16) & 1u16 == 1u16) ==> ((s >> 11u16) & 1u16 == 1u16)) && (((x
        >> 12u16) & 1u16 == 1u16) ==> ((s >> 12u16) & 1u16 == 1u16)) && (((x >> 13u16) & 1u16 == 1u16) ==> ((s
        >> 13u16) & 1u16 == 1u16)) && (((x >> 14u16) & 1u16 == 1u16) ==> ((s >> 14u16) & 1u16 == 1u16)) && (((x
        >> 15u16) & 1u16 == 1u16) ==> ((s >> 15u16) & 1u16 == 1u16)) ==> (x & !s) == 0u16) by (bit_vector);
}

/// For a decomposition completing the first d terms, the residual of X has rank at most the number of terms from
/// d on that reach X.
proof fn lemma_count_sound(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, b2: Seq<u16>, c2: Seq<u16>, r:
    int, d: int, xx: u16, row: Seq<u16>, bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>, rk: nat)
    requires
        0 <= d <= r <= 15,
        r == a.len(),
        d <= b.len(),
        d <= c.len(),
        completes(b, c, b2, c2, d, r),
        is_decomp(ts, a, b2, c2, r),
        row.len() == 9,
        forall|y: int| 0 <= y < 9 ==> #[trigger] row[y] == resid(ts, a, b, c, xx, y, d),
        rank_witness(row, bas, gk, gr, rk),
    ensures
        rk <= nbits(smask(a, xx, d, r), 16),
{
    let s = smask(a, xx, d, r);
    let mk = Seq::new(9, |y: int| mask_of(xreach(a, b2, xx, y), d, r));
    assert forall|y: int| 0 <= y < 9 implies #[trigger] row[y] == comb(c2, mk[y], r) by {
        lemma_resid_rest(ts, a, b, c, b2, c2, r, d, xx, y);
    }
    assert forall|y: int| 0 <= y < 9 implies within(#[trigger] mk[y], s) by {
        assert forall|l: int| 0 <= l < 16 && #[trigger] bit(mk[y], l) implies bit(s, l) by {
            lemma_mask_of_bit(xreach(a, b2, xx, y), d, r, l);
            lemma_mask_of_bit(dreach(a, xx), d, r, l);
        }
        lemma_within_bits(mk[y], s);
    }
    lemma_rank_le(row, c2, r, mk, s, bas, gk, gr, rk);
}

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

/// The number of terms from d on that reach X.
fn count_u(a: &Vec<u16>, xx: u16, d: usize, r: usize) -> (u: u32)
    requires
        d <= r <= 15,
        a.len() == r,
    ensures
        u as nat == nbits(smask(a@, xx, d as int, r as int), 16),
{
    let mut u: u32 = 0;
    proof {
        assert(nbits(0u16, 16) == 0) by (compute_only);
    }
    for l in d..r
        invariant
            u as nat == nbits(mask_of(dreach(a@, xx), d as int, l as int), 16),
            u <= l,
            d <= r <= 15,
            a.len() == r,
    {
        let f = dot_exec(a[l], xx);
        proof {
            let m = mask_of(dreach(a@, xx), d as int, l as int);
            lemma_mask_of_bit(dreach(a@, xx), d as int, l as int, l as int);
            if f {
                lemma_nbits_add(m, l as int, 16);
            } else {
                assert(m ^ 0u16 == m) by (bit_vector);
            }
        }
        if f {
            u = u + 1;
        }
    }
    u
}

/// Add b c^T to the residual of every X that a_d reaches.
fn flip_all(res: &mut Vec<[u16; 9]>, ad: u16, bb: u16, cc: u16)
    requires
        old(res).len() == 512,
        cc < 512,
        forall|xx: int, y: int| 1 <= xx < 512 && 0 <= y < 9 ==> #[trigger] old(res)[xx][y] < 512,
    ensures
        final(res).len() == 512,
        forall|xx: int| 1 <= xx < 512 ==> #[trigger] final(res)[xx]@ == (if dot(ad, xx as u16) {
            add_outer(old(res)[xx]@, bb, cc)
        } else {
            old(res)[xx]@
        }),
        forall|xx: int, y: int| 1 <= xx < 512 && 0 <= y < 9 ==> #[trigger] final(res)[xx][y] < 512,
        final(res)[0]@ == old(res)[0]@,
{
    let ghost res0 = res@;
    for x in 1..512
        invariant
            res.len() == 512,
            res0.len() == 512,
            cc < 512,
            forall|xx: int, y: int| 1 <= xx < 512 && 0 <= y < 9 ==> #[trigger] res0[xx][y] < 512,
            forall|xx: int| 1 <= xx < x ==> #[trigger] res[xx]@ == (if dot(ad, xx as u16) {
                add_outer(res0[xx]@, bb, cc)
            } else {
                res0[xx]@
            }),
            forall|xx: int| x <= xx < 512 ==> #[trigger] res[xx]@ == res0[xx]@,
            forall|xx: int, y: int| 1 <= xx < 512 && 0 <= y < 9 ==> #[trigger] res[xx][y] < 512,
            res[0]@ == res0[0]@,
    {
        if dot_exec(ad, x as u16) {
            let mut row = res[x];
            flip_rows(&mut row, bb, cc);
            proof {
                assert forall|y: int| 0 <= y < 9 implies #[trigger] row[y] < 512 by {
                    let v = res0[x as int][y];
                    assert(v < 512u16 && cc < 512u16 ==> (v ^ cc) < 512u16 && (v ^ 0u16) < 512u16) by (bit_vector);
                }
            }
            res.set(x, row);
        }
    }
}

pub proof fn lemma_add_outer_twice(r: Seq<u16>, bb: u16, cc: u16)
    requires
        r.len() == 9,
    ensures
        add_outer(add_outer(r, bb, cc), bb, cc) =~= r,
{
    assert forall|y: int| 0 <= y < 9 implies #[trigger] add_outer(add_outer(r, bb, cc), bb, cc)[y] == r[y] by {
        let v = r[y];
        let s = if bit(bb, y) { cc } else { 0u16 };
        assert((v ^ s) ^ s == v) by (bit_vector);
    }
}

/// The search below the first d terms.  It returns with the residuals and the first d terms as they were.
#[verifier::loop_isolation(false)]
pub fn dfs(ts: &Vec<u16>, a: &Vec<u16>, r: usize, d: usize, b: &mut Vec<u16>, c: &mut Vec<u16>, res: &mut Vec<
    [u16; 9]>) -> (found: bool)
    requires
        r <= 15,
        d <= r,
        ts.len() == 81,
        a.len() == r,
        old(b).len() == r,
        old(c).len() == r,
        store_ok(ts@, a@, old(b)@, old(c)@, old(res)@, d as int),
    ensures
        final(res).len() == 512,
        forall|xx: int| 0 <= xx < 512 ==> #[trigger] final(res)[xx]@ == old(res)[xx]@,
        final(b).len() == r,
        final(c).len() == r,
        forall|l: int| 0 <= l < d ==> final(b)[l] == old(b)[l] && final(c)[l] == old(c)[l],
        !found ==> forall|b2: Seq<u16>, c2: Seq<u16>|
            #[trigger] completes(old(b)@, old(c)@, b2, c2, d as int, r as int) ==> !is_decomp(ts@, a@, b2, c2, r as int),
    decreases r - d,
{
    let ghost b0 = b@;
    let ghost c0 = c@;
    let ghost res0 = res@;
    if d == r {
        // the leaf: every residual must be zero
        let mut x: usize = 1;
        while x < 512
            invariant
                1 <= x <= 512,
                d == r,
                res@ == res0,
                b@ == b0,
                c@ == c0,
            decreases 512 - x,
        {
            let row = res[x];
            for y in 0..9
                invariant
                    row == res0[x as int],
            {
                if row[y] != 0 {
                    proof {
                        assert forall|b2: Seq<u16>, c2: Seq<u16>|
                            #[trigger] completes(b0, c0, b2, c2, d as int, r as int) implies !is_decomp(
                            ts@,
                            a@,
                            b2,
                            c2,
                            r as int,
                        ) by {
                            if is_decomp(ts@, a@, b2, c2, r as int) {
                                lemma_resid_rest(ts@, a@, b0, c0, b2, c2, r as int, d as int, x as u16, y as int);
                                lemma_comb_zero(c2, r as int);
                                assert(res0[x as int][y as int] == resid(ts@, a@, b0, c0, x as u16, y as int, d as int));
                            }
                        }
                    }
                    return false;
                }
            }
            x = x + 1;
        }
        return true;
    }
    // the count test
    for x in 1..512
        invariant
            d < r,
            res@ == res0,
            b@ == b0,
            c@ == c0,
    {
        let row = res[x];
        proof {
            assert forall|y: int| 0 <= y < 9 implies row[y] < 512 by {
                assert(res0[x as int][y] < 512);
            }
        }
        let rk = rank9(&row);
        let u = count_u(a, x as u16, d, r);
        if (rk as u32) > u {
            proof {
                let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| rank_witness(
                    row@,
                    bas,
                    gk,
                    gr,
                    rk as nat,
                );
                assert forall|b2: Seq<u16>, c2: Seq<u16>|
                    #[trigger] completes(b0, c0, b2, c2, d as int, r as int) implies !is_decomp(
                    ts@,
                    a@,
                    b2,
                    c2,
                    r as int,
                ) by {
                    if is_decomp(ts@, a@, b2, c2, r as int) {
                        assert forall|y: int| 0 <= y < 9 implies #[trigger] row@[y] == resid(
                            ts@,
                            a@,
                            b0,
                            c0,
                            x as u16,
                            y,
                            d as int,
                        ) by {
                            assert(res0[x as int][y] == resid(ts@, a@, b0, c0, x as u16, y, d as int));
                        }
                        lemma_count_sound(ts@, a@, b0, c0, b2, c2, r as int, d as int, x as u16, row@, bas, gk, gr, rk as nat);
                    }
                }
            }
            return false;
        }
    }
    // the branch: every pair (b, c) for term d
    let ad = a[d];
    let mut bb: u16 = 1;
    while bb < 512
        invariant
            d < r,
            1 <= bb <= 512,
            res.len() == 512,
            forall|xx: int| 0 <= xx < 512 ==> #[trigger] res[xx]@ == res0[xx]@,
            b.len() == r,
            c.len() == r,
            forall|l: int| 0 <= l < d ==> b[l] == b0[l] && c[l] == c0[l],
            forall|b2: Seq<u16>, c2: Seq<u16>|
                #[trigger] completes(b0, c0, b2, c2, d as int, r as int) && b2[d as int] < bb ==> !is_decomp(
                    ts@,
                    a@,
                    b2,
                    c2,
                    r as int,
                ),
        decreases 512 - bb,
    {
        let mut cc: u16 = 1;
        while cc < 512
            invariant
                d < r,
                1 <= bb < 512,
                1 <= cc <= 512,
                res.len() == 512,
                forall|xx: int| 0 <= xx < 512 ==> #[trigger] res[xx]@ == res0[xx]@,
                b.len() == r,
                c.len() == r,
                forall|l: int| 0 <= l < d ==> b[l] == b0[l] && c[l] == c0[l],
                forall|b2: Seq<u16>, c2: Seq<u16>|
                    #[trigger] completes(b0, c0, b2, c2, d as int, r as int) && (b2[d as int] < bb || (b2[d as int]
                        == bb && c2[d as int] < cc)) ==> !is_decomp(ts@, a@, b2, c2, r as int),
            decreases 512 - cc,
        {
            b.set(d, bb);
            c.set(d, cc);
            let ghost b1 = b@;
            let ghost c1 = c@;
            let ghost res_before = res@;
            proof {
                assert forall|xx: int, y: int| 1 <= xx < 512 && 0 <= y < 9 implies #[trigger] res[xx][y] < 512 by {
                    assert(res[xx][y] == res0[xx][y]);
                }
            }
            flip_all(res, ad, bb, cc);
            proof {
                assert forall|xx: int, y: int| 1 <= xx < 512 && 0 <= y < 9 implies #[trigger] res[xx][y] == resid(
                    ts@,
                    a@,
                    b1,
                    c1,
                    xx as u16,
                    y,
                    (d + 1) as int,
                ) by {
                    lemma_resid_step(ts@, a@, b0, c0, b1, c1, d as int, xx as u16, y);
                    assert(res_before[xx][y] == res0[xx][y]);
                    let v = res0[xx][y];
                    assert(v ^ 0u16 == v) by (bit_vector);
                }
            }
            let ghost res_f1 = res@;
            let f = dfs(ts, a, r, d + 1, b, c, res);
            let ghost res_mid = res@;
            flip_all(res, ad, bb, cc);
            proof {
                assert forall|xx: int| 0 <= xx < 512 implies #[trigger] res[xx]@ == res0[xx]@ by {
                    assert(res_mid[xx]@ == res_f1[xx]@);
                    if 1 <= xx {
                        if dot(ad, xx as u16) {
                            lemma_add_outer_twice(res0[xx]@, bb, cc);
                        }
                    }
                }
            }
            if f {
                return true;
            }
            proof {
                assert forall|b2: Seq<u16>, c2: Seq<u16>|
                    #[trigger] completes(b0, c0, b2, c2, d as int, r as int) && (b2[d as int] < bb || (b2[d as int]
                        == bb && c2[d as int] < cc + 1)) implies !is_decomp(ts@, a@, b2, c2, r as int) by {
                    if b2[d as int] == bb && c2[d as int] == cc {
                        assert(completes(b1, c1, b2, c2, (d + 1) as int, r as int));
                    }
                }
            }
            cc = cc + 1;
        }
        bb = bb + 1;
    }
    proof {
        assert forall|b2: Seq<u16>, c2: Seq<u16>|
            #[trigger] completes(b0, c0, b2, c2, d as int, r as int) implies !is_decomp(ts@, a@, b2, c2, r as int) by {
            assert(b2[d as int] < 512);
        }
    }
    false
}

} // verus!
