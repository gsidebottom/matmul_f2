//! The state of the completion search (stage S2 of PLAN_334.md): `Solver` of ../ccore.rs, from kern.rs and kload.rs
//! of the <3,3,3> crate without that kernel's caches.
//!
//! For every functional X below xl: the residual of the assigned terms by rows and by columns (`resid_ok` of
//! filters.rs), the number u of unassigned terms that reach X, and the information of the residual (`inf_ok`: its
//! rank when a term can still reach X, and its families and kernels when X is tight or has slack 1; ccore computes
//! them only then).  `apply` and `unapply` assign a term and take the assignment back; `load` takes a new instance
//! into a state at rest (the residuals and the information of the tables, nothing assigned) and makes the
//! hyperplane test.

use vstd::prelude::*;
use crate::linalg::*;
use crate::resid::*;
use crate::kterm::*;
use crate::filters::*;
use crate::info::*;
use crate::ktab::*;
#[cfg(verus_keep_ghost)]
use crate::tensor::{dot, dotn, tx};

verus! {

/// The new residuals are the old ones with b c^T added at the functionals in xs (ccore's apply and unapply).
pub open spec fn flipped(o: Seq<[u16; 12]>, n: Seq<[u16; 12]>, xs: Seq<u16>, b: u16, c: u16) -> bool {
    &&& n.len() == o.len()
    &&& forall|x: int| 0 <= x < o.len() ==> #[trigger] n[x]@ == (if among(xs, xs.len() as int, x) {
        add_outer(o[x]@, b, c)
    } else {
        o[x]@
    })
}

/// The terms in group g.
pub open spec fn grpf(grp: Seq<u8>, g: int) -> spec_fn(int) -> bool {
    |t: int| grp[t] as int == g
}

/// grp[l] is the first term with the first factor of term l.
pub open spec fn grp_ok(inst: Seq<u16>, grp: Seq<u8>, l: int) -> bool {
    &&& grp[l] <= l
    &&& inst[grp[l] as int] == inst[l]
    &&& forall|l2: int| 0 <= l2 < grp[l] ==> inst[l2] != inst[l]
}


/// The residual changes by the contribution of term l when l becomes assigned with (b, c).
pub proof fn lemma_resid32_assign(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, asg: u32, l: int, bb: u16, cc:
    u16, xx: u16, y: int, r: int)
    requires
        0 <= l < r <= 32,
        r <= a.len(),
        r <= b.len(),
        r <= c.len(),
        !abit(asg, l),
    ensures
        resid32(ts, a, b.update(l, bb), c.update(l, cc), asg | (1u32 << (l as u32)), xx, y, r) == resid32(ts, a, b, c, asg,
            xx, y, r) ^ (if dot(a[l], xx) && bit(bb, y) { cc } else { 0u16 }),
{
    let asg2 = asg | (1u32 << (l as u32));
    let tl = l as u32;
    let f = aterm(a, b, c, asg, true, xx, y);
    let g = aterm(a, b.update(l, bb), c.update(l, cc), asg2, true, xx, y);
    let s = if dot(a[l], xx) && bit(bb, y) { cc } else { 0u16 };
    let d = |t: int| if t == l { s } else { 0u16 };
    assert forall|t: int| 0 <= t < r implies #[trigger] g(t) == f(t) ^ d(t) by {
        let tt = t as u32;
        assert(tl < 32 && tt < 32 ==> (((asg | (1u32 << tl)) >> tt) & 1u32 == 1u32) == ((((asg >> tt) & 1u32) == 1u32)
            || tt == tl)) by (bit_vector);
        let v = f(t);
        assert(v ^ 0u16 == v && 0u16 ^ s == s) by (bit_vector);
    }
    lemma_tsum_xor(f, d, g, 0, r);
    lemma_tsum_point(d, l, s, r);
    let p = tsum(f, 0, r);
    let t0 = crate::tensor::tx(ts, xx, y);
    assert(t0 ^ (p ^ s) == (t0 ^ p) ^ s) by (bit_vector);
}

/// The sum of a function that is zero except at l.
pub proof fn lemma_tsum_point(d: spec_fn(int) -> u16, l: int, s: u16, n: int)
    requires
        0 <= l < n,
        d(l) == s,
        forall|t: int| t != l ==> #[trigger] d(t) == 0u16,
    ensures
        tsum(d, 0, n) == s,
    decreases n,
{
    if n - 1 == l {
        lemma_tsum_zero(d, 0, l);
        assert(0u16 ^ s == s) by (bit_vector);
    } else {
        lemma_tsum_point(d, l, s, n - 1);
        assert(s ^ 0u16 == s) by (bit_vector);
    }
}

/// The count of X drops by one when an unassigned term that reaches X becomes assigned.
pub proof fn lemma_ccount_assign(a: Seq<u16>, asg: u32, l: int, xx: u16, n: int)
    requires
        0 <= l < 32,
        0 <= n <= 32,
        !abit(asg, l),
    ensures
        ccount(reaches(a, asg | (1u32 << (l as u32)), xx), n) + (if l < n && dot(a[l], xx) { 1nat } else { 0nat })
            == ccount(reaches(a, asg, xx), n),
    decreases n,
{
    if n > 0 {
        lemma_ccount_assign(a, asg, l, xx, n - 1);
        let tl = l as u32;
        let tt = (n - 1) as u32;
        assert(tl < 32 && tt < 32 ==> (((asg | (1u32 << tl)) >> tt) & 1u32 == 1u32) == ((((asg >> tt) & 1u32) == 1u32)
            || tt == tl)) by (bit_vector);
    }
}

/// Adding b c^T to the rows and c b^T to the columns keeps them transposed and below 4096.
pub proof fn lemma_add_outer_transposed(rows: Seq<u16>, cols: Seq<u16>, bb: u16, cc: u16)
    requires
        transposed(rows, cols),
        forall|j: int| 0 <= j < 12 ==> #[trigger] rows[j] < 4096,
        forall|j: int| 0 <= j < 12 ==> #[trigger] cols[j] < 4096,
        bb < 4096,
        cc < 4096,
    ensures
        transposed(add_outer(rows, bb, cc), add_outer(cols, cc, bb)),
        forall|j: int| 0 <= j < 12 ==> #[trigger] add_outer(rows, bb, cc)[j] < 4096,
        forall|j: int| 0 <= j < 12 ==> #[trigger] add_outer(cols, cc, bb)[j] < 4096,
{
    assert forall|y: int, z: int| 0 <= y < 12 && 0 <= z < 12 implies #[trigger] bit(add_outer(cols, cc, bb)[z], y) == bit(
        add_outer(rows, bb, cc)[y],
        z,
    ) by {
        let p = cols[z];
        let q = rows[y];
        let ty = y as u16;
        let tz = z as u16;
        assert(bit(cols[z], y) == bit(rows[y], z));
        assert(ty < 16 && tz < 16 && (((p >> ty) & 1u16 == 1u16) == ((q >> tz) & 1u16 == 1u16)) ==> ((((p ^ (if (cc
            >> tz) & 1u16 == 1u16 { bb } else { 0u16 })) >> ty) & 1u16 == 1u16) == (((q ^ (if (bb >> ty) & 1u16 == 1u16 {
            cc
        } else {
            0u16
        })) >> tz) & 1u16 == 1u16))) by (bit_vector);
    }
    assert forall|j: int| 0 <= j < 12 implies #[trigger] add_outer(rows, bb, cc)[j] < 4096 by {
        let v = rows[j];
        assert(v < 4096u16 && cc < 4096u16 ==> (v ^ cc) < 4096u16 && (v ^ 0u16) < 4096u16) by (bit_vector);
    }
    assert forall|j: int| 0 <= j < 12 implies #[trigger] add_outer(cols, cc, bb)[j] < 4096 by {
        let v = cols[j];
        assert(v < 4096u16 && bb < 4096u16 ==> (v ^ bb) < 4096u16 && (v ^ 0u16) < 4096u16) by (bit_vector);
    }
}

/// u[x] - 1 for every x in xs (the count update of ccore's apply).
fn sub_term(u: &mut Vec<i16>, xs: &Vec<u16>, xl: usize)
    requires
        old(u).len() == xl,
        forall|i: int| 0 <= i < xs.len() ==> 1 <= #[trigger] xs[i] < xl,
        forall|i: int, j: int| 0 <= i < j < xs.len() ==> #[trigger] xs[i] < #[trigger] xs[j],
        forall|x: int| 1 <= x < xl ==> 0 <= #[trigger] old(u)[x] <= 32,
    ensures
        final(u).len() == xl,
        forall|x: int| 0 <= x < xl ==> #[trigger] final(u)[x] == (if among(xs@, xs.len() as int, x) {
            old(u)[x] - 1
        } else {
            old(u)[x] as int
        }),
{
    let ghost u0 = u@;
    let n = xs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == xs.len(),
            i <= n,
            u.len() == xl,
            u0.len() == xl,
            forall|i2: int| 0 <= i2 < xs.len() ==> 1 <= #[trigger] xs[i2] < xl,
            forall|i2: int, j: int| 0 <= i2 < j < xs.len() ==> #[trigger] xs[i2] < #[trigger] xs[j],
            forall|x: int| 1 <= x < xl ==> 0 <= #[trigger] u0[x] <= 32,
            forall|x: int| 0 <= x < xl ==> #[trigger] u[x] == (if among(xs@, i as int, x) {
                u0[x] - 1
            } else {
                u0[x] as int
            }),
        decreases n - i,
    {
        let x = xs[i] as usize;
        proof {
            assert(1 <= xs[i as int] < xl);
            assert(!among(xs@, i as int, x as int)) by {
                if among(xs@, i as int, x as int) {
                    let j = choose|j: int| 0 <= j < i && xs@[j] as int == x as int;
                    assert(xs[j] < xs[i as int]);
                }
            }
        }
        let ux = u[x];
        u.set(x, ux - 1);
        proof {
            assert forall|y: int| 0 <= y < xl implies #[trigger] u[y] == (if among(xs@, (i + 1) as int, y) {
                u0[y] - 1
            } else {
                u0[y] as int
            }) by {
                if y != x as int {
                    if among(xs@, (i + 1) as int, y) {
                        let j = choose|j: int| 0 <= j < i + 1 && xs@[j] as int == y;
                        assert(j != i);
                    }
                } else {
                    assert(xs@[i as int] as int == y);
                }
            }
        }
        i = i + 1;
    }
}

/// u[x] + 1 for every x in xs (the count update of ccore's unapply); see sub_term.
fn add_back(u: &mut Vec<i16>, xs: &Vec<u16>, xl: usize)
    requires
        old(u).len() == xl,
        forall|i: int| 0 <= i < xs.len() ==> 1 <= #[trigger] xs[i] < xl,
        forall|i: int, j: int| 0 <= i < j < xs.len() ==> #[trigger] xs[i] < #[trigger] xs[j],
        forall|x: int| 1 <= x < xl ==> 0 <= #[trigger] old(u)[x] <= 32,
    ensures
        final(u).len() == xl,
        forall|x: int| 0 <= x < xl ==> #[trigger] final(u)[x] == (if among(xs@, xs.len() as int, x) {
            old(u)[x] + 1
        } else {
            old(u)[x] as int
        }),
{
    let ghost u0 = u@;
    let n = xs.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == xs.len(),
            i <= n,
            u.len() == xl,
            u0.len() == xl,
            forall|i2: int| 0 <= i2 < xs.len() ==> 1 <= #[trigger] xs[i2] < xl,
            forall|i2: int, j: int| 0 <= i2 < j < xs.len() ==> #[trigger] xs[i2] < #[trigger] xs[j],
            forall|x: int| 1 <= x < xl ==> 0 <= #[trigger] u0[x] <= 32,
            forall|x: int| 0 <= x < xl ==> #[trigger] u[x] == (if among(xs@, i as int, x) {
                u0[x] + 1
            } else {
                u0[x] as int
            }),
        decreases n - i,
    {
        let x = xs[i] as usize;
        proof {
            assert(1 <= xs[i as int] < xl);
            assert(!among(xs@, i as int, x as int)) by {
                if among(xs@, i as int, x as int) {
                    let j = choose|j: int| 0 <= j < i && xs@[j] as int == x as int;
                    assert(xs[j] < xs[i as int]);
                }
            }
        }
        let ux = u[x];
        u.set(x, ux + 1);
        proof {
            assert forall|y: int| 0 <= y < xl implies #[trigger] u[y] == (if among(xs@, (i + 1) as int, y) {
                u0[y] + 1
            } else {
                u0[y] as int
            }) by {
                if y != x as int {
                    if among(xs@, (i + 1) as int, y) {
                        let j = choose|j: int| 0 <= j < i + 1 && xs@[j] as int == y;
                        assert(j != i);
                    }
                } else {
                    assert(xs@[i as int] as int == y);
                }
            }
        }
        i = i + 1;
    }
}


proof fn lemma_ccount_le32(p: spec_fn(int) -> bool, n: int)
    requires
        0 <= n <= 32,
    ensures
        ccount(p, n) <= 32,
{
    lemma_ccount_bound(p, n);
}

/// No set bit in the empty set of terms.
proof fn lemma_abit0(t: int)
    ensures
        !abit(0u32, t),
{
    let tt = t as u32;
    assert((0u32 >> tt) & 1u32 == 0u32) by (bit_vector);
}

/// With no term assigned, the residual is the target.
proof fn lemma_resid0(ts: Seq<u16>, a: Seq<u16>, b: Seq<u16>, c: Seq<u16>, xx: u16, y: int, r: int)
    requires
        0 <= r,
    ensures
        resid32(ts, a, b, c, 0u32, xx, y, r) == tx(ts, xx, y),
{
    let f = aterm(a, b, c, 0u32, true, xx, y);
    assert forall|t: int| 0 <= t < r implies #[trigger] f(t) == 0u16 by {
        lemma_abit0(t);
    }
    lemma_tsum_zero(f, 0, r);
    let v = tx(ts, xx, y);
    assert(v ^ 0u16 == v) by (bit_vector);
}

/// v to r zeros, in its own memory.
fn zeros16(v: &mut Vec<u16>, r: usize)
    ensures
        final(v).len() == r,
        forall|i: int| 0 <= i < r ==> #[trigger] final(v)[i] == 0,
{
    v.clear();
    for l in 0..r
        invariant
            v.len() == l,
            forall|i: int| 0 <= i < l ==> #[trigger] v[i] == 0,
    {
        v.push(0);
    }
}

/// The number of terms in each group, into gsz.
fn group_sizes(grp: &Vec<u8>, gsz: &mut Vec<u8>)
    requires
        grp.len() <= 32,
        forall|l: int| 0 <= l < grp.len() ==> #[trigger] grp[l] <= l,
    ensures
        final(gsz).len() == grp.len(),
        forall|g: int| 0 <= g < grp.len() ==> #[trigger] final(gsz)[g] as int == ccount(grpf(grp@, g), grp.len()
            as int),
{
    let r = grp.len();
    gsz.clear();
    for l in 0..r
        invariant
            gsz.len() == l,
            forall|g: int| 0 <= g < l ==> #[trigger] gsz[g] == 0,
    {
        gsz.push(0);
    }
    for l in 0..r
        invariant
            r == grp.len(),
            r <= 32,
            gsz.len() == r,
            forall|l1: int| 0 <= l1 < grp.len() ==> #[trigger] grp[l1] <= l1,
            forall|g: int| 0 <= g < r ==> #[trigger] gsz[g] as int == ccount(grpf(grp@, g), l as int),
    {
        let g = grp[l] as usize;
        proof {
            assert(grp[l as int] <= l);
            assert forall|g2: int| 0 <= g2 < r implies #[trigger] gsz[g2] <= l by {
                lemma_ccount_bound(grpf(grp@, g2), l as int);
            }
        }
        let v = gsz[g];
        gsz.set(g, v + 1);
    }
}

/// The group of term l: the first term with its first factor.
fn group_of(inst: &Vec<u16>, grp: &Vec<u8>, l: usize) -> (g: u8)
    requires
        l < inst.len() <= 32,
        grp.len() == l,
        forall|l1: int| 0 <= l1 < l ==> #[trigger] grp_ok(inst@, grp@, l1),
    ensures
        grp_ok(inst@, grp@.push(g), l as int),
{
    let al = inst[l];
    let mut g = l as u8;
    let mut l2: usize = 0;
    let mut done = false;
    while l2 < l && !done
        invariant
            l2 <= l,
            l < inst.len() <= 32,
            grp.len() == l,
            al == inst[l as int],
            forall|l1: int| 0 <= l1 < l ==> #[trigger] grp_ok(inst@, grp@, l1),
            done ==> (g as int) < l && inst[g as int] == al && forall|l3: int| 0 <= l3 < g ==> inst[l3] != al,
            !done ==> g == l && forall|l3: int| 0 <= l3 < l2 ==> inst[l3] != al,
        decreases l - l2,
    {
        if inst[l2] == al {
            g = grp[l2];
            proof {
                assert(grp_ok(inst@, grp@, l2 as int));
                if (grp[l2 as int] as int) < (l2 as int) {
                    assert(inst[grp[l2 as int] as int] != al);
                }
            }
            done = true;
        }
        l2 = l2 + 1;
    }
    proof {
        let gs = grp@.push(g);
        assert(gs[l as int] == g);
    }
    g
}

/// One more term with first factor v: u[x] + 1 for every x it reaches.
fn add_term(u: &mut Vec<i16>, xs: &Vec<u16>, xl: usize)
    requires
        old(u).len() == xl,
        forall|i: int| 0 <= i < xs.len() ==> 1 <= #[trigger] xs[i] < xl,
        forall|i: int, j: int| 0 <= i < j < xs.len() ==> #[trigger] xs[i] < #[trigger] xs[j],
        forall|x: int| 0 <= x < xl ==> 0 <= #[trigger] old(u)[x] <= 31,
    ensures
        final(u).len() == xl,
        forall|x: int| 0 <= x < xl ==> #[trigger] final(u)[x] == (if crate::resid::among(xs@, xs.len() as int, x) {
            old(u)[x] + 1
        } else {
            old(u)[x] as int
        }),
{
    let ghost u0 = u@;
    let n = xs.len();
    for i in 0..n
        invariant
            n == xs.len(),
            u.len() == xl,
            u0.len() == xl,
            forall|i2: int| 0 <= i2 < xs.len() ==> 1 <= #[trigger] xs[i2] < xl,
            forall|i2: int, j: int| 0 <= i2 < j < xs.len() ==> #[trigger] xs[i2] < #[trigger] xs[j],
            forall|x: int| 0 <= x < xl ==> 0 <= #[trigger] u0[x] <= 31,
            forall|x: int| 0 <= x < xl ==> #[trigger] u[x] == (if crate::resid::among(xs@, i as int, x) {
                u0[x] + 1
            } else {
                u0[x] as int
            }),
    {
        let x = xs[i] as usize;
        proof {
            assert(1 <= xs[i as int] < xl);
            assert(!crate::resid::among(xs@, i as int, x as int)) by {
                if crate::resid::among(xs@, i as int, x as int) {
                    let j = choose|j: int| 0 <= j < i && xs@[j] as int == x as int;
                    assert(xs[j] < xs[i as int]);
                }
            }
        }
        let ux = u[x];
        u.set(x, ux + 1);
        proof {
            assert forall|y: int| 0 <= y < xl implies #[trigger] u[y] == (if crate::resid::among(xs@, (i + 1) as int, y) {
                u0[y] + 1
            } else {
                u0[y] as int
            }) by {
                if y != x as int {
                    if crate::resid::among(xs@, (i + 1) as int, y) {
                        let j = choose|j: int| 0 <= j < i + 1 && xs@[j] as int == y;
                        assert(j != i);
                    }
                } else {
                    assert(xs@[i as int] as int == y);
                }
            }
        }
    }
}

/// The first factors, their groups, and the counts u, into a and grp.
fn terms_of(inst: &Vec<u16>, u: &mut Vec<i16>, t: &KTab, a: &mut Vec<u16>, grp: &mut Vec<u8>)
    requires
        t.tab_ok(),
        old(u).len() == t.xl,
        forall|x: int| 0 <= x < t.xl ==> #[trigger] old(u)[x] == 0,
        inst.len() <= 32,
        forall|l: int| 0 <= l < inst.len() ==> 1 <= #[trigger] inst[l] < t.xl,
    ensures
        final(a)@ == inst@,
        final(grp).len() == inst.len(),
        forall|l: int| 0 <= l < inst.len() ==> #[trigger] grp_ok(inst@, final(grp)@, l),
        final(u).len() == t.xl,
        forall|x: int| 1 <= x < t.xl ==> #[trigger] final(u)[x] as int == ccount(reaches(inst@, 0u32, x as u16),
            inst.len() as int),
{
    let xl = t.xl;
    let r = inst.len();
    a.clear();
    grp.clear();
    for l in 0..r
        invariant
            xl == t.xl,
            r == inst.len(),
            r <= 32,
            t.tab_ok(),
            u.len() == xl,
            a@ == inst@.subrange(0, l as int),
            grp.len() == l,
            forall|l3: int| 0 <= l3 < inst.len() ==> 1 <= #[trigger] inst[l3] < xl,
            forall|x: int| 0 <= x < xl ==> 0 <= #[trigger] u[x] <= l,
            forall|x: int| 1 <= x < xl ==> #[trigger] u[x] as int == ccount(reaches(inst@, 0u32, x as u16), l as int),
            forall|l1: int| 0 <= l1 < l ==> #[trigger] grp_ok(inst@, grp@, l1),
    {
        let al = inst[l];
        a.push(al);
        let g = group_of(inst, grp, l);
        let ghost grp0 = grp@;
        grp.push(g);
        proof {
            assert forall|l1: int| 0 <= l1 < l + 1 implies #[trigger] grp_ok(inst@, grp@, l1) by {
                if l1 < l {
                    assert(grp_ok(inst@, grp0, l1));
                    assert(grp@[l1] == grp0[l1]);
                }
            }
        }
        let v = al as usize;
        proof {
            assert(1 <= inst[l as int] < xl);
            assert forall|i: int| 0 <= i < t.xs[v as int].len() implies 1 <= #[trigger] t.xs[v as int][i] < xl by {
            }
            assert forall|i: int, j: int| 0 <= i < j < t.xs[v as int].len() implies #[trigger] t.xs[v as int][i]
                < #[trigger] t.xs[v as int][j] by {
            }
        }
        let ghost u0 = u@;
        add_term(u, &t.xs[v], xl);
        proof {
            assert forall|x: int| 1 <= x < xl implies #[trigger] u[x] as int == ccount(reaches(inst@, 0u32, x as u16), (l
                + 1) as int) by {
                lemma_abit0(l as int);
                let n = t.xs[v as int].len();
                assert(crate::resid::among(t.xs[v as int]@, n as int, x) == dot(v as u16, x as u16)) by {
                    if crate::resid::among(t.xs[v as int]@, n as int, x) {
                        let j = choose|j: int| 0 <= j < n && t.xs[v as int]@[j] as int == x;
                        assert(dot(v as u16, t.xs[v as int][j]));
                    }
                }
                assert(u0[x] as int == ccount(reaches(inst@, 0u32, x as u16), l as int));
            }
            assert forall|x: int| 0 <= x < xl implies 0 <= #[trigger] u[x] <= l + 1 by {
                assert(0 <= u0[x] <= l);
            }
            assert(a@ =~= inst@.subrange(0, (l + 1) as int));
        }
    }
    proof {
        assert(a@ =~= inst@);
    }
}

/// The switches of the search.  Each is a rule that leaves out children of a node; the theorem of the search holds
/// for every setting.
/// - gauge: the rule for equal first factors (kgauge.rs); its premise is `short_free` (gauge.rs).
/// - rsym: at the root, a term whose first factor no other term has takes only second factors that no symmetry
///   lowers (Tomar's root rule).
/// - psym: the symmetry of the pairs at every node (ccore's --pairsym).
#[derive(Clone, Copy)]
pub struct Opt {
    pub gauge: bool,
    pub rsym: bool,
    pub psym: bool,
}

/// Stage S9b, the lift mode of the search: when `on`, what the search looks for must also have a small lift
/// (lift.rs) in the full target `full` (108 rows, the coordinates of <3,3,4>) by the vector v, with the first factors
/// `reps` (the labels of the leaf: representatives of the cosets of the instance).
pub struct LiftData {
    pub on: bool,
    pub full: Vec<u16>,
    pub v: u16,
    pub reps: Vec<u16>,
}

/// The state of the completion search (ccore's Solver).
pub struct Kern {
    pub tb: KTab,
    /// The instance: r first factors below xl, the first term with each first factor (grp), the sizes of the groups.
    pub r: usize,
    pub a: Vec<u16>,
    pub grp: Vec<u8>,
    pub gsz: Vec<u8>,
    /// For every functional: the residual by rows and by columns, the number of unassigned terms that reach it, and
    /// its information.
    pub res: Vec<[u16; 12]>,
    pub rest: Vec<[u16; 12]>,
    pub u: Vec<i16>,
    pub inf: Vec<Info>,
    /// The assigned terms and their pairs.
    pub assigned: u32,
    pub bsel: Vec<u16>,
    pub csel: Vec<u16>,
    /// The information that the nodes on the path replaced.
    pub saved: Vec<(u16, Info)>,
    pub nodes: u64,
    pub maxnodes: u64,
    pub aborted: bool,
    pub found: bool,
    /// The completion that the search found.
    pub sol_b: Vec<u16>,
    pub sol_c: Vec<u16>,
    /// The switches.
    pub opt: Opt,
    /// The lift mode (stage S9b).
    pub lift: LiftData,
    /// The completions that passed the lift test (a count for the record; no proof reads it).
    pub lift_n: u64,
    /// Per depth: the term without a candidate pair at the last node of that depth that ended so (255: none).  A
    /// hint for the order of the work at the next node of the depth (ccore's lastdead); no proof reads it.
    pub lastdead: [u8; 40],
    /// Per depth: how many nodes in a row lived on after the choice of their branching term (ccore's alive_run of
    /// 2026-12-24); from four on, `choose` leaves out its first pass of counts.  A hint; no proof reads it.
    pub alive_run: [u8; 40],
}

impl Kern {
    /// The residual of X, the count of X.
    pub open spec fn x_ok(&self, x: int) -> bool {
        &&& resid_ok(self.tb.ts@, self.a@, self.bsel@, self.csel@, self.assigned, x as u16, self.r as int, self.res[x]@,
            self.rest[x]@)
        &&& self.u[x] as int == ccount(reaches(self.a@, self.assigned, x as u16), self.r as int)
    }

    pub open spec fn state_ok(&self) -> bool {
        &&& self.tb.tab_ok()
        &&& self.r <= 32
        &&& self.a.len() == self.r
        &&& self.bsel.len() == self.r
        &&& self.csel.len() == self.r
        &&& forall|l: int| 0 <= l < self.r ==> 1 <= #[trigger] self.a[l] < self.tb.xl
        &&& self.res.len() == self.tb.xl
        &&& self.rest.len() == self.tb.xl
        &&& self.u.len() == self.tb.xl
        &&& self.inf.len() == self.tb.xl
        &&& forall|t: int| self.r <= t < 32 ==> !#[trigger] abit(self.assigned, t)
        &&& forall|x: int| 1 <= x < self.tb.xl ==> #[trigger] self.x_ok(x)
        &&& forall|l: int| 0 <= l < self.r && #[trigger] abit(self.assigned, l) ==> 1 <= self.bsel[l] < 4096 && 1
            <= self.csel[l] < 4096
        &&& self.grp.len() == self.r
        &&& forall|l: int| 0 <= l < self.r ==> #[trigger] self.grp[l] < 32
        &&& forall|l: int| 0 <= l < self.r ==> #[trigger] grp_ok(self.a@, self.grp@, l)
        &&& self.gsz.len() == self.r
        &&& forall|g: int| 0 <= g < self.r ==> #[trigger] self.gsz[g] as int == ccount(grpf(self.grp@, g), self.r as int)
    }

    /// The fields that apply and unapply leave alone.
    pub open spec fn same_fixed(&self, other: &Kern) -> bool {
        &&& self.tb == other.tb
        &&& self.r == other.r
        &&& self.a@ == other.a@
        &&& self.lift == other.lift
        &&& self.grp@ == other.grp@
        &&& self.gsz@ == other.gsz@
        &&& self.inf@ == other.inf@
        &&& self.saved@ == other.saved@
        &&& self.nodes == other.nodes
        &&& self.maxnodes == other.maxnodes
        &&& self.aborted == other.aborted
        &&& self.found == other.found
        &&& self.sol_b@ == other.sol_b@
        &&& self.sol_c@ == other.sol_c@
        &&& self.opt == other.opt
    }

    /// The information of X is that of its residual: its rank when a term can still reach X, and all of it when X
    /// is tight or has slack 1.
    pub open spec fn inf_ok(&self, x: int) -> bool {
        // a functional whose stored rank leaves it a slack of 2 or more is read by no rule: then nothing is asked
        // (stage S7: it may keep the information of an ancestor until its rank is needed), except for a full
        // information (kf) up to slack 3, which a child derives its own from (a functional that waits has a
        // stored slack of 4 or more)
        self.u[x] >= 1 && (self.u[x] as int <= self.inf[x].rk + 1 || (self.inf[x].kf != 0 && self.u[x] as int
            <= self.inf[x].rk + 3)) ==> {
            &&& exists|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger]
                rank_witness(self.res[x]@, bas, gk, gr, self.inf[x].rk as nat)
            &&& info_kok(self.inf[x], self.res[x]@, self.rest[x]@)
        }
    }

    /// Stage S7, part b: the stored information of X has the rank of the parent's residual R + b c^T (R the residual
    /// now, (b, c) the pair that the parent's child assigned) when it leaves X a slack of 1 or less there.
    pub open spec fn pinf_ok(&self, x: int, b: u16, c: u16) -> bool {
        (self.u[x] as int <= self.inf[x].rk as int || (self.inf[x].kf != 0 && self.u[x] as int <= self.inf[x].rk as int
            + 2)) ==> exists|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger]
            rank_witness(add_outer(self.res[x]@, b, c), bas, gk, gr, self.inf[x].rk as nat)
    }

    pub open spec fn infs_ok(&self) -> bool {
        forall|x: int| 1 <= x < self.tb.xl ==> #[trigger] self.inf_ok(x)
    }

    /// The same for the functionals that term l does not reach.
    /// The information of the functionals that term l reaches is that of the residuals (all that the candidate
    /// pairs of l read).
    pub open spec fn infs_ok_for(&self, l: int) -> bool {
        forall|x: int| 1 <= x < self.tb.xl && dot(self.a[l], x as u16) ==> #[trigger] self.inf_ok(x)
    }

    pub open spec fn infs_ok_off(&self, l: int) -> bool {
        forall|x: int| 1 <= x < self.tb.xl && !dot(self.a[l], x as u16) ==> #[trigger] self.inf_ok(x)
    }

    /// Between two leaves: the residuals and the information of the tables, nothing assigned, nothing saved.
    pub open spec fn at_rest(&self) -> bool {
        &&& self.tb.tab_ok()
        &&& self.res.len() == self.tb.xl
        &&& self.rest.len() == self.tb.xl
        &&& forall|x: int| 0 <= x < self.tb.xl ==> #[trigger] self.res[x]@ == self.tb.tx[x]@
        &&& forall|x: int| 0 <= x < self.tb.xl ==> #[trigger] self.rest[x]@ == self.tb.txt[x]@
        &&& self.inf@ == self.tb.inf@
        &&& self.u.len() == self.tb.xl
        &&& self.saved@.len() == 0
        &&& self.assigned == 0
    }

    /// No decomposition completes the assigned terms.
    pub open spec fn no_completion(&self) -> bool {
        forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
            completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) ==> !is_decomp32(
                self.tb.ts@,
                self.a@,
                b2,
                c2,
                self.r as int,
            )
    }

    /// A state at rest for the tables tb.
    pub fn new(tb: KTab, maxnodes: u64) -> (k: Kern)
        requires
            tb.tab_ok(),
        ensures
            k.at_rest(),
            k.tb == tb,
            k.maxnodes == maxnodes,
            !k.lift.on,
    {
        let xl = tb.xl;
        let mut res: Vec<[u16; 12]> = Vec::new();
        let mut rest: Vec<[u16; 12]> = Vec::new();
        let mut inf: Vec<Info> = Vec::new();
        let mut u: Vec<i16> = Vec::new();
        for x in 0..xl
            invariant
                xl == tb.xl,
                tb.tab_ok(),
                res.len() == x,
                rest.len() == x,
                inf.len() == x,
                u.len() == x,
                forall|x2: int| 0 <= x2 < x ==> #[trigger] res[x2] == tb.tx[x2],
                forall|x2: int| 0 <= x2 < x ==> #[trigger] rest[x2] == tb.txt[x2],
                forall|x2: int| 0 <= x2 < x ==> #[trigger] inf[x2] == tb.inf[x2],
        {
            res.push(tb.tx[x]);
            rest.push(tb.txt[x]);
            inf.push(tb.inf[x]);
            u.push(0);
        }
        proof {
            assert(inf@ =~= tb.inf@);
        }
        Kern {
            tb,
            r: 0,
            a: Vec::new(),
            grp: Vec::new(),
            gsz: Vec::new(),
            res,
            rest,
            u,
            inf,
            assigned: 0,
            bsel: Vec::new(),
            csel: Vec::new(),
            saved: Vec::new(),
            nodes: 0,
            maxnodes,
            aborted: false,
            found: false,
            sol_b: Vec::new(),
            sol_c: Vec::new(),
            opt: Opt { gauge: false, rsym: false, psym: false },
            lift: LiftData { on: false, full: Vec::new(), v: 0, reps: Vec::new() },
            lift_n: 0,
            lastdead: [255u8; 40],
            alive_run: [0u8; 40],
        }
    }
}

impl Kern {
    /// Assign the unassigned term l the pair (b, c) (ccore's apply, with the bit of l in assigned set here).
    #[verifier::loop_isolation(false)]
    pub fn apply(&mut self, l: usize, bb: u16, cc: u16)
        requires
            old(self).state_ok(),
            l < old(self).r,
            !abit(old(self).assigned, l as int),
            1 <= bb < 4096,
            1 <= cc < 4096,
        ensures
            final(self).state_ok(),
            final(self).same_fixed(old(self)),
            final(self).assigned == old(self).assigned | (1u32 << (l as u32)),
            final(self).bsel@ == old(self).bsel@.update(l as int, bb),
            final(self).csel@ == old(self).csel@.update(l as int, cc),
            flipped(old(self).res@, final(self).res@, old(self).tb.xs[old(self).a[l as int] as int]@, bb, cc),
            flipped(old(self).rest@, final(self).rest@, old(self).tb.xs[old(self).a[l as int] as int]@, cc, bb),
            forall|x: int| 0 <= x < old(self).tb.xl ==> #[trigger] final(self).u[x] == (if among(
                old(self).tb.xs[old(self).a[l as int] as int]@,
                old(self).tb.xs[old(self).a[l as int] as int].len() as int,
                x,
            ) {
                old(self).u[x] - 1
            } else {
                old(self).u[x] as int
            }),
    {
        let ghost old_self = *self;
        let v = self.a[l] as usize;
        proof {
            assert(1 <= self.a[l as int] < self.tb.xl);
        }
        crate::resid::flip(&mut self.res, &mut self.rest, &self.tb.xs[v], bb, cc);
        let n = self.tb.xs[v].len();
        let ghost u0 = self.u@;
        proof {
            assert forall|x: int| 1 <= x < self.tb.xl implies u0[x] as int == ccount(reaches(self.a@, self.assigned,
                x as u16), self.r as int) by {
                assert(old_self.x_ok(x));
            }
        }
        proof {
            assert forall|i: int| 0 <= i < self.tb.xs[v as int].len() implies 1 <= #[trigger] self.tb.xs[v as
                int][i] < self.tb.xl by {
            }
            assert forall|i: int, j: int| 0 <= i < j < self.tb.xs[v as int].len() implies #[trigger] self.tb.xs[v as
                int][i] < #[trigger] self.tb.xs[v as int][j] by {
            }
            assert forall|x: int| 1 <= x < self.tb.xl implies 0 <= #[trigger] u0[x] <= 32 by {
                lemma_ccount_le32(reaches(self.a@, self.assigned, x as u16), self.r as int);
            }
        }
        sub_term(&mut self.u, &self.tb.xs[v], self.tb.xl);

        let ghost asg0 = self.assigned;
        self.assigned = self.assigned | (1u32 << (l as u32));
        self.bsel.set(l, bb);
        self.csel.set(l, cc);
        proof {
            let lt = l as int;
            let tl = l as u32;
            assert forall|t: int| self.r <= t < 32 implies !#[trigger] abit(self.assigned, t) by {
                let tt = t as u32;
                assert(!abit(asg0, t));
                assert(tl < 32 && tt < 32 && tt != tl ==> (((asg0 | (1u32 << tl)) >> tt) & 1u32 == 1u32) == (((asg0 >> tt)
                    & 1u32) == 1u32)) by (bit_vector);
            }
            assert forall|t: int| 0 <= t < self.r && #[trigger] abit(self.assigned, t) implies 1 <= self.bsel[t] < 4096
                && 1 <= self.csel[t] < 4096 by {
                let tt = t as u32;
                assert(tl < 32 && tt < 32 && tt != tl ==> (((asg0 | (1u32 << tl)) >> tt) & 1u32 == 1u32) == (((asg0 >> tt)
                    & 1u32) == 1u32)) by (bit_vector);
                if t != lt {
                    assert(abit(asg0, t));
                }
            }
            assert forall|x: int| 1 <= x < self.tb.xl implies #[trigger] self.x_ok(x) by {
                assert(old_self.x_ok(x));
                let xx = x as u16;
                assert(crate::resid::among(self.tb.xs[v as int]@, n as int, x) == dot(v as u16, xx)) by {
                    if crate::resid::among(self.tb.xs[v as int]@, n as int, x) {
                        let j = choose|j: int| 0 <= j < n && self.tb.xs[v as int]@[j] as int == x;
                        assert(dot(v as u16, self.tb.xs[v as int][j]));
                    }
                }
                assert(self.a@[lt] == v as u16);
                lemma_add_outer_transposed(old_self.res[x]@, old_self.rest[x]@, bb, cc);
                assert forall|y: int| 0 <= y < 12 implies #[trigger] self.res[x]@[y] == resid32(self.tb.ts@, self.a@,
                    self.bsel@, self.csel@, self.assigned, xx, y, self.r as int) by {
                    lemma_resid32_assign(self.tb.ts@, self.a@, old_self.bsel@, old_self.csel@, asg0, lt, bb, cc, xx, y,
                        self.r as int);
                    let w = old_self.res[x]@[y];
                    assert(w ^ 0u16 == w) by (bit_vector);
                }
                lemma_ccount_assign(self.a@, asg0, lt, xx, self.r as int);
            }
        }
    }

    /// Undo the assignment of term l (ccore's unapply, clearing the bit of l in assigned here).
    #[verifier::loop_isolation(false)]
    pub fn unapply(&mut self, l: usize, bb: u16, cc: u16)
        requires
            old(self).state_ok(),
            l < old(self).r,
            abit(old(self).assigned, l as int),
            old(self).bsel[l as int] == bb,
            old(self).csel[l as int] == cc,
        ensures
            final(self).state_ok(),
            final(self).same_fixed(old(self)),
            final(self).assigned == old(self).assigned & !(1u32 << (l as u32)),
            final(self).bsel@ == old(self).bsel@,
            final(self).csel@ == old(self).csel@,
            flipped(old(self).res@, final(self).res@, old(self).tb.xs[old(self).a[l as int] as int]@, bb, cc),
            flipped(old(self).rest@, final(self).rest@, old(self).tb.xs[old(self).a[l as int] as int]@, cc, bb),
            forall|x: int| 0 <= x < old(self).tb.xl ==> #[trigger] final(self).u[x] == (if among(
                old(self).tb.xs[old(self).a[l as int] as int]@,
                old(self).tb.xs[old(self).a[l as int] as int].len() as int,
                x,
            ) {
                old(self).u[x] + 1
            } else {
                old(self).u[x] as int
            }),
    {
        let ghost old_self = *self;
        let v = self.a[l] as usize;
        proof {
            assert(1 <= self.a[l as int] < self.tb.xl);
            assert(1 <= bb < 4096 && 1 <= cc < 4096);
        }
        crate::resid::flip(&mut self.res, &mut self.rest, &self.tb.xs[v], bb, cc);
        let n = self.tb.xs[v].len();
        let ghost u0 = self.u@;
        let ghost asg = self.assigned;
        let tl = l as u32;
        let ghost asg2 = asg & !(1u32 << tl);
        proof {
            assert(asg2 | (1u32 << tl) == asg && !abit(asg2, l as int)) by {
                assert(tl < 32 && (asg >> tl) & 1u32 == 1u32 ==> ((asg & !(1u32 << tl)) | (1u32 << tl)) == asg && !(((asg
                    & !(1u32 << tl)) >> tl) & 1u32 == 1u32)) by (bit_vector);
            }
            assert forall|x: int| 1 <= x < self.tb.xl implies u0[x] as int == ccount(reaches(self.a@, asg, x as u16),
                self.r as int) by {
                assert(old_self.x_ok(x));
            }
        }
        proof {
            assert forall|i: int| 0 <= i < self.tb.xs[v as int].len() implies 1 <= #[trigger] self.tb.xs[v as
                int][i] < self.tb.xl by {
            }
            assert forall|i: int, j: int| 0 <= i < j < self.tb.xs[v as int].len() implies #[trigger] self.tb.xs[v as
                int][i] < #[trigger] self.tb.xs[v as int][j] by {
            }
            assert forall|x: int| 1 <= x < self.tb.xl implies 0 <= #[trigger] u0[x] <= 32 by {
                lemma_ccount_le32(reaches(self.a@, asg, x as u16), self.r as int);
            }
        }
        add_back(&mut self.u, &self.tb.xs[v], self.tb.xl);

        self.assigned = self.assigned & !(1u32 << tl);
        proof {
            let lt = l as int;
            assert(self.assigned == asg2);
            assert forall|t: int| self.r <= t < 32 implies !#[trigger] abit(self.assigned, t) by {
                let tt = t as u32;
                assert(!abit(asg, t));
                assert(tt < 32 && !(((asg >> tt) & 1u32) == 1u32) ==> !((((asg & !(1u32 << tl)) >> tt) & 1u32) == 1u32))
                    by (bit_vector);
            }
            assert forall|t: int| 0 <= t < self.r && #[trigger] abit(self.assigned, t) implies 1 <= self.bsel[t] < 4096
                && 1 <= self.csel[t] < 4096 by {
                let tt = t as u32;
                assert(tt < 32 && ((((asg & !(1u32 << tl)) >> tt) & 1u32) == 1u32) ==> (((asg >> tt) & 1u32) == 1u32))
                    by (bit_vector);
                assert(abit(asg, t));
            }
            assert(self.bsel@.update(lt, bb) == self.bsel@);
            assert(self.csel@.update(lt, cc) == self.csel@);
            assert forall|x: int| 1 <= x < self.tb.xl implies #[trigger] self.x_ok(x) by {
                assert(old_self.x_ok(x));
                let xx = x as u16;
                assert(crate::resid::among(self.tb.xs[v as int]@, n as int, x) == dot(v as u16, xx)) by {
                    if crate::resid::among(self.tb.xs[v as int]@, n as int, x) {
                        let j = choose|j: int| 0 <= j < n && self.tb.xs[v as int]@[j] as int == x;
                        assert(dot(v as u16, self.tb.xs[v as int][j]));
                    }
                }
                assert(self.a@[lt] == v as u16);
                lemma_add_outer_transposed(old_self.res[x]@, old_self.rest[x]@, bb, cc);
                assert forall|y: int| 0 <= y < 12 implies #[trigger] self.res[x]@[y] == resid32(self.tb.ts@, self.a@,
                    self.bsel@, self.csel@, self.assigned, xx, y, self.r as int) by {
                    lemma_resid32_assign(self.tb.ts@, self.a@, self.bsel@, self.csel@, asg2, lt, bb, cc, xx, y,
                        self.r as int);
                    let w = old_self.res[x]@[y];
                    let s0 = if dot(self.a@[lt], xx) && bit(bb, y) { cc } else { 0u16 };
                    let p = resid32(self.tb.ts@, self.a@, self.bsel@, self.csel@, asg2, xx, y, self.r as int);
                    assert(asg2 | (1u32 << (lt as u32)) == asg);
                    assert(w == p ^ s0);
                    assert((p ^ s0) ^ s0 == p && (p ^ 0u16) == p && w ^ 0u16 == w) by (bit_vector);
                }
                lemma_ccount_assign(self.a@, asg2, lt, xx, self.r as int);
            }
        }
    }
}

impl Kern {
    /// ccore's begin: the instance's first factors, the counts u, the groups of equal first factors, and the
    /// hyperplane test (false: some T(X) has a rank above the number of terms that reach X, so no completion).  The
    /// state is at rest before and after.
    pub fn load(&mut self, inst: &Vec<u16>) -> (ok: bool)
        requires
            old(self).at_rest(),
            inst.len() <= 32,
            forall|l: int| 0 <= l < inst.len() ==> 1 <= #[trigger] inst[l] < old(self).tb.xl,
        ensures
            final(self).tb == old(self).tb,
            final(self).state_ok(),
            final(self).infs_ok(),
            final(self).at_rest(),
            final(self).r == inst.len(),
            final(self).a@ == inst@,
            !final(self).found,
            !final(self).aborted,
            final(self).nodes == 0,
            final(self).maxnodes == old(self).maxnodes,
            final(self).opt == old(self).opt,
            final(self).lift == old(self).lift,
            final(self).saved@ == old(self).saved@,
            !ok ==> final(self).no_completion(),
    {
        let xl = self.tb.xl;
        for x in 0..xl
            invariant
                xl == self.tb.xl,
                self.u.len() == xl,
                self.tb == old(self).tb,
                self.res@ == old(self).res@,
                self.rest@ == old(self).rest@,
                self.inf@ == old(self).inf@,
                self.sol_b@ == old(self).sol_b@,
                self.sol_c@ == old(self).sol_c@,
                self.saved@ == old(self).saved@,
                self.assigned == old(self).assigned,
                self.maxnodes == old(self).maxnodes,
                self.opt == old(self).opt,
                forall|x2: int| 0 <= x2 < x ==> #[trigger] self.u[x2] == 0,
        {
            self.u.set(x, 0);
        }
        let r = inst.len();
        self.r = r;
        terms_of(inst, &mut self.u, &self.tb, &mut self.a, &mut self.grp);
        zeros16(&mut self.bsel, r);
        zeros16(&mut self.csel, r);
        proof {
            assert forall|l: int| 0 <= l < self.grp.len() implies #[trigger] self.grp[l] <= l by {
                assert(grp_ok(inst@, self.grp@, l));
            }
        }
        group_sizes(&self.grp, &mut self.gsz);
        self.assigned = 0;
        self.nodes = 0;
        self.aborted = false;
        self.found = false;
        proof {
            assert forall|t: int| self.r <= t < 32 implies !#[trigger] abit(self.assigned, t) by {
                lemma_abit0(t);
            }
            assert forall|t: int| 0 <= t < self.r && #[trigger] abit(self.assigned, t) implies 1 <= self.bsel[t] < 4096 && 1
                <= self.csel[t] < 4096 by {
                lemma_abit0(t);
            }
            assert forall|x: int| 1 <= x < self.tb.xl implies #[trigger] self.x_ok(x) by {
                assert(x0_good(self.tb.ts@, self.tb.tx@, self.tb.txt@, self.tb.inf@, x));
                assert(self.res[x]@ == self.tb.tx[x]@);
                assert(self.rest[x]@ == self.tb.txt[x]@);
                assert forall|y: int| 0 <= y < 12 implies #[trigger] self.res[x]@[y] == resid32(self.tb.ts@, self.a@,
                    self.bsel@, self.csel@, self.assigned, x as u16, y, self.r as int) by {
                    lemma_resid0(self.tb.ts@, self.a@, self.bsel@, self.csel@, x as u16, y, self.r as int);
                }
            }
            assert forall|l: int| 0 <= l < self.r implies #[trigger] self.grp[l] < 32 by {
                assert(grp_ok(inst@, self.grp@, l));
            }
            assert forall|x: int| 1 <= x < self.tb.xl implies #[trigger] self.inf_ok(x) by {
                assert(x0_good(self.tb.ts@, self.tb.tx@, self.tb.txt@, self.tb.inf@, x));
                assert(self.res[x]@ == self.tb.tx[x]@);
                assert(self.rest[x]@ == self.tb.txt[x]@);
                assert(self.inf[x] == self.tb.inf[x]);
            }
        }
        self.hyper_ok()
    }

    /// The hyperplane test: false when some T(X) has a rank above the number of terms that reach X.
    fn hyper_ok(&self) -> (ok: bool)
        requires
            self.state_ok(),
            self.at_rest(),
        ensures
            !ok ==> self.no_completion(),
    {
        let xl = self.tb.xl;
        for x in 1..xl
            invariant
                self.state_ok(),
                self.at_rest(),
                xl == self.tb.xl,
        {
            if self.inf[x].rk as i16 > self.u[x] {
                proof {
                    assert(x0_good(self.tb.ts@, self.tb.tx@, self.tb.txt@, self.tb.inf@, x as int));
                    assert(self.x_ok(x as int));
                    assert(self.res[x as int]@ == self.tb.tx[x as int]@);
                    assert(self.inf[x as int] == self.tb.inf[x as int]);
                    let (bas, gk, gr) = choose|bas: Seq<u16>, gk: Seq<u16>, gr: Seq<u16>| #[trigger] rank_witness(
                        self.tb.tx[x as int]@,
                        bas,
                        gk,
                        gr,
                        self.tb.inf[x as int].rk as nat,
                    );
                    assert forall|b2: Seq<u16>, c2: Seq<u16>| #[trigger]
                        completes32(self.bsel@, self.csel@, self.assigned, b2, c2, self.r as int) implies !is_decomp32(
                        self.tb.ts@,
                        self.a@,
                        b2,
                        c2,
                        self.r as int,
                    ) by {
                        if is_decomp32(self.tb.ts@, self.a@, b2, c2, self.r as int) {
                            lemma_count_sound32(self.tb.ts@, self.a@, self.bsel@, self.csel@, self.assigned, b2, c2,
                                self.r as int, x as u16, self.res[x as int]@, bas, gk, gr, self.tb.inf[x as int].rk as nat);
                        }
                    }
                }
                return false;
            }
        }
        true
    }
}

} // verus!
