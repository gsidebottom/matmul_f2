//! The canonicity test of ipenum (stage 3 of PLAN_ipenum.md).
//!
//! Sets of elements are compared by the least element of their symmetric difference: the set that holds it is the
//! smaller.  A solution is canonical when no listed group element maps it to a smaller set.  The search keeps, per
//! depth, the group elements that can still make a completion non-canonical (the live list): an entry (g, c) has
//! c = NONE when g fixes the prefix, and otherwise c is the least element of the symmetric difference of g(prefix)
//! and the prefix, which then lies in the prefix.  `canon_child` updates the list for a child and refutes the child
//! when some g makes every completion of it non-canonical.

use vstd::prelude::*;
use crate::ip_bits::*;
use crate::ip_spec::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::lemma_len_subset;
#[cfg(verus_keep_ghost)]
use crate::bits::{wbit, lemma_split64};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::bits::{axiom_u64_trailing_zeros, u64_trailing_zeros};

verus! {

impl IpModel {
    /// The image of element e under group element g.
    pub open spec fn gimg(&self, g: int, e: int) -> int {
        self.gperm[g * self.nx + e] as int
    }

    /// The group's tables: each g permutes the elements (it is one to one on them); gsuf[g][e] is at most the image
    /// of every later element.
    pub open spec fn group_ok(&self) -> bool {
        &&& self.ng < 0x1_0000
        &&& self.gperm.len() == self.ng * self.nx
        &&& self.gsuf.len() == self.ng * self.nx
        &&& forall|g: int, e: int| 0 <= g < self.ng && 0 <= e < self.nx ==> 0 <= #[trigger] self.gimg(g, e) < self.nx
        &&& forall|g: int, e1: int, e2: int|
            0 <= g < self.ng && 0 <= e1 < self.nx && 0 <= e2 < self.nx && #[trigger] self.gimg(g, e1) == #[trigger] self.gimg(
                g,
                e2,
            ) ==> e1 == e2
        &&& forall|g: int, e: int, e2: int|
            0 <= g < self.ng && 0 <= e < e2 < self.nx ==> #[trigger] self.gsuf[g * self.nx + e] as int
                <= #[trigger] self.gimg(g, e2)
    }
}

/// x is an element of s.
pub open spec fn mem(s: Seq<int>, x: int) -> bool {
    s.contains(x)
}

/// y is in the image of s under g.
pub open spec fn imem(md: &IpModel, g: int, s: Seq<int>, y: int) -> bool {
    exists|t: int| 0 <= t < s.len() && #[trigger] md.gimg(g, s[t]) == y
}

/// g(s) and s agree below c.
pub open spec fn agree_below(md: &IpModel, g: int, s: Seq<int>, c: int) -> bool {
    forall|x: int| x < c ==> (#[trigger] imem(md, g, s, x) <==> mem(s, x))
}

/// g(s) is smaller than s: the least element of their symmetric difference lies in g(s).
pub open spec fn img_smaller(md: &IpModel, g: int, s: Seq<int>) -> bool {
    exists|c: int| #[trigger] imem(md, g, s, c) && !mem(s, c) && agree_below(md, g, s, c)
}

/// No listed group element maps s to a smaller set.
pub open spec fn canonical(md: &IpModel, s: Seq<int>) -> bool {
    forall|g: int| 0 <= g < md.ng ==> !#[trigger] img_smaller(md, g, s)
}

/// An entry (g, c) of the live list of the prefix s.
pub open spec fn entry_ok(md: &IpModel, s: Seq<int>, g: int, c: u16) -> bool {
    &&& 0 <= g < md.ng
    &&& (c == NONE ==> forall|x: int| #[trigger] imem(md, g, s, x) <==> mem(s, x))
    &&& (c != NONE ==> mem(s, c as int) && !imem(md, g, s, c as int) && agree_below(md, g, s, c as int))
}

/// g makes no completion of p non-canonical.
pub open spec fn harmless(md: &IpModel, p: Seq<int>, g: int) -> bool {
    forall|f: Seq<int>| #[trigger] extends(f, p) && md.elems_ok(f) ==> !img_smaller(md, g, f)
}

// ---------------------------------------------------------------- completions

/// Below the last element of the prefix s, a completion f has the elements of s.
pub proof fn lemma_ext_mem(md: &IpModel, f: Seq<int>, s: Seq<int>, x: int)
    requires
        extends(f, s),
        md.elems_ok(f),
        s.len() >= 1,
        x <= s.last(),
    ensures
        mem(f, x) == mem(s, x),
{
    let d = s.len() as int;
    if mem(s, x) {
        let t = choose|t: int| 0 <= t < s.len() && s[t] == x;
        assert(f.subrange(0, d)[t] == f[t]);
    }
    if mem(f, x) {
        let t = choose|t: int| 0 <= t < f.len() && f[t] == x;
        assert(f.subrange(0, d)[d - 1] == f[d - 1]);
        if t < d {
            assert(f.subrange(0, d)[t] == f[t]);
        } else if t > d - 1 {
            assert(f[d - 1] < f[t]);
        }
    }
}

/// The image of a completion: the image of the prefix, and the images of the later elements.
pub proof fn lemma_ext_imem(md: &IpModel, g: int, f: Seq<int>, s: Seq<int>, y: int)
    requires
        extends(f, s),
        imem(md, g, f, y),
        !imem(md, g, s, y),
    ensures
        exists|t: int| s.len() <= t < f.len() && #[trigger] md.gimg(g, f[t]) == y,
{
    let t = choose|t: int| 0 <= t < f.len() && #[trigger] md.gimg(g, f[t]) == y;
    if t < s.len() {
        assert(f.subrange(0, s.len() as int)[t] == f[t]);
        assert(md.gimg(g, s[t]) == y);
    }
}

/// The image of a prefix is in the image of every completion.
pub proof fn lemma_imem_ext(md: &IpModel, g: int, f: Seq<int>, s: Seq<int>, y: int)
    requires
        extends(f, s),
        imem(md, g, s, y),
    ensures
        imem(md, g, f, y),
{
    let t = choose|t: int| 0 <= t < s.len() && #[trigger] md.gimg(g, s[t]) == y;
    assert(f.subrange(0, s.len() as int)[t] == f[t]);
    assert(md.gimg(g, f[t]) == y);
}

/// The least x >= 0 with q(x), below a known one.
pub proof fn lemma_least(q: spec_fn(int) -> bool, n: int) -> (m: int)
    requires
        0 <= n,
        q(n),
    ensures
        0 <= m <= n,
        q(m),
        forall|x: int| 0 <= x < m ==> !#[trigger] q(x),
    decreases n,
{
    if exists|x: int| 0 <= x < n && #[trigger] q(x) {
        let x = choose|x: int| 0 <= x < n && #[trigger] q(x);
        lemma_least(q, x)
    } else {
        n
    }
}

/// The elements of s and of g(s) are elements of the search.
pub proof fn lemma_range(md: &IpModel, g: int, s: Seq<int>, x: int)
    requires
        md.group_ok(),
        forall|t: int| 0 <= t < s.len() ==> 0 <= #[trigger] s[t] < md.nx,
        0 <= g < md.ng,
    ensures
        imem(md, g, s, x) ==> 0 <= x < md.nx,
        mem(s, x) ==> 0 <= x < md.nx,
{
    if imem(md, g, s, x) {
        let t = choose|t: int| 0 <= t < s.len() && #[trigger] md.gimg(g, s[t]) == x;
        assert(0 <= s[t] < md.nx);
    }
}

/// A point below b that lies in g(f) and not in f gives g(f) smaller than f, when every element of f below the
/// point is in g(f).
pub proof fn lemma_smaller_from(md: &IpModel, g: int, f: Seq<int>, b: int)
    requires
        md.group_ok(),
        md.elems_ok(f),
        0 <= g < md.ng,
        0 <= b,
        imem(md, g, f, b),
        !mem(f, b),
        forall|x: int| 0 <= x < b && mem(f, x) ==> #[trigger] imem(md, g, f, x),
    ensures
        img_smaller(md, g, f),
{
    let q = |x: int| imem(md, g, f, x) && !mem(f, x);
    let c = lemma_least(q, b);
    assert(q(c));
    assert forall|x: int| x < c implies (#[trigger] imem(md, g, f, x) <==> mem(f, x)) by {
        lemma_range(md, g, f, x);
        if 0 <= x {
            assert(!q(x));
        }
    }
    assert(agree_below(md, g, f, c));
}

// ---------------------------------------------------------------- the tests

/// g maps u below the point a up to which g(p) and p agree, and g(u) is not in p: every completion of p + u is
/// smaller in its image (ipenum's `gu < u` with c = NONE, and `gu < c`).
pub proof fn lemma_prune_below(md: &IpModel, p: Seq<int>, u: int, g: int, a: int, f: Seq<int>)
    requires
        md.model_ok(),
        md.group_ok(),
        0 <= g < md.ng,
        md.elems_ok(p.push(u)),
        agree_below(md, g, p, a),
        md.gimg(g, u) < a,
        md.gimg(g, u) < u,
        !mem(p, md.gimg(g, u)),
        extends(f, p.push(u)),
        md.elems_ok(f),
    ensures
        img_smaller(md, g, f),
{
    let s = p.push(u);
    let gu = md.gimg(g, u);
    let d = p.len() as int;
    assert(f.subrange(0, d + 1)[d] == f[d]);
    assert(s[d] == u);
    assert(f[d] == u);
    assert(md.gimg(g, f[d]) == gu);
    assert(imem(md, g, f, gu));
    assert(0 <= gu) by {
        assert(0 <= u < md.nx);
    }
    lemma_ext_mem(md, f, s, gu);
    assert(!mem(s, gu)) by {
        if mem(s, gu) {
            let t = choose|t: int| 0 <= t < s.len() && s[t] == gu;
            if t < d {
                assert(p[t] == gu);
            }
        }
    }
    assert forall|x: int| 0 <= x < gu && mem(f, x) implies #[trigger] imem(md, g, f, x) by {
        lemma_ext_mem(md, f, s, x);
        let t = choose|t: int| 0 <= t < s.len() && s[t] == x;
        if t == d {
            assert(s[t] == u);
        }
        assert(p[t] == x);
        assert(mem(p, x));
        assert(imem(md, g, p, x));
        let t2 = choose|t2: int| 0 <= t2 < p.len() && #[trigger] md.gimg(g, p[t2]) == x;
        assert(f.subrange(0, d + 1)[t2] == f[t2]);
        assert(s[t2] == p[t2]);
        assert(md.gimg(g, f[t2]) == x);
    }
    lemma_smaller_from(md, g, f, gu);
}

/// The least element of the symmetric difference of g(s) and s, when it lies in g(s), is below the last element of
/// s: g(s) has no more elements than s.
pub proof fn lemma_m_below_last(md: &IpModel, g: int, s: Seq<int>, m: int)
    requires
        md.group_ok(),
        md.elems_ok(s),
        0 <= g < md.ng,
        s.len() >= 1,
        imem(md, g, s, m),
        !mem(s, m),
        agree_below(md, g, s, m),
    ensures
        m < s.last(),
{
    if m >= s.last() {
        let ss = s.to_set();
        let isq = Seq::new(s.len(), |t: int| md.gimg(g, s[t]));
        let is = isq.to_set();
        assert(s.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i] != s[j] by {
                if i < j {
                    assert(s[i] < s[j]);
                } else {
                    assert(s[j] < s[i]);
                }
            }
        }
        s.unique_seq_to_set();
        isq.lemma_cardinality_of_set();
        assert(!ss.contains(m));
        assert forall|x: int| ss.insert(m).contains(x) implies is.contains(x) by {
            if x == m {
                let t = choose|t: int| 0 <= t < s.len() && #[trigger] md.gimg(g, s[t]) == m;
                assert(isq[t] == m);
            } else {
                assert(s.contains(x));
                let t = choose|t: int| 0 <= t < s.len() && s[t] == x;
                assert(s[t] <= s.last()) by {
                    if t < s.len() - 1 {
                        assert(s[t] < s[s.len() - 1]);
                    }
                }
                assert(x < m);
                assert(imem(md, g, s, x));
                let t2 = choose|t2: int| 0 <= t2 < s.len() && #[trigger] md.gimg(g, s[t2]) == x;
                assert(isq[t2] == x);
            }
        }
        lemma_len_subset(ss.insert(m), is);
        assert(ss.insert(m).len() == ss.len() + 1);
    }
}

/// first_diff found m in g(s) and not in s: every completion of s is smaller in its image (ipenum's in_image).
pub proof fn lemma_prune_m(md: &IpModel, s: Seq<int>, g: int, m: int, f: Seq<int>)
    requires
        md.model_ok(),
        md.group_ok(),
        0 <= g < md.ng,
        md.elems_ok(s),
        s.len() >= 1,
        imem(md, g, s, m),
        !mem(s, m),
        agree_below(md, g, s, m),
        extends(f, s),
        md.elems_ok(f),
    ensures
        img_smaller(md, g, f),
{
    lemma_m_below_last(md, g, s, m);
    lemma_range(md, g, s, m);
    lemma_imem_ext(md, g, f, s, m);
    lemma_ext_mem(md, f, s, m);
    assert forall|x: int| 0 <= x < m && mem(f, x) implies #[trigger] imem(md, g, f, x) by {
        lemma_ext_mem(md, f, s, x);
        assert(imem(md, g, s, x));
        lemma_imem_ext(md, g, f, s, x);
    }
    lemma_smaller_from(md, g, f, m);
}

/// An entry (g, c) whose c no later element can reach: g makes no completion non-canonical (ipenum drops it when
/// gsuf[g][u] > c).
pub proof fn lemma_drop(md: &IpModel, s: Seq<int>, g: int, c: int)
    requires
        md.model_ok(),
        md.group_ok(),
        0 <= g < md.ng,
        md.elems_ok(s),
        s.len() >= 1,
        mem(s, c),
        !imem(md, g, s, c),
        agree_below(md, g, s, c),
        md.gsuf[g * md.nx + s.last()] as int > c,
    ensures
        harmless(md, s, g),
{
    let u = s.last();
    let d = s.len() as int;
    assert forall|f: Seq<int>| #[trigger] extends(f, s) && md.elems_ok(f) implies !img_smaller(md, g, f) by {
        // the later elements of f map above c
        assert forall|t: int| d <= t < f.len() implies #[trigger] md.gimg(g, f[t]) > c by {
            assert(f.subrange(0, d)[d - 1] == f[d - 1]);
            assert(f[d - 1] < f[t]);
            assert(md.gsuf[g * md.nx + u] as int <= md.gimg(g, f[t]));
        }
        assert(c <= u) by {
            let t = choose|t: int| 0 <= t < s.len() && s[t] == c;
            if t < d - 1 {
                assert(s[t] < s[d - 1]);
            }
        }
        // c is in f and not in g(f), and they agree below c
        lemma_ext_mem(md, f, s, c);
        if imem(md, g, f, c) {
            lemma_ext_imem(md, g, f, s, c);
        }
        assert forall|x: int| x < c implies (#[trigger] imem(md, g, f, x) <==> mem(f, x)) by {
            lemma_ext_mem(md, f, s, x);
            if imem(md, g, f, x) && !imem(md, g, s, x) {
                lemma_ext_imem(md, g, f, s, x);
            }
            if imem(md, g, s, x) {
                lemma_imem_ext(md, g, f, s, x);
            }
        }
        if img_smaller(md, g, f) {
            let c2 = choose|c2: int| #[trigger] imem(md, g, f, c2) && !mem(f, c2) && agree_below(md, g, f, c2);
            if c2 < c {
                assert(imem(md, g, f, c2) <==> mem(f, c2));
            } else if c2 > c {
                assert(imem(md, g, f, c) <==> mem(f, c));
            }
        }
    }
}

// ---------------------------------------------------------------- first_diff

/// The least element m of the symmetric difference of g(s) and s, for s = the prefix + u, and whether it lies in g(s);
/// None when g(s) = s (ipenum's first_diff on s2 = set + u, m2 = fm + u).
pub fn first_diff(md: &IpModel, g: usize, set: &Vec<u16>, u: usize, m2: &MSet) -> (r: Option<(usize, bool)>)
    requires
        md.model_ok(),
        md.group_ok(),
        g < md.ng,
        u < md.nx,
        forall|t: int| 0 <= t < set.len() ==> (#[trigger] set[t] as int) < md.nx,
        forall|x: int| #[trigger] ibit(*m2, x) <==> mem(as_ints(set@).push(u as int), x),
    ensures
        match r {
            None => forall|x: int| #[trigger] imem(md, g as int, as_ints(set@).push(u as int), x) <==> mem(as_ints(set@).push(u as int), x),
            Some((m, inimg)) => {
                &&& m < md.nx
                &&& inimg == imem(md, g as int, as_ints(set@).push(u as int), m as int)
                &&& imem(md, g as int, as_ints(set@).push(u as int), m as int) != mem(as_ints(set@).push(u as int), m as int)
                &&& agree_below(md, g as int, as_ints(set@).push(u as int), m as int)
            },
        },
{
    let nx = md.nx;
    let ghost s = as_ints(set@).push(u as int);
    let ghost gi = g as int;
    proof {
        crate::ip_search::lemma_flat(gi, nx as int, u as int, md.ng as int);
        assert forall|t2: int| 0 <= t2 < s.len() implies 0 <= #[trigger] s[t2] < md.nx by {
            if t2 < set.len() {
                assert(s[t2] == set[t2] as int);
            }
        }
    }
    let base = g * nx;
    let mut gm = i_zero();
    let mut t: usize = 0;
    while t < set.len()
        invariant
            md.model_ok(),
            md.group_ok(),
            g < md.ng,
            u < md.nx,
            nx == md.nx,
            base == g * nx,
            gi == g as int,
            s == as_ints(set@).push(u as int),
            t <= set.len(),
            forall|t2: int| 0 <= t2 < set.len() ==> (#[trigger] set[t2] as int) < md.nx,
            forall|y: int| #[trigger] ibit(gm, y) <==> exists|t2: int| 0 <= t2 < t && #[trigger] md.gimg(gi, set[t2] as int) == y,
        decreases set.len() - t,
    {
        let e = set[t] as usize;
        proof {
            crate::ip_search::lemma_flat(gi, nx as int, e as int, md.ng as int);
        }
        let img = md.gperm[base + e] as usize;
        proof {
            assert(md.gimg(gi, e as int) == img as int);
        }
        let ghost gm0 = gm;
        i_set(&mut gm, img);
        proof {
            assert forall|y: int| #[trigger] ibit(gm, y) <==> exists|t2: int| 0 <= t2 < t + 1 && #[trigger] md.gimg(gi, set[t2] as int) == y by {
                if ibit(gm, y) && y != img as int {
                    assert(ibit(gm0, y));
                }
                if exists|t2: int| 0 <= t2 < t + 1 && #[trigger] md.gimg(gi, set[t2] as int) == y {
                    let t2 = choose|t2: int| 0 <= t2 < t + 1 && #[trigger] md.gimg(gi, set[t2] as int) == y;
                    if t2 < t {
                        assert(ibit(gm0, y));
                    }
                }
            }
        }
        t = t + 1;
    }
    let iu = md.gperm[base + u] as usize;
    proof {
        assert(md.gimg(gi, u as int) == iu as int);
    }
    let ghost gm1 = gm;
    i_set(&mut gm, iu);
    proof {
        // gm is g(s)
        assert forall|y: int| #[trigger] ibit(gm, y) <==> imem(md, gi, s, y) by {
            if ibit(gm, y) {
                if y == iu as int {
                    assert(s[s.len() - 1] == u as int);
                    assert(md.gimg(gi, s[s.len() - 1]) == y);
                } else {
                    assert(ibit(gm1, y));
                    let t2 = choose|t2: int| 0 <= t2 < set.len() && #[trigger] md.gimg(gi, set[t2] as int) == y;
                    assert(s[t2] == set[t2] as int);
                    assert(md.gimg(gi, s[t2]) == y);
                }
            }
            if imem(md, gi, s, y) {
                let t2 = choose|t2: int| 0 <= t2 < s.len() && #[trigger] md.gimg(gi, s[t2]) == y;
                if t2 < set.len() {
                    assert(s[t2] == set[t2] as int);
                    assert(ibit(gm1, y));
                }
            }
        }
    }
    let mut k: usize = 0;
    while k < IW
        invariant
            k <= IW,
            gi == g as int,
            s == as_ints(set@).push(u as int),
            forall|y: int| #[trigger] ibit(gm, y) <==> imem(md, gi, s, y),
            forall|x: int| #[trigger] ibit(*m2, x) <==> mem(s, x),
            forall|x: int| 0 <= x < 64 * k ==> (ibit(gm, x) <==> ibit(*m2, x)),
            forall|t2: int| 0 <= t2 < s.len() ==> 0 <= #[trigger] s[t2] < md.nx,
            md.group_ok(),
            md.model_ok(),
            g < md.ng,
            u < md.nx,
            forall|t2: int| 0 <= t2 < set.len() ==> (#[trigger] set[t2] as int) < md.nx,
        decreases IW - k,
    {
        let a = gm[k];
        let b = m2[k];
        let dd = a ^ b;
        if dd != 0 {
            proof {
                axiom_u64_trailing_zeros(dd);
            }
            let bt = dd.trailing_zeros() as usize;
            let inimg = (a >> bt) & 1 == 1;
            let m = 64 * k + bt;
            proof {
                let tz = bt as u64;
                lemma_split64(k as int, bt as int);
                assert(tz < 64);
                assert((dd >> tz) & 1u64 == 1u64);
                assert(dd == a ^ b && tz < 64 && (dd >> tz) & 1u64 == 1u64 ==> (((a >> tz) & 1u64 == 1u64) != ((b >> tz)
                    & 1u64 == 1u64))) by (bit_vector);
                assert(ibit(gm, m as int) == ((a >> tz) & 1u64 == 1u64));
                assert(ibit(*m2, m as int) == ((b >> tz) & 1u64 == 1u64));
                // below m the two agree
                assert forall|x: int| x < m implies (#[trigger] imem(md, gi, s, x) <==> mem(s, x)) by {
                    if 0 <= x {
                        assert(ibit(gm, x) <==> imem(md, gi, s, x));
                        assert(ibit(*m2, x) <==> mem(s, x));
                        if x < 64 * k {
                            assert(ibit(gm, x) <==> ibit(*m2, x));
                        } else {
                            let j = (x - 64 * k) as u64;
                            lemma_split64(k as int, x - 64 * k);
                            assert(j < tz);
                            assert((dd >> j) & 1u64 == 0u64);
                            assert(dd == a ^ b && j < 64 && (dd >> j) & 1u64 == 0u64 ==> (((a >> j) & 1u64 == 1u64) == ((b
                                >> j) & 1u64 == 1u64))) by (bit_vector);
                            assert(ibit(gm, x) == ((a >> j) & 1u64 == 1u64));
                            assert(ibit(*m2, x) == ((b >> j) & 1u64 == 1u64));
                        }
                    } else {
                        lemma_range(md, gi, s, x);
                    }
                }
                // m is an element of the search
                assert(imem(md, gi, s, m as int) || mem(s, m as int));
                lemma_range(md, gi, s, m as int);
            }
            return Some((m, inimg));
        }
        proof {
            assert(a ^ b == 0u64 ==> a == b) by (bit_vector);
            assert forall|x: int| 0 <= x < 64 * (k + 1) implies (ibit(gm, x) <==> ibit(*m2, x)) by {
                if x >= 64 * k {
                    lemma_split64(k as int, x - 64 * k);
                }
            }
        }
        k = k + 1;
    }
    proof {
        assert forall|x: int| #[trigger] imem(md, gi, s, x) <==> mem(s, x) by {
            assert(ibit(gm, x) <==> imem(md, gi, s, x));
            assert(ibit(*m2, x) <==> mem(s, x));
            if 0 <= x < INB {
                assert(ibit(gm, x) <==> ibit(*m2, x));
            } else {
                if imem(md, gi, s, x) {
                    assert(ibit(gm, x));
                }
                if mem(s, x) {
                    assert(ibit(*m2, x));
                }
            }
        }
    }
    None
}

// ---------------------------------------------------------------- the live list

/// The image and the elements of p + u.
pub proof fn lemma_push_mem(md: &IpModel, g: int, p: Seq<int>, u: int, x: int)
    ensures
        imem(md, g, p.push(u), x) <==> (imem(md, g, p, x) || md.gimg(g, u) == x),
        mem(p.push(u), x) <==> (mem(p, x) || x == u),
{
    let s = p.push(u);
    if imem(md, g, s, x) {
        let t = choose|t: int| 0 <= t < s.len() && #[trigger] md.gimg(g, s[t]) == x;
        if t < p.len() {
            assert(s[t] == p[t]);
            assert(md.gimg(g, p[t]) == x);
        }
    }
    if imem(md, g, p, x) {
        let t = choose|t: int| 0 <= t < p.len() && #[trigger] md.gimg(g, p[t]) == x;
        assert(s[t] == p[t]);
        assert(md.gimg(g, s[t]) == x);
    }
    if md.gimg(g, u) == x {
        assert(s[p.len() as int] == u);
        assert(md.gimg(g, s[p.len() as int]) == x);
    }
    if mem(s, x) {
        let t = choose|t: int| 0 <= t < s.len() && s[t] == x;
        if t < p.len() {
            assert(s[t] == p[t]);
        }
    }
    if mem(p, x) {
        let t = choose|t: int| 0 <= t < p.len() && p[t] == x;
        assert(s[t] == p[t]);
    }
    if x == u {
        assert(s[p.len() as int] == u);
    }
}

/// g is harmless for p: it is harmless for every child of p.
pub proof fn lemma_harmless_ext(md: &IpModel, p: Seq<int>, u: int, g: int)
    requires
        harmless(md, p, g),
    ensures
        harmless(md, p.push(u), g),
{
    assert forall|f: Seq<int>| #[trigger] extends(f, p.push(u)) && md.elems_ok(f) implies !img_smaller(md, g, f) by {
        assert(f.subrange(0, p.len() as int) =~= p) by {
            assert forall|t: int| 0 <= t < p.len() implies f.subrange(0, p.len() as int)[t] == p[t] by {
                assert(f.subrange(0, p.len() as int + 1)[t] == f[t]);
                assert(p.push(u)[t] == p[t]);
            }
        }
        assert(extends(f, p));
    }
}

/// The live lists by depth (ipenum's Search.live), flat: entry k of depth d at d * ng + k; fm is the prefix as a set.
pub struct IpCanon {
    pub fm: MSet,
    pub live: Vec<(u32, u16)>,
    pub live_len: Vec<usize>,
}

impl IpCanon {
    pub open spec fn sizes_ok(&self, md: &IpModel) -> bool {
        &&& self.live.len() == (md.r + 1) * md.ng
        &&& self.live_len.len() == md.r + 1
    }

    pub open spec fn live_at(&self, md: &IpModel, d: int, k: int) -> (u32, u16) {
        self.live[d * md.ng + k]
    }

    pub open spec fn live_entry(&self, md: &IpModel, d: int, k: int, p: Seq<int>) -> bool {
        entry_ok(md, p, self.live_at(md, d, k).0 as int, self.live_at(md, d, k).1)
    }

    pub open spec fn in_live(&self, md: &IpModel, d: int, g: int) -> bool {
        exists|k: int| 0 <= k < self.live_len[d] && #[trigger] self.live_at(md, d, k).0 as int == g
    }

    /// The live list of depth d for the prefix p: its entries are right, and every other group element is harmless.
    pub open spec fn live_ok(&self, md: &IpModel, d: int, p: Seq<int>) -> bool {
        &&& self.live_len[d] <= md.ng
        &&& forall|k: int| 0 <= k < self.live_len[d] ==> #[trigger] self.live_entry(md, d, k, p)
        &&& forall|g: int| 0 <= g < md.ng ==> #[trigger] self.in_live(md, d, g) || harmless(md, p, g)
    }

    /// fm is the prefix p as a set.
    pub open spec fn fm_ok(&self, p: Seq<int>) -> bool {
        forall|x: int| #[trigger] ibit(self.fm, x) <==> mem(p, x)
    }

    pub open spec fn canon_ok(&self, md: &IpModel, d: int, p: Seq<int>) -> bool {
        &&& self.sizes_ok(md)
        &&& self.live_ok(md, d, p)
        &&& self.fm_ok(p)
    }

    /// Is the child p + u still canonical?  Fills the live list of depth d + 1 (ipenum's canon_child).  When it
    /// returns false, some listed group element makes every completion of p + u non-canonical.
    #[verifier::loop_isolation(false)]
    pub fn canon_child(&mut self, md: &IpModel, set: &Vec<u16>, d: usize, u: usize) -> (ok: bool)
        requires
            md.model_ok(),
            md.group_ok(),
            d < md.r,
            set.len() == d,
            u < md.nx,
            md.elems_ok(as_ints(set@).push(u as int)),
            old(self).canon_ok(md, d as int, as_ints(set@)),
        ensures
            final(self).sizes_ok(md),
            final(self).fm == old(self).fm,
            forall|i: int| 0 <= i < (d + 1) * md.ng ==> #[trigger] final(self).live[i] == old(self).live[i],
            forall|j: int| 0 <= j < final(self).live_len.len() && j != d + 1 ==> #[trigger] final(self).live_len[j] == old(self).live_len[j],
            ok ==> final(self).live_ok(md, d + 1, as_ints(set@).push(u as int)),
            !ok ==> forall|f: Seq<int>| #[trigger] extends(f, as_ints(set@).push(u as int)) && md.elems_ok(f) ==> !canonical(md, f),
    {
        let ng = md.ng;
        let nx = md.nx;
        let len_in = self.live_len[d];
        let ghost p = as_ints(set@);
        let ghost s = p.push(u as int);
        let ghost di = d as int;
        let ghost c0 = *self;
        proof {
            lemma_mul_le_c(di + 1, md.r + 1, ng as int);
            assert forall|t: int| 0 <= t < set.len() implies (#[trigger] set[t] as int) < md.nx by {
                assert(s[t] == set[t] as int);
            }
            assert forall|t: int| 0 <= t < p.len() implies p[t] < u as int by {
                assert(s[t] == p[t]);
                assert(s[t] < s[p.len() as int]);
            }
        }
        let mut m2 = self.fm;
        i_set(&mut m2, u);
        proof {
            assert forall|x: int| #[trigger] ibit(m2, x) <==> mem(s, x) by {
                lemma_push_mem(md, 0, p, u as int, x);
            }
        }
        let mut n_out: usize = 0;
        let mut k: usize = 0;
        while k < len_in
            invariant
                md.model_ok(),
                md.group_ok(),
                c0.canon_ok(md, di, p),
                self.sizes_ok(md),
                ng == md.ng,
                nx == md.nx,
                d < md.r,
                u < md.nx,
                len_in == c0.live_len[di],
                len_in <= ng,
                k <= len_in,
                n_out <= k,
                self.fm == c0.fm,
                self.live_len@ == c0.live_len@,
                forall|i: int| 0 <= i < (d + 1) * md.ng ==> #[trigger] self.live[i] == c0.live[i],
                forall|x: int| #[trigger] ibit(m2, x) <==> mem(s, x),
                forall|t: int| 0 <= t < set.len() ==> (#[trigger] set[t] as int) < md.nx,
                forall|t: int| 0 <= t < p.len() ==> p[t] < u as int,
                forall|k2: int| 0 <= k2 < n_out ==> #[trigger] self.live_entry(md, di + 1, k2, s),
                forall|k1: int|
                    0 <= k1 < k ==> (exists|k2: int| 0 <= k2 < n_out && #[trigger] self.live_at(md, di + 1, k2).0 == c0.live_at(md, di, k1).0)
                        || harmless(md, s, #[trigger] c0.live_at(md, di, k1).0 as int),
            decreases len_in - k,
        {
            proof {
                crate::ip_search::lemma_flat(di, ng as int, k as int, md.r + 1);
                assert(c0.live_entry(md, di, k as int, p));
            }
            let (g, c) = self.live[d * ng + k];
            let ghost gg = g as int;
            proof {
                crate::ip_search::lemma_flat(gg, nx as int, u as int, ng as int);
            }
            let gi = g as usize * nx + u;
            let gu = md.gperm[gi] as usize;
            let ghost gu_i = md.gimg(gg, u as int);
            proof {
                assert(gu as int == gu_i);
            }
            let mut push = false;
            let mut cn: u16 = 0;
            if c == NONE {
                if gu < u {
                    proof {
                        assert(agree_below(md, gg, p, u as int)) by {
                            assert forall|x: int| x < u as int implies (#[trigger] imem(md, gg, p, x) <==> mem(p, x)) by {
                            }
                        }
                        assert(!mem(p, gu_i)) by {
                            if mem(p, gu_i) {
                                assert(imem(md, gg, p, gu_i));
                                let t = choose|t: int| 0 <= t < p.len() && #[trigger] md.gimg(gg, p[t]) == gu_i;
                                assert(0 <= p[t] < md.nx) by {
                                    assert(s[t] == p[t]);
                                }
                                assert(md.gimg(gg, p[t]) == md.gimg(gg, u as int));
                            }
                        }
                        assert forall|f: Seq<int>| #[trigger] extends(f, s) && md.elems_ok(f) implies !canonical(md, f) by {
                            lemma_prune_below(md, p, u as int, gg, u as int, f);
                        }
                    }
                    return false;
                } else if gu == u {
                    push = true;
                    cn = NONE;
                    proof {
                        assert forall|x: int| #[trigger] imem(md, gg, s, x) <==> mem(s, x) by {
                            lemma_push_mem(md, gg, p, u as int, x);
                            assert(imem(md, gg, p, x) <==> mem(p, x));
                        }
                    }
                } else {
                    proof {
                        // (g, u) is right for s
                        lemma_push_mem(md, gg, p, u as int, u as int);
                        assert(!mem(p, u as int)) by {
                            if mem(p, u as int) {
                                let t = choose|t: int| 0 <= t < p.len() && p[t] == u as int;
                            }
                        }
                        assert(imem(md, gg, p, u as int) <==> mem(p, u as int));
                        assert forall|x: int| x < u as int implies (#[trigger] imem(md, gg, s, x) <==> mem(s, x)) by {
                            lemma_push_mem(md, gg, p, u as int, x);
                            assert(imem(md, gg, p, x) <==> mem(p, x));
                        }
                        assert(entry_ok(md, s, gg, u as u16));
                    }
                    if (md.gsuf[gi] as usize) <= u {
                        push = true;
                        cn = u as u16;
                    } else {
                        proof {
                            assert(s.last() == u as int);
                            lemma_drop(md, s, gg, u as int);
                        }
                    }
                }
            } else {
                let cc = c as usize;
                proof {
                    assert(mem(p, cc as int));
                    let tc = choose|t: int| 0 <= t < p.len() && p[t] == cc as int;
                    assert(p[tc] < u as int);
                }
                if gu < cc {
                    proof {
                        assert(!mem(p, gu_i)) by {
                            if mem(p, gu_i) {
                                assert(imem(md, gg, p, gu_i));
                                let t = choose|t: int| 0 <= t < p.len() && #[trigger] md.gimg(gg, p[t]) == gu_i;
                                assert(0 <= p[t] < md.nx) by {
                                    assert(s[t] == p[t]);
                                }
                                assert(md.gimg(gg, p[t]) == md.gimg(gg, u as int));
                            }
                        }
                        assert forall|f: Seq<int>| #[trigger] extends(f, s) && md.elems_ok(f) implies !canonical(md, f) by {
                            lemma_prune_below(md, p, u as int, gg, cc as int, f);
                        }
                    }
                    return false;
                }
                if gu == cc {
                    let fd = first_diff(md, g as usize, set, u, &m2);
                    match fd {
                        None => {
                            push = true;
                            cn = NONE;
                        },
                        Some((m, inimg)) => {
                            if inimg {
                                proof {
                                    assert forall|f: Seq<int>| #[trigger] extends(f, s) && md.elems_ok(f) implies !canonical(md, f) by {
                                        lemma_prune_m(md, s, gg, m as int, f);
                                    }
                                }
                                return false;
                            }
                            proof {
                                assert(entry_ok(md, s, gg, m as u16));
                            }
                            if (md.gsuf[gi] as usize) <= m {
                                push = true;
                                cn = m as u16;
                            } else {
                                proof {
                                    assert(s.last() == u as int);
                                    lemma_drop(md, s, gg, m as int);
                                }
                            }
                        },
                    }
                } else {
                    proof {
                        // (g, c) stays right for s
                        lemma_push_mem(md, gg, p, u as int, cc as int);
                        assert forall|x: int| x < cc as int implies (#[trigger] imem(md, gg, s, x) <==> mem(s, x)) by {
                            lemma_push_mem(md, gg, p, u as int, x);
                        }
                        assert(entry_ok(md, s, gg, c));
                    }
                    if (md.gsuf[gi] as usize) <= cc {
                        push = true;
                        cn = c;
                    } else {
                        proof {
                            assert(s.last() == u as int);
                            lemma_drop(md, s, gg, cc as int);
                        }
                    }
                }
            }
            let ghost sb = *self;
            if push {
                proof {
                    crate::ip_search::lemma_flat(di + 1, ng as int, n_out as int, md.r + 1);
                }
                self.live.set((d + 1) * ng + n_out, (g, cn));
                proof {
                    assert forall|k2: int| 0 <= k2 < n_out + 1 implies #[trigger] self.live_entry(md, di + 1, k2, s) by {
                        crate::ip_search::lemma_flat(di + 1, ng as int, k2, md.r + 1);
                        if k2 < n_out as int {
                            assert(sb.live_entry(md, di + 1, k2, s));
                            assert(self.live_at(md, di + 1, k2) == sb.live_at(md, di + 1, k2));
                        }
                    }
                    assert forall|k1: int|
                        0 <= k1 < k + 1 implies (exists|k2: int| 0 <= k2 < n_out + 1 && #[trigger] self.live_at(md, di + 1, k2).0 == c0.live_at(md, di, k1).0)
                        || harmless(md, s, #[trigger] c0.live_at(md, di, k1).0 as int) by {
                        crate::ip_search::lemma_flat(di, ng as int, k1, md.r + 1);
                        if k1 == k as int {
                            assert(self.live_at(md, di + 1, n_out as int).0 == c0.live_at(md, di, k1).0);
                        } else if !harmless(md, s, c0.live_at(md, di, k1).0 as int) {
                            let k2 = choose|k2: int| 0 <= k2 < n_out && #[trigger] sb.live_at(md, di + 1, k2).0 == c0.live_at(md, di, k1).0;
                            crate::ip_search::lemma_flat(di + 1, ng as int, k2, md.r + 1);
                            assert(self.live_at(md, di + 1, k2) == sb.live_at(md, di + 1, k2));
                        }
                    }
                }
                n_out = n_out + 1;
            } else {
                proof {
                    assert forall|k1: int|
                        0 <= k1 < k + 1 implies (exists|k2: int| 0 <= k2 < n_out && #[trigger] self.live_at(md, di + 1, k2).0 == c0.live_at(md, di, k1).0)
                        || harmless(md, s, #[trigger] c0.live_at(md, di, k1).0 as int) by {
                        crate::ip_search::lemma_flat(di, ng as int, k1, md.r + 1);
                    }
                }
            }
            k = k + 1;
        }
        let ghost sx = *self;
        self.live_len.set(d + 1, n_out);
        proof {
            assert forall|k2: int| 0 <= k2 < n_out implies #[trigger] self.live_entry(md, di + 1, k2, s) by {
                assert(sx.live_entry(md, di + 1, k2, s));
            }
            assert forall|g: int| 0 <= g < md.ng implies #[trigger] self.in_live(md, di + 1, g) || harmless(md, s, g) by {
                if c0.in_live(md, di, g) {
                    let k1 = choose|k1: int| 0 <= k1 < c0.live_len[di] && #[trigger] c0.live_at(md, di, k1).0 as int == g;
                    if !harmless(md, s, c0.live_at(md, di, k1).0 as int) {
                        let k2 = choose|k2: int| 0 <= k2 < n_out && #[trigger] sx.live_at(md, di + 1, k2).0 == c0.live_at(md, di, k1).0;
                        assert(self.live_at(md, di + 1, k2) == sx.live_at(md, di + 1, k2));
                    }
                } else {
                    assert(harmless(md, p, g));
                    lemma_harmless_ext(md, p, u as int, g);
                }
            }
        }
        true
    }
}

/// d n <= m n for d <= m.
pub proof fn lemma_mul_le_c(d: int, m: int, n: int)
    requires
        0 <= d <= m,
        0 <= n,
    ensures
        d * n <= m * n,
        0 <= d * n,
{
    crate::ip_search::lemma_mul_le(d, m, n);
}

impl IpCanon {
    /// canon_ok of depth d holds for live lists with the same entries up to depth d and the same fm as a set.
    pub proof fn lemma_same_canon(c0: &IpCanon, c1: &IpCanon, md: &IpModel, d: int, p: Seq<int>)
        requires
            0 <= d <= md.r,
            c0.canon_ok(md, d, p),
            c1.sizes_ok(md),
            c1.live_len[d] == c0.live_len[d],
            forall|i: int| 0 <= i < (d + 1) * md.ng ==> #[trigger] c1.live[i] == c0.live[i],
            forall|x: int| #[trigger] ibit(c1.fm, x) <==> ibit(c0.fm, x),
        ensures
            c1.canon_ok(md, d, p),
    {
        let ng = md.ng as int;
        assert forall|k: int| 0 <= k < c1.live_len[d] implies #[trigger] c1.live_entry(md, d, k, p) by {
            crate::ip_search::lemma_flat(d, ng, k, md.r + 1);
            assert(c1.live_at(md, d, k) == c0.live_at(md, d, k));
            assert(c0.live_entry(md, d, k, p));
        }
        assert forall|g: int| 0 <= g < md.ng implies #[trigger] c1.in_live(md, d, g) || harmless(md, p, g) by {
            if c0.in_live(md, d, g) {
                let k = choose|k: int| 0 <= k < c0.live_len[d] && #[trigger] c0.live_at(md, d, k).0 as int == g;
                crate::ip_search::lemma_flat(d, ng, k, md.r + 1);
                assert(c1.live_at(md, d, k) == c0.live_at(md, d, k));
            }
        }
        assert forall|x: int| #[trigger] ibit(c1.fm, x) <==> mem(p, x) by {
            assert(ibit(c0.fm, x) <==> mem(p, x));
        }
    }

    /// live_ok depends only on the live lists.
    pub proof fn lemma_same_live(c0: &IpCanon, c1: &IpCanon, md: &IpModel, d: int, p: Seq<int>)
        requires
            c0.live_ok(md, d, p),
            c1.live@ == c0.live@,
            c1.live_len@ == c0.live_len@,
        ensures
            c1.live_ok(md, d, p),
    {
        assert forall|k: int| 0 <= k < c1.live_len[d] implies #[trigger] c1.live_entry(md, d, k, p) by {
            assert(c0.live_entry(md, d, k, p));
        }
        assert forall|g: int| 0 <= g < md.ng implies #[trigger] c1.in_live(md, d, g) || harmless(md, p, g) by {
            if c0.in_live(md, d, g) {
                let k = choose|k: int| 0 <= k < c0.live_len[d] && #[trigger] c0.live_at(md, d, k).0 as int == g;
                assert(c1.live_at(md, d, k) == c0.live_at(md, d, k));
            }
        }
    }

    /// The live list at the root: every group element, fixing the empty prefix.
    pub fn new(md: &IpModel) -> (c: IpCanon)
        requires
            md.model_ok(),
            md.group_ok(),
        ensures
            c.canon_ok(md, 0, Seq::<int>::empty()),
    {
        let r = md.r;
        let ng = md.ng;
        proof {
            assert((r + 1) * ng < 0x1_0000_0000) by (nonlinear_arith)
                requires
                    r <= 64,
                    ng < 0x1_0000,
            ;
        }
        let n_live = (r + 1) * ng;
        let mut live: Vec<(u32, u16)> = Vec::new();
        let mut i: usize = 0;
        while i < n_live
            invariant
                live.len() == i,
                i <= n_live,
                n_live == (r + 1) * ng,
                ng == md.ng,
                forall|j: int| 0 <= j < i && j < ng ==> #[trigger] live[j] == (j as u32, NONE),
            decreases n_live - i,
        {
            if i < ng {
                live.push((i as u32, NONE));
            } else {
                live.push((0u32, NONE));
            }
            i = i + 1;
        }
        let r1 = r + 1;
        let mut live_len: Vec<usize> = Vec::new();
        let mut j: usize = 0;
        while j < r1
            invariant
                live_len.len() == j,
                j <= r1,
                r1 == r + 1,
                ng == md.ng,
                forall|q: int| 0 <= q < j ==> #[trigger] live_len[q] == if q == 0 { ng } else { 0 },
            decreases r1 - j,
        {
            live_len.push(if j == 0 { ng } else { 0 });
            j = j + 1;
        }
        let c = IpCanon { fm: i_zero(), live, live_len };
        proof {
            let e = Seq::<int>::empty();
            assert(ng <= n_live) by (nonlinear_arith)
                requires
                    n_live == (r + 1) * ng,
                    0 <= r,
                    0 <= ng,
            ;
            assert forall|k: int| 0 <= k < c.live_len[0] implies #[trigger] c.live_entry(md, 0, k, e) by {
                assert(c.live_at(md, 0, k) == (k as u32, NONE));
                assert forall|x: int| #[trigger] imem(md, k, e, x) <==> mem(e, x) by {
                }
            }
            assert forall|g: int| 0 <= g < md.ng implies #[trigger] c.in_live(md, 0, g) || harmless(md, e, g) by {
                assert(c.live_at(md, 0, g).0 as int == g);
            }
            assert forall|x: int| #[trigger] ibit(c.fm, x) <==> mem(e, x) by {
            }
        }
        c
    }
}

} // verus!
