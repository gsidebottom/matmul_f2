//! ipenum's model built from the parsed IP file (stage 4 of PLAN_ipenum.md).
//!
//! The driver reads the file (Tomar's format) into an `IpFile`: the size r of a solution, the number of labels,
//! every row with its capacity (rows of one label included), and the group, a list of permutations of the labels.
//! `build` makes the model of the search from it, as ipenum's load_model does:
//! - the bound of each label: the least of r and of the capacities of the rows that hold it (`ubmin`);
//! - the elements: the copies of the labels, in the given order of the labels;
//! - the rows that can bind (a row of more than one label, with more copies than its capacity and a capacity
//!   below r), over the elements;
//! - the group on the elements (copy k of label l goes to copy k of the image of l), without the identity and
//!   without repeats; its table gsuf; the sets above and pool0.
//!
//! It returns None where ipenum stops with an error, and where the file breaks a rule that ipenum does not check:
//! a label out of range, a label twice in a row, a negative capacity in a row of one label (ipenum reads it as 0),
//! a group element that is not a permutation of the labels.
//!
//! The theorems:
//! - `theorem_lfeasible`: for every solution c over the labels (c[l] copies of label l, r in all, every row of the
//!   file within its capacity), the elements of c (the first c[l] copies of each label l, in increasing order) are
//!   a feasible sequence of the model;
//! - `theorem_efeasible`: every feasible sequence s of the model is the sequence of the elements of a solution over
//!   the labels, ecount(s) (the number of copies of each label in s).
//! So the feasible sequences of the model are exactly the elements of the solutions over the labels, every row of
//! the file counted, rows of one label and rows that cannot bind included.

use vstd::prelude::*;
use crate::ip_bits::*;
use crate::ip_spec::*;
#[cfg(verus_keep_ghost)]
use crate::ip_search::{imin, lemma_flat, lemma_mul_le};
#[cfg(verus_keep_ghost)]
use crate::kterm::ccount;

verus! {

// ---------------------------------------------------------------- the IP over the labels

/// The IP as the driver reads it from the file.
pub struct IpFile {
    /// The size of a solution.
    pub r: usize,
    /// The number of labels.
    pub nl: usize,
    /// Every row of the file: its labels and its capacity (rows of one label included).
    pub rows: Vec<Vec<u16>>,
    pub caps: Vec<i64>,
    /// The group: permutations of the labels, as the file lists them.
    pub perms: Vec<Vec<u16>>,
}

/// 0, 1, ..., n - 1.
pub open spec fn upto(n: int) -> Seq<int> {
    Seq::new(n as nat, |i: int| i)
}

/// The sum of c over the labels of ls.
pub open spec fn lsum(c: Seq<int>, ls: Seq<int>) -> int
    decreases ls.len(),
{
    if ls.len() == 0 {
        0
    } else {
        lsum(c, ls.drop_last()) + c[ls.last()]
    }
}

/// l is one of the labels of ls.
pub open spec fn lin(ls: Seq<int>, l: int) -> bool {
    exists|t: int| 0 <= t < ls.len() && #[trigger] ls[t] == l
}

/// No label is twice in ls.
pub open spec fn nodup(ls: Seq<int>) -> bool {
    forall|t1: int, t2: int| 0 <= t1 < t2 < ls.len() ==> #[trigger] ls[t1] != #[trigger] ls[t2]
}

/// max(x, 0).
pub open spec fn imax0(x: int) -> int {
    if x < 0 {
        0
    } else {
        x
    }
}

/// l is one of the first t terms of row.
pub open spec fn pin(row: Seq<u16>, t: int, l: int) -> bool {
    exists|t2: int| 0 <= t2 < t && (#[trigger] row[t2]) as int == l
}

impl IpFile {
    /// The labels of row i, as numbers.
    pub open spec fn rlab(&self, i: int) -> Seq<int> {
        as_ints(self.rows[i]@)
    }

    /// Row i as the build needs it: labels below nl, no label twice, at most 65,536 labels, and a capacity of at
    /// least 0.
    pub open spec fn row_ok(&self, i: int) -> bool {
        &&& self.rows[i].len() <= 0x1_0000
        &&& forall|t: int| 0 <= t < self.rows[i].len() ==> (#[trigger] self.rows[i][t] as int) < self.nl
        &&& nodup(self.rlab(i))
        &&& self.caps[i] >= 0
    }

    /// c is a solution over the labels: c[l] copies of label l, r in all, every row within its capacity.
    pub open spec fn lfeasible(&self, c: Seq<int>) -> bool {
        &&& c.len() == self.nl
        &&& forall|l: int| 0 <= l < self.nl ==> 0 <= #[trigger] c[l]
        &&& lsum(c, upto(self.nl as int)) == self.r
        &&& forall|i: int| 0 <= i < self.rows.len() ==> lsum(c, #[trigger] self.rlab(i)) <= self.caps[i]
    }

    /// The bound of label l from r and the first n rows: the least of r and of max(cap, 0) over the rows that
    /// hold l.
    pub open spec fn ubmin(&self, l: int, n: int) -> int
        decreases n,
    {
        if n <= 0 {
            self.r as int
        } else if lin(self.rlab(n - 1), l) {
            imin(self.ubmin(l, n - 1), imax0(self.caps[n - 1] as int))
        } else {
            self.ubmin(l, n - 1)
        }
    }
}

// ---------------------------------------------------------------- the copies of the labels

/// e is one of the copies fst[l] to fst[l] + ub[l] - 1 of label l.
pub open spec fn inb(fst: Seq<usize>, ub: Seq<u8>, l: int, e: int) -> bool {
    fst[l] as int <= e < fst[l] as int + ub[l] as int
}

/// The bounds of the labels, as numbers.
pub open spec fn ubs(lay: &IpLayout) -> Seq<int> {
    Seq::new(lay.ub.len() as nat, |l: int| lay.ub[l] as int)
}

/// Where the copies of the labels are.
pub struct IpLayout {
    /// element -> its label.
    pub elab: Vec<u16>,
    /// label -> its first copy: the copies of label l are the elements fst[l] to fst[l] + ub[l] - 1.
    pub fst: Vec<usize>,
    /// label -> its number of copies (its bound).
    pub ub: Vec<u8>,
}

impl IpLayout {
    /// e is a copy of label l.
    pub open spec fn blk(&self, l: int, e: int) -> bool {
        inb(self.fst@, self.ub@, l, e)
    }

    /// The label of element e.
    pub open spec fn lab(&self, e: int) -> int {
        self.elab[e] as int
    }

    /// Element e is copy off(e) of its label.
    pub open spec fn off(&self, e: int) -> int {
        e - self.fst[self.elab[e] as int] as int
    }

    /// The copies of the labels lie side by side: each element is a copy of its label, and the copies of each
    /// label are the elements with that label.
    pub open spec fn layout_ok(&self, nl: int, nx: int) -> bool {
        &&& self.elab.len() == nx
        &&& self.fst.len() == nl
        &&& self.ub.len() == nl
        &&& forall|l: int| 0 <= l < nl ==> #[trigger] self.fst[l] as int + self.ub[l] as int <= nx
        &&& forall|e: int| 0 <= e < nx ==> #[trigger] self.lab(e) < nl && self.blk(self.lab(e), e)
        &&& forall|l: int, e: int| 0 <= l < nl && #[trigger] self.blk(l, e) ==> 0 <= e < nx && self.lab(e) == l
    }


    /// Permutation p of the file is a permutation of the labels that keeps their bounds.
    pub open spec fn perm_ok(&self, ip: &IpFile, p: int) -> bool {
        &&& ip.perms[p].len() == ip.nl
        &&& forall|l: int|
            0 <= l < ip.nl ==> (#[trigger] ip.perms[p][l] as int) < ip.nl && self.ub[ip.perms[p][l] as int]
                == self.ub[l]
        &&& forall|l1: int, l2: int|
            0 <= l1 < ip.nl && 0 <= l2 < ip.nl && #[trigger] ip.perms[p][l1] == #[trigger] ip.perms[p][l2] ==> l1
                == l2
    }


    /// The elements of the solution c over the labels: the first c[l] copies of each label l.
    pub open spec fn esel(&self, c: Seq<int>) -> spec_fn(int) -> bool {
        |e: int| self.off(e) < c[self.lab(e)]
    }
}

/// m (with capacity cap) holds the copies of the labels of file row i, and cap is its capacity.
pub open spec fn kept_row(ip: &IpFile, lay: &IpLayout, nx: int, m: M256, cap: u8, i: int) -> bool {
    &&& 0 <= i < ip.rows.len()
    &&& cap as int == ip.caps[i] as int
    &&& forall|x: int| #[trigger] ibit(m, x) <==> (0 <= x < nx && lin(ip.rlab(i), lay.lab(x)))
}

/// Table g of gperm is the lift of permutation p.
pub open spec fn lift_eq(ip: &IpFile, lay: &IpLayout, nx: int, gperm: Seq<u16>, g: int, p: int) -> bool {
    &&& 0 <= p < ip.perms.len()
    &&& forall|e: int|
        0 <= e < nx ==> #[trigger] gperm[g * nx + e] as int == lay.fst[ip.perms[p][lay.lab(e)] as int] as int
            + lay.off(e)
}

/// The model and the layout that build returns, with the sources of the rows and of the group of the model.
pub struct IpBuilt {
    pub md: IpModel,
    pub lay: IpLayout,
    /// Row j of the model is row krow[j] of the file.
    pub krow: Ghost<Seq<int>>,
    /// Group element g of the model is the lift of permutation gsrc[g] of the file.
    pub gsrc: Ghost<Seq<int>>,
    /// File row i is model row rk[i] when the model keeps it.
    pub rk: Ghost<Seq<int>>,
}

impl IpBuilt {
    /// What happened to file row i: it has one label (its label's bound), or it is model row rk[i], or it cannot
    /// bind: its labels have at most cap copies, or its capacity is at least r.
    pub open spec fn fate_ok(&self, ip: &IpFile, i: int) -> bool {
        ||| ip.rows[i].len() == 1
        ||| (0 <= self.rk@[i] < self.md.rows.len() && self.krow@[self.rk@[i]] == i)
        ||| lsum(ubs(&self.lay), ip.rlab(i)) <= ip.caps[i]
        ||| ip.caps[i] >= ip.r
    }

    /// Model row j holds the copies of the labels of file row krow[j], and has its capacity.
    pub open spec fn kept_ok(&self, ip: &IpFile, j: int) -> bool {
        kept_row(ip, &self.lay, self.md.nx as int, self.md.rows[j], self.md.cap[j], self.krow@[j])
    }

    /// Group element g of the model is the lift of permutation gsrc[g]: copy k of label l goes to copy k of its
    /// image.
    pub open spec fn lift_ok(&self, ip: &IpFile, g: int) -> bool {
        lift_eq(ip, &self.lay, self.md.nx as int, self.md.gperm@, g, self.gsrc@[g])
    }
}

/// What build ensures: the model of the search, the copies of the labels, and how the rows and the group of the
/// model come from those of the file.
pub open spec fn build_ok(ip: &IpFile, b: &IpBuilt) -> bool {
    let md = &b.md;
    let lay = &b.lay;
    &&& md.model_ok()
    &&& md.group_ok()
    &&& md.r == ip.r
    &&& ip.rows.len() == ip.caps.len()
    &&& forall|i: int| 0 <= i < ip.rows.len() ==> #[trigger] ip.row_ok(i)
    &&& lay.layout_ok(ip.nl as int, md.nx as int)
    &&& forall|l: int| 0 <= l < ip.nl ==> #[trigger] lay.ub[l] as int == ip.ubmin(l, ip.rows.len() as int)
    &&& forall|e: int| 0 <= e < md.nx ==> (#[trigger] ibit(md.first, e) <==> lay.off(e) == 0)
    &&& b.krow@.len() == md.rows.len()
    &&& forall|j: int| 0 <= j < md.rows.len() ==> #[trigger] b.kept_ok(ip, j)
    &&& forall|p: int| 0 <= p < ip.perms.len() ==> #[trigger] lay.perm_ok(ip, p)
    &&& b.gsrc@.len() == md.ng
    &&& forall|g: int| 0 <= g < md.ng ==> #[trigger] b.lift_ok(ip, g)
    &&& b.rk@.len() == ip.rows.len()
    &&& forall|i: int| 0 <= i < ip.rows.len() ==> #[trigger] b.fate_ok(ip, i)
}

// ---------------------------------------------------------------- the elements of a solution over the labels

/// The x < n with q(x), in increasing order.
pub open spec fn selq(q: spec_fn(int) -> bool, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if q(n - 1) {
        selq(q, n - 1).push(n - 1)
    } else {
        selq(q, n - 1)
    }
}

/// The elements of the solution c over the labels, in increasing order.
pub open spec fn eseq(md: &IpModel, lay: &IpLayout, c: Seq<int>) -> Seq<int> {
    selq(lay.esel(c), md.nx as int)
}

/// The elements of c that are copies of the labels of ls.
pub open spec fn rowq(lay: &IpLayout, c: Seq<int>, ls: Seq<int>, nx: int) -> spec_fn(int) -> bool {
    |e: int| 0 <= e < nx && lin(ls, lay.lab(e)) && lay.off(e) < c[lay.lab(e)]
}

/// The numbers a <= x < b.
pub open spec fn ivp(a: int, b: int) -> spec_fn(int) -> bool {
    |x: int| a <= x < b
}

pub proof fn lemma_selq(q: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
    ensures
        selq(q, n).len() == ccount(q, n),
        incr(selq(q, n)),
        forall|t: int| 0 <= t < selq(q, n).len() ==> 0 <= #[trigger] selq(q, n)[t] < n && q(selq(q, n)[t]),
    decreases n,
{
    if n > 0 {
        lemma_selq(q, n - 1);
        let s = selq(q, n - 1);
        if q(n - 1) {
            let s1 = s.push(n - 1);
            assert(selq(q, n) == s1);
            assert forall|i: int, j: int| 0 <= i < j < s1.len() implies s1[i] < s1[j] by {
                assert(s1[i] == s[i]);
                assert(0 <= s[i] < n - 1);
                if j < s.len() {
                    assert(s1[j] == s[j]);
                }
            }
            assert forall|t: int| 0 <= t < s1.len() implies 0 <= #[trigger] s1[t] < n && q(s1[t]) by {
                if t < s.len() {
                    assert(s1[t] == s[t]);
                }
            }
        }
    }
}

/// x < n with q(x) is term ccount(q, x) of selq(q, n).
pub proof fn lemma_selq_index(q: spec_fn(int) -> bool, n: int, x: int)
    requires
        0 <= x < n,
        q(x),
    ensures
        ccount(q, x) < selq(q, n).len(),
        selq(q, n)[ccount(q, x) as int] == x,
    decreases n,
{
    lemma_selq(q, n - 1);
    if x == n - 1 {
        assert(selq(q, n) == selq(q, n - 1).push(n - 1));
    } else {
        lemma_selq_index(q, n - 1, x);
        if q(n - 1) {
            assert(selq(q, n) == selq(q, n - 1).push(n - 1));
        }
    }
}

/// The terms of selq(q, n) with p are the x < n with q and p.
pub proof fn lemma_selq_scount(q: spec_fn(int) -> bool, p: spec_fn(int) -> bool, n: int)
    requires
        0 <= n,
    ensures
        scount(selq(q, n), p) == ccount(andp(q, p), n),
    decreases n,
{
    if n > 0 {
        lemma_selq_scount(q, p, n - 1);
        if q(n - 1) {
            lemma_scount_push(selq(q, n - 1), n - 1, p);
        }
        assert(andp(q, p)(n - 1) == (q(n - 1) && p(n - 1)));
    }
}

/// b - a numbers lie in [a, b).
pub proof fn lemma_ccount_interval(a: int, b: int, n: int)
    requires
        0 <= a <= b <= n,
    ensures
        ccount(ivp(a, b), n) == b - a,
    decreases n,
{
    if n > 0 {
        if b < n {
            lemma_ccount_interval(a, b, n - 1);
            assert(!ivp(a, b)(n - 1));
        } else if a == b {
            assert forall|x: int| 0 <= x < n implies !#[trigger] ivp(a, b)(x) by {}
            lemma_ccount_none(ivp(a, b), n);
        } else {
            lemma_ccount_interval(a, b - 1, n - 1);
            assert forall|x: int| 0 <= x < n - 1 implies #[trigger] ivp(a, b)(x) == ivp(a, b - 1)(x) by {}
            lemma_ccount_agree(ivp(a, b), ivp(a, b - 1), n - 1);
            assert(ivp(a, b)(n - 1));
        }
    }
}

pub proof fn lemma_lin_one(l: int, m: int)
    ensures
        lin(seq![l], m) <==> m == l,
{
    let s = seq![l];
    assert(s[0] == l);
    if lin(s, m) {
        let t = choose|t: int| 0 <= t < s.len() && s[t] == m;
        assert(t == 0);
    }
}

pub proof fn lemma_lin_last(ls: Seq<int>, l: int)
    requires
        ls.len() > 0,
    ensures
        lin(ls, l) <==> (lin(ls.drop_last(), l) || ls.last() == l),
{
    let d = ls.drop_last();
    if lin(ls, l) {
        let t = choose|t: int| 0 <= t < ls.len() && ls[t] == l;
        if t < ls.len() - 1 {
            assert(d[t] == ls[t]);
        }
    }
    if lin(d, l) {
        let t = choose|t: int| 0 <= t < d.len() && d[t] == l;
        assert(ls[t] == d[t]);
    }
    if ls.last() == l {
        assert(ls[ls.len() - 1] == l);
    }
}

pub proof fn lemma_nodup_last(ls: Seq<int>)
    requires
        nodup(ls),
        ls.len() > 0,
    ensures
        nodup(ls.drop_last()),
        !lin(ls.drop_last(), ls.last()),
{
    let d = ls.drop_last();
    assert forall|t1: int, t2: int| 0 <= t1 < t2 < d.len() implies #[trigger] d[t1] != #[trigger] d[t2] by {
        assert(d[t1] == ls[t1] && d[t2] == ls[t2]);
    }
    if lin(d, ls.last()) {
        let t = choose|t: int| 0 <= t < d.len() && d[t] == ls.last();
        assert(d[t] == ls[t]);
        assert(ls[t] != ls[ls.len() - 1]);
    }
}

pub proof fn lemma_pin_step(row: Seq<u16>, t: int, l: int)
    requires
        0 <= t < row.len(),
    ensures
        pin(row, t + 1, l) <==> (pin(row, t, l) || row[t] as int == l),
{
    if pin(row, t + 1, l) {
        let t2 = choose|t2: int| 0 <= t2 < t + 1 && (#[trigger] row[t2]) as int == l;
        if t2 < t {
            assert(pin(row, t, l));
        }
    }
    if pin(row, t, l) {
        let t2 = choose|t2: int| 0 <= t2 < t && (#[trigger] row[t2]) as int == l;
        assert(row[t2] as int == l);
        assert(pin(row, t + 1, l));
    }
    if row[t] as int == l {
        assert(pin(row, t + 1, l));
    }
}

pub proof fn lemma_pin_lin(row: Seq<u16>, l: int)
    ensures
        pin(row, row.len() as int, l) <==> lin(as_ints(row), l),
{
    let ls = as_ints(row);
    if pin(row, row.len() as int, l) {
        let t2 = choose|t2: int| 0 <= t2 < row.len() && (#[trigger] row[t2]) as int == l;
        assert(ls[t2] == l);
    }
    if lin(ls, l) {
        let t2 = choose|t2: int| 0 <= t2 < ls.len() && ls[t2] == l;
        assert(row[t2] as int == l);
        assert(pin(row, row.len() as int, l));
    }
}

pub proof fn lemma_lsum_nonneg(c: Seq<int>, ls: Seq<int>)
    requires
        forall|t: int| 0 <= t < ls.len() ==> 0 <= #[trigger] c[ls[t]],
    ensures
        0 <= lsum(c, ls),
    decreases ls.len(),
{
    if ls.len() > 0 {
        let d = ls.drop_last();
        assert forall|t: int| 0 <= t < d.len() implies 0 <= #[trigger] c[d[t]] by {
            assert(d[t] == ls[t]);
        }
        lemma_lsum_nonneg(c, d);
        assert(0 <= c[ls[ls.len() - 1]]);
    }
}

/// With c at least 0 on the labels of ls, the sum is at least each term.
pub proof fn lemma_lsum_ge(c: Seq<int>, ls: Seq<int>, l: int)
    requires
        forall|t: int| 0 <= t < ls.len() ==> 0 <= #[trigger] c[ls[t]],
        lin(ls, l),
    ensures
        c[l] <= lsum(c, ls),
    decreases ls.len(),
{
    let t0 = choose|t: int| 0 <= t < ls.len() && ls[t] == l;
    let d = ls.drop_last();
    assert forall|t: int| 0 <= t < d.len() implies 0 <= #[trigger] c[d[t]] by {
        assert(d[t] == ls[t]);
    }
    lemma_lin_last(ls, l);
    lemma_lsum_nonneg(c, d);
    assert(0 <= c[ls[ls.len() - 1]]);
    if ls.last() != l {
        lemma_lsum_ge(c, d, l);
    }
}

/// The bound of a label lies in [0, r], and is at most the capacity of each row that holds the label.
pub proof fn lemma_ubmin(ip: &IpFile, l: int, n: int)
    ensures
        0 <= ip.ubmin(l, n) <= ip.r,
        forall|i: int| 0 <= i < n && lin(#[trigger] ip.rlab(i), l) ==> ip.ubmin(l, n) <= imax0(ip.caps[i] as int),
    decreases n,
{
    if n > 0 {
        lemma_ubmin(ip, l, n - 1);
    }
}

/// A solution over the labels takes at most ubmin copies of each label.
pub proof fn lemma_ub(ip: &IpFile, c: Seq<int>, l: int, n: int)
    requires
        ip.lfeasible(c),
        ip.rows.len() == ip.caps.len(),
        forall|i: int| 0 <= i < ip.rows.len() ==> #[trigger] ip.row_ok(i),
        0 <= l < ip.nl,
        0 <= n <= ip.rows.len(),
    ensures
        c[l] <= ip.ubmin(l, n),
    decreases n,
{
    if n == 0 {
        let all = upto(ip.nl as int);
        assert forall|t: int| 0 <= t < all.len() implies 0 <= #[trigger] c[all[t]] by {
            assert(all[t] == t);
        }
        assert(all[l] == l);
        lemma_lsum_ge(c, all, l);
    } else {
        lemma_ub(ip, c, l, n - 1);
        let i = n - 1;
        if lin(ip.rlab(i), l) {
            let ls = ip.rlab(i);
            assert(ip.row_ok(i));
            assert forall|t: int| 0 <= t < ls.len() implies 0 <= #[trigger] c[ls[t]] by {
                assert(ls[t] == ip.rows[i][t] as int);
            }
            lemma_lsum_ge(c, ls, l);
            assert(lsum(c, ls) <= ip.caps[i]);
        }
    }
}

/// The elements of c that are copies of label l: c[l] of them.
pub proof fn lemma_block(lay: &IpLayout, c: Seq<int>, l: int, nl: int, nx: int)
    requires
        lay.layout_ok(nl, nx),
        0 <= l < nl,
        0 <= c[l] <= lay.ub[l] as int,
    ensures
        ccount(rowq(lay, c, seq![l], nx), nx) == c[l],
{
    let f = lay.fst[l] as int;
    assert(f + lay.ub[l] as int <= nx);
    assert forall|e: int| 0 <= e < nx implies #[trigger] rowq(lay, c, seq![l], nx)(e) == ivp(f, f + c[l])(e) by {
        lemma_lin_one(l, lay.lab(e));
        assert(lay.blk(lay.lab(e), e));
        if f <= e < f + c[l] {
            assert(lay.blk(l, e));
        }
    }
    lemma_ccount_agree(rowq(lay, c, seq![l], nx), ivp(f, f + c[l]), nx);
    lemma_ccount_interval(f, f + c[l], nx);
}

/// The elements of c that are copies of the labels of ls (no label twice): lsum(c, ls) of them.
pub proof fn lemma_rowsum(lay: &IpLayout, c: Seq<int>, ls: Seq<int>, nl: int, nx: int)
    requires
        lay.layout_ok(nl, nx),
        nodup(ls),
        forall|t: int| 0 <= t < ls.len() ==> 0 <= #[trigger] ls[t] < nl,
        forall|l: int| 0 <= l < nl ==> 0 <= #[trigger] c[l] <= lay.ub[l] as int,
    ensures
        ccount(rowq(lay, c, ls, nx), nx) == lsum(c, ls),
    decreases ls.len(),
{
    if ls.len() == 0 {
        assert forall|e: int| 0 <= e < nx implies !#[trigger] rowq(lay, c, ls, nx)(e) by {}
        lemma_ccount_none(rowq(lay, c, ls, nx), nx);
    } else {
        let d = ls.drop_last();
        let l = ls.last();
        assert forall|t: int| 0 <= t < d.len() implies 0 <= #[trigger] d[t] < nl by {
            assert(d[t] == ls[t]);
        }
        lemma_nodup_last(ls);
        lemma_rowsum(lay, c, d, nl, nx);
        assert(0 <= ls[ls.len() - 1] < nl);
        lemma_block(lay, c, l, nl, nx);
        let p = rowq(lay, c, ls, nx);
        let pl = rowq(lay, c, seq![l], nx);
        let pd = rowq(lay, c, d, nx);
        lemma_ccount_split(p, pl, nx);
        assert forall|e: int| 0 <= e < nx implies #[trigger] andp(p, pl)(e) == pl(e) by {
            lemma_lin_one(l, lay.lab(e));
            lemma_lin_last(ls, lay.lab(e));
        }
        assert forall|e: int| 0 <= e < nx implies #[trigger] andnp(p, pl)(e) == pd(e) by {
            lemma_lin_one(l, lay.lab(e));
            lemma_lin_last(ls, lay.lab(e));
        }
        lemma_ccount_agree(andp(p, pl), pl, nx);
        lemma_ccount_agree(andnp(p, pl), pd, nx);
    }
}

/// The theorem of the build: the elements of every solution over the labels are a feasible sequence of the model.
pub proof fn theorem_lfeasible(ip: &IpFile, b: &IpBuilt, c: Seq<int>)
    requires
        build_ok(ip, b),
        ip.lfeasible(c),
    ensures
        b.md.feasible(eseq(&b.md, &b.lay, c)),
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx as int;
    let nl = ip.nl as int;
    let q = lay.esel(c);
    let s = selq(q, nx);
    assert(s == eseq(md, lay, c));
    assert forall|l: int| 0 <= l < nl implies 0 <= #[trigger] c[l] <= lay.ub[l] as int by {
        lemma_ub(ip, c, l, ip.rows.len() as int);
    }
    lemma_selq(q, nx);
    // r elements
    let all = upto(nl);
    assert forall|t: int| 0 <= t < all.len() implies 0 <= #[trigger] all[t] < nl by {}
    assert forall|t1: int, t2: int| 0 <= t1 < t2 < all.len() implies #[trigger] all[t1] != #[trigger] all[t2] by {}
    lemma_rowsum(lay, c, all, nl, nx);
    assert forall|e: int| 0 <= e < nx implies #[trigger] q(e) == rowq(lay, c, all, nx)(e) by {
        assert(lay.lab(e) < nl);
        assert(all[lay.lab(e)] == lay.lab(e));
    }
    lemma_ccount_agree(q, rowq(lay, c, all, nx), nx);
    assert(s.len() == md.r);
    assert(md.elems_ok(s));
    // the first-copy rule
    assert forall|t: int| 0 <= t < s.len() implies #[trigger] ibit(md.first, s[t]) || (t >= 1 && s[t - 1] == s[t]
        - 1) by {
        let x = s[t];
        if !ibit(md.first, x) {
            let l = lay.lab(x);
            assert(lay.blk(l, x));
            assert(lay.blk(l, x - 1));
            assert(lay.lab(x - 1) == l);
            assert(q(x - 1));
            lemma_selq_index(q, nx, x);
            lemma_selq_index(q, nx, x - 1);
            let k = ccount(q, x) as int;
            if t < k {
                assert(s[t] < s[k]);
            } else if t > k {
                assert(s[k] < s[t]);
            }
            assert(ccount(q, x) == ccount(q, x - 1) + 1);
        }
    }
    // every row within its capacity
    assert forall|j: int| 0 <= j < md.rows.len() implies #[trigger] md.rcount(s, j) <= md.cap[j] as nat by {
        assert(b.kept_ok(ip, j));
        let i = b.krow@[j];
        let ls = ip.rlab(i);
        assert(ip.row_ok(i));
        assert forall|t: int| 0 <= t < ls.len() implies 0 <= #[trigger] ls[t] < nl by {
            assert(ls[t] == ip.rows[i][t] as int);
        }
        lemma_rowsum(lay, c, ls, nl, nx);
        lemma_selq_scount(q, md.rowp(j), nx);
        assert forall|e: int| 0 <= e < nx implies #[trigger] andp(q, md.rowp(j))(e) == rowq(lay, c, ls, nx)(e) by {
            assert(ibit(md.rows[j], e) <==> (0 <= e < nx && lin(ls, lay.lab(e))));
        }
        lemma_ccount_agree(andp(q, md.rowp(j)), rowq(lay, c, ls, nx), nx);
        assert(lsum(c, ls) <= ip.caps[i]);
    }
}

// ---------------------------------------------------------------- the converse: the labels of a feasible sequence

/// The copies of label l, as a predicate.
pub open spec fn labp(lay: &IpLayout, l: int) -> spec_fn(int) -> bool {
    |e: int| lay.lab(e) == l
}

/// The terms of s, as a predicate.
pub open spec fn memp(s: Seq<int>) -> spec_fn(int) -> bool {
    |x: int| s.contains(x)
}

/// The number of copies of each label in s.
pub open spec fn ecount(lay: &IpLayout, s: Seq<int>, nl: int) -> Seq<int> {
    Seq::new(nl as nat, |l: int| scount(s, labp(lay, l)) as int)
}

/// selq depends only on q below n.
pub proof fn lemma_selq_agree(q1: spec_fn(int) -> bool, q2: spec_fn(int) -> bool, n: int)
    requires
        forall|x: int| 0 <= x < n ==> #[trigger] q1(x) == q2(x),
    ensures
        selq(q1, n) == selq(q2, n),
    decreases n,
{
    if n > 0 {
        lemma_selq_agree(q1, q2, n - 1);
        assert(q1(n - 1) == q2(n - 1));
    }
}

/// A strictly increasing sequence below n is the list of its terms in increasing order.
pub proof fn lemma_incr_selq(s: Seq<int>, n: int)
    requires
        incr(s),
        0 <= n,
        forall|t: int| 0 <= t < s.len() ==> 0 <= #[trigger] s[t] < n,
    ensures
        s == selq(memp(s), n),
    decreases n,
{
    let q = memp(s);
    if n == 0 {
        if s.len() > 0 {
            let x = s[0];
            assert(0 <= x < n);
        }
        assert(s =~= Seq::<int>::empty());
    } else if q(n - 1) {
        let t = choose|t: int| 0 <= t < s.len() && s[t] == n - 1;
        let k = s.len() - 1;
        if t < k {
            assert(s[t] < s[k]);
            assert(s[k] < n);
        }
        let d = s.drop_last();
        assert forall|t2: int| 0 <= t2 < d.len() implies 0 <= #[trigger] d[t2] < n - 1 by {
            assert(d[t2] == s[t2]);
            assert(s[t2] < s[k]);
        }
        assert forall|i: int, j: int| 0 <= i < j < d.len() implies d[i] < d[j] by {
            assert(d[i] == s[i] && d[j] == s[j]);
        }
        lemma_incr_selq(d, n - 1);
        assert forall|x: int| 0 <= x < n - 1 implies #[trigger] q(x) == memp(d)(x) by {
            if s.contains(x) {
                let t3 = choose|t3: int| 0 <= t3 < s.len() && s[t3] == x;
                assert(t3 != k);
                assert(d[t3] == s[t3]);
                assert(d.contains(x));
            }
            if d.contains(x) {
                let t3 = choose|t3: int| 0 <= t3 < d.len() && d[t3] == x;
                assert(s[t3] == d[t3]);
                assert(s.contains(x));
            }
        }
        lemma_selq_agree(q, memp(d), n - 1);
        assert(s =~= d.push(n - 1));
    } else {
        assert forall|t2: int| 0 <= t2 < s.len() implies 0 <= #[trigger] s[t2] < n - 1 by {
            if s[t2] == n - 1 {
                assert(s.contains(n - 1));
            }
        }
        lemma_incr_selq(s, n - 1);
    }
}

/// The sum is monotone in c.
pub proof fn lemma_lsum_mono(c1: Seq<int>, c2: Seq<int>, ls: Seq<int>)
    requires
        forall|t: int| 0 <= t < ls.len() ==> #[trigger] c1[ls[t]] <= c2[ls[t]],
    ensures
        lsum(c1, ls) <= lsum(c2, ls),
    decreases ls.len(),
{
    if ls.len() > 0 {
        let d = ls.drop_last();
        assert forall|t: int| 0 <= t < d.len() implies #[trigger] c1[d[t]] <= c2[d[t]] by {
            assert(d[t] == ls[t]);
        }
        lemma_lsum_mono(c1, c2, d);
        assert(c1[ls[ls.len() - 1]] <= c2[ls[ls.len() - 1]]);
    }
}

/// In a feasible sequence, the copies of a label come first-copy first: with x, every earlier copy of its label.
pub proof fn lemma_down(ip: &IpFile, b: &IpBuilt, s: Seq<int>, x: int, y: int)
    requires
        build_ok(ip, b),
        b.md.feasible(s),
        s.contains(x),
        b.lay.fst[b.lay.lab(x)] as int <= y <= x,
    ensures
        s.contains(y),
    decreases x - y,
{
    let md = &b.md;
    let lay = &b.lay;
    if y < x {
        let t = choose|t: int| 0 <= t < s.len() && s[t] == x;
        assert(0 <= s[t] < md.nx);
        assert(lay.off(x) != 0);
        assert(!ibit(md.first, x));
        assert(ibit(md.first, s[t]) || (t >= 1 && s[t - 1] == s[t] - 1));
        assert(s[t - 1] == x - 1);
        assert(s.contains(x - 1));
        assert(lay.blk(lay.lab(x), x));
        assert(lay.blk(lay.lab(x), x - 1));
        assert(lay.lab(x - 1) == lay.lab(x));
        lemma_down(ip, b, s, x - 1, y);
    }
}

/// The converse of the build: every feasible sequence of the model is the sequence of the elements of a solution
/// over the labels, the numbers of copies of the labels in it.
pub proof fn theorem_efeasible(ip: &IpFile, b: &IpBuilt, s: Seq<int>)
    requires
        build_ok(ip, b),
        b.md.feasible(s),
    ensures
        ip.lfeasible(ecount(&b.lay, s, ip.nl as int)),
        eseq(&b.md, &b.lay, ecount(&b.lay, s, ip.nl as int)) == s,
{
    let md = &b.md;
    let lay = &b.lay;
    let nx = md.nx as int;
    let nl = ip.nl as int;
    let c = ecount(lay, s, nl);
    let ms = memp(s);
    lemma_incr_selq(s, nx);
    assert forall|l: int| 0 <= l < nl implies #[trigger] c[l] == ccount(andp(ms, labp(lay, l)), nx) by {
        lemma_selq_scount(ms, labp(lay, l), nx);
    }
    // the copies of each label in s: at most its bound
    assert forall|l: int| 0 <= l < nl implies 0 <= #[trigger] c[l] <= lay.ub[l] as int by {
        let f = lay.fst[l] as int;
        let u = lay.ub[l] as int;
        assert(f + u <= nx);
        assert forall|e: int| 0 <= e < nx && #[trigger] andp(ms, labp(lay, l))(e) implies ivp(f, f + u)(e) by {
            assert(lay.blk(lay.lab(e), e));
        }
        lemma_ccount_sub(andp(ms, labp(lay, l)), ivp(f, f + u), nx);
        lemma_ccount_interval(f, f + u, nx);
    }
    // s holds the first c[l] copies of each label l
    assert forall|e: int| 0 <= e < nx implies #[trigger] ms(e) == lay.esel(c)(e) by {
        let l = lay.lab(e);
        let f = lay.fst[l] as int;
        assert(lay.blk(l, e));
        assert(0 <= l < nl);
        let p = andp(ms, labp(lay, l));
        if ms(e) {
            assert forall|y: int| 0 <= y < nx && #[trigger] ivp(f, e + 1)(y) implies p(y) by {
                lemma_down(ip, b, s, e, y);
                assert(lay.blk(l, y));
            }
            lemma_ccount_sub(ivp(f, e + 1), p, nx);
            lemma_ccount_interval(f, e + 1, nx);
        } else {
            assert forall|y: int| 0 <= y < nx && #[trigger] p(y) implies ivp(f, e)(y) by {
                assert(lay.blk(lay.lab(y), y));
                if y >= e {
                    assert(y != e);
                    lemma_down(ip, b, s, y, e);
                }
            }
            lemma_ccount_sub(p, ivp(f, e), nx);
            lemma_ccount_interval(f, e, nx);
        }
    }
    lemma_selq_agree(ms, lay.esel(c), nx);
    assert(eseq(md, lay, c) == s);
    // r copies in all
    let q = lay.esel(c);
    lemma_selq(q, nx);
    let all = upto(nl);
    assert forall|t: int| 0 <= t < all.len() implies 0 <= #[trigger] all[t] < nl by {}
    assert forall|t1: int, t2: int| 0 <= t1 < t2 < all.len() implies #[trigger] all[t1] != #[trigger] all[t2] by {}
    lemma_rowsum(lay, c, all, nl, nx);
    assert forall|e: int| 0 <= e < nx implies #[trigger] q(e) == rowq(lay, c, all, nx)(e) by {
        assert(lay.lab(e) < nl);
        assert(all[lay.lab(e)] == lay.lab(e));
    }
    lemma_ccount_agree(q, rowq(lay, c, all, nx), nx);
    assert(lsum(c, all) == ip.r);
    // every row of the file within its capacity
    assert forall|i: int| 0 <= i < ip.rows.len() implies lsum(c, #[trigger] ip.rlab(i)) <= ip.caps[i] by {
        let ls = ip.rlab(i);
        assert(ip.row_ok(i));
        assert(b.fate_ok(ip, i));
        assert forall|t: int| 0 <= t < ls.len() implies 0 <= #[trigger] ls[t] < nl by {
            assert(ls[t] == ip.rows[i][t] as int);
        }
        lemma_rowsum(lay, c, ls, nl, nx);
        if ip.rows[i].len() == 1 {
            let l0 = ls[0];
            assert(ls.drop_last().len() == 0);
            assert(lsum(c, ls.drop_last()) == 0);
            assert(ls.last() == l0);
            assert(lsum(c, ls) == c[l0]);
            lemma_ubmin(ip, l0, ip.rows.len() as int);
            assert(lin(ls, l0));
        } else if 0 <= b.rk@[i] < md.rows.len() && b.krow@[b.rk@[i]] == i {
            let j = b.rk@[i];
            assert(b.kept_ok(ip, j));
            lemma_selq_scount(q, md.rowp(j), nx);
            assert forall|e: int| 0 <= e < nx implies #[trigger] andp(q, md.rowp(j))(e) == rowq(lay, c, ls, nx)(e) by {
                assert(ibit(md.rows[j], e) <==> (0 <= e < nx && lin(ls, lay.lab(e))));
            }
            lemma_ccount_agree(andp(q, md.rowp(j)), rowq(lay, c, ls, nx), nx);
            assert(md.rcount(s, j) <= md.cap[j] as nat);
        } else if lsum(ubs(lay), ls) <= ip.caps[i] {
            assert forall|t: int| 0 <= t < ls.len() implies #[trigger] c[ls[t]] <= ubs(lay)[ls[t]] by {
                assert(0 <= ls[t] < nl);
            }
            lemma_lsum_mono(c, ubs(lay), ls);
        } else {
            assert(ip.caps[i] >= ip.r);
            assert forall|e: int| 0 <= e < nx && #[trigger] rowq(lay, c, ls, nx)(e) implies rowq(lay, c, all, nx)(e) by {
                assert(lay.lab(e) < nl);
                assert(all[lay.lab(e)] == lay.lab(e));
            }
            lemma_ccount_sub(rowq(lay, c, ls, nx), rowq(lay, c, all, nx), nx);
        }
    }
}

// ---------------------------------------------------------------- the build

/// Checks every row: labels below nl, no label twice, at most 65,536 labels, and a capacity of at least 0.
fn check_rows(ip: &IpFile) -> (ok: bool)
    requires
        ip.rows.len() == ip.caps.len(),
        ip.rows.len() < 0x8000_0000,
    ensures
        ok ==> forall|i: int| 0 <= i < ip.rows.len() ==> #[trigger] ip.row_ok(i),
{
    let nl = ip.nl;
    let n = ip.rows.len();
    let mut mark: Vec<u32> = Vec::new();
    let mut k: usize = 0;
    while k < nl
        invariant
            k <= nl,
            mark.len() == k,
            forall|l: int| 0 <= l < k ==> #[trigger] mark[l] == 0,
        decreases nl - k,
    {
        mark.push(0);
        k += 1;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == ip.rows.len(),
            n == ip.caps.len(),
            n < 0x8000_0000,
            nl == ip.nl,
            i <= n,
            mark.len() == nl,
            forall|l: int| 0 <= l < nl ==> #[trigger] mark[l] <= i,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] ip.row_ok(i2),
        decreases n - i,
    {
        let row = &ip.rows[i];
        let len = row.len();
        if len > 0x1_0000 {
            return false;
        }
        if ip.caps[i] < 0 {
            return false;
        }
        let stamp: u32 = (i + 1) as u32;
        let mut t: usize = 0;
        while t < len
            invariant
                n == ip.rows.len(),
                n == ip.caps.len(),
                nl == ip.nl,
                i < n,
                *row == ip.rows[i as int],
                len == row.len(),
                stamp == i + 1,
                t <= len,
                mark.len() == nl,
                forall|l: int| 0 <= l < nl ==> #[trigger] mark[l] <= stamp,
                forall|t2: int| 0 <= t2 < t ==> (#[trigger] row[t2] as int) < nl && mark[row[t2] as int] == stamp,
                forall|t1: int, t2: int| 0 <= t1 < t2 < t ==> #[trigger] row[t1] != #[trigger] row[t2],
            decreases len - t,
        {
            let l = row[t];
            if (l as usize) >= nl {
                return false;
            }
            if mark[l as usize] == stamp {
                return false;
            }
            mark.set(l as usize, stamp);
            t += 1;
        }
        proof {
            let ls = ip.rlab(i as int);
            assert forall|t1: int, t2: int| 0 <= t1 < t2 < ls.len() implies #[trigger] ls[t1] != #[trigger] ls[t2] by {
                assert(ls[t1] == row[t1] as int && ls[t2] == row[t2] as int);
            }
            assert(ip.row_ok(i as int));
        }
        i += 1;
    }
    true
}

/// The bound of each label (ipenum's ub).
fn label_bounds(ip: &IpFile) -> (ub: Vec<u8>)
    requires
        1 <= ip.r <= 64,
        ip.rows.len() == ip.caps.len(),
        forall|i: int| 0 <= i < ip.rows.len() ==> #[trigger] ip.row_ok(i),
    ensures
        ub.len() == ip.nl,
        forall|l: int| 0 <= l < ip.nl ==> #[trigger] ub[l] as int == ip.ubmin(l, ip.rows.len() as int),
{
    let nl = ip.nl;
    let n = ip.rows.len();
    let mut ub: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < nl
        invariant
            k <= nl,
            nl == ip.nl,
            1 <= ip.r <= 64,
            ub.len() == k,
            forall|l: int| 0 <= l < k ==> #[trigger] ub[l] as int == ip.r,
        decreases nl - k,
    {
        ub.push(ip.r as u8);
        k += 1;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            nl == ip.nl,
            n == ip.rows.len(),
            n == ip.caps.len(),
            1 <= ip.r <= 64,
            forall|i2: int| 0 <= i2 < ip.rows.len() ==> #[trigger] ip.row_ok(i2),
            i <= n,
            ub.len() == nl,
            forall|l: int| 0 <= l < nl ==> #[trigger] ub[l] as int == ip.ubmin(l, i as int),
        decreases n - i,
    {
        let row = &ip.rows[i];
        let len = row.len();
        let cap = ip.caps[i];
        let cm: u8 = if cap < 0 {
            0
        } else if cap > 64 {
            64
        } else {
            cap as u8
        };
        let ghost ub0 = ub@;
        proof {
            assert(ip.row_ok(i as int));
            assert forall|l: int| 0 <= l < nl implies #[trigger] ub0[l] <= 64 by {
                lemma_ubmin(ip, l, i as int);
            }
        }
        let mut t: usize = 0;
        while t < len
            invariant
                nl == ip.nl,
                i < n,
                n == ip.rows.len(),
                *row == ip.rows[i as int],
                len == row.len(),
                cap == ip.caps[i as int],
                cm as int == imin(imax0(cap as int), 64),
                forall|t2: int| 0 <= t2 < len ==> (#[trigger] row[t2] as int) < nl,
                forall|l: int| 0 <= l < nl ==> #[trigger] ub0[l] <= 64,
                ub0.len() == nl,
                t <= len,
                ub.len() == nl,
                forall|l: int|
                    0 <= l < nl ==> #[trigger] ub[l] as int == if pin(row@, t as int, l) {
                        imin(ub0[l] as int, imax0(cap as int))
                    } else {
                        ub0[l] as int
                    },
            decreases len - t,
        {
            let l = row[t] as usize;
            proof {
                assert forall|l2: int| 0 <= l2 < nl implies #[trigger] pin(row@, t + 1, l2) == (pin(row@, t as int, l2)
                    || row[t as int] as int == l2) by {
                    lemma_pin_step(row@, t as int, l2);
                }
            }
            if cm < ub[l] {
                ub.set(l, cm);
            }
            t += 1;
        }
        proof {
            assert forall|l: int| 0 <= l < nl implies #[trigger] ub[l] as int == ip.ubmin(l, i + 1) by {
                lemma_pin_lin(row@, l);
            }
        }
        i += 1;
    }
    ub
}

/// What layout ensures.
pub open spec fn layout_post(nl: int, ub: Seq<u8>, lay: IpLayout, first: M256, next: Seq<u16>) -> bool {
    let nx = lay.elab.len() as int;
    &&& nx <= 256
    &&& lay.ub@ == ub
    &&& lay.layout_ok(nl, nx)
    &&& next.len() == nx
    &&& forall|x: int| #[trigger] ibit(first, x) <==> (0 <= x < nx && lay.off(x) == 0)
    &&& forall|e: int|
        0 <= e < nx ==> #[trigger] next[e] == (if e + 1 < lay.fst[lay.lab(e)] as int + lay.ub[lay.lab(e)] as int {
            (e + 1) as u16
        } else {
            NONE
        })
}

/// The copies of the labels in the given order (ipenum's elab, elem_of, first and next).
#[verifier::loop_isolation(false)]
fn layout(ip: &IpFile, ub: Vec<u8>, order: &Vec<usize>) -> (res: Option<(IpLayout, M256, Vec<u16>)>)
    requires
        ub.len() == ip.nl,
        ip.nl <= 0x1_0000,
        forall|l: int| 0 <= l < ip.nl ==> #[trigger] ub[l] <= 64,
    ensures
        res matches Some(x) ==> layout_post(ip.nl as int, ub@, x.0, x.1, x.2@),
{
    let nl = ip.nl;
    if order.len() != nl {
        return None;
    }
    let mut seen: Vec<bool> = Vec::new();
    let mut fst: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < nl
        invariant
            k <= nl,
            seen.len() == k,
            fst.len() == k,
            forall|l: int| 0 <= l < k ==> !#[trigger] seen[l],
        decreases nl - k,
    {
        seen.push(false);
        fst.push(0);
        k += 1;
    }
    let mut elab: Vec<u16> = Vec::new();
    let mut next: Vec<u16> = Vec::new();
    let mut first: M256 = i_zero();
    let mut j: usize = 0;
    while j < nl
        invariant
            j <= nl,
            seen.len() == nl,
            fst.len() == nl,
            elab.len() == next.len(),
            elab.len() <= 256,
            forall|e: int|
                0 <= e < elab.len() ==> (#[trigger] elab[e] as int) < nl && seen[elab[e] as int] && inb(
                    fst@,
                    ub@,
                    elab[e] as int,
                    e,
                ),
            forall|l: int| 0 <= l < nl && #[trigger] seen[l] ==> fst[l] as int + ub[l] as int <= elab.len(),
            forall|l: int, e: int|
                0 <= l < nl && seen[l] && #[trigger] inb(fst@, ub@, l, e) ==> 0 <= e < elab.len() && elab[e] as int
                    == l,
            forall|x: int|
                #[trigger] ibit(first, x) <==> (0 <= x < elab.len() && x == fst[elab[x] as int] as int),
            forall|e: int|
                0 <= e < elab.len() ==> #[trigger] next[e] == (if e + 1 < fst[elab[e] as int] as int
                    + ub[elab[e] as int] as int {
                    (e + 1) as u16
                } else {
                    NONE
                }),
        decreases nl - j,
    {
        let l = order[j];
        if l >= nl {
            return None;
        }
        if seen[l] {
            return None;
        }
        let ghost seen0 = seen@;
        let ghost fst0 = fst@;
        seen.set(l, true);
        let f = elab.len();
        fst.set(l, f);
        let u = ub[l] as usize;
        proof {
            // the elements so far are copies of other labels, whose first copies did not move
            assert forall|e: int| 0 <= e < elab.len() implies (#[trigger] elab[e] as int) != l && fst[elab[e] as int]
                == fst0[elab[e] as int] by {
                assert(seen0[elab[e] as int]);
            }
            assert forall|l2: int, e: int|
                0 <= l2 < nl && l2 != l && seen[l2] && #[trigger] inb(fst@, ub@, l2, e) implies 0 <= e < f
                && elab[e] as int == l2 by {
                assert(seen0[l2]);
                assert(fst@[l2] == fst0[l2]);
                assert(inb(fst0, ub@, l2, e));
            }
        }
        let mut k: usize = 0;
        while k < u
            invariant
                k <= u,
                u == ub[l as int],
                l < nl,
                f <= elab.len(),
                elab.len() == f + k,
                next.len() == f + k,
                elab.len() <= 256,
                seen[l as int],
                fst[l as int] == f,
                forall|e: int|
                    0 <= e < f ==> (#[trigger] elab[e] as int) < nl && (elab[e] as int) != l && seen[elab[e] as int]
                        && inb(fst@, ub@, elab[e] as int, e),
                forall|e: int| f <= e < f + k ==> #[trigger] elab[e] as int == l,
                forall|l2: int, e: int|
                    0 <= l2 < nl && l2 != l && seen[l2] && #[trigger] inb(fst@, ub@, l2, e) ==> 0 <= e < f
                        && elab[e] as int == l2,
                forall|x: int|
                    #[trigger] ibit(first, x) <==> (0 <= x < elab.len() && x == fst[elab[x] as int] as int),
                forall|e: int|
                    0 <= e < elab.len() ==> #[trigger] next[e] == (if e + 1 < fst[elab[e] as int] as int
                        + ub[elab[e] as int] as int {
                        (e + 1) as u16
                    } else {
                        NONE
                    }),
            decreases u - k,
        {
            let e = elab.len();
            if e >= 256 {
                return None;
            }
            if k == 0 {
                i_set(&mut first, e);
            }
            elab.push(l as u16);
            next.push(
                if k + 1 < u {
                    (e + 1) as u16
                } else {
                    NONE
                },
            );
            k += 1;
        }
        j += 1;
    }
    let mut l: usize = 0;
    while l < nl
        invariant
            l <= nl,
            seen.len() == nl,
            forall|l2: int| 0 <= l2 < l ==> #[trigger] seen[l2],
        decreases nl - l,
    {
        if !seen[l] {
            return None;
        }
        l += 1;
    }
    let lay = IpLayout { elab, fst, ub };
    proof {
        let nx = lay.elab.len() as int;
        assert forall|e: int| 0 <= e < nx implies #[trigger] lay.lab(e) < nl && lay.blk(lay.lab(e), e) by {}
        assert forall|l2: int, e: int| 0 <= l2 < nl && #[trigger] lay.blk(l2, e) implies 0 <= e < nx && lay.lab(e)
            == l2 by {
            assert(seen[l2]);
        }
        assert forall|l2: int| 0 <= l2 < nl implies #[trigger] lay.fst[l2] as int + lay.ub[l2] as int <= nx by {
            assert(seen[l2]);
        }
        assert(lay.layout_ok(nl as int, nx));
    }
    Some((lay, first, next))
}

/// The rows that can bind, over the elements (ipenum: a row of more than one label, with more copies than its
/// capacity and a capacity below r).
#[verifier::loop_isolation(false)]
fn kept_rows(ip: &IpFile, lay: &IpLayout, nx: usize) -> (res: (Vec<M256>, Vec<u8>, Ghost<Seq<int>>, Ghost<Seq<int>>))
    requires
        1 <= ip.r <= 64,
        ip.rows.len() == ip.caps.len(),
        forall|i: int| 0 <= i < ip.rows.len() ==> #[trigger] ip.row_ok(i),
        lay.layout_ok(ip.nl as int, nx as int),
        nx <= 256,
        forall|l: int| 0 <= l < ip.nl ==> #[trigger] lay.ub[l] as int == ip.ubmin(l, ip.rows.len() as int),
    ensures
        res.0.len() == res.1.len(),
        res.2@.len() == res.0.len(),
        res.0.len() <= ip.rows.len(),
        forall|j: int| 0 <= j < res.0.len() ==> 1 <= #[trigger] res.1[j] && (res.1[j] as int) < ip.r,
        forall|j: int| 0 <= j < res.0.len() ==> #[trigger] kept_row(ip, lay, nx as int, res.0[j], res.1[j], res.2@[j]),
        res.3@.len() == ip.rows.len(),
        forall|i: int|
            0 <= i < ip.rows.len() ==> {
                ||| ip.rows[i].len() == 1
                ||| (0 <= #[trigger] res.3@[i] < res.0.len() && res.2@[res.3@[i]] == i)
                ||| lsum(ubs(lay), ip.rlab(i)) <= ip.caps[i]
                ||| ip.caps[i] >= ip.r
            },
{
    let n = ip.rows.len();
    let r = ip.r;
    let nl = ip.nl;
    let mut rows: Vec<M256> = Vec::new();
    let mut cap: Vec<u8> = Vec::new();
    let ghost mut krow: Seq<int> = Seq::empty();
    let ghost mut rk: Seq<int> = Seq::empty();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            rk.len() == i,
            forall|i2: int|
                0 <= i2 < i ==> {
                    ||| ip.rows[i2].len() == 1
                    ||| (0 <= #[trigger] rk[i2] < rows.len() && krow[rk[i2]] == i2)
                    ||| lsum(ubs(lay), ip.rlab(i2)) <= ip.caps[i2]
                    ||| ip.caps[i2] >= ip.r
                },
            rows.len() == cap.len(),
            krow.len() == rows.len(),
            rows.len() <= i,
            forall|j: int| 0 <= j < rows.len() ==> 1 <= #[trigger] cap[j] && (cap[j] as int) < r,
            forall|j: int| 0 <= j < rows.len() ==> #[trigger] kept_row(ip, lay, nx as int, rows[j], cap[j], krow[j]),
        decreases n - i,
    {
        let row = &ip.rows[i];
        let len = row.len();
        if len == 1 {
            proof {
                rk = rk.push(-1);
            }
            i += 1;
            continue;
        }
        let c = ip.caps[i];
        proof {
            assert(ip.row_ok(i as int));
        }
        let mut m: M256 = i_zero();
        let mut tot: usize = 0;
        let mut t: usize = 0;
        while t < len
            invariant
                t <= len,
                len == row.len(),
                *row == ip.rows[i as int],
                i < n,
                len <= 0x1_0000,
                c == ip.caps[i as int],
                c >= 0,
                tot <= 64 * t,
                tot as int == lsum(ubs(lay), ip.rlab(i as int).subrange(0, t as int)),
                tot == 0 || c >= 1,
                forall|x: int| #[trigger] ibit(m, x) <==> (0 <= x < nx && pin(row@, t as int, lay.lab(x))),
            decreases len - t,
        {
            let l = row[t] as usize;
            proof {
                assert((row[t as int] as int) < nl);
                lemma_ubmin(ip, l as int, n as int);
                assert(lin(ip.rlab(i as int), l as int)) by {
                    assert(ip.rlab(i as int)[t as int] == l as int);
                }
            }
            let f = lay.fst[l];
            let u = lay.ub[l] as usize;
            proof {
                assert(f + u <= nx);
            }
            let mut k: usize = 0;
            while k < u
                invariant
                    k <= u,
                    f + u <= nx,
                    nx <= 256,
                    forall|x: int|
                        #[trigger] ibit(m, x) <==> ((0 <= x < nx && pin(row@, t as int, lay.lab(x))) || (f <= x < f
                            + k)),
                decreases u - k,
            {
                i_set(&mut m, f + k);
                k += 1;
            }
            proof {
                assert forall|x: int| #[trigger] ibit(m, x) <==> (0 <= x < nx && pin(row@, t + 1, lay.lab(x))) by {
                    if 0 <= x < nx {
                        lemma_pin_step(row@, t as int, lay.lab(x));
                        assert(lay.blk(lay.lab(x), x));
                    }
                    if f <= x < f + u {
                        assert(lay.blk(l as int, x));
                    }
                }
            }
            proof {
                let ls = ip.rlab(i as int);
                assert(ls.subrange(0, t + 1).drop_last() =~= ls.subrange(0, t as int));
                assert(ls.subrange(0, t + 1).last() == ls[t as int]);
                assert(ls[t as int] == l as int);
                assert(ubs(lay)[l as int] == u as int);
            }
            tot = tot + u;
            t += 1;
        }
        proof {
            assert(ip.rlab(i as int).subrange(0, len as int) =~= ip.rlab(i as int));
        }
        if (tot as i64) <= c || c >= r as i64 {
            proof {
                rk = rk.push(-2);
            }
            i += 1;
            continue;
        }
        proof {
            assert forall|x: int| #[trigger] ibit(m, x) <==> (0 <= x < nx && lin(ip.rlab(i as int), lay.lab(x))) by {
                lemma_pin_lin(row@, lay.lab(x));
            }
        }
        rows.push(m);
        cap.push(c as u8);
        proof {
            rk = rk.push(krow.len() as int);
            krow = krow.push(i as int);
            assert(kept_row(ip, lay, nx as int, rows[rows.len() - 1], cap[cap.len() - 1], krow[krow.len() - 1]));
        }
        i += 1;
    }
    (rows, cap, Ghost(krow), Ghost(rk))
}

/// Is q one of the first ng tables of gperm?  (ipenum keeps each group element once.)
fn repeat(gperm: &Vec<u16>, ng: usize, nx: usize, q: &Vec<u16>) -> bool
    requires
        gperm.len() == ng * nx,
        q.len() == nx,
{
    let mut g: usize = 0;
    while g < ng
        invariant
            g <= ng,
            gperm.len() == ng * nx,
            q.len() == nx,
        decreases ng - g,
    {
        proof {
            lemma_mul_le(g as int + 1, ng as int, nx as int);
            assert((g as int + 1) * nx == g * nx + nx) by (nonlinear_arith);
        }
        let base = g * nx;
        let mut e: usize = 0;
        while e < nx && gperm[base + e] == q[e]
            invariant
                e <= nx,
                base + nx <= gperm.len(),
                q.len() == nx,
            decreases nx - e,
        {
            e += 1;
        }
        if e == nx {
            return true;
        }
        g += 1;
    }
    false
}

/// The group on the elements (ipenum): each permutation of the file, checked, lifted to the copies; the identity
/// and repeats are left out.
#[verifier::loop_isolation(false)]
fn lift_group(ip: &IpFile, lay: &IpLayout, nx: usize) -> (res: Option<(Vec<u16>, usize, Ghost<Seq<int>>)>)
    requires
        lay.layout_ok(ip.nl as int, nx as int),
        nx <= 256,
        ip.nl <= 0x1_0000,
    ensures
        res matches Some(x) ==> {
            &&& x.1 < 0x1_0000
            &&& x.0.len() == x.1 * nx
            &&& x.2@.len() == x.1
            &&& forall|p: int| 0 <= p < ip.perms.len() ==> #[trigger] lay.perm_ok(ip, p)
            &&& forall|g: int| 0 <= g < x.1 ==> #[trigger] lift_eq(ip, lay, nx as int, x.0@, g, x.2@[g])
        },
{
    let nl = ip.nl;
    let np = ip.perms.len();
    if np >= 0x8000_0000 {
        return None;
    }
    let mut mark: Vec<u32> = Vec::new();
    let mut k: usize = 0;
    while k < nl
        invariant
            k <= nl,
            mark.len() == k,
            forall|l: int| 0 <= l < k ==> #[trigger] mark[l] == 0,
        decreases nl - k,
    {
        mark.push(0);
        k += 1;
    }
    let mut gperm: Vec<u16> = Vec::new();
    let mut ng: usize = 0;
    let ghost mut gsrc: Seq<int> = Seq::empty();
    let mut pi: usize = 0;
    while pi < np
        invariant
            pi <= np,
            np == ip.perms.len(),
            mark.len() == nl,
            forall|l: int| 0 <= l < nl ==> #[trigger] mark[l] <= pi,
            ng < 0x1_0000,
            gperm.len() == ng * nx,
            gsrc.len() == ng,
            forall|p: int| 0 <= p < pi ==> #[trigger] lay.perm_ok(ip, p),
            forall|g: int| 0 <= g < ng ==> #[trigger] lift_eq(ip, lay, nx as int, gperm@, g, gsrc[g]),
        decreases np - pi,
    {
        let p = &ip.perms[pi];
        if p.len() != nl {
            return None;
        }
        let stamp: u32 = (pi + 1) as u32;
        let mut l: usize = 0;
        while l < nl
            invariant
                l <= nl,
                p.len() == nl,
                *p == ip.perms[pi as int],
                stamp == pi + 1,
                mark.len() == nl,
                forall|l2: int| 0 <= l2 < nl ==> #[trigger] mark[l2] <= stamp,
                forall|l2: int|
                    0 <= l2 < l ==> (#[trigger] p[l2] as int) < nl && mark[p[l2] as int] == stamp && lay.ub[p[l2] as int]
                        == lay.ub[l2],
                forall|l1: int, l2: int| 0 <= l1 < l2 < l ==> #[trigger] p[l1] != #[trigger] p[l2],
            decreases nl - l,
        {
            let pl = p[l] as usize;
            if pl >= nl {
                return None;
            }
            if mark[pl] == stamp {
                return None;
            }
            mark.set(pl, stamp);
            if lay.ub[pl] != lay.ub[l] {
                return None;
            }
            l += 1;
        }
        proof {
            assert forall|l1: int, l2: int|
                0 <= l1 < nl && 0 <= l2 < nl && #[trigger] ip.perms[pi as int][l1] == #[trigger] ip.perms[pi as int][l2]
                implies l1 == l2 by {
                if l1 < l2 {
                    assert(p[l1] != p[l2]);
                } else if l2 < l1 {
                    assert(p[l2] != p[l1]);
                }
            }
            assert(lay.perm_ok(ip, pi as int));
        }
        let mut q: Vec<u16> = Vec::new();
        let mut ident = true;
        let mut e: usize = 0;
        while e < nx
            invariant
                e <= nx,
                q.len() == e,
                p.len() == nl,
                *p == ip.perms[pi as int],
                lay.perm_ok(ip, pi as int),
                forall|e2: int|
                    0 <= e2 < e ==> #[trigger] q[e2] as int == lay.fst[p[lay.lab(e2)] as int] as int + lay.off(e2),
            decreases nx - e,
        {
            let l = lay.elab[e] as usize;
            proof {
                assert(lay.lab(e as int) < nl && lay.blk(lay.lab(e as int), e as int));
                assert((p[l as int] as int) < nl);
                assert(lay.ub[p[l as int] as int] == lay.ub[l as int]);
                assert(lay.fst[p[l as int] as int] as int + lay.ub[p[l as int] as int] as int <= nx);
            }
            let img = lay.fst[p[l] as usize] + (e - lay.fst[l]);
            q.push(img as u16);
            if img != e {
                ident = false;
            }
            e += 1;
        }
        if !ident && !repeat(&gperm, ng, nx, &q) {
            if ng + 1 >= 0x1_0000 {
                return None;
            }
            let ghost gp0 = gperm@;
            let mut e: usize = 0;
            while e < nx
                invariant
                    e <= nx,
                    q.len() == nx,
                    gperm.len() == ng * nx + e,
                    gp0.len() == ng * nx,
                    forall|i: int| 0 <= i < ng * nx ==> #[trigger] gperm[i] == gp0[i],
                    forall|e2: int| 0 <= e2 < e ==> #[trigger] gperm[ng * nx + e2] == q[e2],
                decreases nx - e,
            {
                gperm.push(q[e]);
                e += 1;
            }
            proof {
                assert forall|g: int| 0 <= g < ng implies #[trigger] lift_eq(ip, lay, nx as int, gperm@, g, gsrc[g]) by {
                    assert(lift_eq(ip, lay, nx as int, gp0, g, gsrc[g]));
                    assert forall|e2: int| 0 <= e2 < nx implies #[trigger] gperm[g * nx + e2] == gp0[g * nx + e2] by {
                        lemma_flat(g, nx as int, e2, ng as int);
                    }
                }
                assert(lift_eq(ip, lay, nx as int, gperm@, ng as int, pi as int));
                gsrc = gsrc.push(pi as int);
                assert((ng as int + 1) * nx == ng * nx + nx) by (nonlinear_arith);
            }
            ng += 1;
        }
        pi += 1;
    }
    Some((gperm, ng, Ghost(gsrc)))
}

/// gsuf (ipenum): for each group element g and element e, the smallest image of an element after e, or NONE.
#[verifier::loop_isolation(false)]
fn suffix_min(gperm: &Vec<u16>, ng: usize, nx: usize) -> (gsuf: Vec<u16>)
    requires
        gperm.len() == ng * nx,
    ensures
        gsuf.len() == ng * nx,
        forall|g: int, e: int, e2: int|
            0 <= g < ng && 0 <= e < e2 < nx ==> #[trigger] gsuf[g * nx + e] <= #[trigger] gperm[g * nx + e2],
{
    let total = gperm.len();
    let mut gsuf: Vec<u16> = Vec::new();
    let mut k: usize = 0;
    while k < total
        invariant
            k <= total,
            gsuf.len() == k,
        decreases total - k,
    {
        gsuf.push(NONE);
        k += 1;
    }
    let mut g: usize = 0;
    while g < ng
        invariant
            g <= ng,
            gsuf.len() == ng * nx,
            forall|g2: int, e: int, e2: int|
                0 <= g2 < g && 0 <= e < e2 < nx ==> #[trigger] gsuf[g2 * nx + e] <= #[trigger] gperm[g2 * nx + e2],
        decreases ng - g,
    {
        proof {
            lemma_mul_le(g as int + 1, ng as int, nx as int);
            assert((g as int + 1) * nx == g * nx + nx) by (nonlinear_arith);
        }
        let base = g * nx;
        let mut best: u16 = NONE;
        let mut e: usize = nx;
        while e > 0
            invariant
                e <= nx,
                base == g * nx,
                base + nx <= ng * nx,
                gsuf.len() == ng * nx,
                forall|e2: int| e <= e2 < nx ==> best <= #[trigger] gperm[base + e2],
                forall|e3: int, e2: int| e <= e3 < e2 < nx ==> #[trigger] gsuf[base + e3] <= #[trigger] gperm[base + e2],
                forall|g2: int, e3: int, e2: int|
                    0 <= g2 < g && 0 <= e3 < e2 < nx ==> #[trigger] gsuf[g2 * nx + e3] <= #[trigger] gperm[g2 * nx + e2],
            decreases e,
        {
            e -= 1;
            let ghost gs0 = gsuf@;
            gsuf.set(base + e, best);
            proof {
                assert forall|g2: int, e3: int, e2: int|
                    0 <= g2 < g && 0 <= e3 < e2 < nx implies #[trigger] gsuf[g2 * nx + e3] <= #[trigger] gperm[g2 * nx
                    + e2] by {
                    lemma_flat(g2, nx as int, e3, g as int);
                    assert(gs0[g2 * nx + e3] <= gperm[g2 * nx + e2]);
                }
                assert forall|e3: int, e2: int| e <= e3 < e2 < nx implies #[trigger] gsuf[base + e3] <= #[trigger] gperm[
                    base + e2] by {
                    if e3 > e {
                        assert(gs0[base + e3] <= gperm[base + e2]);
                    }
                }
            }
            if gperm[base + e] < best {
                best = gperm[base + e];
            }
        }
        g += 1;
    }
    gsuf
}

/// above (the elements after u, for each u) and pool0 (all elements).
fn above_sets(nx: usize) -> (res: (Vec<M256>, M256))
    requires
        nx <= 256,
    ensures
        res.0.len() == nx,
        forall|u: int, x: int| 0 <= u < nx ==> (#[trigger] ibit(res.0[u], x) <==> (u < x < nx)),
        forall|x: int| #[trigger] ibit(res.1, x) <==> (0 <= x < nx),
{
    let mut above: Vec<M256> = Vec::new();
    let mut u: usize = 0;
    while u < nx
        invariant
            u <= nx,
            nx <= 256,
            above.len() == u,
            forall|u2: int, x: int| 0 <= u2 < u ==> (#[trigger] ibit(above[u2], x) <==> (u2 < x < nx)),
        decreases nx - u,
    {
        let mut m = i_zero();
        let mut x = u + 1;
        while x < nx
            invariant
                u + 1 <= x <= nx,
                nx <= 256,
                forall|y: int| #[trigger] ibit(m, y) <==> (u < y < x),
            decreases nx - x,
        {
            i_set(&mut m, x);
            x += 1;
        }
        above.push(m);
        u += 1;
    }
    let mut pool0 = i_zero();
    let mut x: usize = 0;
    while x < nx
        invariant
            x <= nx,
            nx <= 256,
            forall|y: int| #[trigger] ibit(pool0, y) <==> (0 <= y < x),
        decreases nx - x,
    {
        i_set(&mut pool0, x);
        x += 1;
    }
    (above, pool0)
}

/// The images of the group on the elements lie among the elements, keep the copy number, and are one to one.
pub proof fn lemma_group(ip: &IpFile, b: &IpBuilt)
    requires
        b.lay.layout_ok(ip.nl as int, b.md.nx as int),
        b.gsrc@.len() == b.md.ng,
        forall|p: int| 0 <= p < ip.perms.len() ==> #[trigger] b.lay.perm_ok(ip, p),
        forall|g: int| 0 <= g < b.md.ng ==> #[trigger] b.lift_ok(ip, g),
    ensures
        forall|g: int, e: int|
            0 <= g < b.md.ng && 0 <= e < b.md.nx ==> 0 <= #[trigger] b.md.gimg(g, e) < b.md.nx && b.lay.lab(
                b.md.gimg(g, e),
            ) == ip.perms[b.gsrc@[g]][b.lay.lab(e)] as int && b.lay.off(b.md.gimg(g, e)) == b.lay.off(e),
        forall|g: int, e1: int, e2: int|
            0 <= g < b.md.ng && 0 <= e1 < b.md.nx && 0 <= e2 < b.md.nx && #[trigger] b.md.gimg(g, e1)
                == #[trigger] b.md.gimg(g, e2) ==> e1 == e2,
{
    let md = &b.md;
    let lay = &b.lay;
    let nl = ip.nl as int;
    let nx = md.nx as int;
    assert forall|g: int, e: int| 0 <= g < md.ng && 0 <= e < md.nx implies 0 <= #[trigger] md.gimg(g, e) < md.nx
        && lay.lab(md.gimg(g, e)) == ip.perms[b.gsrc@[g]][lay.lab(e)] as int && lay.off(md.gimg(g, e)) == lay.off(
        e,
    ) by {
        assert(b.lift_ok(ip, g));
        let p = b.gsrc@[g];
        assert(lay.perm_ok(ip, p));
        let l = lay.lab(e);
        assert(lay.blk(l, e));
        let pl = ip.perms[p][l] as int;
        assert(pl < nl);
        assert(lay.ub[pl] == lay.ub[l]);
        assert(md.gimg(g, e) == lay.fst[pl] as int + lay.off(e));
        assert(lay.blk(pl, md.gimg(g, e)));
    }
    assert forall|g: int, e1: int, e2: int|
        0 <= g < md.ng && 0 <= e1 < md.nx && 0 <= e2 < md.nx && #[trigger] md.gimg(g, e1) == #[trigger] md.gimg(g, e2)
        implies e1 == e2 by {
        assert(b.lift_ok(ip, g));
        let p = b.gsrc@[g];
        assert(lay.perm_ok(ip, p));
        assert(lay.lab(e1) < nl && lay.lab(e2) < nl);
        assert(ip.perms[p][lay.lab(e1)] == ip.perms[p][lay.lab(e2)]);
    }
}

/// ipenum's load_model after the parse: the model of the search and the layout of the copies, or None.
pub fn build(ip: &IpFile, order: &Vec<usize>) -> (res: Option<IpBuilt>)
    ensures
        res matches Some(b) ==> build_ok(ip, &b),
{
    if ip.r < 1 || ip.r > 64 || ip.nl > 0x1_0000 || ip.rows.len() != ip.caps.len() || ip.rows.len() >= 0x8000_0000 {
        return None;
    }
    if !check_rows(ip) {
        return None;
    }
    let ub = label_bounds(ip);
    let ghost ubs = ub@;
    proof {
        assert forall|l: int| 0 <= l < ip.nl implies #[trigger] ub[l] <= 64 by {
            lemma_ubmin(ip, l, ip.rows.len() as int);
        }
    }
    let (lay, first, next) = match layout(ip, ub, order) {
        Some(x) => x,
        None => {
            return None;
        },
    };
    let nx = lay.elab.len();
    let (rows, cap, krow, rk) = kept_rows(ip, &lay, nx);
    if rows.len() >= 0x100_0000 {
        return None;
    }
    let (gperm, ng, gsrc) = match lift_group(ip, &lay, nx) {
        Some(x) => x,
        None => {
            return None;
        },
    };
    let gsuf = suffix_min(&gperm, ng, nx);
    let (above, pool0) = above_sets(nx);
    let md = IpModel { r: ip.r, nx, first, next, rows, cap, ng, gperm, gsuf, above, pool0 };
    let b = IpBuilt { md, lay, krow, gsrc, rk };
    proof {
        let md = &b.md;
        let lay = &b.lay;
        let nl = ip.nl as int;
        // copies_ok
        assert forall|e: int| 0 <= e < nx implies (#[trigger] md.next[e] == NONE || (md.next[e] as int == e + 1 && e
            + 1 < nx)) by {
            assert(lay.blk(lay.lab(e), e));
            assert(lay.fst[lay.lab(e)] as int + lay.ub[lay.lab(e)] as int <= nx);
        }
        assert forall|e: int| 0 <= e < nx implies (#[trigger] ibit(md.first, e) <==> !(e >= 1 && md.next[e - 1] as int
            == e)) by {
            let l = lay.lab(e);
            assert(lay.blk(l, e));
            if e >= 1 {
                let l1 = lay.lab(e - 1);
                assert(lay.blk(l1, e - 1));
                if md.next[e - 1] as int == e {
                    assert(lay.blk(l1, e));
                    assert(l1 == l);
                }
                if lay.off(e) != 0 {
                    assert(lay.blk(l, e - 1));
                    assert(l1 == l);
                }
            }
        }
        assert(md.copies_ok());
        assert forall|i: int, x: int| 0 <= i < md.rows.len() && #[trigger] ibit(md.rows[i], x) implies x < md.nx by {
            assert(kept_row(ip, lay, nx as int, md.rows[i], md.cap[i], b.krow@[i]));
        }
        assert forall|i: int| 0 <= i < md.rows.len() implies 1 <= #[trigger] md.cap[i] by {}
        assert(md.sets_ok());
        assert(md.model_ok());
        assert forall|j: int| 0 <= j < md.rows.len() implies #[trigger] b.kept_ok(ip, j) by {
            assert(kept_row(ip, lay, nx as int, md.rows[j], md.cap[j], b.krow@[j]));
        }
        assert forall|g: int| 0 <= g < md.ng implies #[trigger] b.lift_ok(ip, g) by {
            assert(lift_eq(ip, lay, nx as int, md.gperm@, g, b.gsrc@[g]));
        }
        lemma_group(ip, &b);
        assert forall|g: int, e: int, e2: int| 0 <= g < md.ng && 0 <= e < e2 < md.nx implies #[trigger] md.gsuf[g
            * md.nx + e] as int <= #[trigger] md.gimg(g, e2) by {
            assert(md.gsuf[g * nx + e] <= md.gperm[g * nx + e2]);
        }
        assert(md.group_ok());
        assert forall|e: int| 0 <= e < md.nx implies (#[trigger] ibit(md.first, e) <==> lay.off(e) == 0) by {}
        assert forall|i: int| 0 <= i < ip.rows.len() implies #[trigger] b.fate_ok(ip, i) by {
            assert(b.rk@[i] == rk@[i]);
        }
    }
    Some(b)
}

} // verus!
