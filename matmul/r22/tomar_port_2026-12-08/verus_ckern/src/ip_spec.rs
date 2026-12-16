//! The occupation IP of ipenum over elements (stage 1 of PLAN_ipenum.md).
//!
//! The elements are the copies of the labels, in the search order: the copies of a label are neighbours, and
//! `next[e]` is the copy after e (or NONE).  A solution is a strictly increasing sequence of r elements in which
//! every copy that is not a first copy comes right after the copy before it, and that holds at most cap[i]
//! elements of row i.  `IpModel` holds what the search reads; `model_ok` states how ipenum builds it.

use vstd::prelude::*;
use crate::ip_bits::*;

verus! {

/// No element (ipenum's NONE).
pub const NONE: u16 = 0xFFFF;

/// What the search reads (ipenum's Model without the driver's fields).
pub struct IpModel {
    /// The size of a solution.
    pub r: usize,
    /// The number of elements, at most INB (256, or 512 with the feature `wide`).
    pub nx: usize,
    /// The first copies.
    pub first: MSet,
    /// element -> the next copy of its label, or NONE.
    pub next: Vec<u16>,
    /// The rows that can bind, over elements, and their capacities.
    pub rows: Vec<MSet>,
    pub cap: Vec<u8>,
    /// The group elements other than the identity, without repeats: g * nx + e -> the image of e.
    pub ng: usize,
    pub gperm: Vec<u16>,
    /// g * nx + e -> the smallest image of an element after e, or NONE.
    pub gsuf: Vec<u16>,
    /// above[u]: the elements after u.
    pub above: Vec<MSet>,
    /// All elements.
    pub pool0: MSet,
}

impl IpModel {
    /// e is a first copy exactly when it is not the next copy of e - 1.
    pub open spec fn copies_ok(&self) -> bool {
        &&& self.next.len() == self.nx
        &&& forall|e: int| 0 <= e < self.nx ==> (#[trigger] self.next[e] == NONE || (self.next[e] as int == e + 1 && e + 1
            < self.nx))
        &&& forall|e: int| 0 <= e < self.nx ==> (#[trigger] ibit(self.first, e) <==> !(e >= 1 && self.next[e - 1] as int
            == e))
        &&& forall|e: int| #[trigger] ibit(self.first, e) ==> e < self.nx
    }

    /// The rows and the sets of the search.
    pub open spec fn sets_ok(&self) -> bool {
        &&& self.rows.len() == self.cap.len()
        &&& self.rows.len() < 0x100_0000
        &&& forall|i: int| 0 <= i < self.rows.len() ==> 1 <= #[trigger] self.cap[i]
        &&& forall|i: int, x: int| 0 <= i < self.rows.len() && #[trigger] ibit(self.rows[i], x) ==> x < self.nx
        &&& self.above.len() == self.nx
        &&& forall|u: int, x: int| 0 <= u < self.nx ==> (#[trigger] ibit(self.above[u], x) <==> (u < x < self.nx))
        &&& forall|x: int| #[trigger] ibit(self.pool0, x) <==> (0 <= x < self.nx)
    }

    /// The model as ipenum builds it (the group's tables come in stage 3).
    pub open spec fn model_ok(&self) -> bool {
        &&& 1 <= self.r <= 64
        &&& self.nx <= INB
        &&& self.copies_ok()
        &&& self.sets_ok()
    }

    /// The elements of row i, as a predicate.
    pub open spec fn rowp(&self, i: int) -> spec_fn(int) -> bool {
        mpred(self.rows[i])
    }

    /// The number of elements of s in row i.
    pub open spec fn rcount(&self, s: Seq<int>, i: int) -> nat {
        scount(s, self.rowp(i))
    }

    /// s is a strictly increasing sequence of elements.
    pub open spec fn elems_ok(&self, s: Seq<int>) -> bool {
        &&& incr(s)
        &&& forall|t: int| 0 <= t < s.len() ==> 0 <= #[trigger] s[t] < self.nx
    }

    /// Every copy in s that is not a first copy comes right after the copy before it.
    pub open spec fn first_rule(&self, s: Seq<int>) -> bool {
        forall|t: int| 0 <= t < s.len() ==> #[trigger] ibit(self.first, s[t]) || (t >= 1 && s[t - 1] == s[t] - 1)
    }

    /// s is a solution: r elements, the first-copy rule, and every row within its capacity.
    pub open spec fn feasible(&self, s: Seq<int>) -> bool {
        &&& s.len() == self.r
        &&& self.elems_ok(s)
        &&& self.first_rule(s)
        &&& forall|i: int| 0 <= i < self.rows.len() ==> #[trigger] self.rcount(s, i) <= self.cap[i] as nat
    }
}

/// s extends the prefix p.
pub open spec fn extends(s: Seq<int>, p: Seq<int>) -> bool {
    &&& p.len() <= s.len()
    &&& s.subrange(0, p.len() as int) == p
}

/// The elements of a prefix, as numbers.
pub open spec fn as_ints(v: Seq<u16>) -> Seq<int> {
    Seq::new(v.len(), |t: int| v[t] as int)
}

} // verus!
