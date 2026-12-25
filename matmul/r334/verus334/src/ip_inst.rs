//! The instance of a sequence of elements: the value of each element, its vector modulo the subspace of the class
//! (from ip_leaf.rs of the <3,3,3> crate).

use vstd::prelude::*;

verus! {

/// The instance of a leaf: the value of each of its elements.
pub open spec fn inst_of(ival: Seq<u16>, s: Seq<int>) -> Seq<u16> {
    Seq::new(s.len(), |t: int| ival[s[t]])
}

} // verus!
