//! Parts of ckern, the completion search of `../kernel/ckern.rs` and
//! `../admis/ckern_lib.rs`, verified with Verus: a pilot that measures how
//! much effort a verified line costs (2026-12-11).
//!
//! - [`bits`]: the 512-bit sets and their operations.
//! - [`linalg`]: linear algebra over F2 on 9-bit vectors (rank9).
//! - [`resid`]: the update of the residuals by a rank-one term (flip).
//! - [`dim`]: dimension over F2 (an independent family of n-bit vectors has at most n members).
//! - [`tight`]: the rule of a tight functional, on the row side.
//! - `controls`: concrete instances that meet the lemmas' preconditions.
//! - [`tensor`] (pilot 2): the target, decompositions, contraction by a functional, residuals.
//! - [`dimgen`] (pilot 2): the dimension lemma for any support, and rank subadditivity (the count test).
//! - [`search`] (pilot 2): a reduced completion search with the count test, proved complete.

pub mod bits;
pub mod linalg;
pub mod resid;
pub mod dim;
pub mod tight;
mod controls;
pub mod tensor;
pub mod dimgen;
pub mod search;
