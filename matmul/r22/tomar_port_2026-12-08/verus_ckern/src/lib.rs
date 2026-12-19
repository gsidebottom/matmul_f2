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
//! - [`info`] (full ckern, stage 1): Info::compute, pre_y, masks_of.
//! - [`kterm`] (full ckern, stage 2): terms up to 32, residuals over a set of assigned terms, the count test.
//! - [`rank2`] (full ckern, stage 3): row rank = column rank.
//! - [`rules`] (full ckern, stage 3): the rules of the candidate filters on the compressed lists.
//! - [`filters`] (full ckern, stage 3): the filters pass the pair of every completion.
//! - [`kern`] (full ckern, stage 4): the kernel's state, apply, unapply, the search.

pub mod bits;
pub mod linalg;
pub mod resid;
pub mod dim;
pub mod tight;
mod controls;
pub mod tensor;
pub mod dimgen;
pub mod search;
pub mod info;
pub mod kterm;
pub mod rank2;
pub mod rules;
pub mod filters;
pub mod kern;
pub mod cands;
pub mod ksearch;
pub mod target;
pub mod kload;
pub mod order;
pub mod sym;
pub mod symtab;
pub mod top;
pub mod ip_bits;
pub mod ip_spec;
pub mod ip_seq;
pub mod ip_search;
pub mod ip_canon;
pub mod ip_build;
pub mod ip_leaf;
pub mod ip_job;
pub mod ip_sym;
pub mod ip_orbit;
pub mod ip_sem;
pub mod ip_threads;
pub mod ip_entry;
pub mod quot;
pub mod raise;
pub mod ladder;
pub mod reduce;
pub mod reduce_run;
pub mod main_search;
pub mod box_run;
pub mod scheme;
pub mod main_theorem;
