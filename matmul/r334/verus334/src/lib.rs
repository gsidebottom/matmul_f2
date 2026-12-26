//! The search for rank(<3,3,4>) >= 28 over F2, verified with Verus (PLAN_334.md).
//!
//! The first factors are 3x3 matrices (9 bits, 512 functionals); the second and third factors are 3x4 and 4x3
//! matrices (12 bits each).  The target is 108 rows of 12 bits: row 12 x + y is row y of slice x.
//!
//! Stage S1, the base.  All but `top` are taken over from ../../r22/tomar_port_2026-12-08/verus_ckern (the verified
//! proof of <3,3,3>) with the new dimensions:
//! - [`linalg`]: combinations of vectors, the rank of a 12x12 matrix with its witness.
//! - [`resid`]: the update of a residual by a rank-one term.
//! - [`dim`], [`dimgen`]: an independent family of vectors below bit n has at most n members; rank subadditivity.
//! - [`tight`]: the rule of a tight functional, on the row side.
//! - [`tensor`]: the target, the contraction T(X) by a functional X.
//! - [`kterm`]: terms up to 32, decompositions, residuals over a set of assigned terms, the count test.
//! - [`sym`]: the action of a pair of linear maps on the second and third factors.
//! - [`top`]: the statement: `is_mm334`, `rank_le`, `rank_ge_28`, completions.
//! - [`quo`]: the map modulo a subspace of the first factors and the quotient of <3,3,4>.
//! - [`ip_sym`]: a symmetry of a target (with the swap of the second and third factors) and its check at run time.
//! - [`quot`]: decompositions modulo a subspace, the bound of a subspace, the cap lemma, padding, transport.
//! For stage S2, the completion search:
//! - [`info`]: the echelon families and the kernels of a residual.
//! - [`rank2`]: row rank = column rank.
//! - [`rules`], [`filters`]: the rules of a tight functional and of a functional with slack 1.
//! - [`lsys`]: linear systems in twelve unknowns, their null basis, the Gray code.
//! - [`ktab`]: the tables of a target: T(X) with its information for every functional X.
//! - [`kstate`]: the state of the completion search: residuals, counts, apply, unapply, load.
//! - [`kinf`]: the information of the changed functionals, and the stack that puts the old one back.
//! - [`kcand`]: the rules of a term, its two linear systems, the walk over the second factors.
//! - [`kcount`]: count and list.
//! - [`ksearch`]: the search of one instance and its theorem.

pub mod linalg;
pub mod rankex;
pub mod rank1;
pub mod lift;
pub mod raise_lift;
pub mod resid;
pub mod dim;
pub mod tight;
pub mod dimgen;
pub mod tensor;
pub mod kterm;
pub mod sym;
pub mod top;
pub mod quo;
pub mod ip_sym;
pub mod quot;
pub mod info;
pub mod rank2;
pub mod rules;
pub mod filters;
pub mod lsys;
pub mod ktab;
pub mod kstate;
pub mod kvirt;
pub mod kinf;
pub mod kcand;
pub mod kcontra;
pub mod kcount;
pub mod gauge;
pub mod kgauge;
pub mod ksym;
pub mod kroot;
pub mod ksearch;
pub mod kpiece;
pub mod wbits;
pub mod ip_bits;
pub mod ip_seq;
pub mod ip_spec;
pub mod ip_canon;
pub mod ip_cert;
pub mod ip_dfs;
pub mod ip_run;
pub mod ip_build;
pub mod ip_inst;
pub mod ip_orbit;
pub mod ip_sem;
pub mod qmap;
pub mod kleaf;
pub mod ip_hard;
pub mod ip_par;
pub mod ip_entry;
pub mod raise;
pub mod ladder;
pub mod flat;
pub mod last;
pub mod main_theorem;
