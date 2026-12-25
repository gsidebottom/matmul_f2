//! The parts of the <3,3,4> proof run that are not verified (PLAN_334.md, "What is trusted, and what is not"):
//! the reader of the IP files, the LP oracle of the profile search, and the drivers.  A fault here can make a run
//! slow or make it fail, never make it prove something false: the verified crate checks what it takes from here.
#![forbid(unsafe_code)]

pub mod ipfile;
pub mod lpo;
pub mod packlp;
pub mod scan;
pub mod sym334;
pub mod route;
pub mod planes;
