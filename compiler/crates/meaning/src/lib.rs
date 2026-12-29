//! The interpreter of CORE: the meaning of `CORE.md` as a program, and so the definition of "correct" for every program
//! made. It is written to be read against that page, and nothing in it is there for speed.
pub mod invent;
pub mod machine;
pub mod run;
pub mod step;
pub mod value;
pub mod walk;

mod eval;
mod looked;
mod order;
mod rule;
mod solve;
