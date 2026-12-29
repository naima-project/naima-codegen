//! CORE: the small language that a model becomes when every name and sort is known. Its tree, and what is computed from the
//! tree alone. The meaning of each construct is in `CORE.md`; the crate `meaning` is that page as a program.
pub mod elsewhere;
pub mod flow;
pub mod implied;
pub mod mcrl2;
mod print;
pub mod room;
pub mod tree;
pub mod walk;
