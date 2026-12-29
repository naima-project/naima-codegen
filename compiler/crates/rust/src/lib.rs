//! From a table of steps, or a wiring with one for each machine, to a Rust module: first to LOW, what is done one thing after the other, then to text.
mod low;
mod print;

pub use print::{program, Asks, OPTIMISATIONS, Facts, Flags, functions, joined, module, with_words, Given};
