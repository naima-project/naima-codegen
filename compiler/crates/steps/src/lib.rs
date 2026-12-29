//! STEP: a process of CORE as a table of steps, with where the values of every variable come from. `STEP.md` says what each
//! part means. All that a machine does is in its table: who has it needs of CORE only the sorts, the maps and the actions.
mod linear;
mod make;
pub mod plan;
mod print;
mod table;

pub use make::{forks, machine, offers, table, Next, Offer};
pub use table::*;
