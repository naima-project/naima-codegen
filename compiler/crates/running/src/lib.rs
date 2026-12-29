//! What a wiring means: its machines, its tables and its queue, run as they are written. It is the definition that the
//! program made of the wiring is compared with, and it is never made faster. The order is that of `queue/queue.mcrl2`.
mod outside;
mod queue;
mod row;
mod show;
mod story;
mod things;
mod tries;
mod world;

pub use outside::{Comes, Done, Open};
pub use queue::{Joined, Ran};
pub use show::shown;
pub use story::{told, After, Events, Story};
pub use tries::Tries;
pub use world::{State, World};

use core_lang::tree::Id;
use meaning::value::Value;

/// A machine: its place in the wiring, and its keys.
pub type Who = (Id, Vec<Value>);

#[derive(Clone, Debug, PartialEq)]
pub enum Event {
    Plain(Id, Vec<Value>),
    /// A word of this machine: its action, with these values.
    Word(Who, Id, Vec<Value>),
}

/// One thing that happens. The names are those of the actions in `queue/queue.mcrl2`.
#[derive(Clone, Debug, PartialEq)]
pub enum Moment {
    /// Put at the end of the queue.
    Names(Event),
    /// Put behind all that is not at rest.
    PutsOff(Event),
    /// Leaves the front of the queue.
    Runs(Event),
    Resumes(Event),
    Out(Id, Vec<Value>),
    /// The outside is asked, and does it at once.
    Asks(Id, Vec<Value>),
    /// What was asked with these values has ended, and this event is put in the queue: its answer, or what is told when it fails.
    Ends(Id, Vec<Value>, Event),
    /// Its turn has come. One in the middle of a sequence does not wait for it.
    Speaks(Who),
    Says(Event),
    /// Nobody hears it, and it changes nothing.
    Loses(Event, Why),
    /// No row for it fits these values.
    Passes(Event),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    /// The author wrote that this is no harm.
    Ignored,
    /// No step takes it here, and nobody said that this can be.
    Untaken,
    /// The machine is not there, or no more.
    Gone,
}
