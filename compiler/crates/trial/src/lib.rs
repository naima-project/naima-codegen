//! The program made of a machine, or of a wiring, beside the interpreter: every state of its small world, or runs of words made up. Out comes
//! what was compared, or the first difference.
mod joined;
mod pair;
mod program;
mod runs;
mod small;

pub use joined::wiring;

use core_lang::tree::Machine;
use meaning::step::Steps;
use pair::Pair;
use program::Program;
use std::io::{Error, Result};
use std::path::Path;
use steps::Table;
use text::source::Source;

/// How far the two are compared.
#[derive(Clone, Copy)]
pub enum How {
    /// Every state of the small world, but no more than these are left.
    States(usize),
    /// This many runs, with what is given from outside made up.
    Runs(usize),
}

/// Why the comparison does not go on.
enum End {
    /// They are not the same, in words.
    Differ(String),
    /// The program cannot be asked.
    Broken(Error),
}
type Same<T> = std::result::Result<T, End>;

impl From<Error> for End {
    fn from(e: Error) -> End {
        End::Broken(e)
    }
}

fn differ<T>(what: String) -> Same<T> {
    Err(End::Differ(what))
}

impl End {
    /// Says more of a difference.
    fn with(self, more: impl FnOnce(String) -> String) -> End {
        match self {
            End::Differ(d) => End::Differ(more(d)),
            e => e,
        }
    }
}

/// What is the same, or what differs. `program`: the file to run, made of this table.
pub fn machine(m: &Machine, source: &Source, table: &Table, program: &Path, how: How) -> Result<std::result::Result<String, String>> {
    let steps = Steps::new(&m.core, matches!(how, How::Runs(_)));
    let mut pair = Pair { steps, source, core: &m.core, table, program: Program::new(program)?, undecided: 0, why: None };
    let same = match how {
        How::States(most) => pair.small_world(most),
        How::Runs(n) => pair.runs(n),
    };
    match same {
        Ok(what) if pair.undecided > 0 => {
            let why = pair.why.take().map_or(String::new(), |s| format!("; first {}: {}", pair.at(&s), s.what));
            Ok(Ok(format!("{what}, {} times the interpreter could not tell{why}", pair.undecided)))
        }
        Ok(what) => Ok(Ok(what)),
        Err(End::Differ(d)) => Ok(Err(d)),
        Err(End::Broken(e)) => Err(e),
    }
}
