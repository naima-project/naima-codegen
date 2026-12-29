//! From a wiring as written to a wiring in CORE: the machines with their roles, the tables, and the rows that say what happens
//! when a machine speaks or something comes in. The order in which it happens is that of `queue/queue.mcrl2`.
pub mod border;
mod beside;
mod check;
mod declare;
mod far;
mod files;
mod inside;
mod link;
mod names;
mod once;
mod opaque;
mod row;
mod term;
mod types;
mod through;
pub mod tree;

use std::io::Result;
use std::path::Path;
use text::source::{Message, Source};
use std::collections::BTreeSet;
use tree::{Taken, Wiring};

pub struct Joined {
    pub source: Source,
    /// Says something only where there is no message.
    pub wiring: Wiring,
    pub messages: Vec<Message>,
    /// What may stop a run, and nobody has shown that it cannot.
    pub perhaps: Vec<Message>,
    /// What is wrong, and refuses nothing yet: each once, however often its wiring is taken in.
    pub warnings: Vec<Message>,
    /// The wirings that it is of, those of the other program left out.
    pub taken: Vec<Taken>,
}

/// As `load`, for the program: of what is `far` only the words that cross are there.
pub fn load_apart(path: &Path, outside: Option<&Path>) -> Result<Joined> {
    let mut joined = looked_at(path, outside, true)?;
    if joined.messages.is_empty() {
        joined.messages = far::refused(&joined.wiring);
    }
    if joined.messages.is_empty() {
        far::apart(&mut joined.wiring);
    }
    Ok(joined)
}

/// What is `far` is here as a wiring inside: the two programs as one. `outside`: a model whose sorts and maps say what the wiring is given, for a trial.
pub fn load(path: &Path, outside: Option<&Path>) -> Result<Joined> {
    looked_at(path, outside, false)
}

fn looked_at(path: &Path, outside: Option<&Path>, apart: bool) -> Result<Joined> {
    let (mut joined, files) = known(path, outside, apart)?;
    if joined.messages.is_empty() {
        through::joined(&mut joined, files.through)?;
    }
    if joined.messages.is_empty() {
        (joined.messages, joined.perhaps) = check::all(&joined.wiring, &files.sorts_alone);
    }
    joined.messages.sort_by_key(|m| (m.span.start, m.span.end));
    Ok(joined)
}

/// Its names and its terms, not yet looked at as a whole. `apart`: of what is `far` only its words, else all of it as one inside.
fn known(path: &Path, outside: Option<&Path>, apart: bool) -> Result<(Joined, files::Files)> {
    let mut files = files::read(path, outside, apart)?;
    let mut joined = Joined { source: Source::joined(std::mem::take(&mut files.texts)), wiring: Wiring::default(), messages: std::mem::take(&mut files.messages), perhaps: vec![], warnings: vec![], taken: vec![] };
    let mut met = BTreeSet::new();
    joined.warnings = std::mem::take(&mut files.warnings);
    joined.warnings.retain(|m| met.insert(files::place(&files.taken, m.span.start)));
    joined.taken = std::mem::take(&mut files.taken);
    joined.taken.retain(|t| !files.far.iter().any(|f| f.text.contains(&t.from)));
    if joined.messages.is_empty() {
        (joined.wiring, joined.messages) = understood(&mut files);
    }
    Ok((joined, files))
}
fn understood(files: &mut files::Files) -> (Wiring, Vec<Message>) {
    let (mut w, messages) = declare::wiring(&files.lines, files.whole.called.clone(), std::mem::take(&mut files.places), &files.whole.prompt, &files.roles);
    w.comes_to_rest = (0..w.events.len()).filter_map(|i| Some((i, files.whole.comes_to_rest.get(&w.events[i].name)?.clone()))).collect();
    w.far = far::all(&w, std::mem::take(&mut files.far));
    w.asks.iter_mut().for_each(|a| a.home = files.homes.get(&a.word.name).cloned());
    (w, messages)
}
