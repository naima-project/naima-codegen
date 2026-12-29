//! `prove`: the questions about each machine of a role.
use super::shown;
use crate::args::Args;
use crate::{cannot_read, Answer};
use prove::{machine, Read};
use std::io::Result;
use std::path::Path;
use types::world::{machines, With};

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &["--all"], &[]).ok_or(None)?;
    role(args.path().ok_or(None)?, args.has("--all")).map_err(cannot_read)
}

/// What is said of every machine; the code is 1 where something is refuted or open, 2 where there is no table to ask about.
/// `all`: what is proved is said too.
pub fn role(path: &Path, all: bool) -> Result<(String, u8)> {
    let mut small = machines(path, With::Bounds)?.into_iter();
    let (mut o, mut code) = (String::new(), 0);
    for w in machines(path, With::Given)? {
        if !w.messages.is_empty() {
            return Ok((format!("no      {} does not type-check\n", path.display()), 2));
        }
        let t = steps::machine(&w.machine);
        if !t.messages.is_empty() {
            return Ok((shown(&t.messages, &w.source), 2));
        }
        let small = small.next().filter(|s| s.messages.is_empty());
        let within = small.as_ref().map(|s| Read { machine: &s.machine, source: &s.source });
        let (text, bad) = machine(&Read { machine: &w.machine, source: &w.source }, &t, within.as_ref(), &w.kept, all);
        o += &text;
        code = code.max(bad as u8);
    }
    Ok((o, code))
}
