//! `step`: each machine as a table of steps.
use super::{shown, with, FAULT, REFUSED};
use crate::args::Args;
use crate::{cannot_read, Answer};
use types::world::{machines, With};

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &["--alone"], &[]).ok_or(None)?;
    let path = args.path().ok_or(None)?;
    let (mut o, mut code) = (String::new(), 0);
    for m in machines(path, with(args.has("--alone"), With::Given)).map_err(cannot_read)? {
        if !m.messages.is_empty() {
            return Ok((o + &shown(&m.messages, &m.source), FAULT));
        }
        let t = steps::machine(&m.machine);
        if !t.messages.is_empty() {
            code = REFUSED;
        }
        o += &shown(&t.messages, &m.source);
        o += &t.text(|s| format!("line {}", m.source.place(s.start).0));
        o.push('\n');
    }
    Ok((o, code))
}
