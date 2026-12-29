//! `join`: a wiring with the roles of its machines: whether it holds together and can be printed, and what may stop it.
use super::{code, shown, told_perhaps, told_warnings};
use crate::args::Args;
use crate::{cannot_read, Answer};
use rust::Given;
use wiring::{load_apart, Joined};

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &[], &["--outside"]).ok_or(None)?;
    let mut joined = load_apart(args.path().ok_or(None)?, args.value("--outside").map(|p| p.as_ref())).map_err(cannot_read)?;
    if joined.messages.is_empty() {
        joined.messages = rust::joined(&joined.wiring, &joined.source, Given::Module).1;
    }
    Ok((report(&joined), code(&joined.messages)))
}

pub fn report(j: &Joined) -> String {
    let w = &j.wiring;
    if !j.messages.is_empty() {
        return shown(&j.messages, &j.source) + &told_warnings(&j.warnings, &j.source);
    }
    let targets: usize = w.rows.iter().map(|r| r.targets.len()).sum();
    let mut o = format!(
        "joined  {} machines, {} tables, {} events, {} outputs, {} rows with {targets} targets, {} questions\n",
        w.machines.len(), w.tables.len(), w.events.len(), w.outputs.len(), w.rows.len(), w.questions.len()
    );
    for (f, words) in w.between() {
        let how = if w.far.iter().any(|x| x.name == f.name) { "far     " } else { "through " };
        let (to, from) = if how == "through " { (&words.from, &words.to) } else { (&words.to, &words.from) };
        o += &format!("{how}{}: {} words to it, {} from it, WORDS {:#018x}\n", f.name, to.len(), from.len(), words.number);
    }
    for p in w.promises.values() {
        let (line, _) = j.source.place(p.span.start);
        o += &format!("promise {}:{line}: {}{}\n", j.source.file(p.span.start).1, p.line, if w.goes_through_a_table(&p.holds) { "   (costly: it goes through a whole table)" } else { "" });
    }
    o + &told_warnings(&j.warnings, &j.source) + &told_perhaps(&j.perhaps, &j.source)
}
