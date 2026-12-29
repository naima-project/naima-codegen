//! `play`: a wiring run by the interpreter on events made up.
use super::{code, join};
use crate::args::Args;
use crate::{cannot_read, Answer};
use meaning::value::Stop;
use running::{Comes, shown, told, After, Ran, Story, Tries};
use std::rc::Rc;
use text::source::Source;
use wiring::tree::Wiring;

/// How many events are made up for a run, where nobody says it.
pub const LONG: usize = 30;

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &["--show", "--trace"], &["--outside", "--runs", "--long"]).ok_or(None)?;
    let mut j = wiring::load(args.path().ok_or(None)?, args.value("--outside").map(|p| p.as_ref())).map_err(cannot_read)?;
    if !j.messages.is_empty() {
        return Ok((join::report(&j), code(&j.messages)));
    }
    j.wiring.make_up_sorts();
    let (w, runs) = (&Rc::new(j.wiring), args.number("--runs", 100).ok_or(None)?);
    let long = args.number("--long", LONG).ok_or(None)?;
    if args.has("--trace") {
        return Ok(((1..=runs as u64).map(|seed| trace(w, &Story::made_up(w, seed, long), false)).collect(), 0));
    }
    let place = |s: &Stop| place(&j.source, s);
    let tries = Tries::new(w, runs, long, &place);
    Ok((report(w, &tries, args.has("--show"), &place), !tries.wrong.is_empty() as u8))
}

fn report(w: &Rc<Wiring>, t: &Tries, show: bool, place: &dyn Fn(&Stop) -> String) -> String {
    let outside = w.from_outside();
    let inside: Vec<&str> = (0..w.events.len()).filter(|e| !outside.contains(e)).map(|e| &*w.events[e].name).collect();
    let mut o = format!("played  {} events, and {} things happened\n", t.events, t.moments);
    if !inside.is_empty() {
        o += &format!("inside  only rows name {}: none came from outside\n", inside.join(", "));
    }
    if !t.never.is_empty() {
        o += &format!("never   no run came to {}\n", t.never.iter().map(|on| w.name(*on)).collect::<Vec<_>>().join(", "));
    }
    t.passed.iter().for_each(|e| o += &format!("passes  no row for `{e}` fits some of its values\n"));
    t.undecided.iter().for_each(|(what, n)| o += &format!("undecided, {n} runs: {what}\n"));
    for (what, events) in &t.wrong {
        o += &format!("wrong   {what}\n        after: {}\n", told(w, events));
        if show {
            o += &all(w, &Story::again(w, events), place);
        }
    }
    o
}

/// Everything that happens, a line for each event.
fn all(w: &Wiring, s: &Story, place: &dyn Fn(&Stop) -> String) -> String {
    let line = |r: &Ran<After>| match r {
        Ok(after) => format!("        {}\n", after.seen.iter().map(|m| shown(w, m)).collect::<Vec<_>>().join(" . ")),
        Err(s) => format!("        stops at {}: {}\n", place(s), s.what),
    };
    std::iter::once(&s.begun).chain(&s.then).map(line).collect()
}

/// A run on one line, each thing that happens after a tab: the actions of `queue/queue.mcrl2`. `begun`: with what happens before
/// anything comes.
pub fn trace(w: &Wiring, s: &Story, begun: bool) -> String {
    let mut o = String::new();
    if let (true, Ok(b)) = (begun, &s.begun) {
        b.seen.iter().for_each(|m| o += &format!("\t{}", shown(w, m)));
        o += "\trests";
    }
    for (e, r) in s.events.iter().zip(&s.then) {
        let Ok(After { seen, .. }) = r else { break };
        // The end of an ask says itself what comes in.
        if let Comes::Tells(..) = e {
            o += &format!("\tcomes({})", told(w, &vec![e.clone()]));
        }
        seen.iter().for_each(|m| o += &format!("\t{}", shown(w, m)));
        o += "\trests";
    }
    o + "\n"
}

/// `file:line:column`
fn place(source: &Source, s: &Stop) -> String {
    let (line, column) = source.place(s.at.0);
    format!("{}:{line}:{column}", source.file(s.at.0).1)
}
