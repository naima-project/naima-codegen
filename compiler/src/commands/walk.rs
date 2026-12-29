//! `walk`: the transition system of a model, as the interpreter has it.
use super::{code, shown};
use crate::args::Args;
use crate::{cannot_read, Answer};
use meaning::walk::{walk, Walk};
use text::source::{Message, Span};
use types::world::{load, Model, With};

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &[], &["--start", "--most", "--joined"]).ok_or(None)?;
    let path = args.path().ok_or(None)?;
    let most = args.value("--most").map(|n| n.parse()).transpose().map_err(|_| None)?;
    let m = load(path, With::Bounds, args.value("--start").map(|s| s.as_str())).map_err(cannot_read)?;
    if !m.messages.is_empty() {
        return Ok((shown(&m.messages, &m.source), code(&m.messages)));
    }
    if let Some(f) = args.value("--joined") {
        std::fs::write(f, syntax::model::print::file(&m.file)).map_err(|e| Some(format!("{f}: {e}")))?;
    }
    let w = walk(&m.core, most).ok_or_else(|| Some(format!("{}: no `init`, and no `open` in faces.txt", path.display())))?;
    say_stops(&m, &w);
    Ok((w.aut(&m.core), 0))
}

/// On the error output, for the other one is the transition system.
fn say_stops(m: &Model, w: &Walk) {
    for (s, from) in &w.stops {
        let stop = Message::fault(Span { start: s.at.0, end: s.at.1 }, s.what.clone(), "");
        let way = w.way(&m.core, *from).join(" . ");
        eprintln!("{}{}    after: {way}", if s.undecided { "undecided, " } else { "" }, stop.show(&m.source));
    }
    if w.cut > 0 {
        eprintln!("{} states were not left", w.cut);
    }
}
