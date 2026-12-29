//! In one wiring one name is one word. Two `fun` told apart by what they are given, or a `question` beside a `fun`, are two readings of one
//! name for who reads; and which of the two a term means hung on the wirings around it.
use std::collections::BTreeMap;
use syntax::wiring::tree::{Line, LineKind};
use text::cursor::Name;
use text::source::Message;

/// What a line of the wiring declares that rows and terms name, and what it is.
fn word(k: &LineKind) -> Option<(&Name, &'static str)> {
    match k {
        LineKind::Declare(w, n, ..) => Some((n, w.text())),
        LineKind::Ask { name, .. } => Some((name, "ask")),
        LineKind::Machine { name, .. } => Some((name, "machine")),
        LineKind::Part { name, .. } => Some((name, "wiring inside")),
        _ => None,
    }
}

/// The lines are of one file, whose text begins at `from` in the text of all.
pub fn said(lines: &[Line], text: &str, from: usize) -> Vec<Message> {
    let mut first: BTreeMap<&str, (&Name, &str)> = BTreeMap::new();
    let mut out = vec![];
    for (n, is) in lines.iter().filter_map(|l| word(&l.kind)) {
        match first.get(&*n.text) {
            None => drop(first.insert(&n.text, (n, is))),
            Some((m, was)) => {
                let line = text[..m.span.start - from].matches('\n').count() + 1;
                out.push(Message::refused(n.span, format!("`{n}` is a `{is}` here, and a `{was}` in line {line}: in one wiring one name is one word"), "another name for one of the two"));
            }
        }
    }
    out
}
