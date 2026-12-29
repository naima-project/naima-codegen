//! From the files beside a model or beside the wirings to their trees, and back. Each is a short grammar of lines (WIRING.md,
//! "The files beside").
pub mod faces;
pub mod package;
pub mod store;

use crate::wiring::parse::{end, over, skip, word};
use std::fmt::Display;
use text::cursor::{Cursor, Got, Name};
use text::lex::{Mode, Tok};
use text::source::{Message, Source, Span};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Said<T> {
    pub span: Span,
    pub kind: T,
}

fn lines<T>(source: &Source, mut one: impl FnMut(&mut Cursor) -> Got<T>) -> (Vec<Said<T>>, Vec<Message>) {
    let mut c = Cursor::new(source, Mode::Lines);
    let mut v = vec![];
    while c.tok() != Tok::End {
        let start = c.span();
        match one(&mut c).and_then(|k| end(&c, "the line").map(|_| k)) {
            Ok(kind) => v.push(Said { span: c.since(start), kind }),
            Err(m) => {
                c.faults.push(*m);
                skip(&mut c);
            }
        }
        if c.tok() == Tok::Line {
            c.step();
        }
    }
    c.finish();
    (v, c.faults)
}

/// The names to the end of the line, one at least.
fn names(c: &mut Cursor) -> Got<Vec<Name>> {
    let mut v = vec![word(c)?];
    while !over(c) {
        v.push(word(c)?);
    }
    Ok(v)
}

/// The file written again, a line for each line.
pub fn print<T: Display>(v: &[Said<T>]) -> String {
    v.iter().map(|l| format!("{}\n", l.kind)).collect()
}
