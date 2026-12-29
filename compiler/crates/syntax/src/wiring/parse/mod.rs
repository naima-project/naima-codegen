//! From a text to the tree of a wiring, line by line, or to its faults. What each line may be is in WIRING.md.
mod declare;
mod old;
mod pieces;
mod route;
mod term;
mod ty;

pub use pieces::{bars, condition, end, file_path, over, skip, use_tree, word};
pub use term::{divides, postfix, term, STORE, WIRING};
pub use ty::{path, ty};

use super::tree::*;
use text::cursor::{Cursor, Got};
use text::lex::{Mode, Tok};
use text::source::{Message, Source};

const WORDS: &[&str] = &["models", "prompt", "sort", "rust", "alias", "event", "output", "table", "prim", "fun", "question", "ask", "far", "through"];

pub fn file(source: &Source) -> (File, Vec<Message>) {
    let mut c = Cursor::new(source, Mode::Lines);
    let mut f = File::default();
    while c.tok() != Tok::End {
        let start = c.span();
        let notes = c.notes();
        match line(&mut c) {
            Ok(kind) => f.lines.push(Line { span: c.since(start), notes, kind }),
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
    (f, c.faults)
}

fn line(c: &mut Cursor) -> Got<LineKind> {
    let kind = kind(c)?;
    end(c, "the line")?;
    Ok(kind)
}

fn kind(c: &mut Cursor) -> Got<LineKind> {
    if c.tok() != Tok::Name {
        return c.miss("the beginning of a line", "a declaration, a machine `m = folder.Process`, or a route `event(..) -> ..`");
    }
    if !begins_with_a_word(c)? {
        return route::machine_or_route(c);
    }
    let w = c.text();
    if old::is_old(w) {
        return old::refused(c);
    }
    c.step();
    match w {
        "models" => Ok(LineKind::Models(file_path(c)?)),
        "prompt" => Ok(LineKind::Prompt),
        "sort" => declare::sort(c),
        "rust" => declare::rust(c),
        "alias" => declare::alias(c),
        "ask" => declare::ask(c),
        "far" => route::far(c),
        "through" => route::through(c),
        _ => declare::name(c, Word::ALL.into_iter().find(|x| x.1 == w).map_or(Word::Event, |x| x.0)),
    }
}

/// A word of the grammar can also be the name of an event or of a machine: what follows says which it is.
fn begins_with_a_word(c: &Cursor) -> Got<bool> {
    let (w, next) = (c.text(), c.at + 1);
    let sign = matches!(c.tok_at(next), Tok::Sign("(" | "[" | "=" | "->" | "."));
    let known = WORDS.contains(&w) || old::is_old(w);
    if !sign && !known && c.tok_at(next) == Tok::Name {
        return c.fault(c.span(), format!("no line begins with `{w}`"), format!("one of: {}", WORDS.join(", ")));
    }
    Ok(!sign && known)
}
