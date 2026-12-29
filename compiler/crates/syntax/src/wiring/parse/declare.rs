//! The lines that declare: sorts and their Rust types, and names with a type.
use super::pieces::{a_term, a_type, only, params};
use super::{bars, path, postfix, word, WIRING};
use crate::model;
use crate::wiring::tree::*;
use text::cursor::{Cursor, Got, Name};
use text::source::Message;

pub fn sort(c: &mut Cursor) -> Got<LineKind> {
    let n = word(c)?;
    c.want("=", "after the name of the sort")?;
    c.folders = true;
    let s = model::parse::sort(c);
    c.folders = false;
    Ok(LineKind::Sort(n, s?))
}

/// `rust N = TYPE`, `rust N = TYPE opaque`, `rust N = TYPE: pattern = term | ..`
pub fn rust(c: &mut Cursor) -> Got<LineKind> {
    let folder = c.eat_folder();
    let mut n = folder.map_or_else(|| word(c), Ok)?;
    // `folder.S`, a sort of a model.
    if c.eat(".") {
        let of = word(c)?;
        n = Name { span: n.span.to(of.span), text: format!("{n}.{of}") };
    }
    c.want("=", "after the name of the type")?;
    let t = a_type(c)?;
    let written = if c.eat_word("opaque") {
        Written::Opaque
    } else if c.eat(":") {
        Written::As(bars(c, one_written)?)
    } else {
        Written::Plain
    };
    Ok(LineKind::Rust(n, t, written))
}
fn one_written(c: &mut Cursor) -> Got<(Term, Term)> {
    let p = super::term::pattern(c)?;
    c.want("=", "and how the program writes it")?;
    Ok((p, a_term(c)?))
}

pub fn alias(c: &mut Cursor) -> Got<LineKind> {
    let a = path(c, false, WIRING)?;
    c.want("=", "after the sort of the model")?;
    Ok(LineKind::Alias(a, path(c, false, WIRING)?))
}

/// `event n(..)`, `fun f(..): T = t`: a name with its type, and with a value when it is worked out.
pub fn name(c: &mut Cursor, w: Word) -> Got<LineKind> {
    let n = word(c)?;
    let p = params(c)?;
    let t = only(c, ":", a_type)?;
    if let (Word::Event | Word::Output, Some(t)) = (w, &t) {
        let what = format!("an `{}` brings no answer, and `{n}` has a type after `:`", w.text());
        return Err(Box::new(Message::refused(t.span, what, "the line without it: its values are in its brackets, `n(x: S)`; an `ask` for what is answered")));
    }
    if w == Word::Event && c.eat_word("when") {
        return Ok(LineKind::Declare(w, n, p, t, Some(a_term(c)?)));
    }
    let v = only(c, "=", a_term)?;
    if v.is_some() && c.is_word("for") {
        let what = format!("the value of `{n}` is one of several, and which one is not said");
        return Err(Box::new(Message::refused(c.span(), what, "`[t for ..]`, with what is wanted of the list: its first, its last, or all")));
    }
    if let (Word::Prim, Some(v)) = (w, &v) {
        let what = format!("a `prim` no longer says which function it is, and `{n}` has something after `=`");
        return Err(Box::new(Message::refused(v.span, what, "the line without it: the program gives the function by this name, in its module `given`; a `fun` for what is worked out here")));
    }
    // What is worked out has a value; the rest is given.
    match w {
        Word::Fun | Word::Question if v.is_none() => c.miss(&format!("`=` and what the `{}` answers", w.text()), "`prim` for a function given from outside"),
        Word::Fun | Word::Question if t.is_none() => c.fault(n.span, format!("`{n}` has no type"), format!("`{} {n}(..): T = ..`", w.text())),
        Word::Event | Word::Output if v.is_some() => c.fault(n.span, format!("`{n}` is declared with a value"), "its values come with it: `n(x: S)`"),
        Word::Table if t.is_none() => c.miss("`:` and the type", ""),
        _ => Ok(LineKind::Declare(w, n, p, t, v)),
    }
}

/// `ask n(x: S): y: T when p else event(x)`: what the outside is asked, its answer `y`, what this promises, and what is told
/// when it fails.
pub fn ask(c: &mut Cursor) -> Got<LineKind> {
    let (name, params) = (word(c)?, params(c)?);
    let (mut answer, mut ty) = (None, None);
    if c.eat(":") {
        if c.is_at(c.at + 1, ":") {
            answer = Some(word(c)?);
            c.want(":", "after the name of the answer")?;
        }
        ty = Some(a_type(c)?);
    }
    let when = if c.eat_word("when") { Some(a_term(c)?) } else { None };
    Ok(LineKind::Ask { name, params, answer, ty, when, fails: if c.eat_word("else") { Some(postfix(c, WIRING)?) } else { None } })
}
