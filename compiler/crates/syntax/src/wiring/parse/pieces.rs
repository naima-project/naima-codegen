//! What many lines are made of: names, paths of files, parameters, conditions on the build.
use super::{postfix, term, ty, WIRING};
use crate::wiring::tree::*;
use text::cursor::{Cursor, Got, Name};
use text::lex::Tok;
use text::source::Message;

pub fn word(c: &mut Cursor) -> Got<Name> {
    if c.tok() != Tok::Name {
        return c.miss("a name", "");
    }
    Ok(Name { span: c.span(), text: c.take() })
}

/// The line is over.
pub fn over(c: &Cursor) -> bool {
    matches!(c.tok(), Tok::Line | Tok::End)
}

pub fn end(c: &Cursor, what: &str) -> Got<()> {
    if over(c) {
        return Ok(());
    }
    c.miss(&format!("the end of {what}"), "a line that begins with a blank continues the one before; one that does not begins something new")
}

/// To the end of the line, without judging it.
pub fn skip(c: &mut Cursor) {
    while !matches!(c.tok(), Tok::Line | Tok::End) {
        c.step();
        if c.tok() != Tok::Line {
            c.notes();
        }
    }
}

/// `a | b`: one at least.
pub fn bars<T>(c: &mut Cursor, one: fn(&mut Cursor) -> Got<T>) -> Got<Vec<T>> {
    let mut v = vec![one(c)?];
    while c.eat("|") {
        v.push(one(c)?);
    }
    Ok(v)
}

/// What follows this sign, when it is there.
pub fn only<T>(c: &mut Cursor, sign: &str, one: fn(&mut Cursor) -> Got<T>) -> Got<Option<T>> {
    Ok(if c.eat(sign) { Some(one(c)?) } else { None })
}

pub fn a_type(c: &mut Cursor) -> Got<Ty> {
    ty(c, WIRING)
}

pub fn a_term(c: &mut Cursor) -> Got<Term> {
    term(c, WIRING)
}

pub fn param(c: &mut Cursor) -> Got<Param> {
    let own = c.tok_at(c.at + 1) == Tok::Name && c.eat_word("own");
    let mut mutable = eat_mut(c);
    let name = word(c)?;
    let t = if c.eat(":") {
        // `x: mut T` is `mut x: T`.
        mutable |= eat_mut(c);
        Some(a_type(c)?)
    } else {
        None
    };
    if let Some(v) = only(c, "=", a_term)? {
        let what = format!("nothing is left out where something is named, and `{name}` has a value for when it is");
        return Err(Box::new(Message::refused(v.span, what, "the name without it: whoever names the whole gives each value")));
    }
    Ok(Param { mutable, own, name, ty: t, value: None })
}

/// `mut` before a name; alone it is itself a name.
pub fn eat_mut(c: &mut Cursor) -> bool {
    c.tok_at(c.at + 1) == Tok::Name && c.eat_word("mut")
}

/// `(x: T, ..)` or `[k: K, ..]`, or nothing.
pub fn params(c: &mut Cursor) -> Got<Params> {
    let square = c.is("[");
    if !c.eat("[") && !c.eat("(") {
        return Ok(Params::default());
    }
    let all = c.list(if square { "]" } else { ")" }, false, param)?;
    Ok(Params { square, all })
}

/// `feature = "x"`, `not(..)`, `any(.., ..)`: a condition on the build.
pub fn condition(c: &mut Cursor) -> Got<Term> {
    let start = c.span();
    let n = word(c)?;
    let name = Term { span: n.span, kind: TermKind::Name(n.text) };
    let kind = if c.eat("(") {
        TermKind::Call(Box::new(name), c.list(")", true, condition)?)
    } else if c.eat("=") {
        TermKind::Chain(Box::new(name), vec![("=", postfix(c, WIRING)?)])
    } else {
        return Ok(name);
    };
    Ok(Term { span: c.since(start), kind })
}

/// `../web/wiring.txt`: what stands together, with no blank.
pub fn file_path(c: &mut Cursor) -> Got<Path> {
    if over(c) {
        return c.miss("a path", "");
    }
    let start = c.span();
    c.step();
    while c.touches(c.at) && !c.is(",") && !over(c) {
        c.step();
    }
    let span = c.since(start);
    Ok(Name { span, text: c.source.at(span).into() })
}

pub fn use_tree(c: &mut Cursor) -> Got<Use> {
    let mut path = vec![];
    loop {
        if c.eat("*") {
            return Ok(Use { path, end: UseEnd::All });
        }
        if c.eat("{") {
            return Ok(Use { path, end: UseEnd::Some(c.list("}", true, use_tree)?) });
        }
        path.push(word(c)?);
        if !c.eat("::") {
            break;
        }
    }
    let end = if c.eat_word("as") { UseEnd::As(word(c)?) } else { UseEnd::Here };
    Ok(Use { path, end })
}
