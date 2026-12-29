//! The names of a model, alone or with their sorts, and the words that can name nothing.

use crate::model::tree::*;
use text::cursor::{Cursor, Got, Name};
use super::{sort, SECTIONS};
use text::lex::Tok;

/// Words that name nothing, anywhere: the tools refuse them even where only a name can stand.
const RESERVED: &[&str] = &[
    "act", "allow", "block", "comm", "cons", "delay", "delta", "dist", "div", "end", "eqn", "exists", "false", "forall", "glob", "hide", "in",
    "init", "inf", "lambda", "map", "mod", "mu", "nu", "pbes", "pres", "proc", "rename", "sort", "struct", "sum", "sup", "tau", "true", "val",
    "var", "whr", "yaled", "Bool", "Pos", "Nat", "Int", "Real", "List", "Set", "Bag", "FSet", "FBag", "eqninf", "condeq", "condsm", "form",
];

pub fn name(c: &mut Cursor) -> Got<Name> {
    if c.tok() != Tok::Name {
        return c.miss("a name", "");
    }
    let (span, text) = (c.span(), c.text());
    if RESERVED.contains(&text) {
        let mut write = format!("another name, as `{text}_`");
        if SECTIONS.contains(&text) {
            write += &format!("; or, if `{text}` begins a section, end the declaration before it");
        }
        return c.fault(span, format!("`{text}` is a word of mCRL2 and can name nothing"), write);
    }
    c.step();
    Ok(Name { span, text: text.into() })
}

pub fn names(c: &mut Cursor) -> Got<Vec<Name>> {
    let mut n = vec![name(c)?];
    while c.eat(",") {
        n.push(name(c)?);
    }
    Ok(n)
}

pub fn typed(c: &mut Cursor) -> Got<Vars> {
    let names = names(c)?;
    c.want(":", "and the sort")?;
    Ok(Vars { names, sort: sort(c)? })
}

pub fn vars(c: &mut Cursor) -> Got<Vec<Vars>> {
    let mut v = vec![typed(c)?];
    while c.eat(",") {
        v.push(typed(c)?);
    }
    Ok(v)
}

/// The missing `;` is at the end of what was read, often lines above.
pub fn semicolon(c: &mut Cursor, of: &str) -> Got<()> {
    if c.eat(";") {
        return Ok(());
    }
    let (line, _) = c.source.place(c.span_at(c.at.saturating_sub(1)).start);
    c.miss(&format!("`;` after {of}"), &format!("`;` at the end of line {line}, if it ends there"))
}
