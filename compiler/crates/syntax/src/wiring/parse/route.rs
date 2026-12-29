//! The lines of machines and routes, and what is done when a word is heard.
use super::pieces::{a_term, params};
use super::term::{mods, pattern};
use super::{file_path, over, postfix, term, word, WIRING};
use crate::wiring::tree::*;
use text::cursor::{Cursor, Got, Name};
use text::lex::Tok;

pub fn machine_or_route(c: &mut Cursor) -> Got<LineKind> {
    if machine_here(c) { machine(c) } else { route(c) }
}

/// A machine: `name = ..` or `name[..] = ..`, with no arrow in the line.
fn machine_here(c: &Cursor) -> bool {
    let after = if c.is_at(c.at + 1, "[") { c.after(c.at + 1).unwrap_or(c.at + 1) } else { c.at + 1 };
    let mut i = after;
    while !matches!(c.tok_at(i), Tok::Line | Tok::End) && !c.is_at(i, "->") {
        i = c.after(i).unwrap_or(i + 1);
    }
    c.is_at(after, "=") && !c.is_at(i, "->")
}

fn machine(c: &mut Cursor) -> Got<LineKind> {
    let name = word(c)?;
    let keys = params(c)?.all;
    c.want("=", "and the process of the machine")?;
    let start = c.at;
    let whole = file_path(c)?;
    if c.is_word("given") {
        return c.refuse("a machine is no longer `given` its beginning", "the event that brings it: `begins(k, a) -> m[k] = new(a)`");
    }
    Ok(match process(c, start) {
        Some(process) => {
            let folder = whole.text[..whole.text.len() - process.text.len() - 1].into();
            LineKind::Machine { name, keys, folder: Name { span: whole.span, text: folder }, process }
        }
        None => LineKind::Part { far: false, name, keys, folder: whole },
    })
}

/// `far desk = ../desk`: after its first word it is written as a wiring inside.
pub fn far(c: &mut Cursor) -> Got<LineKind> {
    let start = c.span();
    match machine(c)? {
        LineKind::Part { name, keys, folder, .. } => Ok(LineKind::Part { far: true, name, keys, folder }),
        _ => c.fault(c.since(start), "only a wiring can be `far`, and this is a machine", "`far name = folder`, where the folder holds a `wiring.txt`"),
    }
}

/// `through desk = ../lamp`: the folder is that of the root of the other program.
pub fn through(c: &mut Cursor) -> Got<LineKind> {
    let name = word(c)?;
    c.want("=", "and the folder of the other program, which has it `far`")?;
    Ok(LineKind::Through { name, folder: file_path(c)? })
}

/// `folder.Process`: the last `.Name` is the process. Without one it is the folder of a wiring.
fn process(c: &Cursor, start: usize) -> Option<Name> {
    let last = c.at - 1;
    let is = last >= start + 2 && c.tok_at(last) == Tok::Name && c.is_at(last - 1, ".");
    is.then(|| Name { span: c.span_at(last), text: c.text_at(last).into() })
}

fn route(c: &mut Cursor) -> Got<LineKind> {
    let mut left = vec![];
    loop {
        let word = postfix(c, WIRING)?;
        let answer = if c.eat("=") { Some(pattern(c)?) } else { None };
        left.push(Left { word, answer });
        if !c.eat(",") {
            break;
        }
    }
    c.want("->", "and who hears it")?;
    Ok(LineKind::Route { left, targets: targets(c)? })
}

/// Separated by `;`: one after the last means nothing.
fn targets(c: &mut Cursor) -> Got<Vec<Target>> {
    let mut v = vec![];
    while !over(c) {
        v.push(target(c)?);
        if !c.eat(";") {
            break;
        }
    }
    Ok(v)
}

fn target(c: &mut Cursor) -> Got<Target> {
    let start = c.span();
    let kind = if c.is_word("out") && !c.is_at(c.at + 1, "(") && !c.is_at(c.at + 1, "=") {
        let some = said(c);
        c.step();
        TargetKind::Out(if some { Some(postfix(c, WIRING)?) } else { None })
    } else if said(c) && c.eat_word("then") {
        TargetKind::Then(postfix(c, WIRING)?)
    } else if said(c) && c.is_word("wake") {
        return c.refuse("`wake` is no longer written", "a word told to the machine; or an `ask` whose answer comes when it is time");
    } else {
        let t = postfix(c, WIRING)?;
        match c.tok() {
            Tok::Sign(s @ ("=" | "+=" | "-=")) => set(c, t, s)?,
            _ => TargetKind::Tell(t),
        }
    };
    let mods = mods(c, WIRING)?;
    Ok(Target { span: c.since(start), inward: 0, kind, mods })
}

/// After this word comes what it speaks of.
fn said(c: &Cursor) -> bool {
    c.tok_at(c.at + 1) == Tok::Name && !matches!(c.text_at(c.at + 1), "for" | "when" | "if")
}

/// `t = v`, `t += v`, `t = none`, `t = new(..)`
fn set(c: &mut Cursor, t: Term, sign: &'static str) -> Got<TargetKind> {
    c.step();
    let alone = match c.tok_at(c.at + 1) {
        Tok::Line | Tok::End | Tok::Sign(";" | "|") => true,
        Tok::Name => matches!(c.text_at(c.at + 1), "for" | "when" | "if"),
        _ => false,
    };
    if sign == "=" && alone && c.eat_word("none") {
        return Ok(TargetKind::Gone(t));
    }
    if sign == "=" && (alone || c.is_at(c.at + 1, "(")) && c.eat_word("new") {
        return Ok(TargetKind::New(t, if c.eat("(") { Some(c.list(")", false, a_term)?) } else { None }));
    }
    Ok(TargetKind::Set(t, sign, term(c, WIRING)?))
}
