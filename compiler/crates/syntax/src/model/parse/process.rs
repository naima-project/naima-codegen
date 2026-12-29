//! The processes of a model.

use crate::model::tree::*;
use text::cursor::{Cursor, Got, Name};
use super::data::{two_readings, unit};
use super::{expr, name, vars};
use text::lex::Tok;

pub fn process(c: &mut Cursor) -> Got<Proc> {
    c.deeper(|c| {
        let notes = c.notes();
        let mut p = climb(c, 0, 0)?;
        match &mut p.kind {
            // Before a choice in full, a note is of its first alternative.
            ProcKind::Chain("+", v) => v[0].notes.splice(0..0, notes),
            _ => p.notes.splice(0..0, notes),
        };
        Ok(p)
    })
}

fn level(c: &Cursor) -> Option<u8> {
    match c.tok() {
        Tok::Sign("@") => Some(ops::AT),
        Tok::Sign(s) => ops::process(s),
        _ => None,
    }
}

fn climb(c: &mut Cursor, min: u8, reach: u8) -> Got<Proc> {
    let start = c.span();
    let mut left = operand(c, reach)?;
    while let Some(level) = level(c).filter(|l| *l >= min) {
        let kind = match c.tok() {
            Tok::Sign("@") => ProcKind::At(Box::new(left), time(c)?),
            Tok::Sign(sign) => {
                if matches!(left.kind, ProcKind::At(..)) && !ops::process_right(level) {
                    two_readings(c, level)?;
                }
                ProcKind::Chain(sign, chain(c, left, sign, level)?)
            }
            _ => break,
        };
        left = Proc { span: c.since(start), notes: vec![], kind };
    }
    Ok(left)
}

/// `@ t`: what was open before it stays open after it.
fn time(c: &mut Cursor) -> Got<Expr> {
    let (at, open) = (c.at, c.open);
    c.step();
    let t = unit(c)?;
    if open.0 == at {
        c.open = (c.at, open.1);
    }
    Ok(t)
}

/// `left`, and all that the same sign joins to it.
fn chain(c: &mut Cursor, left: Proc, sign: &'static str, level: u8) -> Got<Vec<Proc>> {
    let right = ops::process_right(level);
    let mut all = vec![left];
    while c.is(sign) {
        let mut notes = c.notes();
        c.step();
        if sign == "+" {
            notes.extend(c.notes());
        }
        let mut p = climb(c, level + 1, if right { level } else { level + 1 })?;
        p.notes.splice(0..0, notes);
        all.push(p);
        if !right && c.is(sign) {
            two_readings(c, level)?;
        }
    }
    Ok(all)
}

/// Whether a condition stands here: a unit of data and then `->`. Only brackets are jumped, so nothing is read twice.
fn condition_here(c: &Cursor) -> bool {
    let mut i = c.at;
    while matches!(c.tok_at(i), Tok::Sign("!" | "-" | "#")) {
        i += 1;
    }
    match c.tok_at(i) {
        Tok::Name | Tok::Number => i += 1,
        Tok::Sign("(") => match c.after(i) {
            Some(n) => i = n,
            None => return false,
        },
        _ => return false,
    }
    while c.is_at(i, "(") {
        match c.after(i) {
            Some(n) => i = n,
            None => return false,
        }
    }
    c.is_at(i, "->")
}

fn operand(c: &mut Cursor, reach: u8) -> Got<Proc> {
    let start = c.span();
    let kind = if condition_here(c) {
        condition(c, reach)?
    } else if c.is("(") {
        return in_brackets(c);
    } else if c.tok() != Tok::Name {
        return c.miss("a process", if c.is("!") || c.is("#") || c.is("{") || c.is("[") { "a condition stands in brackets: `(..) -> p`" } else { "" });
    } else {
        match c.text() {
            "delta" => silent(c, ProcKind::Delta),
            "tau" => silent(c, ProcKind::Tau),
            "sum" | "dist" => sum(c, reach)?,
            word @ ("block" | "hide" | "allow" | "rename" | "comm") => over_actions(c, word)?,
            _ => named(c)?,
        }
    };
    Ok(Proc { span: c.since(start), notes: vec![], kind })
}

/// Its notes are said inside the brackets; outside, the node is the same.
fn in_brackets(c: &mut Cursor) -> Got<Proc> {
    let start = c.span();
    c.step();
    let mut p = process(c)?;
    if !c.eat(")") {
        return c.miss("`)`", "a condition stands before `->` and in brackets of its own: `(x == y) -> p`");
    }
    p.span = c.since(start);
    Ok(p)
}

fn condition(c: &mut Cursor, reach: u8) -> Got<ProcKind> {
    let e = unit(c)?;
    let level = reach.max(ops::COND);
    // Up to its `<>` a branch is a whole process: `c -> a + b <> d`.
    let whole = if c.has_other(c.at) { 0 } else { level };
    c.step();
    let then = c.deeper(|c| climb(c, whole, whole))?;
    let other = if c.eat("<>") { Some(Box::new(c.deeper(|c| climb(c, level, level))?)) } else { None };
    c.open = (c.at, ops::COND);
    Ok(ProcKind::If(e, Box::new(then), other))
}

fn silent(c: &mut Cursor, kind: ProcKind) -> ProcKind {
    c.step();
    kind
}

fn sum(c: &mut Cursor, reach: u8) -> Got<ProcKind> {
    let dist = c.is_word("dist");
    c.step();
    let v = vars(c)?;
    let mut odds = None;
    if dist {
        c.want("[", "and the distribution")?;
        odds = Some(expr(c)?);
        c.want("]", "after the distribution")?;
    }
    c.want(".", "after the variables")?;
    let level = reach.max(ops::SUM);
    let p = Box::new(c.deeper(|c| climb(c, level, level))?);
    c.open = (c.at, ops::SUM);
    Ok(match odds {
        Some(e) => ProcKind::Dist(v, e, p),
        None => ProcKind::Sum(v, p),
    })
}

/// `block({a, b}, p)` and the others that say something of the actions of a process.
fn over_actions(c: &mut Cursor, word: &str) -> Got<ProcKind> {
    c.step();
    c.want("(", &format!("after `{word}`"))?;
    c.want("{", &format!("and the actions of `{word}`"))?;
    Ok(match word {
        "allow" => ProcKind::Allow(c.list("}", false, at_once)?, last(c, word)?),
        "rename" => ProcKind::Rename(c.list("}", false, new_name)?, last(c, word)?),
        "comm" => ProcKind::Comm(c.list("}", false, meeting)?, last(c, word)?),
        "block" => ProcKind::Block(c.list("}", false, name)?, last(c, word)?),
        _ => ProcKind::Hide(c.list("}", false, name)?, last(c, word)?),
    })
}

/// `, p)`
fn last(c: &mut Cursor, word: &str) -> Got<Box<Proc>> {
    c.want(",", "and the process")?;
    let p = process(c)?;
    c.want(")", &format!("after the process of `{word}`"))?;
    Ok(Box::new(p))
}

/// `a -> b`
fn new_name(c: &mut Cursor) -> Got<(Name, Name)> {
    let a = name(c)?;
    c.want("->", "and the new name")?;
    Ok((a, name(c)?))
}

/// `a | b -> c`
fn meeting(c: &mut Cursor) -> Got<(Vec<Name>, Name)> {
    let start = c.span();
    let a = at_once(c)?;
    if a.len() < 2 {
        return c.fault(c.since(start), "a communication of one action", "two or more: `a | b -> c`; for one, `rename`");
    }
    c.want("->", "and the action it becomes")?;
    Ok((a, name(c)?))
}

/// `a | b`
fn at_once(c: &mut Cursor) -> Got<Vec<Name>> {
    let mut v = vec![name(c)?];
    while c.eat("|") {
        v.push(name(c)?);
    }
    Ok(v)
}

/// `a`, `a(1)`, `P(x = 1)`
fn named(c: &mut Cursor) -> Got<ProcKind> {
    let n = name(c)?;
    if c.eat("(") {
        if c.eat(")") {
            return Ok(ProcKind::Call(n, vec![]));
        }
        if c.tok() == Tok::Name && c.is_at(c.at + 1, "=") {
            return Ok(ProcKind::Call(n, c.list(")", true, parameter)?));
        }
        return Ok(ProcKind::Named(n, c.list(")", true, expr)?));
    }
    if let Tok::Sign(s @ ("==" | "!=" | "&&" | "<" | ">" | "<=" | ">=" | "=>")) = c.tok() {
        return c.miss(&format!("the rest of the process after `{}`", n.text), &format!("a condition with `{s}` stands in brackets: `(..) -> p`"));
    }
    Ok(ProcKind::Named(n, vec![]))
}

/// `x = e`
fn parameter(c: &mut Cursor) -> Got<(Name, Expr)> {
    let x = name(c)?;
    c.want("=", "after the parameter; either all are named or none")?;
    Ok((x, expr(c)?))
}
