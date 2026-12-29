//! The terms of a model.

use crate::model::tree::*;
use text::cursor::{Cursor, Got, Name};
use super::{name, sort, vars};
use text::lex::Tok;
use text::source::Message;

pub fn expr(c: &mut Cursor) -> Got<Expr> {
    c.deeper(|c| climb(c, 0, 0))
}

/// What the signs of level `min` and tighter hold together. A quantifier found inside reaches as far as signs of level
/// `reach` go, those of the sign before it: in mCRL2 `!exists x: S . p(x) && q` is `(!exists x: S . p(x)) && q`.
fn climb(c: &mut Cursor, min: u8, reach: u8) -> Got<Expr> {
    let (start, from) = (c.span(), c.at);
    let mut left = operand(c, reach)?;
    loop {
        let kind = if min == 0 && c.is_word("whr") {
            let whole = !matches!(left.kind, ExprKind::Chain(..) | ExprKind::Prefix(..) | ExprKind::Bind(..)) || c.after(from) == Some(c.at);
            ExprKind::Where(Box::new(left), definitions(c, whole)?)
        } else if let Some(level) = level(c).filter(|l| *l >= min) {
            ExprKind::Chain(Box::new(left), chain(c, level)?)
        } else {
            return Ok(left);
        };
        left = Expr { span: c.since(start), kind };
    }
}

/// `whr x = e, .. end`; `whole`: what stands before it cannot be taken apart.
fn definitions(c: &mut Cursor, whole: bool) -> Got<Vec<(Name, Expr)>> {
    let mut v = vec![];
    loop {
        c.step();
        let n = name(c)?;
        c.want("=", "after the name")?;
        v.push((n, expr(c)?));
        if !c.is(",") {
            break;
        }
    }
    c.want_word("end", "after what `whr` says")?;
    if !whole && (level(c).is_some() || c.is_word("whr")) {
        let what = format!("`whr .. end` between two signs: how much of what is before it belongs to it depends, in mCRL2, on the `{}` after it", c.text());
        return Err(Box::new(Message::refused(c.span(), what, "brackets around the term with its `whr .. end`")));
    }
    Ok(v)
}

/// The signs of one level, in the order written, each with the operand after it.
fn chain(c: &mut Cursor, of: u8) -> Got<Vec<(&'static str, Expr)>> {
    let right = ops::right(of);
    let mut v = vec![];
    while level(c) == Some(of) {
        let sign = match c.tok() {
            Tok::Sign(s) => s,
            _ => ["in", "div", "mod"].into_iter().find(|w| c.is_word(w)).unwrap_or("in"),
        };
        c.step();
        v.push((sign, climb(c, of + 1, if right { of } else { of + 1 })?));
        if !right && level(c) == Some(of) {
            two_readings(c, of)?;
        }
    }
    Ok(v)
}

/// `p == exists x: S . q == r`: mCRL2 finds two readings and refuses the file.
pub fn two_readings(c: &Cursor, level: u8) -> Got<()> {
    if c.open.0 == c.at && level >= c.open.1 {
        return c.miss("a bracket", "the text reads in two ways, and mCRL2 refuses it: put brackets around the quantifier, `sum` or condition before this sign, to where it ends");
    }
    Ok(())
}

fn level(c: &Cursor) -> Option<u8> {
    match c.tok() {
        Tok::Sign(s) => ops::data(s),
        Tok::Name => ops::data(c.text()),
        _ => None,
    }
}

fn operand(c: &mut Cursor, reach: u8) -> Got<Expr> {
    if let Tok::Sign(s @ ("!" | "-" | "#")) = c.tok() {
        return prefixed(c, s);
    }
    if let Some((b, _)) = Binder::ALL.into_iter().find(|b| c.is_word(b.1)) {
        return bound(c, b, reach);
    }
    let start = c.span();
    let mut e = atom(c)?;
    loop {
        let kind = if c.eat("(") {
            ExprKind::Apply(Box::new(e), c.list(")", true, expr)?)
        } else if c.eat("[") {
            let (k, v) = change(c)?;
            ExprKind::Update(Box::new(e), Box::new(k), Box::new(v))
        } else {
            return Ok(e);
        };
        e = Expr { span: c.since(start), kind };
    }
}

fn prefixed(c: &mut Cursor, sign: &'static str) -> Got<Expr> {
    let start = c.span();
    c.step();
    let e = c.deeper(|c| climb(c, ops::PREFIX + 1, ops::PREFIX + 1))?;
    if level(c) == Some(ops::PREFIX) {
        two_readings(c, ops::PREFIX)?;
    }
    Ok(Expr { span: c.since(start), kind: ExprKind::Prefix(sign, Box::new(e)) })
}

fn bound(c: &mut Cursor, b: Binder, reach: u8) -> Got<Expr> {
    let start = c.span();
    c.step();
    let v = vars(c)?;
    c.want(".", "after the variables")?;
    let level = reach.max(ops::BINDER);
    let e = c.deeper(|c| climb(c, level, level))?;
    c.open = (c.at, ops::BINDER);
    Ok(Expr { span: c.since(start), kind: ExprKind::Bind(b, v, Box::new(e)) })
}

/// `k -> v]`
fn change(c: &mut Cursor) -> Got<(Expr, Expr)> {
    let k = expr(c)?;
    c.want("->", "in `f[k -> v]`")?;
    let v = expr(c)?;
    if c.is(",") {
        return c.miss("`]`", "one change in each pair of brackets: `f[a -> x][b -> y]`");
    }
    c.want("]", "after the new value")?;
    Ok((k, v))
}

/// A name, a number, or something in brackets.
fn atom(c: &mut Cursor) -> Got<Expr> {
    let start = c.span();
    let kind = match c.tok() {
        Tok::Name if matches!(c.text(), "true" | "false") => {
            let t = c.text().to_string();
            c.step();
            ExprKind::Name(t)
        }
        Tok::Name => ExprKind::Name(name(c)?.text),
        Tok::Number => {
            let t = c.text().to_string();
            c.step();
            if c.tok() == Tok::Number && c.touches(c.at) {
                return c.fault(start.to(c.span()), "a number does not begin with 0", "take the zeros away");
            }
            ExprKind::Number(t)
        }
        Tok::Sign("(") => {
            c.step();
            let e = expr(c)?;
            c.want(")", "after what is in brackets")?;
            return Ok(e);
        }
        Tok::Sign("[") => {
            c.step();
            ExprKind::List(c.list("]", false, expr)?)
        }
        Tok::Sign("{") => braces(c)?,
        _ => return c.miss("a term", ""),
    };
    Ok(Expr { span: c.since(start), kind })
}

fn braces(c: &mut Cursor) -> Got<ExprKind> {
    let open = c.at;
    c.step();
    if c.is(":") && c.is_at(c.at + 1, "}") {
        c.step();
        c.step();
        return Ok(ExprKind::Bag(vec![]));
    }
    if c.eat("}") {
        return Ok(ExprKind::Set(vec![]));
    }
    if c.is_at(open + 2, ":") && condition_follows(c, open) {
        return comprehension(c);
    }
    let first = expr(c)?;
    if c.eat(":") {
        return bag(c, first);
    }
    let mut v = vec![first];
    if c.eat(",") {
        v.extend(c.list("}", true, expr)?);
    } else if !c.eat("}") {
        return c.miss("`,` or `}`", "");
    }
    Ok(ExprKind::Set(v))
}

/// `{x: S | e}` has a `|` of its own; a bag `{x: 1, y: 2}` has none.
fn condition_follows(c: &Cursor, open: usize) -> bool {
    let (mut i, end) = (open + 3, c.after(open).unwrap_or(usize::MAX));
    while i < end && c.tok_at(i) != Tok::End && !c.is_at(i, "|") && !c.is_at(i, ",") {
        i = c.after(i).unwrap_or(i + 1);
    }
    c.is_at(i, "|")
}

fn comprehension(c: &mut Cursor) -> Got<ExprKind> {
    let n = name(c)?;
    c.step();
    let s = sort(c)?;
    c.want("|", "after the sort")?;
    let e = expr(c)?;
    c.want("}", "after the condition")?;
    Ok(ExprKind::Such(n, s, Box::new(e)))
}

/// The rest of a bag, after its first element and `:`.
fn bag(c: &mut Cursor, first: Expr) -> Got<ExprKind> {
    let mut v = vec![(first, expr(c)?)];
    if c.eat(",") {
        v.extend(c.list("}", true, |c| {
            let e = expr(c)?;
            c.want(":", "and how many times")?;
            Ok((e, expr(c)?))
        })?);
    } else {
        c.want("}", "after the elements")?;
    }
    Ok(ExprKind::Bag(v))
}

/// The data that may stand before `->` or after `@`: a name, a number, a call of one, `!`, `-` or `#` before it, or brackets.
pub fn unit(c: &mut Cursor) -> Got<Expr> {
    let start = c.span();
    if let Tok::Sign(s @ ("!" | "-" | "#")) = c.tok() {
        c.step();
        let e = c.deeper(unit)?;
        return Ok(Expr { span: c.since(start), kind: ExprKind::Prefix(s, Box::new(e)) });
    }
    if c.is("[") || c.is("{") {
        return c.miss("a condition or a time", "put it in brackets");
    }
    let mut e = atom(c)?;
    while c.eat("(") {
        let a = c.list(")", true, expr)?;
        e = Expr { span: c.since(start), kind: ExprKind::Apply(Box::new(e), a) };
    }
    Ok(e)
}
