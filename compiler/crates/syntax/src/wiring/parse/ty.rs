//! The types of a wiring, and of a store.
use super::pieces::word;
use super::term::{term, Where, WIRING};
use crate::wiring::tree::*;
use text::cursor::{Cursor, Got};
use text::lex::Tok;

pub fn ty(c: &mut Cursor, w: Where) -> Got<Ty> {
    c.deeper(|c| {
        let start = c.span();
        let mut v = vec![one(c, w)?];
        let sign = if w.store && c.is("|") { "|" } else { "#" };
        while c.eat(sign) {
            v.push(one(c, w)?);
        }
        let kind = if sign == "|" {
            TyKind::Either(v)
        } else if c.eat("->") {
            TyKind::Arrow(v, Box::new(ty(c, w)?))
        } else if v.len() > 1 {
            return c.miss("`->`", "a product of types is only before `->`; for a pair, `(A, B)`");
        } else {
            return Ok(v.remove(0));
        };
        Ok(Ty { span: c.since(start), kind })
    })
}

fn one(c: &mut Cursor, w: Where) -> Got<Ty> {
    let start = c.span();
    let before_a_name = c.tok_at(c.at + 1) == Tok::Name;
    let kind = match c.tok() {
        Tok::Life => TyKind::Life(c.take()),
        Tok::Sign("&") => {
            c.step();
            let life = if c.tok() == Tok::Life { Some(c.take()) } else { None };
            let mutable = c.eat_word("mut");
            TyKind::Ref(life, mutable, Box::new(c.deeper(|c| one(c, w))?))
        }
        Tok::Sign("(") => {
            c.step();
            let mut v = c.list(")", false, |c| ty(c, w))?;
            if v.len() == 1 {
                return Ok(v.remove(0));
            }
            TyKind::Tuple(v)
        }
        Tok::Sign("[") => slice(c, w)?,
        Tok::Sign("{") if w.store => record(c, w)?,
        Tok::Name if before_a_name && c.eat_word("dyn") => TyKind::Bounds("dyn", bounds(c, w)?),
        Tok::Name if before_a_name && c.eat_word("impl") => TyKind::Bounds("impl", bounds(c, w)?),
        Tok::Name if before_a_name && w.store && c.eat_word("readonly") => TyKind::Bounds("readonly", vec![one(c, w)?]),
        Tok::Name | Tok::Sign("..") => return path(c, false, w),
        _ => return c.miss("a type", ""),
    };
    Ok(Ty { span: c.since(start), kind })
}

/// `[T]`, `[T; 16]`
fn slice(c: &mut Cursor, w: Where) -> Got<TyKind> {
    c.step();
    let t = Box::new(ty(c, w)?);
    if c.eat(";") {
        let n = term(c, WIRING)?;
        c.want("]", "after the length")?;
        return Ok(TyKind::Array(t, Box::new(n)));
    }
    c.want("]", "after the type of the elements")?;
    Ok(TyKind::Slice(t))
}

/// `{ readonly a: T; b: U }`
fn record(c: &mut Cursor, w: Where) -> Got<TyKind> {
    c.step();
    let mut v = vec![];
    while !c.eat("}") {
        let read = !c.is_at(c.at + 1, ":") && c.eat_word("readonly");
        let n = word(c)?;
        c.want(":", "after the field")?;
        v.push((read, n, ty(c, w)?));
        if !c.eat(";") && !c.eat(",") && !c.is("}") {
            return c.miss("`;` or `}`", "");
        }
    }
    Ok(TyKind::Record(v))
}

/// `A + B`, and `Fn(X) -> Y` among them.
fn bounds(c: &mut Cursor, w: Where) -> Got<Vec<Ty>> {
    let mut v = vec![];
    loop {
        let start = c.span();
        let t = one(c, w)?;
        v.push(if c.eat("->") {
            let to = one(c, w)?;
            Ty { span: c.since(start), kind: TyKind::Arrow(vec![t], Box::new(to)) }
        } else {
            t
        });
        if !c.eat("+") {
            return Ok(v);
        }
    }
}

/// What stands between `<` and `>`.
pub fn sharp(c: &mut Cursor, w: Where) -> Got<Vec<Ty>> {
    c.want("<", "")?;
    c.list(">", true, |c| {
        let start = c.span();
        if c.tok() == Tok::Name && c.is_at(c.at + 1, ":") {
            let n = word(c)?.text;
            c.step();
            let b = bounds(c, w)?;
            let b = Ty { span: c.since(start), kind: TyKind::Bounds("", b) };
            return Ok(Ty { span: c.since(start), kind: TyKind::Bounded(n, Box::new(b)) });
        }
        if c.tok() == Tok::Name && c.is_at(c.at + 1, "=") {
            let n = word(c)?.text;
            c.step();
            let t = ty(c, w)?;
            return Ok(Ty { span: c.since(start), kind: TyKind::Equal(n, Box::new(t)) });
        }
        ty(c, w)
    })
}

/// A path; in a term what a step is given stands after `::`, and `(` begins a call.
pub fn path(c: &mut Cursor, in_term: bool, w: Where) -> Got<Ty> {
    let start = c.span();
    let mut v: Vec<Step> = vec![];
    let mut by = "";
    loop {
        let folder = if v.is_empty() && !in_term { c.eat_folder() } else { None };
        let n = folder.map_or_else(|| word(c), Ok)?;
        let mut args = Args::None;
        if !in_term && c.is("<") {
            args = Args::Sharp(sharp(c, w)?);
        } else if in_term && c.is("::") && c.is_at(c.at + 1, "<") {
            c.step();
            args = Args::Sharp(sharp(c, w)?);
        } else if !in_term && c.is("(") {
            c.step();
            args = Args::Round(c.list(")", false, |c| ty(c, w))?);
        }
        v.push(Step { by, name: n.text, args });
        by = match c.tok() {
            Tok::Sign("::") if c.tok_at(c.at + 1) == Tok::Name => "::",
            Tok::Sign(".") if !in_term && c.tok_at(c.at + 1) == Tok::Name => ".",
            _ => break,
        };
        c.step();
    }
    let mut t = Ty { span: c.since(start), kind: TyKind::Path(v) };
    while w.store && !in_term && c.is("[") && c.is_at(c.at + 1, "]") {
        c.step();
        c.step();
        t = Ty { span: c.since(start), kind: TyKind::Many(Box::new(t)) };
    }
    Ok(t)
}
