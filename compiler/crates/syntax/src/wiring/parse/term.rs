//! The terms of a wiring; those of a store are the same, with its few forms added.
use super::pieces::word;
use super::ty::{path, ty};
use crate::wiring::tree::*;
use text::cursor::{Cursor, Got, Name};
use text::lex::Tok;

/// Words that say how a thing is handed on, before a term. `made(x)`, without a blank, is none: a model may have a `made`.
const HANDING: &[&str] = &["own", "mut", "move", "copy", "copied", "take", "made", "ask", "telling", "found", "inside", "each"];

/// Words that stand after a term, and so begin none.
const AFTER: &[&str] = &["in", "for", "when", "if", "else", "or", "but"];

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Where {
    /// `in` ends the term: the name of a `for` or of a `let`.
    pub before_in: bool,
    /// The term is of a store: `c ? a : b`, `(x) => t`, `f?(x)`.
    pub store: bool,
}
pub const WIRING: Where = Where { before_in: false, store: false };
pub const STORE: Where = Where { before_in: false, store: true };

pub fn term(c: &mut Cursor, w: Where) -> Got<Term> {
    c.deeper(|c| {
        let start = c.span();
        let t = climb(c, 0, w)?;
        let (condition, yes, no) = if w.store && c.eat("?") {
            let yes = term(c, w)?;
            c.want(":", "and the other value")?;
            (t, yes, term(c, w)?)
        } else if let Some((condition, no)) = if_else(c, w)? {
            (condition, t, no)
        } else {
            return Ok(t);
        };
        Ok(Term { span: c.since(start), kind: TermKind::If(Box::new(condition), Box::new(yes), Box::new(no)) })
    })
}

/// `if c else b`, after `a`; without `else`, the `if` is of the target.
fn if_else(c: &mut Cursor, w: Where) -> Got<Option<(Term, Term)>> {
    let at = c.at;
    if w.store || !c.eat_word("if") {
        return Ok(None);
    }
    let condition = term(c, w)?;
    if c.eat_word("else") {
        return Ok(Some((condition, term(c, w)?)));
    }
    c.at = at;
    Ok(None)
}

/// Signs of level `min` and tighter; they group from the left, in one chain for each level.
fn climb(c: &mut Cursor, min: u8, w: Where) -> Got<Term> {
    if min == TIGHTEST {
        return cast(c, w);
    }
    let start = c.span();
    let t = climb(c, min + 1, w)?;
    if min == COMPARED && !w.store && c.is_word("is") && c.tok_at(c.at + 1) == Tok::Name {
        c.step();
        let n = word(c)?;
        return Ok(Term { span: c.since(start), kind: TermKind::Is(Box::new(t), n) });
    }
    let mut rest = vec![];
    while let Some((_, sign)) = level(c, w).filter(|l| l.0 == min) {
        c.step();
        rest.push((sign, climb(c, min + 1, w)?));
    }
    Ok(if rest.is_empty() { t } else { Term { span: c.since(start), kind: TermKind::Chain(Box::new(t), rest) } })
}

const TIGHTEST: u8 = 8;
/// `==`, `in`, and `m is P`.
const COMPARED: u8 = 2;

/// How tightly the sign that stands here binds, and the sign.
fn level(c: &Cursor, w: Where) -> Option<(u8, &'static str)> {
    let s = match c.tok() {
        Tok::Sign(s) => s,
        Tok::Name if c.text() == "in" && !w.before_in => "in",
        _ => return None,
    };
    let level = match s {
        "||" => 0,
        "&&" => 1,
        "==" | "!=" | "<" | "<=" | ">" | ">=" | "in" => COMPARED,
        "|>" => 3,
        "<|" => 4,
        "<<" => 5,
        "+" | "++" | "-" => 6,
        "*" | "/" => 7,
        _ => return None,
    };
    Some((level, s))
}

fn cast(c: &mut Cursor, w: Where) -> Got<Term> {
    let start = c.span();
    let mut t = unary(c, w)?;
    if let Some((what, write)) = (!w.store).then(|| divides(c.text())).flatten() {
        return c.refuse(what, write);
    }
    while !w.store && c.eat_word("as") {
        t = Term { kind: TermKind::Cast(Box::new(t), sort_after_as(c)?), span: c.since(start) };
    }
    Ok(t)
}

/// `N`, `log.N`, `List(N)`: what follows it, as `<` or `/`, is a sign of the term around.
fn sort_after_as(c: &mut Cursor) -> Got<Ty> {
    let start = c.span();
    let mut v = vec![Step { by: "", name: word(c)?.text, args: Args::None }];
    while c.is(".") && c.tok_at(c.at + 1) == Tok::Name {
        c.step();
        v.push(Step { by: ".", name: word(c)?.text, args: Args::None });
    }
    if let ([s], true) = (&mut v[..], c.eat("(")) {
        s.args = Args::Round(c.list(")", false, |c| c.deeper(sort_after_as))?);
    }
    Ok(Ty { span: c.since(start), kind: TyKind::Path(v) })
}

/// The words of mCRL2 for a division: why each is refused in a wiring, and what is written instead.
pub fn divides(word: &str) -> Option<(&'static str, &'static str)> {
    match word {
        "div" => Some(("`div` is not a word of a wiring", "`a / b`: the whole part")),
        "mod" => Some(("`mod` is not a word of a wiring", "`Int2Nat(a - a / b * b)`: what is left")),
        _ => None,
    }
}

pub fn pattern(c: &mut Cursor) -> Got<Term> {
    unary(c, Where { before_in: true, ..WIRING })
}

/// A term begins at this token.
pub fn starts(c: &Cursor, i: usize) -> bool {
    match c.tok_at(i) {
        Tok::Name => !AFTER.contains(&c.text_at(i)) || c.word_at(i, "if") && c.is_at(i + 1, "("),
        Tok::Number | Tok::Text => true,
        Tok::Sign(s) => matches!(s, "(" | "[" | "{" | "&" | "#" | "|"),
        _ => false,
    }
}

fn unary(c: &mut Cursor, w: Where) -> Got<Term> {
    let start = c.span();
    let kind = match c.tok() {
        Tok::Sign(s @ ("!" | "#" | "*" | "-")) => {
            c.step();
            if s == "*" && (c.is("]") || c.is(",")) {
                return Ok(Term { span: start, kind: TermKind::Every });
            }
            TermKind::Prefix(s, prefixed(c, w)?)
        }
        Tok::Sign("&") => {
            c.step();
            let mutable = starts(c, c.at + 1) && c.eat_word("mut");
            TermKind::Prefix(if mutable { "&mut" } else { "&" }, prefixed(c, w)?)
        }
        Tok::Sign("|" | "||") => closure(c, w)?,
        Tok::Name => match handing(c, w) {
            Some(word) => {
                c.step();
                TermKind::Prefix(word, prefixed(c, w)?)
            }
            None if c.is_word("by") && c.is_at(c.at + 2, ":") => by(c, w)?,
            None if c.is_word("let") && starts(c, c.at + 1) => a_let(c, w)?,
            None => return postfix(c, w),
        },
        _ => return postfix(c, w),
    };
    Ok(Term { span: c.since(start), kind })
}

fn prefixed(c: &mut Cursor, w: Where) -> Got<Box<Term>> {
    Ok(Box::new(c.deeper(|c| unary(c, w))?))
}

fn handing(c: &Cursor, w: Where) -> Option<&'static str> {
    let word = HANDING.iter().find(|h| c.is_word(h))?;
    let a_call = c.is_at(c.at + 1, "(") && c.span_at(c.at + 1).start == c.span().end;
    let of_a_name = *word != "found" || c.tok_at(c.at + 1) == Tok::Name;
    (!w.store && starts(c, c.at + 1) && of_a_name && !a_call).then_some(word)
}

/// `|x, y: T| t`
fn closure(c: &mut Cursor, w: Where) -> Got<TermKind> {
    let mut parameters = vec![];
    if !c.eat("||") {
        c.step();
        parameters = c.list("|", false, |c| {
            let name = word(c)?;
            Ok(Param { mutable: false, own: false, name, ty: if c.eat(":") { Some(ty(c, w)?) } else { None }, value: None })
        })?;
    }
    Ok(TermKind::Closure(parameters, Box::new(term(c, w)?)))
}

/// `by x: t`
fn by(c: &mut Cursor, w: Where) -> Got<TermKind> {
    c.step();
    let n = word(c)?;
    c.step();
    Ok(TermKind::By(n, Box::new(term(c, w)?)))
}

/// `let p = a in b`
fn a_let(c: &mut Cursor, w: Where) -> Got<TermKind> {
    c.step();
    let p = pattern(c)?;
    c.want("=", "after the name of `let`")?;
    let a = climb(c, 0, Where { before_in: true, ..w })?;
    c.want_word("in", "after the value of `let`")?;
    Ok(TermKind::Let(Box::new(p), Box::new(a), Box::new(term(c, w)?)))
}

/// A term and what is done with it from the right: calls, fields, how a failure is taken.
pub fn postfix(c: &mut Cursor, w: Where) -> Got<Term> {
    let start = c.span();
    // Inside brackets, `in` is a sign again.
    let w = Where { before_in: false, ..w };
    let mut t = atom(c, w)?;
    loop {
        let made = matches!(t.kind, TermKind::Name(_) | TermKind::Path(_)) && !w.store;
        let old = Box::new(t);
        let kind = if c.eat("(") {
            TermKind::Call(old, c.list(")", false, |c| term(c, w))?)
        } else if c.eat("[") {
            TermKind::Index(old, c.list("]", true, |c| term(c, w))?)
        } else if c.is(".") || c.is("?.") {
            let maybe = c.is("?.");
            c.step();
            TermKind::Field(old, maybe, field(c)?)
        } else if made && c.eat("{") {
            TermKind::Make(old, c.list("}", false, |c| given(c, w))?)
        } else if let Some(how) = failing(c, w)? {
            TermKind::Answer(old, how)
        } else {
            return Ok(*old);
        };
        t = Term { span: c.since(start), kind };
    }
}

fn field(c: &mut Cursor) -> Got<Name> {
    match c.tok() {
        Tok::Number => Ok(Name { span: c.span(), text: c.take() }),
        _ => word(c),
    }
}

/// `f: t`
fn given(c: &mut Cursor, w: Where) -> Got<(Name, Term)> {
    let n = word(c)?;
    c.want(":", "after the field")?;
    Ok((n, term(c, w)?))
}

/// What is done when a call fails. In a store `f?(x)` calls what may not be there, and `c ? a : b` is a choice.
fn failing(c: &mut Cursor, w: Where) -> Got<Option<Failing>> {
    let call = c.touches(c.at) && c.touches(c.at + 1) && c.is_at(c.at + 1, "(");
    Ok(Some(if c.eat("!") {
        Failing::Never
    } else if (!w.store || call) && c.eat("?") {
        Failing::On
    } else if c.word_at(c.at + 1, "none") && c.eat_word("or") {
        c.step();
        Failing::None
    } else if !w.store && c.eat_word("but") {
        Failing::But(Box::new(pattern(c)?))
    } else {
        return Ok(None);
    }))
}

fn atom(c: &mut Cursor, w: Where) -> Got<Term> {
    let start = c.span();
    let kind = match c.tok() {
        Tok::Name if c.is_at(c.at + 1, "::") => TermKind::Path(path(c, true, w)?),
        Tok::Name if AFTER.contains(&c.text()) && !c.is_at(c.at + 1, "(") => return c.miss("a term", ""),
        Tok::Name => TermKind::Name(c.take()),
        Tok::Number => TermKind::Number(c.take()),
        Tok::Text if w.store => TermKind::Text(c.take()),
        Tok::Text => TermKind::Text(pieces(c)?),
        Tok::Sign("(") if w.store && c.after(c.at).is_some_and(|i| c.is_at(i, "=>")) => arrow(c, w)?,
        Tok::Sign("(") => return round(c, w),
        Tok::Sign("[") => gathered(c, w, "]")?,
        Tok::Sign("{") => gathered(c, w, "}")?,
        _ => return c.miss("a term", ""),
    };
    Ok(Term { span: c.since(start), kind })
}

/// `"one, " "two"`: pieces one after the other, on one line or on several, are one text, with nothing between them. Bytes are pieces of bytes.
fn pieces(c: &mut Cursor) -> Got<String> {
    let mut all: String = c.take();
    while c.tok() == Tok::Text {
        let bytes = |t: &str| t.starts_with('x');
        if bytes(&all) != bytes(c.text()) {
            return c.miss("a piece of the same kind as the one before it: a text, or bytes", "`\"..\"` after `\"..\"`, `x\"..\"` after `x\"..\"`");
        }
        let next: String = c.take();
        let (from, between) = if bytes(&next) { (2, " ") } else { (1, "") };
        all = format!("{}{between}{}", all.strip_suffix('"').unwrap_or(&all), &next[from..]);
    }
    Ok(all)
}

/// `(x, y) => t`, in a store.
fn arrow(c: &mut Cursor, w: Where) -> Got<TermKind> {
    c.step();
    let parameters = c.list(")", false, |c| Ok(Param { mutable: false, own: false, name: word(c)?, ty: None, value: None }))?;
    c.step();
    Ok(TermKind::Closure(parameters, Box::new(term(c, w)?)))
}

/// `(t)` is `t`; `()`, `(a, b)` are tuples.
fn round(c: &mut Cursor, w: Where) -> Got<Term> {
    let start = c.span();
    c.step();
    let mut v = vec![];
    if !c.eat(")") {
        let t = term(c, w)?;
        if c.eat(")") {
            return Ok(t);
        }
        if !c.eat(",") {
            return c.miss("`,` or `)`", "");
        }
        v = c.list(")", true, |c| term(c, w))?;
        v.insert(0, t);
    }
    Ok(Term { span: c.since(start), kind: TermKind::Tuple(v) })
}

/// `[a, b]`, `[t for p in s]`, `[0; 16]`, and the first two with braces.
fn gathered(c: &mut Cursor, w: Where, end: &str) -> Got<TermKind> {
    let list = end == "]";
    let of = |v| if list { TermKind::List(v) } else { TermKind::Set(v) };
    c.step();
    if c.eat(end) {
        return Ok(of(vec![]));
    }
    let t = term(c, w)?;
    if c.is_word("for") {
        let m = mods(c, w)?;
        c.want(end, "after what is gathered")?;
        return Ok(TermKind::All(list, Box::new(t), m));
    }
    if list && c.eat(";") {
        let n = term(c, w)?;
        c.want("]", "after how many")?;
        return Ok(TermKind::Repeat(Box::new(t), Box::new(n)));
    }
    let mut v = vec![t];
    if c.eat(",") {
        v.extend(c.list(end, true, |c| term(c, w))?);
    } else if !c.eat(end) {
        return c.miss(&format!("`,`, `for` or `{end}`"), "");
    }
    Ok(of(v))
}

/// `for p in s`, `when c`, as many as there are.
pub fn mods(c: &mut Cursor, w: Where) -> Got<Vec<Mod>> {
    let mut v = vec![];
    loop {
        if c.eat_word("for") {
            let p = pattern(c)?;
            c.want_word("in", "and where it is looked for")?;
            v.push(Mod::For(p, climb(c, 0, w)?));
        } else if c.is_word("when") || c.is_word("if") {
            c.step();
            v.push(Mod::When(climb(c, 0, w)?));
        } else {
            return Ok(v);
        }
    }
}
