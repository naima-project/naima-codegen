//! `store.txt`: a store of the page around a machine, or around several.
use super::{lines, names, Said};
use crate::show::{after, join, list};
use crate::wiring::parse::{file_path, over, postfix, term, ty, word, STORE};
use crate::wiring::tree::{Param, Term, TermKind, Ty};
use std::fmt::{self, Display, Formatter};
use text::cursor::{Cursor, Got, Name};
use text::lex::Tok;
use text::source::{Message, Source};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Store {
    /// `use a, type B from path`
    Use(Vec<(bool, Name)>, Name),
    Type(Name, Ty),
    Option(Vec<Name>),
    Record(Vec<Name>),
    /// `map f = .field`, `map f = term`
    MapField(Name, Name),
    Map(Name, Term),
    Store { name: Name, of: Vec<Name>, made: Vec<Param> },
    Fields(Vec<Name>),
    Start(Name, Term),
    View(Name, Option<Ty>, Term),
    Give(Name, Term),
    Begin(Term),
    Hear(Name, Vec<Param>, Term),
    Query(Name, Vec<Param>, Term),
    /// `said(params) -> do; ..`
    Said(Term, Vec<Deed>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Deed {
    /// `call then t else t lacking t hears t`, each once at most; `nothing` is a name like others.
    Call(Term, Vec<(&'static str, Term)>),
    Forget(Name),
}

pub fn read(source: &Source) -> (Vec<Said<Store>>, Vec<Message>) {
    lines(source, line)
}

fn line(c: &mut Cursor) -> Got<Store> {
    // `said -> ..`, `said(x) -> ..`: whatever its name.
    if !(c.tok_at(c.at + 1) == Tok::Name && c.tok() == Tok::Name) {
        return said(c);
    }
    let w = c.text();
    c.step();
    Ok(match w {
        "use" => used(c)?,
        "type" => {
            let n = word(c)?;
            c.want("=", "after the name of the sort")?;
            Store::Type(n, ty(c, STORE)?)
        }
        "option" => Store::Option(names(c)?),
        "record" => Store::Record(names(c)?),
        "fields" => Store::Fields(names(c)?),
        "map" => map(c)?,
        "store" => store(c)?,
        "start" => named(c, Store::Start)?,
        "give" => named(c, Store::Give)?,
        "view" => {
            let n = word(c)?;
            let t = if c.eat(":") { Some(ty(c, STORE)?) } else { None };
            c.want("=", "and what it shows")?;
            Store::View(n, t, term(c, STORE)?)
        }
        "begin" => Store::Begin(term(c, STORE)?),
        "hear" => function(c, Store::Hear)?,
        "query" => function(c, Store::Query)?,
        _ => {
            c.at -= 1;
            return c.miss("a line of a store", "one of: use, type, option, record, map, store, fields, start, view, give, begin, hear, query; or `said(..) -> ..`");
        }
    })
}

fn said(c: &mut Cursor) -> Got<Store> {
    let word = postfix(c, STORE)?;
    c.want("->", "and what is done when the machine says it")?;
    let mut v = vec![deed(c)?];
    while c.eat(";") {
        v.push(deed(c)?);
    }
    Ok(Store::Said(word, v))
}

fn deed(c: &mut Cursor) -> Got<Deed> {
    if c.is_word("forget") && c.tok_at(c.at + 1) == Tok::Name {
        c.step();
        return Ok(Deed::Forget(word(c)?));
    }
    let t = term(c, STORE)?;
    let mut v = vec![];
    while !over(c) {
        let Some(w) = ["then", "else", "lacking", "hears"].into_iter().find(|w| c.is_word(w)) else { break };
        if v.iter().any(|(x, _)| *x == w) {
            return c.fault(c.span(), format!("a second `{w}`"), "one word is heard after a call");
        }
        c.step();
        v.push((w, term(c, STORE)?));
    }
    Ok(Deed::Call(t, v))
}

fn used(c: &mut Cursor) -> Got<Store> {
    let mut v = vec![];
    loop {
        let a_type = c.tok_at(c.at + 1) == Tok::Name && !c.word_at(c.at + 1, "from") && c.eat_word("type");
        v.push((a_type, word(c)?));
        if !c.eat(",") {
            break;
        }
    }
    c.want_word("from", "and the module")?;
    Ok(Store::Use(v, file_path(c)?))
}

fn map(c: &mut Cursor) -> Got<Store> {
    if !(c.is_at(c.at + 1, "=") && c.is_at(c.at + 2, ".")) {
        return named(c, Store::Map);
    }
    let n = word(c)?;
    c.step();
    c.step();
    Ok(Store::MapField(n, word(c)?))
}

fn store(c: &mut Cursor) -> Got<Store> {
    let name = word(c)?;
    c.want_word("of", "and the process")?;
    let mut of = vec![word(c)?];
    while c.eat(",") {
        of.push(word(c)?);
    }
    c.want("(", "and what it is made with")?;
    Ok(Store::Store { name, of, made: c.list(")", false, param)? })
}

/// `n = t`
fn named(c: &mut Cursor, of: fn(Name, Term) -> Store) -> Got<Store> {
    let n = word(c)?;
    c.want("=", "after the name")?;
    Ok(of(n, term(c, STORE)?))
}

/// `n(x, y: T) = t`
fn function(c: &mut Cursor, of: fn(Name, Vec<Param>, Term) -> Store) -> Got<Store> {
    let n = word(c)?;
    c.want("(", "after the name")?;
    let v = c.list(")", false, param)?;
    c.want("=", "after the parameters")?;
    Ok(of(n, v, term(c, STORE)?))
}

fn param(c: &mut Cursor) -> Got<Param> {
    let name = word(c)?;
    let ty = if c.eat(":") { Some(ty(c, STORE)?) } else { None };
    let value = if c.eat("=") { Some(term(c, STORE)?) } else { None };
    Ok(Param { mutable: false, own: false, name, ty, value })
}

impl Display for Store {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Store::Use(v, from) => write!(f, "use {} from {from}", join(v, ", ", |(a_type, n), f| write!(f, "{}{n}", if *a_type { "type " } else { "" }))),
            Store::Type(n, t) => write!(f, "type {n} = {t}"),
            Store::Option(v) => write!(f, "option {}", list(v, " ")),
            Store::Record(v) => write!(f, "record {}", list(v, " ")),
            Store::Fields(v) => write!(f, "fields {}", list(v, " ")),
            Store::MapField(n, field) => write!(f, "map {n} = .{field}"),
            Store::Map(n, t) => write!(f, "map {n} = {}", InStore(t)),
            Store::Start(n, t) => write!(f, "start {n} = {}", InStore(t)),
            Store::Give(n, t) => write!(f, "give {n} = {}", InStore(t)),
            Store::View(n, y, t) => write!(f, "view {n}{} = {}", after(": ", y), InStore(t)),
            Store::Hear(n, v, t) => write!(f, "hear {n}({}) = {}", list(v, ", "), InStore(t)),
            Store::Query(n, v, t) => write!(f, "query {n}({}) = {}", list(v, ", "), InStore(t)),
            Store::Begin(t) => write!(f, "begin {}", InStore(t)),
            Store::Store { name, of, made } => write!(f, "store {name} of {}({})", list(of, ", "), list(made, ", ")),
            Store::Said(word, v) => write!(f, "{} -> {}", InStore(word), list(v, "; ")),
        }
    }
}

impl Display for Deed {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Deed::Forget(n) => write!(f, "forget {n}"),
            Deed::Call(t, v) => write!(f, "{}{}", InStore(t), join(v, "", |(w, t), f| write!(f, " {w} {}", InStore(t)))),
        }
    }
}

/// The two forms a store writes in its own way stand only at the top of a term; inside, the wiring's printer is enough.
struct InStore<'a>(&'a Term);

impl Display for InStore<'_> {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match &self.0.kind {
            TermKind::If(c, a, b) => write!(f, "({c}) ? ({}) : ({})", InStore(a), InStore(b)),
            TermKind::Closure(v, t) => write!(f, "({}) => {}", list(v, ", "), InStore(t)),
            _ => write!(f, "{}", self.0),
        }
    }
}
