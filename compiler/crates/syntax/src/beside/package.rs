//! `crate.txt`: the package made around the wirings: its modules, its constants, what can go wrong.
use super::{lines, names, Said};
use crate::show::{after, join, list, some};
use crate::wiring::parse::{bars, condition, file_path, path, term, ty, use_tree, word, WIRING};
use crate::wiring::tree::{Term, Ty, Use};
use std::fmt::{self, Display, Formatter};
use text::cursor::{Cursor, Got, Name};
use text::lex::Tok;
use text::source::{Message, Source};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Package {
    Item(Item),
    Module { name: Name, private: bool, items: Vec<Item> },
    Machines(Name),
    Error(Name, Vec<Case>),
    /// `from TYPE = Case("text")`
    From(Ty, Name, Name),
    Tests(Vec<Name>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Use(Use),
    Const(Name, Ty, Term),
    File(Name, Name),
    Under(Term, Box<Item>),
}

/// `Name[(T)] [from T] [["="] "text"]`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub name: Name,
    pub holds: Vec<Ty>,
    pub from: Option<Ty>,
    pub text: Option<Name>,
}

pub fn read(source: &Source) -> (Vec<Said<Package>>, Vec<Message>) {
    lines(source, line)
}

fn line(c: &mut Cursor) -> Got<Package> {
    let w = c.text();
    if !matches!(w, "module" | "machines" | "error" | "from" | "tests") {
        return Ok(Package::Item(item(c)?));
    }
    c.step();
    Ok(match w {
        "module" => {
            let name = word(c)?;
            let private = c.eat_word("private");
            Package::Module { name, private, items: if c.eat("|") { bars(c, item)? } else { vec![] } }
        }
        "machines" => Package::Machines(word(c)?),
        "error" => {
            let n = word(c)?;
            c.want("|", "and the cases")?;
            Package::Error(n, bars(c, case)?)
        }
        "from" => from(c)?,
        _ => Package::Tests(names(c)?),
    })
}

fn item(c: &mut Cursor) -> Got<Item> {
    Ok(match c.text() {
        "use" => {
            c.step();
            Item::Use(use_tree(c)?)
        }
        "const" => {
            c.step();
            let n = word(c)?;
            c.want(":", "and its type")?;
            let t = ty(c, WIRING)?;
            c.want("=", "and its value")?;
            Item::Const(n, t, term(c, WIRING)?)
        }
        "file" => {
            c.step();
            let n = word(c)?;
            c.want("=", "and where it is")?;
            Item::File(n, file_path(c)?)
        }
        "under" => {
            c.step();
            let t = condition(c)?;
            c.want(":", "after the condition")?;
            Item::Under(t, Box::new(c.deeper(item)?))
        }
        _ => return c.miss("`use`, `const`, `file` or `under`", "a line of the package begins with one of these, or with module, machines, error, from, tests"),
    })
}

fn case(c: &mut Cursor) -> Got<Case> {
    let name = word(c)?;
    let holds = if c.eat("(") { c.list(")", true, |c| ty(c, WIRING))? } else { vec![] };
    let from = if c.eat_word("from") { Some(path(c, false, WIRING)?) } else { None };
    let some = c.eat("=") || c.tok() == Tok::Text;
    Ok(Case { name, holds, from, text: if some { Some(text(c)?) } else { None } })
}

fn from(c: &mut Cursor) -> Got<Package> {
    let t = path(c, false, WIRING)?;
    c.want("=", "and the case it becomes")?;
    let n = word(c)?;
    c.want("(", "and what it says")?;
    let s = text(c)?;
    c.want(")", "after the text")?;
    Ok(Package::From(t, n, s))
}

fn text(c: &mut Cursor) -> Got<Name> {
    if c.tok() != Tok::Text {
        return c.miss("a text in `\"`", "");
    }
    Ok(Name { span: c.span(), text: c.take() })
}

impl Display for Package {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Package::Item(i) => write!(f, "{i}"),
            Package::Module { name, private, items } => {
                write!(f, "module {name}{}{}", if *private { " private" } else { "" }, join(items, "", |i, f| write!(f, " | {i}")))
            }
            Package::Machines(n) => write!(f, "machines {n}"),
            Package::Error(n, v) => write!(f, "error {n}{}", join(v, "", |c, f| write!(f, " | {c}"))),
            Package::From(t, n, s) => write!(f, "from {t} = {n}({s})"),
            Package::Tests(v) => write!(f, "tests{}", join(v, "", |n, f| write!(f, " {n}"))),
        }
    }
}

impl Display for Item {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Item::Use(u) => write!(f, "use {u}"),
            Item::Const(n, t, v) => write!(f, "const {n}: {t} = {v}"),
            Item::File(n, from) => write!(f, "file {n} = {from}"),
            Item::Under(t, i) => write!(f, "under {t}: {i}"),
        }
    }
}

impl Display for Case {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}{}{}{}", self.name, some(&self.holds, "(", list(&self.holds, ", "), ")"), after(" from ", &self.from), after(" = ", &self.text))
    }
}
