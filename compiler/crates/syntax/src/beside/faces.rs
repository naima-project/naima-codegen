//! `faces.txt`: which actions a process says, and how it begins.
use super::{lines, Said};
use crate::model::parse::{expr, name};
use crate::model::tree::Expr;
use crate::show::{join, list};
use crate::wiring::parse::over;
use std::fmt::{self, Display, Formatter};
use text::cursor::{Cursor, Got, Name};
use text::source::{Message, Source};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Face {
    /// `P: a b c`: these it says; the others happen to it. None is allowed.
    Says(Name, Vec<Name>),
    /// `open P(terms)`: its first values.
    Open(Name, Vec<Expr>),
    /// `asks f g`: maps of the model the program asks.
    Asks(Vec<Name>),
    /// `change f g`: maps of the world that change their first argument in place.
    Change(Vec<Name>),
    /// `begin P a`: heard as soon as it is made.
    Begin(Name, Name),
}

pub fn read(source: &Source) -> (Vec<Said<Face>>, Vec<Message>) {
    lines(source, line)
}

fn line(c: &mut Cursor) -> Got<Face> {
    if c.is_at(c.at + 1, ":") {
        let n = name(c)?;
        c.step();
        return Ok(Face::Says(n, all(c)?));
    }
    let word = c.text();
    c.step();
    Ok(match word {
        "open" => {
            let n = name(c)?;
            Face::Open(n, if c.eat("(") { c.list(")", false, expr)? } else { vec![] })
        }
        "asks" => Face::Asks(all(c)?),
        "change" => Face::Change(all(c)?),
        "begin" => Face::Begin(name(c)?, name(c)?),
        _ => {
            c.at -= 1;
            return c.miss("`Process:` with the words it says, or `open`, `asks`, `change`, `begin`", "");
        }
    })
}

fn all(c: &mut Cursor) -> Got<Vec<Name>> {
    let mut v = vec![];
    while !over(c) {
        v.push(name(c)?);
    }
    Ok(v)
}

impl Display for Face {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let names = |v| join(v, "", |n: &Name, f| write!(f, " {n}"));
        match self {
            Face::Says(p, v) => write!(f, "{p}:{}", names(v)),
            Face::Open(p, v) => write!(f, "open {p}({})", list(v, ", ")),
            Face::Asks(v) => write!(f, "asks{}", names(v)),
            Face::Change(v) => write!(f, "change{}", names(v)),
            Face::Begin(p, a) => write!(f, "begin {p} {a}"),
        }
    }
}
