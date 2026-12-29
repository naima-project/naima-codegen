//! The sorts of a model.

use crate::model::tree::*;
use text::cursor::{Cursor, Got};
use super::name;
use text::lex::Tok;

const HOLDERS: [&str; 5] = ["List", "Set", "Bag", "FSet", "FBag"];

pub fn sort(c: &mut Cursor) -> Got<Sort> {
    let start = c.span();
    let mut from = product(c)?;
    if c.eat("->") {
        let to = c.deeper(sort)?;
        return Ok(Sort { span: c.since(start), kind: SortKind::Arrow(from, Box::new(to)) });
    }
    if from.len() > 1 {
        return c.fault(c.since(start), "a product of sorts stands alone", "`A # B` stands before `->` or after the `:` of an action; for a pair, `struct pair(A, B)`");
    }
    Ok(from.remove(0))
}

/// `A # B`; in brackets it is the same product.
pub fn product(c: &mut Cursor) -> Got<Vec<Sort>> {
    let mut v = vec![one_sort(c)?];
    while c.eat("#") {
        v.push(one_sort(c)?);
    }
    Ok(v)
}

fn one_sort(c: &mut Cursor) -> Got<Sort> {
    let start = c.span();
    if c.eat("(") {
        let s = c.deeper(sort)?;
        c.want(")", "after the sort")?;
        return Ok(s);
    }
    if c.tok() != Tok::Name && !(c.folders && c.is("..")) {
        return c.miss("a sort", "");
    }
    let word = c.text();
    let holder = HOLDERS.into_iter().find(|w| *w == word);
    let kind = match word {
        "Bool" | "Pos" | "Nat" | "Int" | "Real" => {
            c.step();
            SortKind::Name(word.into())
        }
        _ if holder.is_some() => {
            c.step();
            c.want("(", &format!("after `{word}`, with the sort of the elements"))?;
            let s = c.deeper(sort)?;
            c.want(")", "after the sort of the elements")?;
            SortKind::Of(holder.unwrap_or_default(), Box::new(s))
        }
        "struct" => {
            c.step();
            let mut v = vec![constructor(c)?];
            while c.eat("|") {
                v.push(constructor(c)?);
            }
            SortKind::Struct(v)
        }
        _ => {
            let folder = if c.folders { c.eat_folder() } else { None };
            let mut n = folder.map_or_else(|| name(c), Ok)?.text;
            // In the wiring, a sort of one of the machines' models: `folder.Sort`.
            while c.folders && c.eat(".") {
                n = n + "." + &name(c)?.text;
            }
            SortKind::Name(n)
        }
    };
    Ok(Sort { span: c.since(start), kind })
}

fn constructor(c: &mut Cursor) -> Got<Constructor> {
    let n = name(c)?;
    let mut fields = vec![];
    if c.eat("(") {
        fields = c.list(")", true, |c| {
            let f = if c.is_at(c.at + 1, ":") { Some(name(c)?) } else { None };
            if f.is_some() {
                c.step();
            }
            Ok((f, c.deeper(sort)?))
        })?;
    }
    let ask = if c.eat("?") { Some(name(c)?) } else { None };
    Ok(Constructor { name: n, fields, ask })
}
