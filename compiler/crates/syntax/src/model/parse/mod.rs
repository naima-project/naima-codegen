//! From a text to the tree of a model, or to its faults. The grammar is that of the mCRL2 tools (release 202607), checked
//! against them by `scripts/against_mcrl2.py`.
mod data;
mod names;
mod process;
mod sort;

pub use data::expr;
pub use names::{name, vars};
pub use sort::sort;

use crate::model::tree::*;
use text::cursor::{Cursor, Got};
use names::{names, semicolon, typed};
use process::process;
use text::lex::{Mode, Note, Tok};
use text::source::{Message, Source};

const SECTIONS: &[&str] = &["sort", "cons", "map", "glob", "var", "eqn", "act", "proc", "init"];

/// A file, or a piece of one: an `init` is not asked for. The faults are all those found, a declaration at a time.
pub fn file(source: &Source) -> (File, Vec<Message>) {
    let mut c = Cursor::new(source, Mode::Model);
    let mut f = File::default();
    let mut inside = None;
    while c.tok() != Tok::End {
        let from = c.at;
        let word = inside.take().filter(|_| !SECTIONS.contains(&c.text()));
        if let Err((word, m)) = section(&mut c, &mut f, word) {
            c.faults.push(*m);
            c.at = c.at.max(from);
            to_the_next(&mut c);
            inside = word;
        }
    }
    let mut inits = f.parts.iter().filter(|p| matches!(p.kind, PartKind::Init(_))).skip(1);
    if let Some(p) = inits.next() {
        c.faults.push(Message::fault(p.span, "a second `init`", "a file has one"));
    }
    c.finish();
    (f, c.faults)
}

/// On after the next `;`, in the same section: what is between is not judged.
fn to_the_next(c: &mut Cursor) {
    while c.tok() != Tok::End && !c.is(";") {
        c.notes();
        c.step();
    }
    c.notes();
    c.step();
}

/// A section from its word; or, after a fault, the rest of the section of the word given.
fn section<'a>(c: &mut Cursor<'a>, f: &mut File, inside: Option<&'a str>) -> Result<(), (Option<&'a str>, Box<Message>)> {
    let head = c.notes();
    if let Some(word) = inside {
        return declarations(c, f, word, head).map_err(|m| (inside, m));
    }
    let word = c.text();
    if c.tok() != Tok::Name || !SECTIONS.contains(&word) {
        let e: Got<()> = c.miss("a section", "begin with one of sort, cons, map, glob, var, eqn, act, proc, init; a `;` ends each declaration, and the last one before a new section too");
        return e.map_err(|m| (None, m));
    }
    c.step();
    declarations(c, f, word, head).map_err(|m| (Some(if word == "var" { "eqn" } else { word }), m))
}

/// One declaration at least, then as many as there are.
fn declarations(c: &mut Cursor, f: &mut File, word: &str, mut notes: Vec<Note>) -> Got<()> {
    let one: fn(&mut Cursor) -> Got<PartKind> = match word {
        "sort" => sorts,
        "cons" => |c| Ok(PartKind::Cons(typed(c)?)),
        "map" => |c| Ok(PartKind::Map(typed(c)?)),
        "glob" => |c| Ok(PartKind::Glob(vars(c)?)),
        "act" => actions,
        "proc" => definition,
        "init" => |c| Ok(PartKind::Init(process(c)?)),
        _ => return equations(c, f, word, notes),
    };
    loop {
        notes.extend(c.notes());
        let start = c.span();
        let kind = one(c)?;
        semicolon(c, "the declaration")?;
        f.parts.push(Part { span: c.since(start), notes: std::mem::take(&mut notes), kind });
        if word == "init" || section_over(c) {
            return Ok(());
        }
    }
}

fn section_over(c: &Cursor) -> bool {
    c.tok() == Tok::End || SECTIONS.contains(&c.text())
}

fn sorts(c: &mut Cursor) -> Got<PartKind> {
    let mut n = names(c)?;
    if n.len() == 1 && c.eat("=") {
        return Ok(PartKind::Sort(n.remove(0), sort(c)?));
    }
    Ok(PartKind::Sorts(n))
}

fn actions(c: &mut Cursor) -> Got<PartKind> {
    let n = names(c)?;
    Ok(PartKind::Act(n, if c.eat(":") { sort::product(c)? } else { vec![] }))
}

fn definition(c: &mut Cursor) -> Got<PartKind> {
    let n = name(c)?;
    let mut parameters = vec![];
    if c.eat("(") {
        parameters = vars(c)?;
        c.want(")", "after the parameters")?;
    }
    c.want("=", "and the process")?;
    Ok(PartKind::Proc(n, parameters, process(c)?))
}

/// The equations up to the next section, with the variables before them when the section begins with `var`.
fn equations(c: &mut Cursor, f: &mut File, word: &str, mut notes: Vec<Note>) -> Got<()> {
    let start = c.span_at(c.at - 1);
    let mut variables = vec![];
    while word == "var" && (variables.is_empty() || !c.eat_word("eqn")) {
        variables.extend(vars(c)?);
        c.want(";", "after the variables")?;
    }
    let mut all = vec![];
    while all.is_empty() || !section_over(c) {
        all.push(equation(c, std::mem::take(&mut notes))?);
    }
    f.parts.push(Part { span: c.since(start), notes: vec![], kind: PartKind::Eqns(variables, all) });
    Ok(())
}

fn equation(c: &mut Cursor, mut notes: Vec<Note>) -> Got<Equation> {
    notes.extend(c.notes());
    let start = c.span();
    let mut left = expr(c)?;
    let mut when = None;
    if c.eat("->") {
        when = Some(std::mem::replace(&mut left, expr(c)?));
    }
    c.want("=", "between the two sides of the equation")?;
    let right = expr(c)?;
    semicolon(c, "the equation")?;
    Ok(Equation { span: c.since(start), notes, when, left, right })
}
