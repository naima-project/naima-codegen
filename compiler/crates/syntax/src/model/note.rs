//! From a `%!` line to what the author tells the compiler in it: `word name(patterns): formula when condition -- reason`.
//! Every line has its reason. Which of the other pieces are wanted depends on the word, and is said once, in `SHAPES`.
use super::parse::{expr, name};
use super::tree::*;
use text::cursor::{Cursor, Got, Name};
use text::lex::{Mode, Note, Tok};
use text::source::{Message, Source};

#[derive(Clone, Debug)]
pub struct Told {
    pub name: Name,
    pub with: Option<Vec<Expr>>,
    pub that: Option<Expr>,
    pub when: Option<Expr>,
    pub reason: String,
}

/// The word; whether it may have `(patterns)` and `when`; whether it must have `: formula`; how it is written.
const SHAPES: [(&str, bool, bool, &str); 5] = [
    ("ignored", true, false, "`%! ignored word(pattern) when condition -- reason`"),
    ("fact", false, true, "`%! fact name: formula -- reason`"),
    ("carried", false, true, "`%! carried name: formula -- reason`"),
    ("pure", false, false, "`%! pure name -- reason`"),
    ("order", false, false, "`%! order name -- reason`"),
];

pub fn read(source: &Source, n: &Note) -> Got<Told> {
    let (_, open, formula, shape) = SHAPES.into_iter().find(|s| s.0 == n.word).unwrap_or(SHAPES[0]);
    let line = source.at(n.span);
    let Some(cut) = line.find("--") else {
        return Err(Box::new(Message::fault(n.span, format!("a `%! {}` line without its reason", n.word), shape)));
    };
    let reason = line[cut + 2..].trim();
    if reason.is_empty() {
        return Err(Box::new(Message::fault(n.span, format!("a `%! {}` line whose reason is empty", n.word), shape)));
    }
    // The same places as in the file: all that is not of this line is blank.
    let from = line.find(&n.word).unwrap_or(0) + n.word.len();
    let blank: String = " ".repeat(n.span.start + from) + &line[from..cut];
    let own = Source::new(source.path.clone(), blank);
    let mut c = Cursor::new(&own, Mode::Model);
    let mut t = Told { name: name(&mut c)?, with: None, that: None, when: None, reason: reason.into() };
    if open && c.eat("(") {
        t.with = Some(c.list(")", true, expr)?);
    }
    if formula {
        c.want(":", "and what always holds")?;
        t.that = Some(expr(&mut c)?);
    }
    if open && c.eat_word("when") {
        t.when = Some(expr(&mut c)?);
    }
    match c.faults.pop() {
        Some(m) => Err(Box::new(m)),
        None if c.tok() != Tok::End => c.miss("the reason, after `--`,", shape),
        None => Ok(t),
    }
}

/// Every note of a model, with nothing asked of its names.
pub fn file(source: &Source, f: &File) -> Vec<Message> {
    let notes = f.parts.iter().flat_map(|p| p.notes.iter().chain(inside(&p.kind)));
    notes.filter_map(|n| read(source, n).err()).map(|m| *m).collect()
}

fn inside(p: &PartKind) -> Vec<&Note> {
    match p {
        PartKind::Eqns(_, es) => es.iter().flat_map(|e| &e.notes).collect(),
        PartKind::Proc(_, _, p) | PartKind::Init(p) => of_process(p),
        _ => vec![],
    }
}

fn of_process(p: &Proc) -> Vec<&Note> {
    p.notes.iter().chain(p.parts().into_iter().flat_map(of_process)).collect()
}
