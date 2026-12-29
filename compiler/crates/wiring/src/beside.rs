//! What a wiring has of one that another program runs. Two programs are two spaces of names: the other is read, joined and looked at alone,
//! and of it come only lines that say its words, those that the lines here speak of, and the sorts that they carry.
use crate::files::{Beyond, Files};
use crate::inside::{declared, Whole};
use crate::link::{constructors, Role};
use crate::names::{Head, Renames, Walk};
use crate::tree::{Does, On, Wiring};
use crate::{check, understood};
use core_lang::tree::{Id, Low, Sort};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use syntax::model::tree::{self as model, Constructor, SortKind};
use syntax::wiring::tree::*;
use text::cursor::Name;
use text::source::{Message, Span};

/// `around`: the lines that may speak of it, each with what stands before the names of its wiring.
pub fn words(mut files: Files, far: &mut Beyond, around: &[(String, Vec<Line>)]) -> (Whole, Vec<Message>) {
    let (w, mut messages) = understood(&mut files);
    if messages.is_empty() {
        messages = check::all(&w, &files.sorts_alone).0;
    }
    if messages.is_empty() {
        messages = crate::far::refused(&w);
    }
    if !messages.is_empty() {
        return (Whole::default(), messages);
    }
    let spoken = Spoken::of(&far.name, around);
    let there = There::new(&w, &files);
    let here = |n: &String| format!("{}.{n}", far.name);
    let (says, hears) = says_and_hears(&w);
    (far.says, far.hears) = (says.iter().map(here).collect(), hears.iter().map(here).collect());
    let (lines, called, made) = there.lines(&spoken);
    (files.whole.words(lines, called, made), vec![])
}

/// The words that its rows say, and those that they hear, by their names there.
fn says_and_hears(w: &Wiring) -> (BTreeSet<String>, BTreeSet<String>) {
    let said = |d: &Does| match d {
        Does::Name(e, ..) | Does::Later(e, ..) => Some(w.events[*e].name.clone()),
        Does::Out(o, _) => Some(w.outputs[*o].name.clone()),
        _ => None,
    };
    let fails = w.asks.iter().filter_map(|a| Some(w.events[a.fails.as_ref()?.event].name.clone()));
    let hears = w.rows.iter().filter_map(|r| if let On::Event(e) = r.on { Some(w.events[e].name.clone()) } else { None });
    (w.rows.iter().flat_map(|r| &r.targets).filter_map(|t| said(&t.does)).chain(fails).collect(), hears.collect())
}

/// What the lines around it name of it, by its name there.
struct Spoken {
    before: String,
    names: RefCell<BTreeSet<String>>,
    sorts: RefCell<BTreeSet<String>>,
}
impl Spoken {
    fn of(name: &str, around: &[(String, Vec<Line>)]) -> Spoken {
        let mut s = Spoken { before: String::new(), names: RefCell::default(), sorts: RefCell::default() };
        for (part, lines) in around {
            s.before = format!("{}.", &name[part.len()..]);
            lines.iter().for_each(|l| drop(Walk::new(&s).kind(&l.kind)));
        }
        s
    }
}
/// `log.disk.writes`, whatever the keys.
fn path(t: &Term) -> Option<String> {
    match &t.kind {
        TermKind::Name(n) => Some(n.clone()),
        TermKind::Index(f, _) => path(f),
        TermKind::Field(f, false, n) => Some(format!("{}.{n}", path(f)?)),
        _ => None,
    }
}
impl Renames for Spoken {
    fn head(&self, t: &Term, _: bool) -> Option<Head> {
        self.names.borrow_mut().extend(path(t)?.strip_prefix(&self.before).map(String::from));
        None
    }
    fn sort(&self, n: &str) -> Option<String> {
        self.sorts.borrow_mut().extend(n.strip_prefix(&self.before).map(String::from));
        None
    }
}

struct There<'f> {
    w: &'f Wiring,
    files: &'f Files,
    /// The one name by which each sort is called here.
    names: BTreeMap<Id, String>,
    /// The sorts that are met, and those of them that have no line yet.
    met: RefCell<BTreeSet<String>>,
    todo: RefCell<Vec<String>>,
}

/// Each sort by its one name, and met.
impl Renames for There<'_> {
    fn head(&self, _: &Term, _: bool) -> Option<Head> {
        None
    }
    fn sort(&self, n: &str) -> Option<String> {
        let name = self.one_name(n)?;
        if self.met.borrow_mut().insert(name.clone()) {
            self.todo.borrow_mut().push(name.clone());
        }
        Some(name)
    }
}

impl<'f> There<'f> {
    fn new(w: &'f Wiring, files: &'f Files) -> There<'f> {
        let mut names = BTreeMap::new();
        for (n, s) in &w.sorts {
            if let Sort::Name(i) = s {
                if *n == w.core.sorts[*i].name || !names.contains_key(i) {
                    names.insert(*i, n.clone());
                }
            }
        }
        There { w, files, names, met: RefCell::default(), todo: RefCell::default() }
    }
    fn one_name(&self, n: &str) -> Option<String> {
        match self.w.sorts.get(n)? {
            Sort::Name(i) => self.names.get(i).cloned(),
            _ => Some(n.into()),
        }
    }
    fn called<'n>(&'n self, n: &'n String) -> &'n String {
        self.files.whole.called.get(n).unwrap_or(n)
    }

    /// The words, in the order of its lines, and their sorts; what each name means in them; and the sorts that roles make, with the
    /// name that the role gives: `log.keeper.Kept`.
    fn lines(&self, spoken: &Spoken) -> (Vec<Line>, BTreeMap<String, String>, BTreeMap<String, String>) {
        let names = spoken.names.borrow();
        let wanted: BTreeSet<&String> = names.iter().map(|n| self.called(n)).collect();
        let (mut lines, mut made) = (vec![], BTreeMap::new());
        for l in &self.files.lines {
            if let LineKind::Declare(word @ (Word::Event | Word::Output), n, params, ..) = &l.kind {
                if wanted.contains(&n.text) {
                    // What it promises its own program looks at.
                    let kind = Walk::new(self).kind(&LineKind::Declare(*word, n.clone(), params.clone(), None, None));
                    lines.push(Line { kind, ..l.clone() });
                    if *word == Word::Event {
                        lines.push(heard_there(n, params));
                    }
                }
            }
        }
        let words: BTreeSet<String> = lines.iter().filter_map(|l| declared(&l.kind)).map(|n| n.text.clone()).collect();
        spoken.sorts.borrow().iter().for_each(|n| drop(self.sort(self.called(n))));
        loop {
            let Some(name) = self.todo.borrow_mut().pop() else { break };
            let is = |l: &&Line| matches!(&l.kind, LineKind::Sort(n, _) | LineKind::Rust(n, ..) if n.text == name || self.one_name(&n.text).as_ref() == Some(&name) && matches!(l.kind, LineKind::Rust(_, _, Written::As(_))));
            let from = lines.len();
            lines.extend(self.files.lines.iter().filter(is).map(|l| Line { kind: Walk::new(self).kind(&l.kind), ..l.clone() }));
            if !lines[from..].iter().any(|l| declared(&l.kind).is_some()) {
                if let Some((line, by)) = self.made_by_a_role(&name) {
                    lines.push(line);
                    made.insert(name, by);
                }
            }
        }
        let met = self.met.borrow();
        let means = |n: &String| if words.contains(n) { Some(n.clone()) } else { self.one_name(n).filter(|o| met.contains(o)) };
        let all = self.w.sorts.keys().chain(&words).map(|n| (n, n)).chain(&self.files.whole.called);
        let called = all.filter_map(|(n, c)| Some((n.clone(), means(c)?))).collect();
        (lines, called, made)
    }

    fn made_by_a_role(&self, name: &str) -> Option<(Line, String)> {
        let id = *self.names.iter().find(|(_, n)| *n == name)?.0;
        let def = &self.w.core.sorts[id];
        let (cons, sort) = (def.cons.as_ref()?, name.rsplit('.').next()?);
        let by = |r: &Role| Some(format!("{}.{sort}", r.folder)).filter(|n| self.w.sorts.get(n) == Some(&Sort::Name(id)));
        let (made, by) = self.files.roles.iter().find_map(|r| Some((constructors(&r.alone, sort)?, by(r)?)))?;
        let here = |text: &str| Name { span: def.span, text: text.into() };
        let field = |(n, s): &(Option<String>, Sort)| (n.as_deref().map(here), self.written(s, def.span));
        let one = |(c, m): (&core_lang::tree::Con, &Constructor)| Constructor { name: here(&c.name), fields: c.fields.iter().map(field).collect(), ask: m.ask.as_ref().map(|a| here(&a.text)) };
        let kind = SortKind::Struct(cons.iter().zip(made).map(one).collect());
        Some((Line { span: def.span, notes: vec![], kind: LineKind::Sort(here(name), model::Sort { span: def.span, kind }) }, by))
    }
    fn written(&self, s: &Sort, span: Span) -> model::Sort {
        let of = |w, e: &Sort| SortKind::Of(w, Box::new(self.written(e, span)));
        let kind = match s {
            Sort::Name(i) => SortKind::Name(self.names.get(i).and_then(|n| self.sort(n)).unwrap_or_default()),
            Sort::Bool => SortKind::Name("Bool".into()),
            Sort::Num(n) => SortKind::Name(match n.low { Low::Pos => "Pos", Low::Nat => "Nat", Low::Int => "Int" }.into()),
            Sort::List(e) => of("List", e),
            Sort::Set(e, true) => of("FSet", e),
            Sort::Set(e, false) => of("Set", e),
            Sort::Map(a, b) => SortKind::Arrow(a.iter().map(|s| self.written(s, span)).collect(), Box::new(self.written(b, span))),
            Sort::Any => SortKind::Name(String::new()),
        };
        model::Sort { span, kind }
    }
}

/// A row that does nothing: its own rows hear this word, and they are not here.
fn heard_there(n: &Name, params: &Params) -> Line {
    let term = |kind| Term { span: n.span, kind };
    let name = term(TermKind::Name(n.text.clone()));
    let any: Vec<Term> = params.all.iter().map(|_| term(TermKind::Name("_".into()))).collect();
    let word = if any.is_empty() { name } else { term(TermKind::Call(Box::new(name), any)) };
    Line { span: n.span, notes: vec![], kind: LineKind::Route { left: vec![Left { word, answer: None }], targets: vec![] } }
}
