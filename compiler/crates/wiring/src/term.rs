//! Terms of a wiring as terms of CORE. What reads a table or a machine, and `{.. for ..}`, becomes a call of a map made here;
//! all the rest is a term of mCRL2 and is typed as one.
use crate::tree::{Bytes, Holder, How, Mod, Read, Seen, Table};
use crate::types::Types;
use core_lang::tree::*;
use core_lang::walk::{calls, free, told_reads};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use syntax::model::refuse;
use syntax::model::tree::{self as model, ExprKind};
use syntax::wiring::parse::divides;
use syntax::wiring::tree::{self as written, Term, TermKind, TyKind};
use text::cursor::Name;
use text::source::Span;
use types::names::{Decl, Names, What};
use types::terms::Terms;

/// The machines and the tables by their names.
#[derive(Default)]
pub struct Holders {
    pub tables: Vec<Table>,
    pub machines: Vec<Known>,
    /// Names that two roles have for different things.
    pub twice: BTreeSet<(String, String)>,
    /// The sorts with a line `rust N = TYPE` and nothing more, and that type.
    pub plain: BTreeMap<Id, String>,
    pub opaque: BTreeSet<Id>,
    /// What makes a value of one sort from one of another, with whether some term uses it.
    pub seen: RefCell<BTreeMap<Id, (Seen, bool)>>,
}

/// The type of the program for each sort that has one, where that is all that its line says.
pub fn plain(types: &Types) -> BTreeMap<Id, String> {
    types.iter().filter(|(_, t)| matches!(t.how, How::Plain)).map(|(i, t)| (*i, t.name.to_string())).collect()
}

/// What a term can know of a machine.
pub struct Known {
    pub name: String,
    pub keys: Vec<Sort>,
    pub made: bool,
    pub process: ProcDef,
    /// Those of its role: each is a situation that it can be in.
    pub all: Vec<ProcDef>,
}

impl Holders {
    pub fn called(&self, n: &str) -> Option<Holder> {
        let table = self.tables.iter().position(|t| t.name == n).map(Holder::Table);
        table.or_else(|| self.machines.iter().position(|m| m.name == n).map(Holder::Machine))
    }
    pub fn keys(&self, h: Holder) -> &[Sort] {
        match h {
            Holder::Table(t) => &self.tables[t].keys,
            Holder::Machine(m) => &self.machines[m].keys,
        }
    }
}

pub type Reads = BTreeMap<Id, Read>;

pub struct Speaker<'a, 'n> {
    pub t: Terms<'n>,
    pub holders: &'a Holders,
    pub reads: &'a mut Reads,
    /// In `a` of `a if m is P else b`: the machine as written, and the situations that it is in one of.
    known_in: Vec<(Term, Vec<Name>)>,
    /// The names of each `let` around, and what they stand for.
    lets: Vec<(Name, Term)>,
}

/// What a type of the wiring is as a sort; the names are those of the wiring, or `folder.Sort`.
pub fn sort(names: &mut Names, ty: &written::Ty) -> Sort {
    match as_sort(ty) {
        Some(s) => {
            refuse::sort(&mut names.messages, &s);
            names.sort(&s)
        }
        None => {
            names.refused(ty.span, "this is no sort: a table, an event and a function carry values of the models", "a sort, or `rust N = ..` and `N` here");
            Sort::Any
        }
    }
}

fn as_sort(ty: &written::Ty) -> Option<model::Sort> {
    let kind = match &ty.kind {
        TyKind::Path(v) => match &v[..] {
            [s] if s.args == written::Args::None => model::SortKind::Name(s.name.clone()),
            [s] => match (&*s.name, &s.args) {
                ("List", written::Args::Round(v)) if v.len() == 1 => model::SortKind::Of("List", Box::new(as_sort(&v[0])?)),
                ("FSet", written::Args::Round(v)) if v.len() == 1 => model::SortKind::Of("FSet", Box::new(as_sort(&v[0])?)),
                _ => return None,
            },
            // `folder.Sort`; of a wiring inside, `log.Sort` and `log.folder.Sort`.
            v if v.iter().all(|s| s.by != "::" && s.args == written::Args::None) => model::SortKind::Name(ty.name()?),
            _ => return None,
        },
        TyKind::Arrow(a, b) => model::SortKind::Arrow(a.iter().map(as_sort).collect::<Option<_>>()?, Box::new(as_sort(b)?)),
        _ => return None,
    };
    Some(model::Sort { span: ty.span, kind })
}

impl<'a, 'n> Speaker<'a, 'n> {
    pub fn new(names: &'n mut Names, holders: &'a Holders, reads: &'a mut Reads) -> Speaker<'a, 'n> {
        Speaker { t: Terms::new(names), holders, reads, known_in: vec![], lets: vec![] }
    }
}

impl Speaker<'_, '_> {
    /// The term in the sort wanted; or nothing, and then why is said.
    pub fn term(&mut self, e: &Term, want: &Sort) -> Option<E> {
        let e = self.as_model(e)?;
        let e = self.t.term(&e, want)?;
        self.uses(&e);
        Some(e)
    }
    /// Those that no term uses are not printed.
    fn uses(&self, e: &E) {
        let mut called = BTreeSet::new();
        calls(e, &mut called);
        self.holders.seen.borrow_mut().iter_mut().filter(|(f, _)| called.contains(f)).for_each(|(_, s)| s.1 = true);
    }
    pub fn terms(&mut self, v: &[Term], want: &[Sort]) -> Option<Vec<E>> {
        let all: Vec<Option<E>> = v.iter().zip(want).map(|(e, s)| self.term(e, s)).collect();
        all.into_iter().collect()
    }

    /// The names of `for` stay in scope: who calls takes them away.
    pub fn mods(&mut self, v: &[written::Mod]) -> Option<Vec<Mod>> {
        v.iter().map(|m| match m {
            written::Mod::When(c) => self.term(c, &Sort::Bool).map(Mod::When),
            written::Mod::For(p, s) => {
                let (s, of) = self.gone_through(s)?;
                Some(Mod::For(self.filter(p, &of)?, s))
            }
        }).collect()
    }

    /// What a `for` goes through, and the sort of its elements.
    fn gone_through(&mut self, s: &Term) -> Option<(E, Sort)> {
        let e = match self.rows_of(s) {
            Some((h, first)) => self.keys(h, first, s)?,
            _ => self.as_model(s)?,
        };
        let n = self.t.build(&e);
        let can = self.t.infer(n);
        let found = can.iter().find_map(|s| if let Sort::List(e) | Sort::Set(e, _) = s { Some((s.clone(), (**e).clone())) } else { None });
        let Some((whole, of)) = found else {
            if self.t.finish(n, &Sort::Any).is_some() {
                self.t.names.fault(s.span, "`for` goes through a list, a set, or the keys of a table", "");
            }
            return None;
        };
        let e = self.t.finish(n, &whole)?;
        self.uses(&e);
        Some((e, of))
    }

    /// A pattern in `for`: what it does not fit is passed over, so it may only name a constructor.
    fn filter(&mut self, p: &Term, of: &Sort) -> Option<Pattern> {
        let (q, _) = self.pattern(p, of, &mut vec![])?;
        if let Pattern::Is(_) = q {
            self.t.names.refused(p.span, "a value as a pattern of `for`: what is not this value would be passed over in silence", "a name here, and `when name == ..`");
            return None;
        }
        Some(q)
    }

    // Patterns.

    /// The names in it come into scope. `seen`: those of the same row, each of which stands once.
    pub fn pattern(&mut self, p: &Term, of: &Sort, seen: &mut Vec<String>) -> Option<(Pattern, Span)> {
        let q = match &p.kind {
            TermKind::Name(n) if n == "_" => Pattern::Var(self.t.names.var("_", of.clone())),
            TermKind::Name(n) if n == "true" || n == "false" => Pattern::Is(self.term(p, of)?),
            TermKind::Number(_) => Pattern::Is(self.term(p, of)?),
            TermKind::Name(n) => match self.constructor(n, of, 0) {
                Some((s, k, _)) => Pattern::Con(s, k, vec![]),
                None => Pattern::Var(self.new_name(n, p.span, of, seen)?),
            },
            TermKind::Call(f, v) => {
                let TermKind::Name(n) = &f.kind else { return self.no_pattern(p.span) };
                let Some((s, k, sorts)) = self.constructor(n, of, v.len()) else { return self.no_pattern(p.span) };
                Pattern::Con(s, k, v.iter().zip(&sorts).map(|(p, s)| self.pattern(p, s, seen).map(|p| p.0)).collect::<Option<_>>()?)
            }
            _ => return self.no_pattern(p.span),
        };
        Some((q, p.span))
    }
    fn no_pattern<T>(&mut self, span: Span) -> Option<T> {
        self.t.names.fault(span, "this does not take a value apart", "a name, `_`, or a constructor of the sort with names in it");
        None
    }
    fn new_name(&mut self, n: &str, span: Span, of: &Sort, seen: &mut Vec<String>) -> Option<Id> {
        if seen.iter().any(|s| s == n) {
            self.t.names.refused(span, format!("`{n}` stands twice in one row"), "two names, and `when` they are equal");
            return None;
        }
        seen.push(n.into());
        self.t.enter(n, of.clone());
        self.t.scope.last().map(|s| s.1)
    }
    fn constructor(&self, n: &str, of: &Sort, fields: usize) -> Option<(Id, usize, Vec<Sort>)> {
        self.t.names.funs.get(n)?.iter().find_map(|d| match d.what {
            What::Con(s, k) if d.result == *of && d.params.len() == fields => Some((s, k, d.params.clone())),
            _ => None,
        })
    }

    // From the grammar of a wiring to the one of a model.

    fn as_model(&mut self, e: &Term) -> Option<model::Expr> {
        let kind = match &e.kind {
            TermKind::Name(n) => return self.name(n, e),
            TermKind::Number(n) => ExprKind::Number(n.clone()),
            TermKind::List(v) => ExprKind::List(self.all(v)?),
            TermKind::Set(v) => ExprKind::Set(self.all(v)?),
            TermKind::All(list, what, mods) => return self.each(*list, what, mods, e.span),
            TermKind::Call(f, v) => return self.call(f, v, e.span),
            TermKind::Index(f, k) => return self.index(f, k, e.span),
            TermKind::Field(a, false, n) => return self.field(a, n, e.span),
            TermKind::Prefix(op @ ("#" | "!" | "-"), a) => ExprKind::Prefix(op, Box::new(self.as_model(a)?)),
            TermKind::Chain(a, v) => return self.chain(a, v, e.span),
            TermKind::If(c, a, b) => {
                let (yes, no) = if let TermKind::Prefix("!", c) = &c.kind { (vec![], situations(c)) } else { (situations(c), vec![]) };
                let v = [self.as_model(c)?, self.under(yes, a)?, self.under(no, b)?];
                return Some(apply("if", v.into(), e.span));
            }
            TermKind::Is(m, p) => return self.is_in(m, p, e.span),
            TermKind::Cast(a, to) => return self.cast(a, to, e.span),
            TermKind::Let(p, a, b) => match &p.kind {
                TermKind::Name(n) => {
                    let around = self.without(std::slice::from_ref(n));
                    self.lets.push((Name { span: p.span, text: n.clone() }, (**a).clone()));
                    let b = self.as_model(b);
                    self.lets.pop();
                    self.known_in = around;
                    ExprKind::Where(Box::new(b?), vec![(Name { span: p.span, text: n.clone() }, self.as_model(a)?)])
                }
                _ => return self.not_yet(p.span, "a pattern in `let`"),
            },
            TermKind::Text(_) => {
                self.t.names.refused(e.span, "a text is written in a line of its own", "`fun name: N = \"..\"`, and `name` here");
                return None;
            }
            _ => return self.not_yet(e.span, "this form of term, which speaks to the program and not of the models"),
        };
        Some(model::Expr { span: e.span, kind })
    }
    fn not_yet<T>(&mut self, span: Span, what: &str) -> Option<T> {
        self.t.names.refused(span, what, "a `fun` or a `prim`, and its name here");
        None
    }
    fn all(&mut self, v: &[Term]) -> Option<Vec<model::Expr>> {
        v.iter().map(|e| self.as_model(e)).collect()
    }

    fn name(&mut self, n: &str, e: &Term) -> Option<model::Expr> {
        if self.t.lookup(n).is_none() {
            if let Some((what, write)) = divides(n).filter(|_| !self.t.names.funs.contains_key(n)) {
                self.t.names.refused(e.span, what, write);
                return None;
            }
            if let Some(h) = self.holder(e) {
                return self.held(h, &[], e);
            }
            let part = self.t.names.places.at(e.span);
            if self.holders.twice.iter().any(|(p, m)| m == n && p.starts_with(part)) {
                self.t.names.refused(e.span, format!("two roles have `{n}`, and they are not the same"), "another name in one of the two");
                return None;
            }
        }
        Some(model::Expr { span: e.span, kind: ExprKind::Name(n.into()) })
    }

    fn call(&mut self, f: &Term, v: &[Term], span: Span) -> Option<model::Expr> {
        if let TermKind::Field(m, _, n) = &f.kind {
            if self.machine(m).is_some() {
                self.t.names.refused(n.span, "a question to a machine with values", "what the machine remembers, as `m[k].name`, and a `fun` of it");
                return None;
            }
        }
        if let (TermKind::Name(n), [x]) = (&f.kind, v) {
            if matches!(&**n, "text" | "form_name") && self.t.lookup(n).is_none() {
                return self.text(n, f, x, span);
            }
        }
        let args = self.all(v)?;
        Some(model::Expr { span, kind: ExprKind::Apply(Box::new(self.as_model(f)?), args) })
    }

    // A value seen in another sort.

    /// `text(x)`, `form_name(x)`: what a line of this wiring calls so; what a role has by this name, where it fits; else the text of the value, or
    /// the name of its constructor.
    fn text(&mut self, named: &str, f: &Term, x: &Term, span: Span) -> Option<model::Expr> {
        let x = self.as_model(x)?;
        let part = self.t.names.places.at(f.span).to_string();
        let here: Vec<&Decl> = self.t.names.funs.get(named).into_iter().flatten().filter(|d| part.is_empty() || d.of.iter().any(|p| p.starts_with(&part))).collect();
        let (some, own) = (!here.is_empty(), here.iter().any(|d| matches!(d.what, What::Map(_)) && d.own.contains(&part)));
        let theirs = model::Expr { span, kind: ExprKind::Apply(Box::new(model::Expr { span: f.span, kind: ExprKind::Name(named.into()) }), vec![x.clone()]) };
        if own || some && !self.sorts_of(&theirs)?.1.is_empty() {
            return Some(theirs);
        }
        let from = self.one_sort(&x)?;
        let strings: Vec<Id> = self.holders.plain.iter().filter(|(_, t)| *t == "String").map(|(i, _)| *i).collect();
        if matches!(from, Sort::Name(i) if strings.contains(&i)) {
            self.t.names.refused(span, "this is a text already, and its text would have quotes around it", "the value itself");
            return None;
        }
        if strings.is_empty() {
            self.t.names.refused(span, "the text of a value, or the name of its form, is of a sort for which the program has a `String`, and there is none here", "`rust N = String`");
            return None;
        }
        if named == "form_name" {
            if !matches!(from, Sort::Name(i) if self.t.names.core.sorts[i].cons.is_some()) {
                self.t.names.refused(span, "only a value of a `struct` has a form with a name", "`text(x)`; or a `prim`");
                return None;
            }
            let name = format!("form of {}", self.t.names.core.sort(&from));
            strings.into_iter().for_each(|i| self.seen(&name, &from, Sort::Name(i), Seen::Form, span));
            return Some(apply(&name, vec![x], span));
        }
        if self.has_no_text(&from, &mut vec![]) {
            self.t.names.refused(span, "a map, or something opaque, has no text", "the text of what is in it");
            return None;
        }
        let name = format!("text of {}", self.t.names.core.sort(&from));
        strings.into_iter().for_each(|i| self.seen(&name, &from, Sort::Name(i), Seen::Text, span));
        Some(apply(&name, vec![x], span))
    }
    fn has_no_text(&self, s: &Sort, over: &mut Vec<Id>) -> bool {
        match s {
            Sort::Map(..) => true,
            Sort::List(e) | Sort::Set(e, _) => self.has_no_text(e, over),
            Sort::Name(i) if over.contains(i) => false,
            Sort::Name(i) => {
                over.push(*i);
                let of = self.t.names.core.sorts[*i].cons.iter().flatten().flat_map(|c| &c.fields);
                self.holders.opaque.contains(i) || of.into_iter().any(|f| self.has_no_text(&f.1, over))
            }
            _ => false,
        }
    }
    /// `x as S`
    fn cast(&mut self, x: &Term, to: &written::Ty, span: Span) -> Option<model::Expr> {
        let said = self.t.names.messages.len();
        let to = sort(self.t.names, to);
        if to == Sort::Any || self.t.names.messages.len() > said {
            return None;
        }
        let x = self.as_model(x)?;
        let from = self.one_sort(&x)?;
        if from == to || (&from, &to) == (&POS, &NAT) {
            return Some(x);
        }
        let list = |s: &Sort| if let Sort::List(e) = &to { **e == *s } else { false };
        let is_nat = from == NAT || from == POS;
        // A sort of the program is `Nat` itself where an `alias` of a wiring around says so.
        if is_nat && list(&NAT) {
            return Some(model::Expr { span, kind: ExprKind::List(vec![x]) });
        }
        let (given, how) = match &to {
            _ if to == NAT && self.is_number(&from) => (from.clone(), Seen::Nat),
            Sort::List(n) if is_nat && self.is_number(n) => (NAT, Seen::IfItFits),
            _ if self.is_one_type(&from, &to) => (from.clone(), Seen::Same),
            _ => match (self.bytes(&from), self.bytes(&to), &to) {
                (Some(Bytes::Just(_)), Some(many @ (Bytes::Many | Bytes::Shared)), _) => (from.clone(), Seen::AllBytes(many)),
                (Some(Bytes::Many | Bytes::Shared), None, Sort::List(k)) => match self.bytes(k) {
                    Some(Bytes::Just(n)) => (from.clone(), Seen::IfSoLong(n)),
                    _ => return self.no_cast(&from, &to, span),
                },
                _ => return self.no_cast(&from, &to, span),
            },
        };
        let core = &self.t.names.core;
        let name = format!("{} as {}", core.sort(&given), core.sort(&to));
        self.seen(&name, &given, to, how, span);
        Some(apply(&name, vec![x], span))
    }
    fn is_number(&self, s: &Sort) -> bool {
        matches!(s, Sort::Name(i) if self.holders.plain.get(i).is_some_and(|t| matches!(&**t, "u8" | "u16" | "u32" | "u64")))
    }
    fn bytes(&self, s: &Sort) -> Option<Bytes> {
        if let Sort::Name(i) = s { self.holders.plain.get(i).and_then(|t| Bytes::of(t)) } else { None }
    }
    /// Two sorts of one type of the program, a text or bytes.
    fn is_one_type(&self, a: &Sort, b: &Sort) -> bool {
        let of = |s: &Sort| if let Sort::Name(i) = s { self.holders.plain.get(i) } else { None };
        of(a).is_some_and(|t| of(b) == Some(t) && (t == "String" || Bytes::of(t).is_some()))
    }
    fn no_cast(&mut self, from: &Sort, to: &Sort, span: Span) -> Option<model::Expr> {
        let core = &self.t.names.core;
        let (a, b) = (core.sort(from), core.sort(to));
        let write = match (self.is_number(from), self.is_number(to)) {
            _ if matches!((self.bytes(from), self.bytes(to)), (Some(Bytes::Many | Bytes::Shared), Some(Bytes::Just(_)))) => format!("`as List({b})`: the bytes, or nothing where they are not as many"),
            (false, true) if *from == NAT || *from == POS => format!("`as List({b})`: the number, or nothing where it does not fit"),
            (true, true) => format!("`as Nat as List({b})`: the number, or nothing where it does not fit"),
            _ => "`x as Nat`, of a sort `rust N = u16` (`u8`, `u32`, `u64`); `n as List(N)`; one text, or one type of bytes, as another; `[u8; N]` as bytes of any length, and those as `List(N)`; or a `prim`".into(),
        };
        self.t.names.refused(span, format!("`as` does not make a `{b}` of a `{a}`"), write);
        None
    }
    /// The map from this sort to that one, made the first time. Several may have one name: what is wanted of them tells which.
    fn seen(&mut self, name: &str, from: &Sort, to: Sort, how: Seen, span: Span) {
        let is = |d: &Decl| d.params == [from.clone()] && d.result == to;
        if self.t.names.funs.get(name).is_some_and(|v| v.iter().any(is)) {
            return;
        }
        let before = self.t.names.funs.remove(name).unwrap_or_default();
        let i = add_map(self.t.names, name, span, vec![from.clone()], to);
        self.t.names.funs.entry(name.into()).or_default().splice(0..0, before);
        self.holders.seen.borrow_mut().insert(i, (how, false));
    }

    /// The term as built, with the names of each `let` around it, and the sorts that it can have.
    fn sorts_of(&mut self, e: &model::Expr) -> Option<(usize, Vec<Sort>)> {
        let (mut e, all) = (e.clone(), std::mem::take(&mut self.lets));
        for (k, (n, a)) in all.iter().enumerate().rev() {
            self.lets = all[..k].to_vec();
            let a = self.as_model(a);
            self.lets.clear();
            let Some(a) = a else { break };
            e = model::Expr { span: e.span, kind: ExprKind::Where(Box::new(e), vec![(n.clone(), a)]) };
        }
        self.lets = all;
        let n = self.t.build(&e);
        Some((n, self.t.infer(n).to_vec()))
    }
    /// Its sort, where it can have only one.
    fn one_sort(&mut self, e: &model::Expr) -> Option<Sort> {
        let (n, can) = self.sorts_of(e)?;
        match &can[..] {
            [s] if *s != Sort::Any => return Some(s.clone()),
            [_, ..] if can.iter().all(|s| *s == POS || *s == NAT) => return Some(NAT),
            [] => drop(self.t.finish(n, &Sort::Any)),
            _ => self.t.names.refused(e.span, "this can be of several sorts, and which one is not said", "a `fun` with its sort, and its name here"),
        }
        None
    }

    /// Signs of one row group from the left, `|>` from the right.
    fn chain(&mut self, a: &Term, v: &[(&'static str, Term)], span: Span) -> Option<model::Expr> {
        if let [("in", b)] = v {
            if let Some((h, first)) = self.rows_of(b) {
                return self.has(h, first, a, b, span);
            }
        }
        let all: Vec<model::Expr> = std::iter::once(a).chain(v.iter().map(|x| &x.1)).map(|e| self.as_model(e)).collect::<Option<_>>()?;
        let two = |op: &'static str, a: model::Expr, b: model::Expr| model::Expr { span: a.span.to(b.span), kind: ExprKind::Chain(Box::new(a), vec![(op, b)]) };
        let mut all = all.into_iter();
        if v.iter().all(|x| x.0 == "|>") {
            return all.rev().reduce(|r, l| two("|>", l, r));
        }
        let first = all.next()?;
        Some(v.iter().zip(all).fold(first, |l, (x, r)| two(x.0, l, r)))
    }

    // What is read of tables and machines.

    fn holder(&self, e: &Term) -> Option<Holder> {
        match &e.kind {
            // In a line of `log`, a table or a machine is `log.x`: `x` alone is that of the wiring around it.
            TermKind::Name(n) if self.t.lookup(n).is_none() && n.starts_with(self.t.names.places.at(e.span)) => self.holders.called(n),
            _ => None,
        }
    }
    /// `t`, or `t[k]` where it has more keys than these: all its rows, or those whose keys begin so.
    fn rows_of<'e>(&self, e: &'e Term) -> Option<(Holder, &'e [Term])> {
        let (name, first) = if let TermKind::Index(f, k) = &e.kind { (&**f, &k[..]) } else { (e, &[][..]) };
        self.holder(name).filter(|h| self.holders.keys(*h).len() > first.len()).map(|h| (h, first))
    }
    /// `m` or `m[k]`: the machine, and its keys as written.
    fn machine<'e>(&self, e: &'e Term) -> Option<(Id, &'e [Term])> {
        let (name, keys) = if let TermKind::Index(f, k) = &e.kind { (&**f, &k[..]) } else { (e, &[][..]) };
        if let Some(Holder::Machine(m)) = self.holder(name) { Some((m, keys)) } else { None }
    }

    fn index(&mut self, f: &Term, k: &[Term], span: Span) -> Option<model::Expr> {
        if let Some(h) = self.holder(f) {
            return self.held(h, k, f);
        }
        let k = self.all(k)?;
        Some(model::Expr { span, kind: ExprKind::Apply(Box::new(self.as_model(f)?), k) })
    }
    fn held(&mut self, h: Holder, keys: &[Term], e: &Term) -> Option<model::Expr> {
        let Holder::Table(t) = h else {
            self.t.names.fault(e.span, "a machine is not a value", "what it remembers, as `m[k].name`");
            return None;
        };
        let table = &self.holders.tables[t];
        let name = self.read(format!("{}[]", table.name), table.keys.clone(), table.value.clone(), Read::Row(t));
        self.at_keys(name, h, keys, e.span)
    }
    /// A read at these keys, which must be as many as there are.
    fn at_keys(&mut self, name: String, h: Holder, keys: &[Term], span: Span) -> Option<model::Expr> {
        let wanted = self.holders.keys(h).len();
        if keys.len() != wanted {
            self.t.names.fault(span, format!("this has {wanted} keys, and here are {}", keys.len()), "");
            return None;
        }
        Some(apply(&name, self.all(keys)?, span))
    }

    /// `m[k].x`: what the machine remembers under this name; of any other value, the field of its sort.
    fn field(&mut self, a: &Term, n: &Name, span: Span) -> Option<model::Expr> {
        let Some((m, keys)) = self.machine(a) else { return Some(apply(&n.text, vec![self.as_model(a)?], span)) };
        if let Some((_, all)) = self.known_in.iter().rev().find(|k| k.0 == *a).cloned() {
            return self.field_in(m, keys, &all, n, span);
        }
        let known = &self.holders.machines[m];
        let p = &known.process;
        let Some(at) = p.params.iter().position(|i| self.t.names.core.vars[*i].0 == n.text) else {
            let write = "one of the names between the brackets of its process; or, in a `question`, `m.x if m is P else ..` for one that its process `P` has";
            self.t.names.fault(n.span, format!("`{}` does not remember `{}`", p.name, n.text), write);
            return None;
        };
        let i = p.params[at];
        if !p.body.reads().contains(&i) && !told_reads(&p.told).contains(&i) {
            self.t.names.refused(n.span, format!("`{}` never reads `{}` itself, so nothing keeps it", p.name, n.text), "a word that says it, and a table");
            return None;
        }
        let name = self.read(format!("{}.{}", known.name, n.text), known.keys.clone(), self.t.names.core.sort_of(i), Read::Remembers(m, at));
        self.at_keys(name, Holder::Machine(m), keys, span)
    }

    // The situation that a machine is in.

    /// `m is P`
    fn is_in(&mut self, m: &Term, p: &Name, span: Span) -> Option<model::Expr> {
        let Some((id, keys)) = self.machine(m) else {
            self.t.names.fault(m.span, "only a machine is in a situation", "`m is P`, where `P` is a process of its role; of a value, `==` or the question of a constructor");
            return None;
        };
        let at = self.situation(id, p)?;
        let known = &self.holders.machines[id];
        let name = self.read(format!("{} is {p}", known.name), known.keys.clone(), Sort::Bool, Read::Is(id, at));
        self.at_keys(name, Holder::Machine(id), keys, span)
    }
    fn situation(&mut self, m: Id, p: &Name) -> Option<Id> {
        let known = &self.holders.machines[m];
        let at = known.all.iter().position(|q| q.name == p.text);
        if at.is_none() {
            let all: Vec<String> = known.all.iter().map(|q| format!("`{}`", q.name)).collect();
            self.t.names.fault(p.span, format!("the role of `{}` has no process `{p}`", known.name), format!("one of {}", all.join(", ")));
        }
        at
    }
    /// `m.x`, where `m` is in one of these: each of them has an `x`, of one sort.
    fn field_in(&mut self, m: Id, keys: &[Term], all: &[Name], n: &Name, span: Span) -> Option<model::Expr> {
        let one_of: Vec<Id> = all.iter().map(|p| self.situation(m, p)).collect::<Option<_>>()?;
        let known = &self.holders.machines[m];
        let param = |p: &Id| known.all[*p].params.iter().copied().find(|i| self.t.names.core.vars[*i].0 == n.text);
        let params: Vec<Option<Id>> = one_of.iter().map(param).collect();
        let without = |i: &Option<Id>| i.is_none_or(|i| params[0].is_none_or(|first| self.t.names.core.vars[i] != self.t.names.core.vars[first]));
        if let Some(k) = params.iter().position(without) {
            let what = format!("`{}` has no `{}`{}", all[k], n.text, if k > 0 { format!(" as `{}` has it", all[0]) } else { String::new() });
            self.t.names.fault(n.span, what, "one of the names between the brackets of that process");
            return None;
        }
        let param = params[0]?;
        let names: Vec<&str> = all.iter().map(|p| &*p.text).collect();
        let name = self.read(format!("{}.{} in {}", known.name, n.text, names.join(" ")), known.keys.clone(), self.t.names.core.sort_of(param), Read::In { machine: m, one_of, param });
        self.at_keys(name, Holder::Machine(m), keys, span)
    }
    /// This term, where these are known.
    fn under(&mut self, more: Vec<(Term, Vec<Name>)>, e: &Term) -> Option<model::Expr> {
        let before = self.known_in.len();
        self.known_in.extend(more);
        let e = self.as_model(e);
        self.known_in.truncate(before);
        e
    }
    /// Within it these names are other values, and `m[k]` another machine. Gives what was known before.
    fn without(&mut self, names: &[String]) -> Vec<(Term, Vec<Name>)> {
        let before = self.known_in.clone();
        self.known_in.retain(|k| !names.iter().any(|n| may_say(&k.0, n)));
        before
    }

    fn has(&mut self, h: Holder, first: &[Term], key: &Term, holder: &Term, span: Span) -> Option<model::Expr> {
        let name = format!("in {}", self.whole(h, holder)?);
        let name = self.read(name, self.holders.keys(h).to_vec(), Sort::Bool, Read::Has(h));
        let rest = if let TermKind::Tuple(v) = &key.kind { &v[..] } else { std::slice::from_ref(key) };
        self.at_keys(name, h, &[first, rest].concat(), span)
    }
    fn keys(&mut self, h: Holder, first: &[Term], holder: &Term) -> Option<model::Expr> {
        let whole = self.whole(h, holder)?;
        let (given, [last]) = self.holders.keys(h).split_at(first.len()) else { return self.not_yet(holder.span, "`for` through something with several keys more than are given") };
        let name = self.read(format!("keys of {whole} {}", first.len()), given.to_vec(), Sort::Set(Box::new(last.clone()), true), Read::Keys(h));
        Some(apply(&name, self.all(first)?, holder.span))
    }
    /// The name of what is there for some keys only.
    fn whole(&mut self, h: Holder, e: &Term) -> Option<String> {
        match h {
            Holder::Table(t) => Some(self.holders.tables[t].name.clone()),
            Holder::Machine(m) if self.holders.machines[m].made => Some(self.holders.machines[m].name.clone()),
            Holder::Machine(_) => {
                self.t.names.refused(e.span, "this machine is there for every key at any time: nothing says for which it was ever used", "a set that a machine or a table keeps");
                None
            }
        }
    }

    // `{t for p in s when c}`

    fn each(&mut self, list: bool, what: &Term, mods: &[written::Mod], span: Span) -> Option<model::Expr> {
        let (base, lets) = (self.t.scope.len(), self.lets.clone());
        self.lets_said_in(what, mods);
        let from = self.t.scope.len();
        let mut made = vec![];
        mods.iter().for_each(|m| if let written::Mod::For(p, _) = m { names_of(p, &mut made) });
        let around = self.without(&made);
        self.lets.retain(|l| !made.contains(&l.0.text));
        let mods = self.mods(mods);
        let what = if mods.is_some() { self.term(what, &Sort::Any) } else { None };
        self.t.scope.truncate(from);
        (self.known_in, self.lets) = (around, lets);
        let given = mods.as_ref().zip(what.as_ref()).map(|(m, w)| self.taken_from_around(m, w));
        let names: Vec<model::Expr> = given.iter().flatten().filter_map(|i| self.t.scope.iter().rev().find(|s| s.1 == *i)).map(|s| model::Expr { span, kind: ExprKind::Name(s.0.clone()) }).collect();
        self.t.scope.truncate(base);
        let (mods, what, given) = (mods?, what?, given?);
        let of = Box::new(what.sort.clone());
        let result = if list { Sort::List(of) } else { Sort::Set(of, true) };
        let sorts = self.t.names.core.sorts_of(&given);
        let name = self.read(format!("each {}", self.t.names.core.funs.len()), sorts, result, Read::Each { given, mods, what, list });
        Some(if names.is_empty() { model::Expr { span, kind: ExprKind::Name(name) } } else { apply(&name, names, span) })
    }
    /// What is gathered is worked out apart, and is given the names around it that it reads: those of a `let` too, each with its one sort.
    fn lets_said_in(&mut self, what: &Term, mods: &[written::Mod]) {
        let all = self.lets.clone();
        let is_said = |n: &str| says(what, n) || mods.iter().any(|m| says_in(m, n));
        for (k, (n, a)) in all.iter().enumerate() {
            // Of two by one name the inner one is meant.
            if !is_said(&n.text) || all[k + 1..].iter().any(|l| l.0.text == n.text) {
                continue;
            }
            self.lets = all[..k].to_vec();
            let sort = self.sort_alone(a);
            self.t.enter(&n.text, sort);
        }
        self.lets = all.into_iter().filter(|l| !is_said(&l.0.text)).collect();
    }
    /// The sort of a term that is printed where it stands: what is made to find it goes again. One with something wrong in it says so there.
    fn sort_alone(&mut self, a: &Term) -> Sort {
        let before = self.t.names.core.funs.len();
        let sort = self.as_model(a).and_then(|a| self.one_sort(&a)).unwrap_or(Sort::Any);
        if self.t.names.core.funs.len() > before {
            let names = &mut *self.t.names;
            names.core.funs.truncate(before);
            names.funs.values_mut().for_each(|v| v.retain(|d| !matches!(d.what, What::Map(i) if i >= before)));
            names.funs.retain(|_, v| !v.is_empty());
            self.reads.retain(|i, _| *i < before);
            self.holders.seen.borrow_mut().retain(|i, _| *i < before);
        }
        sort
    }
    /// The names that it reads and does not make itself.
    fn taken_from_around(&self, mods: &[Mod], what: &E) -> Vec<Id> {
        let read = mods.iter().flat_map(|m| free(m.term())).chain(free(what));
        let around: BTreeSet<Id> = self.t.scope.iter().map(|s| s.1).collect();
        read.filter(|i| around.contains(i)).collect::<BTreeSet<_>>().into_iter().collect()
    }

    /// A map with no equations that stands for something read, made the first time.
    fn read(&mut self, name: String, params: Vec<Sort>, result: Sort, what: Read) -> String {
        if !self.t.names.funs.contains_key(&name) {
            let i = add_map(self.t.names, &name, Span::default(), params, result);
            self.reads.insert(i, what);
        }
        name
    }
}

/// What `m is P`, `m is P || m is Q`, or several such with `&&`, say of each machine.
fn situations(c: &Term) -> Vec<(Term, Vec<Name>)> {
    match &c.kind {
        TermKind::Is(m, p) => vec![((**m).clone(), vec![p.clone()])],
        TermKind::Chain(a, v) if v.iter().all(|x| x.0 == "&&") => std::iter::once(&**a).chain(v.iter().map(|x| &x.1)).flat_map(situations).collect(),
        TermKind::Chain(a, v) if v.iter().all(|x| x.0 == "||") => {
            let all: Option<Vec<(&Term, &Name)>> = std::iter::once(&**a).chain(v.iter().map(|x| &x.1)).map(|t| if let TermKind::Is(m, p) = &t.kind { Some((&**m, p)) } else { None }).collect();
            match all {
                Some(all) if all.iter().all(|x| x.0 == all[0].0) => vec![(all[0].0.clone(), all.iter().map(|x| x.1.clone()).collect())],
                _ => vec![],
            }
        }
        _ => vec![],
    }
}
/// Whether a value is seen in another sort in it: `text(x)`, `x as S`.
pub fn sees(t: &Term) -> bool {
    let of_mod = |m: &written::Mod| match m {
        written::Mod::For(_, t) | written::Mod::When(t) => sees(t),
    };
    match &t.kind {
        TermKind::Cast(..) => true,
        TermKind::Call(f, v) => v.len() == 1 && matches!(&f.kind, TermKind::Name(n) if n == "text" || n == "form_name") || v.iter().any(sees),
        TermKind::List(v) | TermKind::Set(v) | TermKind::Index(_, v) => v.iter().any(sees),
        TermKind::All(_, a, m) => sees(a) || m.iter().any(of_mod),
        TermKind::Field(a, ..) | TermKind::Prefix(_, a) => sees(a),
        TermKind::Chain(a, v) => sees(a) || v.iter().any(|x| sees(&x.1)),
        TermKind::If(a, b, c) => sees(a) || sees(b) || sees(c),
        TermKind::Let(_, a, b) => sees(a) || sees(b),
        _ => false,
    }
}
/// Whether this name is said in the term, in the forms that a wiring takes.
fn says(t: &Term, name: &str) -> bool {
    let any = |v: &[Term]| v.iter().any(|t| says(t, name));
    match &t.kind {
        TermKind::Name(n) => n == name,
        TermKind::Tuple(v) | TermKind::List(v) | TermKind::Set(v) => any(v),
        TermKind::All(_, a, m) => says(a, name) || m.iter().any(|m| says_in(m, name)),
        TermKind::Call(f, v) | TermKind::Index(f, v) => says(f, name) || any(v),
        TermKind::Field(a, ..) | TermKind::Prefix(_, a) | TermKind::Cast(a, _) | TermKind::Is(a, _) => says(a, name),
        TermKind::Chain(a, v) => says(a, name) || v.iter().any(|x| says(&x.1, name)),
        TermKind::If(a, b, c) => says(a, name) || says(b, name) || says(c, name),
        TermKind::Let(_, a, b) => says(a, name) || says(b, name),
        _ => false,
    }
}
fn says_in(m: &written::Mod, name: &str) -> bool {
    match m {
        written::Mod::For(_, t) | written::Mod::When(t) => says(t, name),
    }
}
/// The names in a pattern, and with them its constructors.
fn names_of(p: &Term, out: &mut Vec<String>) {
    match &p.kind {
        TermKind::Name(n) => out.push(n.clone()),
        TermKind::Call(_, v) | TermKind::Tuple(v) => v.iter().for_each(|p| names_of(p, out)),
        _ => {}
    }
}
/// Whether this name stands in the term; also where it is of a form that is not looked into.
fn may_say(t: &Term, name: &str) -> bool {
    match &t.kind {
        TermKind::Name(n) => n == name,
        TermKind::Number(_) => false,
        TermKind::Call(f, v) | TermKind::Index(f, v) => may_say(f, name) || v.iter().any(|t| may_say(t, name)),
        TermKind::Field(a, _, _) => may_say(a, name),
        _ => true,
    }
}

pub fn add_map(names: &mut Names, name: &str, span: Span, params: Vec<Sort>, result: Sort) -> Id {
    let i = names.core.funs.len();
    let plain = name.replace("[]", " row").replace(|c: char| !c.is_ascii_alphanumeric() && c != '_', "_");
    names.core.funs.push(Fun { name: plain, span, params: params.clone(), result: result.clone(), cases: None, told: vec![] });
    names.funs.insert(name.into(), vec![Decl { own: vec![], of: vec![], what: What::Map(i), params, result }]);
    i
}

fn apply(f: &str, args: Vec<model::Expr>, span: Span) -> model::Expr {
    let name = model::Expr { span, kind: ExprKind::Name(f.into()) };
    if args.is_empty() { name } else { model::Expr { span, kind: ExprKind::Apply(Box::new(name), args) } }
}
