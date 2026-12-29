//! What has to be so before a word, as one term: the first values with which all holds, by the finds of the table.
use crate::print::{all, call, constructor, Print, Scope};
use core_lang::mcrl2::cast;
use core_lang::tree::*;
use core_lang::walk::{conjuncts, free};
use std::collections::BTreeSet;
use steps::plan::{Find, How};
use steps::Item;
use text::source::Span;

/// A value written as a term: the variables of `open` that it has get theirs, and the rest must be the same.
pub struct Fit<'c> {
    pub s: Scope<'c>,
    pub open: BTreeSet<Id>,
    /// All that has to hold, each only looked at where those before it do.
    pub when: Vec<String>,
}

/// What a search is in: what came with the word, and the sort of what it all comes to.
pub struct Search<'a> {
    pub came: &'a [String],
    pub result: &'a str,
}

type Next<'a, 'w, 'c> = &'a mut dyn FnMut(&mut Print<'w>, &Scope<'c>) -> String;

impl<'w> Print<'w> {
    /// `next` with the first values for which every item holds, or `none`.
    pub fn items<'c>(&mut self, v: &[Item], s: &Scope<'c>, of: &Search, none: &str, next: Next<'_, 'w, 'c>) -> String {
        let Some((i, rest)) = v.split_first() else { return next(self, s) };
        match i {
            Item::When(c, is) => {
                let (c, then) = (self.term(s, c), self.items(rest, s, of, none, next));
                if *is { format!("if({c}, {then}, {none})") } else { format!("if({c}, {none}, {then})") }
            }
            Item::Let(vars, v) => {
                let v = self.terms(s, v);
                let mut s = s.clone();
                s.names.extend(vars.iter().copied().zip(v));
                self.items(rest, &s, of, none, next)
            }
            Item::Choose { vars, that, finds, span } => {
                if let Some(f) = self.only_one(finds, vars, s, of) {
                    let then = self.items(rest, &f.s, of, none, next);
                    return format!("if({}, {then}, {none})", all(&f.when));
                }
                let (sort, values, list) = self.found(vars, that, finds, *span, s, of);
                self.each(s, (&sort, &list), of.result, none, &mut |p, s, x, more| {
                    let mut s = s.clone();
                    s.names.extend(vars.iter().zip(&values).map(|(i, v)| (*i, format!("{v}({x})"))));
                    p.items(rest, &s, of, more, next)
                })
            }
        }
    }

    /// Where every value is told by the word or by an equation, there is nothing to look through.
    fn only_one<'c>(&mut self, finds: &[Find], vars: &[Id], s: &Scope<'c>, of: &Search) -> Option<Fit<'c>> {
        let told = |f: &Find| matches!(f, Find::Test(_) | Find::Came(..) | Find::Each { how: How::Equal, .. });
        if !finds.iter().all(told) {
            return None;
        }
        let mut f = Fit { s: s.clone(), open: vars.iter().copied().collect(), when: vec![] };
        finds.iter().for_each(|x| self.fits(x, &mut f, of));
        Some(f)
    }
    fn fits(&mut self, x: &Find, f: &mut Fit, of: &Search) {
        match x {
            Find::Test(c) => f.when.push(self.term(&f.s, c)),
            Find::Came(k, e) => self.fit(e, of.came[*k].clone(), f),
            Find::Each { of: e, from, .. } => {
                let from = self.term(&f.s, from);
                self.fit(e, from, f);
            }
            _ => {}
        }
    }

    /// All the values that these variables may have, as a list from the least: its sort, the names of its parts, and the list.
    fn found(&mut self, vars: &[Id], that: &[E], finds: &[Find], span: Span, s: &Scope, of: &Search) -> (String, Vec<String>, String) {
        let sort = self.taken.name("Found");
        let one = self.taken.name("found");
        let parts: Vec<String> = vars.iter().map(|i| self.taken.name(&s.core.vars[*i].0)).collect();
        let fields: Vec<(String, String)> = parts.iter().cloned().zip(vars.iter().map(|i| self.sort(&s.core.vars[*i].1))).collect();
        self.declare(&sort, &[constructor(&one, &fields)]);
        let f = Fit { s: s.clone(), open: vars.iter().copied().collect(), when: vec![] };
        let look = Look { vars, one, sort: format!("FSet({sort})"), that, span };
        let set = self.look(finds, f, &look, of);
        let list = self.list_of(&sort, &set);
        (sort, parts, list)
    }

    /// The set of all that is found, find by find.
    fn look(&mut self, finds: &[Find], mut f: Fit, l: &Look, of: &Search) -> String {
        let Some((x, rest)) = finds.split_first() else {
            if l.vars.iter().any(|i| !f.s.names.contains_key(i) || f.open.contains(i)) {
                return self.refused(l.span, "a value that comes from nowhere", "a set or a list that it is in");
            }
            return format!("{{{}}}", call(&l.one, &f.s.of(l.vars)));
        };
        let span = l.span;
        match x {
            Find::Test(_) | Find::Came(..) | Find::Each { how: How::Equal, .. } => {
                f.when.clear();
                self.fits(x, &mut f, of);
                let when = all(&f.when);
                format!("if({when}, {}, {{}})", self.look(rest, f, l, of))
            }
            Find::Some(v) => {
                f.open.extend(v);
                self.look(rest, f, l, of)
            }
            Find::Either(v) => {
                let ways: Vec<String> = v.iter().map(|w| self.look(&[&w[..], rest].concat(), Fit { s: f.s.clone(), open: f.open.clone(), when: vec![] }, l, of)).collect();
                format!("({})", ways.join(" + "))
            }
            Find::Each { how: How::In, of: e, from } => {
                let (sort, list) = self.elements(&f.s, from);
                self.through(e, (sort, list), rest, f, l, of)
            }
            Find::Each { how, of: e, from } => {
                let top = self.number(&f.s, from);
                let below = self.below(&if *how == How::Less { top } else { format!("({top} + 1)") });
                self.through(&as_nat(e), ("Nat".into(), below), rest, f, l, of)
            }
            // The keys that the conditions tell from the others are among all of them; then all that has to hold is asked again.
            Find::All(i) | Find::Near(i, ..) => {
                let e = f.s.core.read(*i, span);
                let sort = self.sort(&e.sort);
                let values = format!("[{}]", self.values(&e.sort, span).join(", "));
                let again: Vec<Find> = if matches!(x, Find::Near(..)) { l.that.iter().flat_map(conjuncts).map(Find::Test).collect() } else { vec![] };
                self.through(&e, (sort, values), &[rest, &again].concat(), f, l, of)
            }
            Find::Asked(..) => self.look(rest, f, l, of),
            Find::Endless(i) => {
                let name = f.s.core.vars[*i].0.clone();
                self.refused(span, format!("`{name}` comes from nowhere"), "a set or a list that it is in")
            }
        }
    }

    /// Each element of the list, written as this term.
    fn through(&mut self, e: &E, (sort, list): (String, String), rest: &[Find], f: Fit, l: &Look, of: &Search) -> String {
        self.each(&f.s, (&sort, &list), &l.sort, "{}", &mut |p, s, x, more| {
            let mut one = Fit { s: s.clone(), open: f.open.clone(), when: vec![] };
            p.fit(e, x.into(), &mut one);
            let when = all(&one.when);
            format!("(if({when}, {}, {{}}) + {more})", p.look(rest, one, l, of))
        })
    }

    /// A number as `Nat`; one below nothing is 0, for there is none below it.
    fn number(&mut self, s: &Scope, e: &E) -> String {
        let text = self.term(s, e);
        match &e.sort {
            Sort::Num(Num { low: Low::Int, .. }) => format!("if({text} < 0, 0, Int2Nat({text}))"),
            Sort::Num(_) => cast(text, &e.sort, &NAT),
            _ => self.refused(e.span, "all that is less than this", "a set or a list that it is in"),
        }
    }

    /// `text` is the value that is written as `e`.
    pub fn fit(&mut self, e: &E, text: String, f: &mut Fit) {
        if !free(e).iter().any(|i| f.open.contains(i)) {
            let e = self.term(&f.s, e);
            f.when.push(format!("{e} == {text}"));
            return;
        }
        match &e.kind {
            Kind::Var(i) => {
                f.open.remove(i);
                f.s.names.insert(*i, text);
            }
            Kind::Con(i, k, v) => {
                let c = &self.w.core.sorts[*i].cons.as_ref().expect("it has constructors")[*k];
                f.when.push(format!("{}({text})", crate::sort::made_by(c)));
                v.iter().zip(&c.fields).for_each(|(e, field)| self.fit(e, format!("{}({text})", field.0.as_deref().unwrap_or("_")), f));
            }
            Kind::Cast(a) => {
                match (&e.sort, &a.sort) {
                    (Sort::Num(Num { low: Low::Int, .. }), Sort::Num(Num { low: Low::Nat, .. })) => f.when.push(format!("{text} >= 0")),
                    (Sort::Num(_), Sort::Num(Num { low: Low::Pos, .. })) => f.when.push(format!("{text} > 0")),
                    _ => {}
                }
                let text = cast(text, &e.sort, &a.sort);
                self.fit(a, text, f);
            }
            Kind::List(v) => {
                f.when.push(format!("#{text} == {}", v.len()));
                v.iter().enumerate().for_each(|(k, e)| self.fit(e, format!("({text} . {k})"), f));
            }
            Kind::Op(Op::First, v) => {
                f.when.push(format!("{text} != []"));
                self.fit(&v[0], format!("head({text})"), f);
                self.fit(&v[1], format!("tail({text})"), f);
            }
            _ => drop(self.refused(e.span, "a value cannot be told from this term here", "variables, constructors and lists alone")),
        }
    }
}

/// What is looked for: the variables, the constructor of all their values as one, the sort of the set of these, and what has to hold.
struct Look<'a> {
    vars: &'a [Id],
    one: String,
    sort: String,
    that: &'a [E],
    span: Span,
}

/// The term as a `Nat`: what is counted from nothing is one.
fn as_nat(e: &E) -> E {
    expr(e.span, NAT, Kind::Cast(e.clone()))
}
