//! Terms as Rust. The parts are printed in the order written, for each place that a fault can name gets its number when
//! it is first met.
use super::body::{bare, Body};
use super::key::key;
use super::sort::copied;
use super::{list_of, Given};
use crate::low::Do;
use core_lang::elsewhere::elsewhere;
use core_lang::tree::{Low as Range, *};
use core_lang::walk::{calls, finite, free};
use std::collections::BTreeSet;
use text::source::Span;

/// One equation that is for every value: no fault says that none fits.
pub fn is_simple(c: &[Case]) -> bool {
    matches!(c, [c] if c.when.is_none() && c.with.iter().all(|p| matches!(p, Pattern::Var(_))))
}

impl Body<'_, '_> {
    /// The value itself.
    ///
    /// The parts are worked out in the order written. A value goes to the last that reads it; one that is read twice in what is
    /// not just made of its parts can be lent there meanwhile, so it stays.
    pub fn own(&mut self, e: &E) -> String {
        match &e.kind {
            Kind::Var(_) | Kind::List(_) | Kind::Set(_) | Kind::Con(..) | Kind::Cast(_) | Kind::If(..) | Kind::Let(..) => self.own_of(e),
            Kind::Some(..) | Kind::Such(..) | Kind::Map(..) => self.many_times(|b| b.own_of(e)),
            _ => {
                let read = free(e);
                let root = |i: &Id| self.scope.of.get(i).map(|n| n.root().to_string());
                let roots: Vec<Option<String>> = read.iter().map(root).collect();
                let twice: Vec<Id> = read.iter().zip(&roots).filter(|(_, r)| r.is_some() && roots.iter().filter(|x| x == r).count() > 1).map(|x| *x.0).collect();
                self.before(twice, |b| b.own_of(e))
            }
        }
    }
    fn own_of(&mut self, e: &E) -> String {
        match &e.kind {
            Kind::Var(i) => self.variable(*i, e),
            Kind::Bool(b) => b.to_string(),
            Kind::Num(n) if e.sort == INT => format!("rt::Int::new(false, {n})"),
            Kind::Num(n) => format!("{n}{}", self.m.sort(&e.sort)),
            Kind::List(v) if v.is_empty() => self.empty(&e.sort),
            Kind::List(v) => format!("vec![{}]", self.many(v)),
            Kind::Set(v) if v.is_empty() => self.empty(&e.sort),
            Kind::Set(v) => format!("rt::Set::from([{}])", self.many(v)),
            Kind::Con(s, k, v) => {
                let one = |(j, x): (usize, String)| if self.m.is_boxed(*s, *k, j) { format!("Box::new({x})") } else { x };
                let v: Vec<String> = self.each(v).into_iter().enumerate().map(one).collect();
                format!("{}{}", self.m.constructor(*s, *k), list_of(&v))
            }
            Kind::Field(by, a, n) => self.field(by, a, n, e.span) + if copied(&e.sort) { "" } else { ".clone()" },
            Kind::Made(by, a, _) => self.made(by, a),
            Kind::Call(f, v) if self.m.lends(*f) => self.call(*f, v, e.span) + ".clone()",
            Kind::Call(f, v) => self.call(*f, v, e.span),
            Kind::Op(op, v) => self.sign(e, *op, v),
            Kind::Cast(a) => self.cast(a, &e.sort, e.span),
            Kind::If(c, a, b) => {
                let c = self.before([free(a), free(b)].concat(), |x| x.own(c));
                format!("(if {} {{ {} }} else {{ {} }})", bare(&c), self.own(a), self.own(b))
            }
            Kind::Let(i, a, b) => {
                let a = self.before(free(b), |x| x.own(a));
                format!("{{ let {} = {a}; {} }}", self.name(*i, false), self.own(b))
            }
            Kind::Some(v, b) => self.exists(v, b),
            Kind::Such(i, b) => self.such(*i, b),
            Kind::Map(v, b) => self.map(v, b, e.span),
            Kind::At(f, k) if k.is_empty() => {
                let t = format!("({}).elsewhere({})", self.lend(f), self.m.at(e.span));
                self.tried(t)
            }
            Kind::At(f, k) => {
                let t = format!("({}).at({}, {})", self.lend(f), self.lend_key(k), self.m.at(e.span));
                self.tried(t)
            }
            Kind::Put(f, k, v) if self.is_new(f) => {
                let t = format!("({}).with({}, {}, {})", self.own(f), key(self.each(k)), self.own(v), self.m.at(e.span));
                self.tried(t)
            }
            Kind::Put(f, k, v) => {
                let t = format!("({}).put({}, {}, {})", self.lend(f), key(self.each(k)), self.own(v), self.m.at(e.span));
                self.tried(t)
            }
        }
    }

    /// A call that can stop the function.
    pub fn tried(&mut self, t: String) -> String {
        self.stops = true;
        t + "?"
    }

    pub fn each<'e>(&mut self, v: impl IntoIterator<Item = &'e E>) -> Vec<String> {
        let v: Vec<&E> = v.into_iter().collect();
        let after = |k: usize| v[k + 1..].iter().flat_map(|e| free(e)).collect::<Vec<_>>();
        v.iter().enumerate().map(|(k, e)| self.before(after(k), |b| b.own(e))).collect()
    }
    pub fn many(&mut self, v: &[E]) -> String {
        self.each(v).join(", ")
    }
    /// The value where it is copied, else a reference to it.
    pub fn given(&mut self, e: &E) -> String {
        if copied(&e.sort) { self.own(e) } else { self.lend(e) }
    }
    /// The same, where a list may be only a part of one.
    pub fn seen(&mut self, e: &E) -> String {
        self.part(e).unwrap_or_else(|| self.given(e))
    }
    /// A reference to the value; what the world keeps is lent as it stands. Not for what goes on while the world changes.
    pub fn lend(&mut self, e: &E) -> String {
        match &e.kind {
            Kind::Call(f, v) if self.m.lends(*f) => self.call(*f, v, e.span),
            Kind::Field(by, a, n) if !copied(&e.sort) => self.field(by, a, n, e.span),
            Kind::At(f, k) if !k.is_empty() && !copied(&e.sort) => {
                let t = format!("({}).see({}, {})", self.lend(f), self.lend_key(k), self.m.at(e.span));
                format!("&*{}", self.tried(t))
            }
            _ => self.refer(e),
        }
    }
    pub fn lend_key(&mut self, k: &[E]) -> String {
        match k {
            [k] if !copied(&k.sort) => self.lend(k),
            _ => format!("&{}", key(self.each(k))),
        }
    }

    fn empty(&self, s: &Sort) -> String {
        match s {
            Sort::List(s) if **s != Sort::Any => format!("Vec::<{}>::new()", self.m.sort(s)),
            Sort::Set(s, _) if **s != Sort::Any => format!("rt::Set::<{}>::new()", self.m.sort(s)),
            Sort::Set(..) => "rt::Set::new()".into(),
            _ => "Vec::new()".into(),
        }
    }

    fn field(&mut self, by: &[(usize, usize)], a: &E, name: &str, span: Span) -> String {
        let at = self.m.at(span);
        let t = format!("({}).{}({at})", self.lend(a), self.m.field_of(&a.sort, by, name));
        self.tried(t)
    }

    fn made(&mut self, by: &[usize], a: &E) -> String {
        let Sort::Name(s) = &a.sort else { unreachable!("a constructor makes a sort with a name") };
        let by: Vec<String> = by.iter().map(|k| format!("{} {{ .. }}", self.m.constructor(*s, *k))).collect();
        format!("matches!({}, {})", self.lend(a), by.join(" | "))
    }

    fn call(&mut self, f: Id, v: &[E], span: Span) -> String {
        let mut args: Vec<String> = v.iter().enumerate().map(|(k, e)| if self.m.owns(f, k) { self.taken(e) } else if self.m.takes_parts(f) { self.seen(e) } else { self.given(e) }).collect();
        let (name, cases) = (&self.m.funs[f], &self.m.core.funs[f].cases);
        if self.m.reads_state(f) {
            args.push(self.m.at(span).to_string());
            return self.tried(format!("self.{name}({})", args.join(", ")));
        }
        let is_given = cases.is_none() && !self.m.is_made_here(f);
        if is_given && !self.m.is_given(f) {
            return self.m.refuse(span, "a function that no `prim` declares, and that has no term");
        }
        if is_given && self.m.given == Given::Module {
            return format!("given::{name}({})", args.join(", "));
        }
        if !cases.as_ref().is_some_and(|c| is_simple(c)) {
            args.push(self.m.at(span).to_string());
        }
        self.tried(format!("{name}({})", args.join(", ")))
    }

    // The same value in another sort.

    fn cast(&mut self, a: &E, to: &Sort, span: Span) -> String {
        if let (Sort::Num(from), Sort::Num(n)) = (&a.sort, to) {
            return self.cast_number(a, *from, *n, to, span);
        }
        if self.m.sort(&a.sort) == self.m.sort(to) {
            return self.own(a);
        }
        // What is always empty has the sort that is wanted.
        match &a.kind {
            Kind::List(v) | Kind::Set(v) if v.is_empty() => self.empty(to),
            Kind::Cast(b) => self.cast(b, to, span),
            Kind::If(c, x, y) => {
                let c = self.before([free(x), free(y)].concat(), |b| b.own(c));
                format!("(if {} {{ {} }} else {{ {} }})", bare(&c), self.cast(x, to, span), self.cast(y, to, span))
            }
            _ if self.m.has_any(&a.sort) => self.own(a),
            _ => self.m.refuse(span, "a collection seen in another sort"),
        }
    }

    fn cast_number(&mut self, a: &E, from: Num, n: Num, to: &Sort, span: Span) -> String {
        let (v, s, at) = (self.own(a), self.m.sort(to), self.m.at(span));
        if n.low == Range::Pos && from.low != Range::Pos {
            self.tried(format!("rt::above_0::<{s}>({v}, {at})"))
        } else if self.m.sort(&a.sort) == s {
            v
        } else if n.low == Range::Int {
            format!("rt::Num::int({v})")
        } else if n.wide && from.low != Range::Int {
            format!("({v} as u128)")
        } else {
            self.tried(format!("rt::cast::<{s}>({v}, {at})"))
        }
    }

    // Searches, printed inside a term.

    fn exists(&mut self, vars: &[Id], that: &E) -> String {
        let found = self.inside(vars, that, Do::Exists);
        format!("{{ let mut found = false; {} found }}", found.trim_end_matches(' '))
    }

    fn such(&mut self, i: Id, that: &E) -> String {
        let found = self.inside(&[i], that, Do::Found(vec![i]));
        let s = self.m.sort(self.low.sort(i));
        format!("{{ let mut found = rt::Set::<{s}>::new(); {found} found }}")
    }

    /// The search, in one line.
    fn inside(&mut self, vars: &[Id], that: &E, then: Do) -> String {
        let finds = self.low.search(vars, that, then);
        let around = std::mem::take(&mut self.text);
        self.within(|b| b.all(&finds, 0));
        std::mem::replace(&mut self.text, around).replace('\n', " ")
    }

    // Maps as values.

    /// Where the keys are finitely many, a row for each; where the key is not read, one value; where it is told
    /// from a few others, a row for each of these and one value; else a rule.
    fn map(&mut self, v: &[Id], b: &E, span: Span) -> String {
        let core = self.m.core;
        let sorts = core.sorts_of(v);
        let free: BTreeSet<Id> = free(b).into_iter().collect();
        if sorts.iter().all(|s| finite(core, s)) {
            let (of, b) = self.within(|x| (key(x.names(v, true)), x.own(b)));
            return format!("rt::Map::rows(<{} as rt::All>::all(), |{of}| Ok({b}))", self.m.key(&sorts));
        }
        if !v.iter().any(|i| free.contains(i)) {
            return self.one_value(b);
        }
        let own: Vec<Id> = free.into_iter().filter(|i| !v.contains(i)).collect();
        self.within(|x| x.rule(v, &own, b, &sorts, span))
    }

    fn one_value(&mut self, b: &E) -> String {
        let before = std::mem::take(&mut self.stops);
        let t = self.own(b);
        let (stops, s) = (self.stops, self.m.sort(&b.sort));
        self.stops |= before;
        if stops { format!("rt::Map::same_everywhere((|| -> rt::Ran<{s}> {{ Ok({t}) }})())") } else { format!("rt::Map::same_everywhere(Ok({t}))") }
    }

    /// The rule has values of its own for the variables that it reads; two are the same rule when these are the same.
    fn rule(&mut self, v: &[Id], own: &[Id], b: &E, sorts: &[Sort], span: Span) -> String {
        let mut called = BTreeSet::new();
        calls(b, &mut called);
        if called.iter().any(|f| self.m.reads_state(*f)) {
            return self.m.refuse(span, "a function with keys without end that reads tables or machines, or gathers with `for`, when it is asked");
        }
        let at = self.m.at(span);
        let (mut give, mut with) = (String::new(), String::new());
        for i in own {
            let value = self.own(&self.low.var(*i, span));
            let n = self.name(*i, false);
            give += &format!("let {n} = {value}; ");
            with += &format!("&{n}, ");
        }
        let of = key(self.names(v, true));
        let rule = format!("rt::Map::rule({at}, format!(\"{{:?}}\", ({})), move |{of}: &{}| Ok({}))", with.trim_end(), self.m.key(sorts), self.own(b));
        let (near, Some(far)) = elsewhere(self.m.core, v, &[], b) else {
            let sort = format!("rt::Map<{}, {}>", self.m.key(sorts), self.m.sort(&b.sort));
            self.m.found.rules.borrow_mut().push((sort, span));
            return format!("{{ {give}{rule} }}");
        };
        let (k, s) = (self.m.key(sorts), self.m.sort(&b.sort));
        let (near, far) = (self.keys(sorts.to_vec(), &near, span), self.own(&far));
        format!("{{ {give}let near = (|| -> rt::Ran<rt::Set<{k}>> {{ Ok({near}) }})(); let far = (|| -> rt::Ran<{s}> {{ Ok({far}) }})(); {rule}.told(near, far, {at}) }}")
    }
}
