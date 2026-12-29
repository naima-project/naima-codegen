//! LOW as lines of Rust: one function of the module being printed.
use super::key::{key, part};
use super::name::{clean, Named, Scope};
use super::sort::copied;
use super::{list_of, pad, Module};
use crate::low::{reads, Do, Low};
use core_lang::elsewhere::Near;
use core_lang::tree::{Low as Range, *};
use core_lang::walk::free;
use std::collections::{BTreeMap, BTreeSet};
use steps::Word;
use text::source::Span;

pub struct Body<'r, 'c> {
    pub m: &'r Module<'c>,
    pub low: Low<'c>,
    pub scope: Scope,
    pub text: String,
    /// Whether a term printed since this was put back can stop the function, with a `?`.
    pub stops: bool,
    /// Inside a step: the place that it starts from.
    pub from: Option<usize>,
    /// What the step changes: the machine itself, or a copy where several steps are looked at.
    pub changes: &'static str,
    /// The names of what the machine remembers and of the values of the word: no other variable gets one of them.
    pub kept: BTreeSet<String>,
    /// Those of what the place alone has, by its variables.
    pub at_place: BTreeMap<Id, String>,
    /// Whether nothing of the world changes in this function: what it keeps is lent for as long as is needed.
    pub only_reads: bool,
    /// What is still read after the term that is printed now: every other value that this function made is given away.
    pub after: Vec<Id>,
    /// Inside what may be done again, or be done later: nothing is given away.
    pub again: bool,
}

/// The machine, and the copy of it that a step changes where others may fit too.
pub const ITSELF: &str = "self";
pub const COPY: &str = "state";

impl<'r, 'c> Body<'r, 'c> {
    pub fn new(m: &'r Module<'c>, scope: Scope) -> Body<'r, 'c> {
        Body { m, low: Low::new(m.core), scope, text: String::new(), stops: false, from: None, changes: ITSELF, kept: BTreeSet::new(), at_place: BTreeMap::new(), only_reads: false, after: vec![], again: false }
    }

    pub fn line(&mut self, deep: usize, t: &str) {
        self.text += &pad(deep);
        self.text += t;
        self.text.push('\n');
    }

    /// The names given meanwhile are not in scope after it.
    pub fn within<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let of = self.scope.of.clone();
        let r = work(self);
        self.scope.of = of;
        r
    }

    /// What `work` prints is followed by what reads these.
    pub fn before<T>(&mut self, more: impl IntoIterator<Item = Id>, work: impl FnOnce(&mut Self) -> T) -> T {
        let n = self.after.len();
        self.after.extend(more);
        let r = work(self);
        self.after.truncate(n);
        r
    }
    /// What `work` prints may be done more than once, or not now.
    pub fn many_times<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let again = std::mem::replace(&mut self.again, true);
        let r = work(self);
        self.again = again;
        r
    }
    /// Whether the value of this variable can be given away here: it was made in this function, and nothing after reads it,
    /// nor a reference that leads into it.
    pub fn is_last(&self, n: &Named) -> bool {
        !self.again && !n.reference && !n.part && !self.kept.contains(&n.text) && !self.after.iter().filter_map(|i| self.scope.of.get(i)).any(|x| x.root() == n.text)
    }
    /// The value that a reference to this term leads into, where that has a name.
    fn root(&self, e: &E) -> Option<String> {
        match &e.kind {
            Kind::Var(i) => self.scope.of.get(i).map(|n| n.root().to_string()),
            Kind::Field(_, a, _) | Kind::At(a, _) => self.root(a),
            _ => None,
        }
    }

    /// A name for a value that is no variable of the model: not that of a map, which could not be called while it is in scope.
    pub fn unused(&mut self, n: &str) -> String {
        loop {
            let name = self.scope.unused(n);
            if !self.m.funs.contains(&name) {
                return name;
            }
        }
    }
    /// The name of a variable that gets its value here.
    pub fn name(&mut self, i: Id, reference: bool) -> String {
        // Not the one that it had, if another variable stands for the same value or leads into it.
        let is_shared = |n: &Named| self.scope.of.iter().any(|(j, x)| *j != i && x.root() == n.text);
        let own = self.scope.of.get(&i).is_some_and(|n| !self.kept.contains(&n.text) && !is_shared(n));
        if let Some(n) = self.scope.of.get_mut(&i).filter(|_| own) {
            (n.reference, n.part, n.into) = (reference, false, None);
            return n.text.clone();
        }
        let n = self.m.core.vars.get(i).map_or_else(|| "x".to_string(), |v| clean(&v.0));
        let n = self.not_a_map(n);
        self.scope.enter(i, n, reference)
    }
    /// In a whole program a map with equations is `map_f`: a variable by that name would hide it.
    pub fn not_a_map(&self, mut n: String) -> String {
        while n.starts_with("map_") && self.m.funs.contains(&n) {
            n.push('_');
        }
        n
    }
    /// The same, for a part of a list.
    pub fn name_of_part(&mut self, i: Id) -> String {
        let n = self.name(i, true);
        self.scope.of.entry(i).and_modify(|n| n.part = true);
        n
    }
    pub fn names(&mut self, v: &[Id], reference: bool) -> Vec<String> {
        v.iter().map(|i| self.name(*i, reference)).collect()
    }
    /// The names of references into the value with this name.
    fn leads_into(&mut self, v: &[Id], root: Option<String>) {
        v.iter().for_each(|i| drop(self.scope.of.entry(*i).and_modify(|n| n.into = root.clone())));
    }

    pub fn all(&mut self, v: &[Do], deep: usize) {
        // Where the function ends with these, nothing is read after them.
        let after = if leaves(v) { std::mem::take(&mut self.after) } else { self.after.clone() };
        let kept = self.m.has_owned().then(|| self.kept.clone());
        for (k, d) in v.iter().enumerate() {
            if kept.is_some() && leaves(v) {
                self.take_out(d, &v[k + 1..], deep);
            }
            self.before(reads(&v[k + 1..]), |b| b.one(d, deep));
        }
        self.kept = kept.unwrap_or_else(|| std::mem::take(&mut self.kept));
        self.after = after;
    }

    pub fn block(&mut self, head: &str, v: &[Do], deep: usize) {
        self.line(deep, head);
        self.within(|b| b.all(v, deep + 1));
        self.line(deep, "}");
    }

    fn one(&mut self, d: &Do, deep: usize) {
        if let Some((head, inside)) = self.head(d) {
            // In a loop what is done is followed by the same once more.
            let more = if matches!(d, Do::Each(..) | Do::Count(..) | Do::All(..)) { reads(std::slice::from_ref(d)) } else { BTreeSet::new() };
            return self.before(more, |b| b.block(&head, inside, deep));
        }
        match d {
            Do::Let(i, e) => self.let_(*i, e, deep),
            Do::Lets(v, e) => self.lets(v, e, deep),
            Do::If(c, a, b) => self.if_(c, a, b, deep),
            Do::First(e, x, l, v) => self.first(e, *x, *l, v, deep),
            Do::Fits(i, e, v) => self.fits(*i, e, v, deep),
            Do::Sorted(vars, found, then) => self.sorted(vars, found, then, deep),
            Do::Meets(m) => self.meets(m, deep),
            Do::Can(k) => self.can(*k, deep),
            Do::Next(k, v) => self.next(*k, v, deep),
            Do::Found(v) => {
                let l = format!("found.insert({});", key(self.read(v)));
                self.line(deep, &l);
            }
            Do::Near(i, near, far, v) => self.near(*i, near, far, v, deep),
            Do::Endless(i, span) => {
                let l = self.endless(*i, *span);
                self.line(deep, &format!("{l};"));
            }
            // Not `=`: where this is always reached, rustc would warn that the value before is never read.
            Do::Exists => self.line(0, "found |= true;"),
            Do::Says(at, e) => {
                let l = format!("rt::says(&mut said, {}, {})?;", self.own(e), self.m.at(*at));
                self.line(deep, &l);
            }
            Do::Gives(e) => {
                let l = format!("return Ok({});", within(&self.own(e)));
                self.line(deep, &l);
            }
            Do::Say(w) => {
                let w = if w.is_some() { format!("Some({})", self.word(w)) } else { "None".into() };
                self.line(deep, &format!("out.push({w});"));
            }
            Do::Line(n) => self.line(deep, &format!("// Line {n}.")),
            Do::NoHarm => self.line(deep, "return Ok(true);"),
            Do::End => self.line(deep, "return Ok(rt::Did::Ends);"),
            Do::Does(d) => self.does(d, deep),
            Do::Adds(e, list) => {
                let l = format!("out.{}({});", if *list { "push" } else { "insert" }, self.own(e));
                self.line(deep, &l);
            }
            Do::Heard => self.line(deep, "return Ok(true);"),
            Do::Each(..) | Do::Count(..) | Do::All(..) | Do::Open(..) | Do::Asked(..) => {}
        }
    }

    /// Of what is one line and a block: the line, and what is done inside.
    fn head<'d>(&mut self, d: &'d Do) -> Option<(String, &'d [Do])> {
        Some(match d {
            Do::Each(i, e, v) => {
                let (from, own, root) = if matches!(e.sort, Sort::Map(..)) { (format!("&{}", self.values_of(e)), false, None) } else { self.before(reads(v), |b| b.gone_into(e, v)) };
                let head = format!("for {} in {from} {{", self.name(*i, !own));
                self.leads_into(&[*i], root);
                (head, v)
            }
            Do::Count(i, e, with, v) => {
                let e = self.before(reads(v), |b| b.own(e));
                (format!("for {} in rt::up_to({e}, {with}) {{", self.name(*i, false)), v)
            }
            Do::All(i, v) => {
                let s = self.sort_of(*i);
                (format!("for {} in <{s} as rt::All>::all() {{", self.name(*i, false)), v)
            }
            Do::Open(e, s, k, names, v) => {
                let (from, own, root) = self.before(reads(v), |b| b.gone_into(e, v));
                let names_here = self.names(names, !own);
                let mut head = format!("if let {}{} = {from} {{", self.m.constructor(*s, *k), list_of(&names_here));
                // What is in a `Box` is read as the others are.
                for (_, n) in names_here.iter().enumerate().filter(|(j, _)| self.m.is_boxed(*s, *k, *j)) {
                    head += &format!(" let {n} = {}{n};", if own { "*" } else { "&**" });
                }
                self.leads_into(names, root);
                (head, v)
            }
            Do::Asked(k, e, v) => (format!("if match &given_{k} {{ None => true, Some(x) => *x == {} }} {{", self.before(reads(v), |b| b.own(e))), v),
            _ => return None,
        })
    }

    fn let_(&mut self, i: Id, e: &E, deep: usize) {
        // Another name for a value that has one costs nothing.
        if let Kind::Var(j) = &e.kind {
            if let Some(n) = self.scope.of.get(j).filter(|_| self.low.sort(i) == &e.sort).cloned() {
                self.scope.of.insert(i, n);
                return;
            }
        }
        let v = self.own(e);
        let l = format!("let {} = {};", self.name(i, false), within(&v));
        self.line(deep, &l);
    }

    fn lets(&mut self, v: &[Id], e: &[E], deep: usize) {
        // What is just another name is no value of its own.
        let same = |i: &Id, e: &E| match &e.kind {
            Kind::Var(j) => self.scope.of.get(j).filter(|n| !n.part && self.low.sort(*i) == &e.sort).cloned(),
            _ => None,
        };
        let named: Vec<(Id, Named)> = v.iter().zip(e).filter_map(|(i, e)| Some((*i, same(i, e)?))).collect();
        let (v, e): (Vec<Id>, Vec<E>) = v.iter().zip(e).filter(|(i, _)| !named.iter().any(|n| n.0 == **i)).map(|(i, e)| (*i, e.clone())).unzip();
        let e = self.before(named.iter().filter_map(|n| self.stands_for(&n.1)).collect::<Vec<_>>(), |b| b.many(&e));
        // First the other names, so that none of the new ones hides what they stand for.
        self.scope.of.extend(named);
        let v = self.names(&v, false);
        if !v.is_empty() {
            self.line(deep, &format!("let ({},) = ({e},);", v.join(", ")));
        }
    }

    /// A variable that has this name.
    fn stands_for(&self, n: &Named) -> Option<Id> {
        self.scope.of.iter().find(|x| x.1.text == n.text).map(|x| *x.0)
    }

    fn if_(&mut self, c: &E, a: &[Do], b: &[Do], deep: usize) {
        let c = self.before(reads(a).into_iter().chain(reads(b)).collect::<Vec<_>>(), |x| x.own(c));
        if a.is_empty() {
            return self.block(&format!("if !({c}) {{"), b, deep);
        }
        self.line(deep, &format!("if {} {{", bare(&c)));
        self.within(|x| x.all(a, deep + 1));
        if !b.is_empty() {
            self.line(deep, "} else {");
            self.within(|x| x.all(b, deep + 1));
        }
        self.line(deep, "}");
    }

    fn first(&mut self, e: &E, x: Id, l: Id, v: &[Do], deep: usize) {
        // The names lead into it: it is lent for as long as they are read.
        let root = self.root(e);
        let e = self.before(reads(v), |b| b.gone_into(e, v)).0;
        let ids = [x, l];
        let (x, l) = (self.name(x, true), self.name_of_part(l));
        self.leads_into(&ids, root);
        self.line(deep, &format!("if let [{x}, {l} @ ..] = &{e}[..] {{"));
        self.within(|b| b.all(v, deep + 1));
        self.line(deep, "}");
    }

    fn fits(&mut self, i: Id, e: &E, v: &[Do], deep: usize) {
        let e = self.before(reads(v), |b| b.own(e));
        let s = self.sort_of(i);
        let n = self.name(i, false);
        let above = matches!(self.low.sort(i), Sort::Num(k) if k.low == Range::Pos);
        let above = if above { format!(".filter(|{n}| *{n} > 0)") } else { String::new() };
        self.block(&format!("if let Some({n}) = rt::in_range::<{s}>({e}){above} {{"), v, deep);
    }

    fn sorted(&mut self, vars: &[Id], found: &[Do], then: &[Do], deep: usize) {
        let s: Vec<String> = vars.iter().map(|i| self.sort_of(*i)).collect();
        self.line(deep, &format!("let mut found = rt::Set::<{}>::new();", key(s)));
        let more = reads(then);
        self.before(more.clone(), |b| b.within(|b| b.all(found, deep)));
        let head = format!("for {} in found {{", key(self.names(vars, false)));
        let more: Vec<Id> = more.into_iter().filter(|i| !vars.contains(i)).collect();
        self.before(more, |b| b.block(&head, then, deep));
    }

    /// Refused, with the sets of the role that the author may name.
    fn endless(&self, i: Id, span: Span) -> String {
        let core = self.m.core;
        let (name, sort) = &core.vars[i];
        let has = |s: &Sort| match s {
            Sort::Set(e, _) | Sort::List(e) => **e == *sort,
            Sort::Map(k, _) => k[..] == [sort.clone()],
            _ => false,
        };
        let sets: BTreeSet<String> = self.scope.of.keys().filter_map(|j| core.vars.get(*j)).filter(|v| has(&v.1)).map(|v| format!("`{}`", v.0)).collect();
        let sets = if sets.is_empty() { "nothing that is known here holds any: the role must keep a set of them".into() } else { format!("known here: {}", Vec::from_iter(sets).join(", ")) };
        let what = format!("`{name}` can be any `{}`: no condition here says of which finite set it is", core.sort(sort));
        self.m.refused(span, &what, &format!("a condition `{name} in ..`, with a set or a list that holds all that are meant; {sets}"))
    }

    fn near(&mut self, i: Id, near: &[Near], far: &E, v: &[Do], deep: usize) {
        let more: Vec<Id> = reads(v).into_iter().chain(free(far)).filter(|j| *j != i).collect();
        let n = self.after.len();
        self.after.extend(more);
        let keys = self.many_times(|b| b.keys(std::slice::from_ref(b.low.sort(i)).to_vec(), near, far.span));
        let l = format!("let near = {keys};");
        self.line(deep, "{");
        self.line(deep + 1, &l);
        if !matches!(far.kind, Kind::Bool(false)) {
            let (far, at) = (self.own(far), self.m.at(far.span));
            self.line(deep + 1, &format!("if {far} {{ return rt::stop(rt::What::Endless, {at}); }}"));
        }
        let head = format!("for {} in near {{", self.name(i, false));
        self.block(&head, v, deep + 1);
        self.after.truncate(n);
        self.line(deep, "}");
    }

    fn asked(&self, m: &E) {
        self.m.found.asked.borrow_mut().push((self.m.sort(&m.sort), m.clone()));
    }
    fn values_of(&mut self, m: &E) -> String {
        self.asked(m);
        let t = format!("({}).values({})", self.lend(m), self.m.at(m.span));
        self.tried(t)
    }

    /// The set of these keys.
    pub fn keys(&mut self, sorts: Vec<Sort>, near: &[Near], span: Span) -> String {
        let mut t = format!("{{ let mut keys = rt::Set::<{}>::new(); ", self.m.key(&sorts));
        for n in near {
            t += &match n {
                Near::Is(e) => format!("keys.insert({}); ", self.own(e)),
                Near::In(e) => format!("keys.extend(({}).iter().cloned()); ", self.seen(e)),
                Near::Rows(m, at) => {
                    let Sort::Map(k, _) = &m.sort else { unreachable!("the rows are of a map") };
                    let one = |j: &usize| part("k", *j, k.len()) + ".clone()";
                    self.asked(m);
                    let rows = format!("({}).keys({})", self.lend(m), self.m.at(span));
                    let rows = self.tried(rows);
                    format!("keys.extend({rows}.map(|k| {})); ", key(at.iter().map(one).collect()))
                }
            };
        }
        t + "keys }"
    }

    /// Of a step that can be made: what it does is done to a copy, to be compared or left; an answer is given at once, if it
    /// is the one asked for.
    fn can(&mut self, k: usize, deep: usize) {
        let s = &self.m.t.steps[k];
        match (s.by, &s.word) {
            (By::Asked, Some((a, v))) => {
                let l = format!("let answer = {};", self.word(&s.word));
                self.line(deep, &l);
                let names: Vec<String> = (0..v.len()).map(|k| format!("x{k}")).collect();
                let same: Vec<String> = names.iter().enumerate().map(|(k, x)| format!("given_{k}.as_ref().is_none_or(|x| x == {x})")).collect();
                let push = "answers.push(answer);";
                let wanted = format!("if matches!(&answer, Word::{}{} if {}) {{ {push} }}", self.m.acts[*a], list_of(&names), same.join(" && "));
                self.line(deep, if names.is_empty() { push } else { &wanted });
            }
            _ => {
                let todo = self.low.does(s);
                self.line(deep, &format!("steps.{}(self, |{COPY}, out| {{", if s.by == By::Said { "first" } else { "fits" }));
                self.changes = COPY;
                self.many_times(|b| b.within(|b| b.all(&todo, deep + 1)));
                self.changes = ITSELF;
                self.line(deep, "});");
            }
        }
    }

    pub fn word(&mut self, w: &Word) -> String {
        let Some((a, v)) = w else { return "None".into() };
        let v = self.each(v);
        format!("Word::{}{}", self.m.acts[*a], list_of(&v))
    }

    fn sort_of(&self, i: Id) -> String {
        self.m.sort(self.low.sort(i))
    }
    /// The values of these variables.
    fn read(&mut self, v: &[Id]) -> Vec<String> {
        v.iter().map(|i| self.own(&self.low.var(*i, Span::default()))).collect()
    }

    // Variables, the only terms that depend on what is in scope.

    pub fn variable(&mut self, i: Id, e: &E) -> String {
        match (self.scope.of.get(&i), copied(&e.sort)) {
            (Some(n), true) => if n.reference { format!("*{}", n.text) } else { n.text.clone() },
            (Some(n), false) if self.is_last(n) => n.text.clone(),
            (Some(n), false) => format!("{}.{}()", n.text, if n.part { "to_vec" } else { "clone" }),
            (None, _) => self.m.refuse(e.span, "a variable with no value"),
        }
    }
    /// The name of what is only a part of a list.
    pub fn part(&self, e: &E) -> Option<String> {
        let Kind::Var(i) = &e.kind else { return None };
        self.scope.of.get(i).filter(|n| n.part).map(|n| n.text.clone())
    }
    /// What a block goes through or takes apart: the value itself where nobody reads it any more, or else a reference; and the
    /// name of what that leads into. What the world keeps is lent, and copied only where the block changes the world.
    fn gone_into(&mut self, e: &E, inside: &[Do]) -> (String, bool, Option<String>) {
        match &e.kind {
            Kind::Var(i) => match self.scope.of.get(i) {
                Some(n) if self.is_last(n) => (n.text.clone(), true, None),
                _ => (self.part(e).unwrap_or_else(|| self.refer(e)), false, self.root(e)),
            },
            Kind::Call(..) | Kind::Field(..) | Kind::At(..) if self.is_kept(e) && (self.only_reads || !self.m.changes(inside) || !self.is_of_world(e)) => (self.lend(e), false, self.root(e)),
            _ => (self.own(e), true, None),
        }
    }
    /// Whether what is lent for this term stands somewhere, and is not made for it.
    fn is_kept(&self, e: &E) -> bool {
        match &e.kind {
            Kind::Var(_) => true,
            Kind::Call(f, _) => self.m.lends(*f),
            Kind::Field(_, a, _) => self.is_kept(a),
            // Lent through a value that ends with the block, while the block writes.
            Kind::At(a, _) => self.only_reads && self.is_kept(a),
            _ => false,
        }
    }
    fn is_of_world(&self, e: &E) -> bool {
        match &e.kind {
            Kind::Call(..) => true,
            Kind::Field(_, a, _) | Kind::At(a, _) => self.is_of_world(a),
            _ => false,
        }
    }
    /// A reference to the value.
    pub fn refer(&mut self, e: &E) -> String {
        let Kind::Var(i) = &e.kind else { return format!("&{}", self.own(e)) };
        match self.scope.of.get(i) {
            Some(n) if n.part => format!("&{}.to_vec()", n.text),
            Some(n) => if n.reference { n.text.clone() } else { format!("&{}", n.text) },
            None => self.m.refuse(e.span, "a variable with no value"),
        }
    }
}

/// Whether nothing is done after these: every way through them ends the function.
pub fn leaves(v: &[Do]) -> bool {
    v.iter().any(|d| match d {
        Do::Next(..) | Do::End | Do::NoHarm | Do::Gives(_) => true,
        Do::If(_, a, b) => leaves(a) && leaves(b),
        _ => false,
    })
}

/// A text without the parentheses around the whole of it. The lint of Rust for these, even where it is allowed, copies the whole
/// program for each one, so a long program would take hours.
pub fn within(c: &str) -> &str {
    let Some(inner) = c.strip_prefix('(').and_then(|c| c.strip_suffix(')')) else { return c };
    let mut deep = 0i32;
    for x in inner.chars() {
        deep += (x == '(') as i32 - (x == ')') as i32;
        // A comma outside makes it several values, and a quotation can have a parenthesis in it.
        if deep < 0 || matches!(x, '"' | '\'') || deep == 0 && x == ',' {
            return c;
        }
    }
    if inner.is_empty() { c } else { inner }
}
/// The same of a condition, where a value with named fields must have them.
pub fn bare(c: &str) -> &str {
    if c.contains('{') { c } else { within(c) }
}
