//! Maps and their equations, as text; and the terms of CORE in it.
use crate::names::Taken;
use core_lang::mcrl2::Names;
use core_lang::tree::*;
use core_lang::walk::inside;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use text::source::{Message, Span};
use wiring::tree::Wiring;

pub struct Print<'w> {
    pub w: &'w Wiring,
    pub taken: Taken,
    pub text: String,
    pub messages: Vec<Message>,
    /// By sort, the map that makes a list of a set, from the least.
    pub(crate) lists: BTreeMap<String, String>,
    /// The maps without equations that were met.
    pub(crate) given: BTreeSet<Id>,
    /// The tests `is_x` that have their equations already, each with its sort.
    pub(crate) tests: BTreeSet<(Id, String)>,
    /// The map of the numbers below one, where it is needed.
    pub(crate) below: Option<String>,
    pub(crate) names: World,
}

/// The names of the parts of the world.
#[derive(Default)]
pub struct World {
    pub tables: Vec<Holds>,
    pub machines: Vec<Holds>,
    /// How many have come from outside; and the world when one more has.
    pub came: String,
    pub one_more: String,
}

/// The names of what a table, or the machines of one name, are here.
#[derive(Clone, Default)]
pub struct Holds {
    /// The constructor of its keys.
    pub key: String,
    pub key_sort: String,
    pub keys: Vec<String>,
    /// What it has at a key, and the keys where there is something.
    pub at: String,
    pub there: String,
    /// What is changed: something is put there, or it goes.
    pub puts: String,
    pub drops: String,
    /// The sort of what it has; the constructor where there is nothing, and that of a row with the name of its value.
    pub state: String,
    pub none: String,
    pub row: String,
    pub value: String,
}

/// What can be spoken of in a term: the parameters of the map that is written, and what stands for each variable of CORE.
#[derive(Clone)]
pub struct Scope<'c> {
    pub core: &'c Core,
    pub params: Vec<(String, String)>,
    pub names: Names,
}

impl<'c> Scope<'c> {
    pub fn new(core: &'c Core) -> Scope<'c> {
        Scope { core, params: vec![], names: Names::new() }
    }
    /// With these variables as parameters.
    pub fn with(&self, vars: &[Id]) -> Scope<'c> {
        let mut s = self.clone();
        s.names = self.core.mcrl2_bound(vars, &self.names).1;
        s.params.extend(vars.iter().map(|i| (s.names[i].clone(), self.core.mcrl2_sort(&self.core.vars[*i].1))));
        s
    }
    pub fn and(&self, name: &str, sort: &str) -> Scope<'c> {
        let mut s = self.clone();
        s.params.push((name.into(), sort.into()));
        s
    }
    pub fn of(&self, v: &[Id]) -> Vec<String> {
        v.iter().map(|i| self.names[i].clone()).collect()
    }
    fn given(&self) -> Vec<String> {
        self.params.iter().map(|p| p.0.clone()).collect()
    }
}

pub fn call(name: &str, v: &[String]) -> String {
    if v.is_empty() { name.into() } else { format!("{name}({})", v.join(", ")) }
}
/// `c(a: S, b: T)`, or `c`.
pub fn constructor(name: &str, fields: &[(String, String)]) -> String {
    call(name, &fields.iter().map(|(n, s)| format!("{n}: {s}")).collect::<Vec<_>>())
}
pub fn all(v: &[String]) -> String {
    if v.is_empty() { "true".into() } else { v.join(" && ") }
}

impl<'w> Print<'w> {
    pub fn new(w: &'w Wiring) -> Print<'w> {
        let messages = w.machines.iter().flat_map(|m| steps::machine(&m.role).messages).collect();
        Print { w, taken: Taken::of(w), text: String::new(), messages, lists: BTreeMap::new(), tests: BTreeSet::new(), given: BTreeSet::new(), below: None, names: World::default() }
    }

    pub fn refused(&mut self, span: Span, what: impl Into<String>, write: &str) -> String {
        self.messages.push(Message::refused(span, what.into(), write));
        "true".into()
    }
    pub fn line(&mut self, l: &str) {
        let _ = writeln!(self.text, "{l}");
    }
    pub fn declare(&mut self, sort: &str, cons: &[String]) {
        self.line(&format!("sort {sort} = struct {};", cons.join(" | ")));
    }

    /// A map with one equation for all values: `name(params) = is`.
    pub fn define(&mut self, name: &str, s: &Scope, result: &str, is: &str) {
        let left = call(name, &s.given());
        self.map(name, &s.params.iter().map(|p| p.1.clone()).collect::<Vec<_>>(), result);
        self.equations(&s.params, &[(left, is.into())]);
    }
    pub fn map(&mut self, name: &str, sorts: &[String], result: &str) {
        self.line(&if sorts.is_empty() { format!("map  {name}: {result};") } else { format!("map  {name}: {} -> {result};", sorts.join(" # ")) });
    }
    pub fn equations(&mut self, vars: &[(String, String)], v: &[(String, String)]) {
        if !vars.is_empty() {
            self.line(&format!("var  {};", vars.iter().map(|(n, s)| format!("{n}: {s}")).collect::<Vec<_>>().join("; ")));
        }
        v.iter().enumerate().for_each(|(k, (a, b))| self.line(&format!("{} {a} = {b};", if k == 0 { "eqn " } else { "    " })));
    }

    /// The elements of a list one after the other: `body` is given the element and what the rest comes to; `empty` is for none.
    pub fn each<'c>(&mut self, s: &Scope<'c>, (sort, list): (&str, &str), result: &str, empty: &str, body: &mut dyn FnMut(&mut Self, &Scope<'c>, &str, &str) -> String) -> String {
        let (name, x, l) = (self.taken.name("each"), self.taken.name("x"), self.taken.name("l"));
        let with = |first: &str| call(&name, &[&[first.to_string()], &s.given()[..]].concat());
        let is = body(self, &s.and(&x, sort), &x, &with(&l));
        self.map(&name, &[&[format!("List({sort})")], &s.params.iter().map(|p| p.1.clone()).collect::<Vec<_>>()[..]].concat(), result);
        let vars = [&[(x.clone(), sort.into()), (l.clone(), format!("List({sort})"))], &s.params[..]].concat();
        self.equations(&vars, &[(with("[]"), empty.into()), (with(&format!("{x} |> {l}")), is)]);
        with(list)
    }

    pub fn sort(&self, s: &Sort) -> String {
        self.w.core.mcrl2_sort(s)
    }
    pub fn sorts_of(&self, v: &[Sort]) -> Vec<String> {
        v.iter().map(|s| self.sort(s)).collect()
    }
    pub fn term(&mut self, s: &Scope, e: &E) -> String {
        self.needs(e);
        s.core.mcrl2(e, &s.names)
    }
    pub fn terms(&mut self, s: &Scope, v: &[E]) -> Vec<String> {
        v.iter().map(|e| self.term(s, e)).collect()
    }

    /// `is_x` is written by its name alone: it gets its equations where it is first met. A map that only the outside has needs them too.
    fn needs(&mut self, e: &E) {
        if let Kind::Call(f, _) = &e.kind {
            let fun = &self.w.core.funs[*f];
            if fun.cases.is_none() && !self.w.reads.contains_key(f) && self.given.insert(*f) {
                self.refused(fun.span, format!("nobody says what `{}` is", fun.name), "its equations in the model that `--outside` gives");
            }
        }
        if let Kind::Made(which, of, name) = &e.kind {
            if let Sort::Name(i) = &of.sort {
                if self.tests.insert((*i, name.clone())) {
                    self.test(*i, which, name);
                }
            }
        }
        inside(e).into_iter().for_each(|e| self.needs(e));
    }
    fn test(&mut self, sort: Id, which: &[usize], name: &str) {
        let of = &self.w.core.sorts[sort];
        let x = self.taken.name("x");
        let is: Vec<String> = which.iter().map(|k| format!("{}({x})", crate::sort::made_by(&of.cons.as_ref().expect("it has constructors")[*k]))).collect();
        self.map(name, std::slice::from_ref(&of.name), "Bool");
        self.equations(&[(x.clone(), of.name.clone())], &[(format!("{name}({x})"), if is.is_empty() { "false".into() } else { is.join(" || ") })]);
    }
}
