//! The tables and the machines as they are now, and what a term reads of them.
use crate::Who;
use core_lang::tree::*;
use core_lang::walk::alike;
use meaning::invent::{invent, part, values};
use meaning::run::{Outside, Run};
use meaning::step::Left;
use meaning::value::*;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;
use text::source::Span;
use wiring::tree::{Holder, Mod, Read, Wiring};

#[derive(Clone, PartialEq)]
pub struct State {
    pub tables: Vec<BTreeMap<Vec<Value>, Value>>,
    /// A machine that is there for every key is not among them while it is as it was opened.
    pub machines: Vec<BTreeMap<Vec<Value>, Left>>,
}

pub struct World {
    pub wiring: Rc<Wiring>,
    pub now: RefCell<State>,
    /// How each machine is opened, where nobody makes it.
    pub opened: Vec<Option<Left>>,
    of_none: OfNone,
}

impl World {
    pub fn new(wiring: Rc<Wiring>, opened: Vec<Option<Left>>) -> World {
        let state = State { tables: vec![BTreeMap::new(); wiring.tables.len()], machines: vec![BTreeMap::new(); wiring.machines.len()] };
        World { of_none: OfNone(wiring.clone()), wiring, now: RefCell::new(state), opened }
    }

    // Machines.

    /// `None`: it is not there.
    pub fn machine(&self, who: &Who) -> Option<Left> {
        self.now.borrow().machines[who.0].get(&who.1).cloned().or_else(|| self.opened[who.0].clone())
    }
    pub fn becomes(&self, who: &Who, l: Left) {
        let all = &mut self.now.borrow_mut().machines[who.0];
        if self.opened[who.0].as_ref() == Some(&l) {
            all.remove(&who.1);
        } else {
            all.insert(who.1.clone(), l);
        }
    }
    pub fn goes(&self, who: &Who) {
        self.now.borrow_mut().machines[who.0].remove(&who.1);
    }

    /// What it has under the name of this parameter, in whatever place it is: `join` has seen that each has it.
    fn remembers(&self, who: &Who, at: usize, span: Span) -> Ran<Value> {
        let name = &self.wiring.machines[who.0].name;
        let role = &self.wiring.machines[who.0].role;
        let process = &role.core.procs[role.process];
        let Some(l) = self.machine(who) else { return fault(span, format!("there is no `{name}` with this key")) };
        let alike = alike(&role.core, process.params[at]);
        let mut found: Option<&(Id, Value)> = None;
        for x in kept(&l).into_iter().filter(|x| alike.contains(&x.0)) {
            if found.is_some_and(|f| f.0 != x.0) {
                return fault(span, format!("`{name}` keeps two of this name"));
            }
            found = Some(x);
        }
        match found {
            Some((_, v)) => Ok(v.clone()),
            None if l == Left::Done => fault(span, format!("`{name}` has ended")),
            None => fault(span, format!("`{name}` does not keep this here")),
        }
    }

    /// The values of this process, where what is left to the machine is the whole of it, or of one that is nothing but a call of it.
    fn is_in(&self, run: &Run, who: &Who, process: Id, span: Span) -> Ran<Option<(Id, Env)>> {
        let (name, core) = (&self.wiring.machines[who.0].name, &self.wiring.machines[who.0].role.core);
        let Some(l) = self.machine(who) else { return fault(span, format!("there is no `{name}` with this key")) };
        let (piece, env) = match &l {
            Left::Done => return fault(span, format!("`{name}` has ended")),
            Left::Do(p, env) => (&p.0, Env::of(env)),
            _ => return Ok(None),
        };
        let Some(first) = core.procs.iter().position(|d| Rc::ptr_eq(&d.body, piece)) else { return Ok(None) };
        let mut at = (first, env);
        for _ in 0..core.procs.len() {
            if Rc::ptr_eq(&core.procs[at.0].body, &core.procs[process].body) {
                return Ok(Some(at));
            }
            let ProcKind::Call(j, v) = &core.procs[at.0].body.kind else { break };
            let values: Vec<Value> = v.iter().map(|e| run.eval(e, &at.1)).collect::<Ran<_>>()?;
            at = (*j, named(&core.procs[*j].params, &values));
        }
        Ok(None)
    }
    fn has_in(&self, run: &Run, who: &Who, one_of: &[Id], param: Id, span: Span) -> Ran<Value> {
        let core = &self.wiring.machines[who.0].role.core;
        for p in one_of {
            if let Some((at, env)) = self.is_in(run, who, *p, span)? {
                let Some(i) = core.procs[at].params.iter().find(|i| core.vars[**i] == core.vars[param]) else { break };
                return run.eval(&core.read(*i, span), &env);
            }
        }
        fault(span, format!("`{}` does not keep this here", self.wiring.machines[who.0].name))
    }

    /// The values that are kept, and their parts.
    pub fn met(&self) -> Vec<Value> {
        let (now, mut out) = (self.now.borrow(), vec![]);
        now.tables.iter().flatten().for_each(|(k, v)| k.iter().chain([v]).for_each(|v| part(v, &mut out)));
        now.machines.iter().flatten().for_each(|(_, l)| values(l, &mut out));
        out
    }

    // Tables.

    pub fn put(&self, table: Id, keys: Vec<Value>, v: Value) {
        self.now.borrow_mut().tables[table].insert(keys, v);
    }
    pub fn forget(&self, table: Id, keys: &[Value]) {
        self.now.borrow_mut().tables[table].remove(keys);
    }
    /// Without a row it is as its line says; or else only a truth value and a set have a plain value.
    fn row(&self, run: &Run, table: Id, keys: &[Value], span: Span) -> Ran<Value> {
        let t = &self.wiring.tables[table];
        match (self.now.borrow().tables[table].get(keys), &t.first, &t.value) {
            (Some(v), ..) => Ok(v.clone()),
            (None, Some(first), _) => run.eval(first, &Env::default()),
            (None, None, Sort::Bool) => Ok(Value::Bool(false)),
            (None, None, Sort::Set(..)) => Ok(Value::Set(Default::default())),
            (None, None, _) => fault(span, format!("`{}` has no row for this key", t.name)),
        }
    }

    fn keys(&self, h: Holder) -> Vec<Vec<Value>> {
        let now = self.now.borrow();
        match h {
            Holder::Table(t) => now.tables[t].keys().cloned().collect(),
            Holder::Machine(m) => now.machines[m].keys().cloned().collect(),
        }
    }
}

impl Outside for World {
    fn says(&self, run: &Run, map: Id, with: &[Value], span: Span) -> Option<Ran<Value>> {
        let keys = || with.to_vec();
        if self.wiring.texts.contains_key(&map) {
            return self.of_none.says(run, map, with, span);
        }
        Some(match self.wiring.reads.get(&map)? {
            Read::Row(t) => self.row(run, *t, with, span),
            Read::Remembers(m, at) => self.remembers(&(*m, keys()), *at, span),
            Read::Is(m, p) => self.is_in(run, &(*m, keys()), *p, span).map(|at| Value::Bool(at.is_some())),
            Read::In { machine, one_of, param } => self.has_in(run, &(*machine, keys()), one_of, *param, span),
            Read::Has(h) => Ok(Value::Bool(self.keys(*h).contains(&keys()))),
            Read::Keys(h) => Ok(Value::Set(self.keys(*h).into_iter().filter(|k| k.starts_with(with)).filter_map(|mut k| k.pop()).collect())),
            Read::Says { .. } | Read::Each { .. } => return self.of_none.says(run, map, with, span),
        })
    }
}

/// What is said with no table and no machine at hand: all that a role is given.
pub struct OfNone(pub Rc<Wiring>);

impl Outside for OfNone {
    fn says(&self, run: &Run, map: Id, with: &[Value], _: Span) -> Option<Ran<Value>> {
        if let Some(text) = self.0.texts.get(&map).filter(|_| run.invented) {
            // Two that are the same text are the same value.
            return Some(Ok(invent(run.core, &Fun { name: text.name(), ..run.core.funs[map].clone() }, with)));
        }
        match self.0.reads.get(&map)? {
            Read::Says { given, what } => Some(run.eval(what, &named(given, with))),
            Read::Each { given, mods, what, list } => {
                let mut out = vec![];
                let all = each(run, mods, &named(given, with), &mut |env| {
                    out.push(run.eval(what, env)?);
                    Ok(())
                });
                Some(all.map(|()| if *list { Value::List(out) } else { Value::Set(out.into_iter().collect()) }))
            }
            _ => None,
        }
    }
}

/// The variables that a machine still reads, with their values.
fn kept(l: &Left) -> Vec<&(Id, Value)> {
    match l {
        Left::Done => vec![],
        Left::Do(_, env) => env.iter().collect(),
        Left::Then(a, b) | Left::Both(a, b) => [kept(a), kept(b)].concat(),
        Left::Under(_, a) => kept(a),
    }
}

fn named(names: &[Id], values: &[Value]) -> Env {
    names.iter().zip(values).fold(Env::default(), |e, (i, v)| e.with(*i, v.clone()))
}

/// `work` for each choice of the names of `for`, where every `when` holds. Each is read when its turn comes.
pub fn each(run: &Run, mods: &[Mod], env: &Env, work: &mut dyn FnMut(&Env) -> Ran<()>) -> Ran<()> {
    let Some((first, rest)) = mods.split_first() else { return work(env) };
    let (p, all) = match first {
        Mod::When(c) => return if run.holds(c, env)? { each(run, rest, env, work) } else { Ok(()) },
        Mod::For(p, all) => (p, run.eval(all, env)?),
    };
    let all: Vec<Value> = match all {
        Value::List(v) => v,
        Value::Set(v) => v.into_iter().collect(),
        _ => vec![],
    };
    for x in &all {
        if let Some(env) = run.fits(&mut std::iter::once((p, x)), env)? {
            each(run, rest, &env, work)?;
        }
    }
    Ok(())
}
