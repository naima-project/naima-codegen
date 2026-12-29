//! A table of steps as statements: for each place what holds there, for each step what it needs and where it leads; and every
//! question about them.
use crate::guess::Guess;
use crate::logic::solve::{never_all, Told};
use crate::logic::term::*;
use crate::needs::{Check, Need, Needs, Way};
use core_lang::tree::*;
use meaning::run::Run;
use meaning::value::{self, Rest, Value};
use std::collections::{BTreeMap, BTreeSet};
use steps::{values, Item, Table, Then};
use text::source::Span;

/// A state, by its variables.
pub type State = BTreeMap<Id, Value>;

/// The answer to a question: proved, or what holds in a case that was left open, for people.
pub type Said = Result<(), Vec<String>>;

/// One question about the machine and its answer.
#[derive(Clone, Debug)]
pub struct Found {
    pub check: Check,
    pub span: Span,
    /// The other step or equation, or the calls that lead there.
    pub by: Vec<Span>,
    pub what: String,
    pub told: Said,
}

pub struct Prover<'t, 'c> {
    pub n: Needs<'c>,
    pub table: &'t Table<'c>,
    /// For each place: names for what is remembered, and what holds.
    pub envs: Vec<Env>,
    facts: Vec<Vec<Term>>,
    pub guesses: Vec<BTreeSet<Guess>>,
}

/// The way to a step, with names for the values that it finds.
pub struct Taken {
    pub env: Env,
    pub way: Way,
}
/// A step from its place to each of its ends.
pub struct Gone {
    pub found: Env,
    pub needs: Vec<Need>,
    pub ends: Vec<End>,
}
/// Under what a step ends, and in which place with which values; `None`: the machine has ended.
pub struct End {
    pub when: Vec<Term>,
    pub to: Option<(usize, Env)>,
}

impl<'t, 'c> Prover<'t, 'c> {
    /// `seen`: states met by running the machine; they prove nothing, and spare the work of trying what one of them refutes.
    pub fn new(table: &'t Table<'c>, seen: &[State]) -> Prover<'t, 'c> {
        let mut p = Prover::quick(table);
        p.n.known.trying = true;
        p.guess(seen);
        p.n.known.trying = false;
        p
    }
    /// It knows of a state only what the author has written, and not what is found to hold after every step.
    pub fn quick(table: &'t Table<'c>) -> Prover<'t, 'c> {
        let core = table.core;
        let mut n = Needs::new(core);
        let plain = plain(table);
        let (mut envs, mut facts) = (vec![], vec![]);
        for p in &table.places {
            let env: Env = p.vars.iter().map(|i| (*i, n.t.free(&core.vars[*i].0, &core.vars[*i].1))).collect();
            let mut hold: Vec<Term> = plain.iter().filter_map(|i| env.get(i)).map(|m| n.t.plain(*m)).collect();
            let told = p.of.iter().flat_map(|i| &core.procs[*i].told);
            hold.extend(told.filter_map(|t| if let ToldKind::Fact(_, e) = &t.kind { Some(n.t.of(e, &env)) } else { None }));
            facts.push(hold);
            envs.push(env);
        }
        Prover { n, table, envs, facts, guesses: vec![BTreeSet::new(); table.places.len()] }
    }

    // What is asked.

    /// Whether `goal` follows in a place: from what is there first; then with what always holds of what the goal speaks of;
    /// and then of all that is spoken of.
    pub fn follows(&mut self, at: usize, when: &[Term], goal: Term) -> Told {
        let mut all = [&self.facts[at][..], when].concat();
        all.push(self.n.t.not(goal));
        let mut last = never_all(&mut self.n.t, &self.n.known, &all);
        let mut count = 0;
        for terms in [&[goal][..], &all.clone()] {
            if last.is_ok() {
                break;
            }
            let more = self.guesses_about(at, terms);
            if more.len() == count {
                continue;
            }
            count = more.len();
            let env = self.envs[at].clone();
            let more: Vec<Term> = more.iter().map(|g| self.statement(g, &env)).collect();
            last = never_all(&mut self.n.t, &self.n.known, &[&all[..], &more].concat());
        }
        last
    }

    /// The same for the values that the machine begins with.
    pub fn begins_with(&mut self, goal: Term) -> bool {
        self.n.follows(&[], goal).is_ok()
    }

    pub fn say(&self, t: Told) -> Said {
        const LONG: usize = 60;
        t.map_err(|v| v.iter().filter(|t| self.n.t.size(**t, LONG) < LONG).map(|t| self.n.t.show(*t)).collect())
    }

    // Where a step leads.

    /// What the first place begins with, where somebody says.
    pub fn first(&mut self) -> Option<Env> {
        let v = self.n.t.of_all(self.table.start.as_ref()?, &Env::new());
        Some(self.env_of(0, v))
    }
    fn env_of(&self, place: usize, v: Vec<Term>) -> Env {
        self.table.places[place].vars.iter().copied().zip(v).collect()
    }

    /// The way to a step from its place: what holds, and what it needs on the way.
    pub fn take(&mut self, s: usize, mark: &str) -> Taken {
        let env = self.envs[self.table.steps[s].at].clone();
        self.path(s, &env, mark)
    }
    /// The same in another state.
    pub fn path(&mut self, s: usize, env: &Env, mark: &str) -> Taken {
        let (table, core) = (self.table, self.table.core);
        let step = &table.steps[s];
        let (mut env, mut way) = (env.clone(), Way::default());
        for i in &step.path {
            match i {
                Item::Choose { vars, that, .. } => {
                    for v in vars {
                        let n = self.n.t.free(&format!("{}{mark}", core.vars[*v].0), &core.vars[*v].1);
                        env.insert(*v, n);
                    }
                    for e in that {
                        self.n.read(e, &env, &mut way);
                        way.when.push(self.n.t.of(e, &env));
                    }
                }
                Item::When(e, is) => {
                    self.n.read(e, &env, &mut way);
                    way.when.push(self.is(e, *is, &env));
                }
                Item::Let(vars, v) => {
                    self.n.read_all(v, &env, &mut way);
                    env.extend(vars.iter().copied().zip(self.n.t.of_all(v, &env)));
                }
            }
        }
        self.n.read_all(values(&step.word), &env, &mut way);
        Taken { env, way }
    }
    fn is(&mut self, e: &E, is: bool, env: &Env) -> Term {
        let e = self.n.t.of(e, env);
        if is { e } else { self.n.t.not(e) }
    }

    /// What makes a step open in this state, with these values found.
    pub fn open_for(&mut self, s: usize, env: &Env, found: &Env) -> Vec<Term> {
        let (table, mut env, mut when) = (self.table, env.clone(), vec![]);
        for i in &table.steps[s].path {
            match i {
                Item::Choose { vars, that, .. } => {
                    env.extend(vars.iter().filter_map(|v| found.get(v).map(|t| (*v, *t))));
                    when.extend(self.n.t.of_all(that, &env));
                }
                Item::When(e, is) => when.push(self.is(e, *is, &env)),
                Item::Let(vars, v) => env.extend(vars.iter().copied().zip(self.n.t.of_all(v, &env))),
            }
        }
        when
    }

    pub fn go(&mut self, s: usize) -> Gone {
        let Taken { env, mut way } = self.take(s, "");
        let mut ends = vec![];
        self.ends(&self.table.steps[s].then, &env, &mut way, &mut ends);
        Gone { found: env, needs: way.needs, ends }
    }
    /// Everything that can come after: where it goes, under what, with which values.
    fn ends(&mut self, t: &Then, env: &Env, way: &mut Way, out: &mut Vec<End>) {
        match t {
            Then::Say(_, w, t) => {
                self.n.read_all(values(w), env, way);
                self.ends(t, env, way, out);
            }
            Then::If(c, a, b) => {
                self.n.read(c, env, way);
                let c = self.n.t.of(c, env);
                way.when.push(c);
                self.ends(a, env, way, out);
                way.when.pop();
                way.when.push(self.n.t.not(c));
                self.ends(b, env, way, out);
                way.when.pop();
            }
            Then::Go(p, v) => {
                self.n.read_all(v, env, way);
                let v = self.n.t.of_all(v, env);
                out.push(End { when: way.when.clone(), to: Some((*p, self.env_of(*p, v))) });
            }
            Then::End => out.push(End { when: way.when.clone(), to: None }),
        }
    }
}

/// The maps that begin with a plain value for every key: `none`, an empty list or set, true or false; or a value given from
/// outside for just this. A row that nobody wrote reads as that value, which the author wrote for it, and as no number.
fn plain(t: &Table) -> Vec<Id> {
    let run = Run::new(t.core, false);
    let given = |e: &E| matches!(&e.kind, Kind::Map(_, b) if matches!(&b.kind, Kind::Call(f, v) if v.is_empty() && t.core.funs[*f].cases.is_none()));
    let is_plain = |v: &Value| match v {
        Value::Bool(_) => true,
        Value::List(v) => v.is_empty(),
        Value::Set(v) => v.is_empty(),
        Value::Con(_, _, v) => v.is_empty(),
        _ => false,
    };
    let is = |e: &E| given(e) || match run.eval(e, &value::Env::default()) {
        Ok(Value::Map(m)) => matches!(&m.rest, Rest::Same(Ok(v)) if is_plain(v)),
        _ => false,
    };
    t.start.iter().flatten().zip(&t.places[0].vars).filter(|(e, _)| is(e)).map(|(_, i)| *i).collect()
}
