//! What a term needs so that the program does not stop in it, and what each map of the model needs of its values.
//! `Plain`: a row of a map that nobody wrote reads as the value that the map began with. Where the author gave an empty, a true
//! or a false one for just that, it says something; any other is read as if it were a row, and that is asked about.
mod equations;
mod read;

use crate::logic::lemma::{known, Known};
use crate::logic::solve::{never_all, Told};
use crate::logic::term::*;
use core_lang::tree::*;
use core_lang::walk::calls;
use std::collections::BTreeSet;
use text::source::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Check {
    /// Two steps for one word heard.
    Pair,
    /// One step for one word heard, with other values found.
    Again,
    /// Two equations that both fit.
    Overlap,
    /// No equation fits.
    Cover,
    /// Another partial function.
    Partial,
    /// A row that nobody wrote, read as if it were one.
    Row,
    /// A map that may call itself without end.
    Descent,
    /// The machine may speak without end.
    Rest,
    /// What a `%!` line says that always holds, or another stop.
    Fact,
}

pub const CHECKS: [Check; 9] = [Check::Pair, Check::Again, Check::Overlap, Check::Cover, Check::Partial, Check::Row, Check::Descent, Check::Rest, Check::Fact];

#[derive(Clone, Debug)]
pub struct Need {
    pub check: Check,
    pub span: Span,
    pub what: String,
    pub when: Vec<Term>,
    pub goal: Term,
    /// The calls on the way, from the step inwards.
    pub by: Vec<Span>,
}

/// While a text is read: what holds here, and what was needed so far.
#[derive(Clone, Default)]
pub struct Way {
    pub when: Vec<Term>,
    pub needs: Vec<Need>,
}

/// A call: of which map, with what, under what, and where.
pub struct Called {
    pub fun: Id,
    pub values: Vec<Term>,
    pub when: Vec<Term>,
    pub span: Span,
}

pub struct Needs<'c> {
    pub t: Terms<'c>,
    pub known: Known,
    /// Of each map: its values, as names, and what it needs of them.
    pub of: Vec<(Vec<Term>, Vec<Need>)>,
    /// Decided in the map itself, for every value: what it is, and the case left open.
    pub own: Vec<(Need, Told)>,
    /// The maps whose equations were set beside each other.
    asked: BTreeSet<Id>,
    /// When it is asked for: each call that is read.
    calls: Option<Vec<Called>>,
}

impl<'c> Needs<'c> {
    pub fn new(core: &'c Core) -> Needs<'c> {
        let mut t = Terms::new(core);
        let known = known(&mut t);
        let of = core.funs.iter().map(|f| (values(&mut t, f), vec![])).collect();
        let mut n = Needs { t, known, of, own: vec![], asked: BTreeSet::new(), calls: None };
        groups(core).iter().for_each(|g| n.group(g));
        n
    }

    pub fn follows(&mut self, when: &[Term], goal: Term) -> Told {
        if goal == YES {
            return Ok(());
        }
        let not = self.t.not(goal);
        never_all(&mut self.t, &self.known, &[when, &[not]].concat())
    }

    /// The calls that the equations of a map make.
    pub fn calls_of(&mut self, f: Id) -> Vec<Called> {
        self.calls = Some(vec![]);
        let own = self.own.len();
        self.equations(f);
        self.own.truncate(own);
        self.calls.take().unwrap_or_default()
    }

    /// What maps that call each other need: what does not hold for every value is asked of who calls.
    fn group(&mut self, group: &[Id]) {
        for f in group {
            let mut needs = self.equations(*f);
            if self.known.again[*f] {
                self.ask_for_all_rows(*f, &mut needs);
            }
            for n in needs {
                if self.follows(&n.when, n.goal).is_err() {
                    self.of[*f].1.push(n);
                } else {
                    self.own.push((n, Ok(())));
                }
            }
        }
        if self.known.again[group[0]] && group.iter().any(|g| !self.of[*g].1.is_empty()) {
            group.iter().for_each(|f| self.again(*f));
        }
    }

    /// With what a map needs of the first call it may ask for the next: that has to hold again.
    fn again(&mut self, f: Id) {
        let mine = self.of[f].1.clone();
        let mut needs = self.equations(f);
        self.ask_for_all_rows(f, &mut needs);
        // Two spans are always equal: it is where they begin that tells them apart.
        let at = |n: &Need| (n.span.start, n.by.iter().map(|s| s.start).collect::<Vec<_>>());
        for need in needs.into_iter().filter(|n| !n.by.is_empty()) {
            if mine.iter().any(|m| at(m) == at(&need)) {
                continue;
            }
            let mut when = need.when.clone();
            for m in &mine {
                let q = self.t.and(m.when.clone());
                let q = self.t.not(q);
                when.push(self.t.or(vec![q, m.goal]));
            }
            let told = self.follows(&when, need.goal);
            if told.is_err() {
                let what = format!("{} (when `{}` calls itself)", need.what, self.t.core.funs[f].name);
                self.own.push((Need { what, ..need }, told));
            }
        }
    }

    /// A map that calls itself with a map among its values cannot say which rows it will read. So it asks for all of them, or
    /// for a map where a row that nobody wrote says something plain.
    fn ask_for_all_rows(&mut self, f: Id, needs: &mut [Need]) {
        for n in needs.iter_mut().filter(|n| n.check == Check::Row) {
            let mut all = BTreeSet::new();
            self.t.inside(n.goal, &mut all);
            let of: Vec<Term> = all.iter().filter_map(|t| if let Node::App(Form::Plain, v) = &self.t.node[*t] { Some(v[0]) } else { None }).collect();
            if let [mut m] = of[..] {
                while let Node::App(Form::Put, v) = &self.t.node[m] {
                    m = v[0];
                }
                if self.of[f].0.contains(&m) {
                    n.goal = self.t.plain(m);
                    n.when.clear();
                }
            }
        }
    }
}

/// Names for the values of a map: those of the first equation that gives one.
fn values(t: &mut Terms, f: &Fun) -> Vec<Term> {
    let name = |k: usize| f.cases.iter().flatten().find_map(|c| if let Pattern::Var(i) = &c.with[k] { Some(t.core.vars[*i].0.clone()) } else { None });
    let names: Vec<String> = (0..f.params.len()).map(|k| name(k).unwrap_or(format!("value {}", k + 1))).collect();
    names.iter().zip(&f.params).map(|(n, s)| t.free(n, s)).collect()
}

/// The maps that call each other together, and those that are called before those that call them.
fn groups(core: &Core) -> Vec<Vec<Id>> {
    let all = 0..core.funs.len();
    let direct: Vec<BTreeSet<Id>> = core.funs.iter().map(called).collect();
    let reach: Vec<BTreeSet<Id>> = all.clone().map(|f| reached(&direct, f)).collect();
    let (mut out, mut done) = (vec![], BTreeSet::<Id>::new());
    while let Some(f) = all.clone().find(|f| !done.contains(f) && reach[*f].iter().all(|g| done.contains(g) || g == f || reach[*g].contains(f))) {
        let group: Vec<Id> = all.clone().filter(|g| *g == f || reach[f].contains(g) && reach[*g].contains(&f)).collect();
        done.extend(&group);
        out.push(group);
    }
    out
}
fn called(f: &Fun) -> BTreeSet<Id> {
    let mut out = BTreeSet::new();
    f.cases.iter().flatten().flat_map(|c| c.when.iter().chain([&c.result])).for_each(|e| calls(e, &mut out));
    out
}
fn reached(next: &[BTreeSet<Id>], from: Id) -> BTreeSet<Id> {
    let (mut seen, mut todo) = (BTreeSet::new(), vec![from]);
    while let Some(g) = todo.pop() {
        todo.extend(next[g].iter().filter(|h| seen.insert(**h)));
    }
    seen
}
