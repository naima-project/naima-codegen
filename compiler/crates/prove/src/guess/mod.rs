//! What holds in every state of a place, though nobody wrote it: guessed by the sorts, and kept while it holds at the beginning
//! and after every step.
mod met;

use crate::logic::term::*;
use crate::prover::{End, Prover, State};
use core_lang::tree::*;
use core_lang::walk::finite;
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Guess {
    /// Nothing is in both.
    Apart(Id, Id),
    /// All of the first is in the second.
    Part(Id, Id),
    /// This is one of that set, or is none.
    In(Id, Id, bool),
    /// Each of this set has a row in this map.
    Rows(Id, Id),
    AtMost(Id, Id),
    /// When this is so, that is so.
    When(Id, Is, Id, Is),
    /// This is always so.
    Always(Id, Is),
    /// When it is made by this constructor, its field is so.
    Field(Id, usize, usize, Is),
    /// For each of this set the map says something made by this constructor.
    Says(Id, Id, usize),
    /// Every row of this map is made by this constructor.
    Row(Id, usize),
    /// Of two in this set with the same value here, both are the same.
    One(Id, usize),
}

/// How one value may be.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Is {
    No,
    Yes,
    Made(usize),
    Not(usize),
    Empty,
    Full,
}

impl Guess {
    fn reads(&self) -> [Id; 2] {
        match self {
            Guess::Apart(a, b) | Guess::Part(a, b) | Guess::Rows(a, b) | Guess::AtMost(a, b) | Guess::When(a, _, b, _) | Guess::Says(a, b, _) | Guess::In(a, b, _) => [*a, *b],
            Guess::One(a, _) | Guess::Row(a, _) | Guess::Always(a, _) | Guess::Field(a, ..) => [*a, *a],
        }
    }
}

impl Prover<'_, '_> {
    /// Takes away what does not hold at the beginning, and then, until there is no more, what some step does not keep.
    pub fn guess(&mut self, seen: &[State]) {
        let table = self.table;
        let Some(first) = self.first() else { return };
        self.guesses = table.places.iter().map(|p| guesses(table.core, &p.vars)).collect();
        self.guesses[0].retain(|g| seen.iter().all(|s| g.is_met(s)));
        for g in self.guesses[0].clone() {
            let goal = self.statement(&g, &first);
            if !self.begins_with(goal) {
                self.guesses[0].remove(&g);
            }
        }
        let steps = (0..table.steps.len()).filter(|s| table.steps[*s].by != By::Asked);
        let steps: Vec<(usize, Vec<End>)> = steps.map(|s| (table.steps[s].at, self.go(s).ends)).collect();
        while self.lose_some(&steps) {}
    }

    /// Whether some step takes away a guess.
    fn lose_some(&mut self, steps: &[(usize, Vec<End>)]) -> bool {
        let mut some = false;
        for (from, end) in steps.iter().flat_map(|(from, ends)| ends.iter().map(move |e| (*from, e))) {
            let Some((to, env)) = &end.to else { continue };
            for g in self.guesses[*to].clone() {
                let still = g.reads().iter().all(|i| self.envs[from].get(i) == env.get(i));
                if still && self.guesses[from].contains(&g) {
                    continue;
                }
                let goal = self.statement(&g, env);
                if self.follows(from, &end.when, goal).is_err() {
                    self.guesses[*to].remove(&g);
                    some = true;
                }
            }
        }
        some
    }

    /// The guesses about the variables that these terms speak of, and about the sets that one of them is in.
    pub fn guesses_about(&self, at: usize, terms: &[Term]) -> Vec<Guess> {
        let mut met = BTreeSet::new();
        terms.iter().for_each(|t| self.n.t.inside(*t, &mut met));
        let mut vars: BTreeSet<Id> = self.envs[at].iter().filter(|(_, t)| met.contains(t)).map(|(i, _)| *i).collect();
        let sets: Vec<Id> = self.guesses[at].iter().filter_map(|g| if let Guess::In(a, b, true) = g { vars.contains(a).then_some(*b) } else { None }).collect();
        vars.extend(sets);
        self.guesses[at].iter().filter(|g| g.reads().iter().all(|i| vars.contains(i))).cloned().collect()
    }

    // A guess as a statement about a state.

    pub fn statement(&mut self, g: &Guess, env: &Env) -> Term {
        match g {
            Guess::Apart(a, b) => {
                let (a, b) = (self.n.t.elements(env[a]), self.n.t.elements(env[b]));
                let s = self.n.t.sort[a].clone();
                let both = self.n.t.sign(Op::Meet, vec![a, b], s);
                self.is_so(both, Is::Empty)
            }
            Guess::Part(a, b) => {
                let (a, b) = (self.n.t.elements(env[a]), self.n.t.elements(env[b]));
                self.n.t.at_most(a, b)
            }
            Guess::In(a, b, true) => self.n.t.among(env[a], env[b]),
            Guess::In(a, b, false) => {
                let x = self.n.t.among(env[a], env[b]);
                self.n.t.not(x)
            }
            Guess::AtMost(a, b) => self.n.t.at_most(env[a], env[b]),
            Guess::Rows(a, m) => {
                let (a, rows) = (self.n.t.elements(env[a]), self.n.t.rows(env[m]));
                self.n.t.at_most(a, rows)
            }
            Guess::Says(a, m, k) => {
                let a = self.n.t.elements(env[a]);
                self.says(env[m], a, *k)
            }
            Guess::Row(m, k) => {
                let rows = self.n.t.rows(env[m]);
                self.says(env[m], rows, *k)
            }
            Guess::When(a, x, b, y) => {
                let (x, y) = (self.is_so(env[a], *x), self.is_so(env[b], *y));
                self.when(x, y)
            }
            Guess::Always(a, x) => self.is_so(env[a], *x),
            Guess::Field(a, k, j, x) => {
                let field = self.n.t.field(env[a], *k, *j);
                let (made, x) = (self.is_so(env[a], Is::Made(*k)), self.is_so(field, *x));
                self.when(made, x)
            }
            Guess::One(a, j) => match self.n.t.sort[env[a]].clone() {
                Sort::Set(e, _) => self.n.t.one_for_each(env[a], &e, *j),
                _ => YES,
            },
        }
    }
    fn when(&mut self, a: Term, b: Term) -> Term {
        let not_a = self.n.t.not(a);
        self.n.t.or(vec![not_a, b])
    }
    /// For each of `of` the map says something made by `k`: those for which it does not are none.
    fn says(&mut self, map: Term, of: Term, k: usize) -> Term {
        let s = self.n.t.sort[of].clone();
        let off = self.n.t.app(Form::Off(k), vec![map, of], s);
        self.is_so(off, Is::Empty)
    }
    fn is_so(&mut self, x: Term, is: Is) -> Term {
        let (plain, not) = match is {
            Is::Yes => return x,
            Is::No => (x, true),
            Is::Made(k) => (self.n.t.made_by(vec![k], x), false),
            Is::Not(k) => (self.n.t.made_by(vec![k], x), true),
            Is::Empty | Is::Full => {
                let nil = self.n.t.nil(&self.n.t.sort[x].clone());
                (self.n.t.equal(x, nil), is == Is::Full)
            }
        };
        if not { self.n.t.not(plain) } else { plain }
    }
}

// What may be guessed, by the sorts.

fn guesses(core: &Core, vars: &[Id]) -> BTreeSet<Guess> {
    let alone = vars.iter().flat_map(|a| of_one(core, *a));
    let pairs = vars.iter().flat_map(|a| vars.iter().filter(move |b| *b != a).flat_map(move |b| of_two(core, *a, *b)));
    alone.chain(pairs).collect()
}

fn of_one(core: &Core, a: Id) -> Vec<Guess> {
    let s = &core.vars[a].1;
    let mut out: Vec<Guess> = may_be(core, s).into_iter().map(|x| Guess::Always(a, x)).collect();
    match s {
        Sort::Name(i) => {
            for (k, c) in core.sorts[*i].cons.iter().flatten().enumerate() {
                for (j, f) in c.fields.iter().enumerate() {
                    out.extend(may_be(core, &f.1).into_iter().map(|x| Guess::Field(a, k, j, x)));
                }
            }
        }
        Sort::Map(k, r) if k.len() == 1 && !finite(core, &k[0]) => out.extend((0..several(core, r)).map(|j| Guess::Row(a, j))),
        Sort::Set(e, _) => {
            let Sort::Name(i) = **e else { return out };
            if let Some([c]) = core.sorts[i].cons.as_deref() {
                out.extend((0..c.fields.len()).filter(|_| c.fields.len() > 1).map(|j| Guess::One(a, j)));
            }
        }
        _ => {}
    }
    out
}

fn of_two(core: &Core, a: Id, b: Id) -> Vec<Guess> {
    let (s, r) = (&core.vars[a].1, &core.vars[b].1);
    let mut out = vec![];
    if element(r) == Some(s) {
        out.extend([Guess::In(a, b, true), Guess::In(a, b, false)]);
    }
    if element(s).is_some() && element(s) == element(r) {
        out.push(Guess::Part(a, b));
        out.extend((a < b).then_some(Guess::Apart(a, b)));
    }
    match (element(s), r) {
        (Some(e), Sort::Map(k, r)) if k[..] == [e.clone()] => {
            out.push(Guess::Rows(a, b));
            out.extend((0..several(core, r)).map(|j| Guess::Says(a, b, j)));
        }
        _ => {}
    }
    if matches!((s, r), (Sort::Num(_), Sort::Num(_))) {
        out.push(Guess::AtMost(a, b));
    }
    // `Not` before the arrow is said by the other way round.
    for x in may_be(core, s).into_iter().filter(|x| !matches!(x, Is::Not(_))) {
        out.extend(may_be(core, r).into_iter().map(|y| Guess::When(a, x, b, y)));
    }
    out
}

fn element(s: &Sort) -> Option<&Sort> {
    if let Sort::Set(e, _) | Sort::List(e) = s { Some(e) } else { None }
}
/// How many constructors a sort has, if it has more than one.
fn several(core: &Core, s: &Sort) -> usize {
    let Sort::Name(i) = s else { return 0 };
    core.sorts[*i].cons.as_ref().map_or(0, |c| if c.len() > 1 { c.len() } else { 0 })
}
fn may_be(core: &Core, s: &Sort) -> Vec<Is> {
    match s {
        Sort::Bool => vec![Is::No, Is::Yes],
        Sort::Set(..) | Sort::List(_) => vec![Is::Empty, Is::Full],
        Sort::Name(_) => {
            let n = several(core, s);
            // Of two, not to be one is to be the other.
            (0..n).map(Is::Made).chain((0..n).filter(|_| n > 2).map(Is::Not)).collect()
        }
        _ => vec![],
    }
}
