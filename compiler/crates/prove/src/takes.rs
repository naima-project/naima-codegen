//! Whether each word that a machine hears is taken wherever it can come: by a step, or by a `%!` line that ignores it.
use crate::logic::term::*;
use crate::prover::{Prover, Said};
use core_lang::tree::*;
use core_lang::walk::{free, told_reads};
use std::collections::{BTreeMap, BTreeSet};
use steps::plan::{endless, path};
use steps::{values, Item, Table};
use text::source::Span;

/// The words that a machine hears.
pub fn heard(t: &Table) -> BTreeSet<Id> {
    t.steps.iter().filter(|s| s.by == By::Heard).filter_map(|s| s.word.as_ref().map(|w| w.0)).collect()
}

/// The words heard with a value that no finite set is known for, and the sort of that value.
pub fn without_end(t: &Table) -> BTreeSet<(String, String)> {
    let core = t.core;
    let mut out = BTreeSet::new();
    for s in t.steps.iter().filter(|s| s.by == By::Heard) {
        let Some((a, _)) = &s.word else { continue };
        for i in path(core, &t.places[s.at].vars, &s.path, &[], By::Heard).0 {
            if let Item::Choose { finds, .. } = i {
                out.extend(endless(&finds).into_iter().map(|v| (core.acts[*a].name.clone(), core.sort(&core.vars[v].1))));
            }
        }
    }
    out
}

impl Prover<'_, '_> {
    /// For each place and each word heard, whether it is taken there. While the machine has something to say it hears nothing:
    /// the word waits.
    pub fn takes(&mut self) -> Vec<(Id, Said)> {
        let table = self.table;
        let heard = heard(table);
        let mut out = vec![];
        for p in 0..table.places.len() {
            for a in &heard {
                let ids: Vec<Id> = table.core.acts[*a].sorts.iter().map(|s| self.n.t.var("it", s)).collect();
                let came: Vec<Term> = ids.iter().enumerate().map(|(k, i)| self.n.t.free(&format!("value {}", k + 1), &self.n.t.var_sort(*i))).collect();
                let mut any = self.steps_open(p, *a, &ids, &came);
                any.extend(self.ignored(p, *a, &came));
                let goal = self.n.t.or(any);
                let told = self.follows(p, &[], goal);
                out.push((*a, self.say(told)));
            }
        }
        out
    }

    /// When a step of this place is open: for this word with these values, or to say something.
    fn steps_open(&mut self, place: usize, a: Id, ids: &[Id], came: &[Term]) -> Vec<Term> {
        let mut env = self.envs[place].clone();
        env.extend(ids.iter().copied().zip(came.iter().copied()));
        let mut out = vec![];
        for s in self.table.places[place].steps.clone().map(|s| &self.table.steps[s]) {
            let open = match s.by {
                By::Said => open(&self.n.t, &s.path, &[], &[]),
                By::Heard if s.word.as_ref().is_some_and(|w| w.0 == a) => open(&self.n.t, &s.path, values(&s.word), ids),
                _ => None,
            };
            out.extend(open.map(|e| self.n.t.of(&e, &env)));
        }
        out
    }
    /// When a `%!` line says that this word is no harm here.
    fn ignored(&mut self, place: usize, a: Id, came: &[Term]) -> Vec<Term> {
        let mut out = vec![];
        for t in self.table.core.procs.iter().flat_map(|p| &p.told) {
            let ToldKind::Ignored(b, with, when) = &t.kind else { continue };
            // One that reads other variables speaks of another process.
            if *b != a || told_reads(std::slice::from_ref(t)).iter().any(|i| !self.table.places[place].vars.contains(i)) {
                continue;
            }
            let mut env = self.envs[place].clone();
            let mut fits = self.n.t.fits_all(with.as_deref().unwrap_or(&[]), came, &mut env);
            fits.extend(when.iter().map(|w| self.n.t.of(w, &env)));
            out.push(self.n.t.and(fits));
        }
        out
    }
}

/// That a step is open for these values, as one term: `exists` what it finds. `None` where it cannot be said in one.
fn open(t: &Terms, path: &[Item], word: &[E], came: &[Id]) -> Option<E> {
    let term = |kind| expr(Span::default(), Sort::Bool, kind);
    let var = |i: Id| expr(Span::default(), t.var_sort(i), Kind::Var(i));
    let is = chosen_for_the_word(path, word, came);
    let word = word.iter().zip(came).map(|(w, i)| equal(&var(*i), w.clone())).rev().reduce(|b, a| and(a, b));
    let mut out = word.unwrap_or(term(Kind::Bool(true)));
    for i in path.iter().rev() {
        out = match i {
            Item::When(c, true) => and(c.clone(), out),
            Item::When(c, false) => and(not(c), out),
            Item::Choose { vars, that, .. } => {
                let b = that.iter().rev().fold(out, |b, a| and(a.clone(), b));
                let vars: Vec<Id> = vars.iter().copied().filter(|v| !is.contains_key(v)).collect();
                if vars.is_empty() { b } else { term(Kind::Some(vars, b)) }
            }
            // All at the same time: one of them may not read another.
            Item::Let(vars, v) if v.iter().flat_map(free).any(|i| vars.contains(&i)) => return None,
            Item::Let(vars, v) => vars.iter().zip(v).fold(out, |b, (i, x)| term(Kind::Let(*i, x.clone(), b))),
        };
    }
    Some(is.into_iter().fold(out, |b, (v, i)| term(Kind::Let(v, var(i), b))))
}
/// What is chosen for nothing but the word is the value that came.
fn chosen_for_the_word(path: &[Item], word: &[E], came: &[Id]) -> BTreeMap<Id, Id> {
    let mut is = BTreeMap::new();
    for (w, i) in word.iter().zip(came) {
        if let Kind::Var(v) = w.kind {
            if path.iter().any(|p| matches!(p, Item::Choose { vars, .. } if vars.contains(&v))) {
                is.entry(v).or_insert(*i);
            }
        }
    }
    is
}
