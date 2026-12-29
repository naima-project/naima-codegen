//! Whether the maps that call themselves come to an end.
use super::{may_go_on, Compared, Measure, Next, Turn};
use crate::needs::{Called, Needs};
use core_lang::tree::*;
use core_lang::walk::reaches;
use std::collections::BTreeSet;
use text::source::Span;

/// A call inside a group of maps that call each other: the map that calls, and what it calls.
type Within = (Id, Called);

/// What may get smaller at each call: the `n`th value of a sort; or what it lacks of another of the same sort.
struct Kind {
    sort: Sort,
    nth: usize,
    of: Option<usize>,
}

impl Needs<'_> {
    /// Every call by which a map may come back to itself: the map, the place, and whether that comes to an end.
    pub fn descent(&mut self) -> Vec<(Id, Span, bool)> {
        let core = self.t.core;
        let (mut out, mut done) = (vec![], BTreeSet::<Id>::new());
        for f in (0..core.funs.len()).filter(|f| self.known.again[*f]).collect::<Vec<_>>() {
            if done.contains(&f) {
                continue;
            }
            let group: Vec<Id> = (0..core.funs.len()).filter(|g| *g == f || reaches(core, f, *g) && reaches(core, *g, f)).collect();
            done.extend(&group);
            let calls = self.calls_within(&group);
            let by: Vec<Vec<Turn>> = kinds(&core.funs[f]).iter().map(|k| calls.iter().map(|c| self.turn(k, c)).collect()).collect();
            let next: Next = calls.iter().map(|a| (0..calls.len()).filter(|b| calls[*b].0 == a.1.fun).collect()).collect();
            let rest = may_go_on(&next, &by);
            out.extend(calls.iter().enumerate().map(|(k, (g, c))| (*g, c.span, !rest.contains(&k))));
        }
        out
    }

    fn calls_within(&mut self, group: &[Id]) -> Vec<Within> {
        let mut out = vec![];
        for g in group {
            out.extend(self.calls_of(*g).into_iter().filter(|c| group.contains(&c.fun)).map(|c| (*g, c)));
        }
        out
    }

    fn turn(&mut self, k: &Kind, (from, c): &Within) -> Turn {
        let Some((before, after)) = self.before_and_after(&k.sort, k.nth, *from, c) else { return Turn::Other };
        let inside = match k.of.map(|n| self.before_and_after(&k.sort, n, *from, c)) {
            Some(None) => return Turn::Other,
            x => x.flatten(),
        };
        let compared: Compared = Measure { before, after, inside }.compared(&mut self.t);
        compared.turn(|goal| self.follows(&c.when, goal).is_ok())
    }
    fn before_and_after(&self, s: &Sort, n: usize, from: Id, c: &Called) -> Option<(usize, usize)> {
        let core = self.t.core;
        let place = |g: Id| core.funs[g].params.iter().enumerate().filter(|p| p.1 == s).nth(n).map(|p| p.0);
        Some((self.of[from].0[place(from)?], c.values[place(c.fun)?]))
    }
}

/// The first value of a sort, the second, and so on. A set that may have no end can lose an element for ever.
fn kinds(f: &Fun) -> Vec<Kind> {
    let mut out = vec![];
    for (j, sort) in f.params.iter().enumerate().filter(|p| !matches!(p.1, Sort::Set(_, false))) {
        let nth = f.params[..j].iter().filter(|r| *r == sort).count();
        out.push(Kind { sort: sort.clone(), nth, of: None });
        if matches!(sort, Sort::Set(..)) {
            let others = (0..f.params.iter().filter(|r| *r == sort).count()).filter(|n| *n != nth);
            out.extend(others.map(|n| Kind { sort: sort.clone(), nth, of: Some(n) }));
        }
    }
    out
}
