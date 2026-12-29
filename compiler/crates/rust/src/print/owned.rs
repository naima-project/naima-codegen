//! A list that a `prim` is given as its own: `own l: List(S)`. What the machine remembers of it is taken out of its place first, so
//! that nobody else has the list, or what is in it, while the function works.
use super::body::{Body, ITSELF};
use super::role::Slot;
use super::sort::copied;
use crate::low::{reads, Do};
use core_lang::tree::*;
use core_lang::walk::{free, inside, uncast};
use std::collections::BTreeSet;

impl Body<'_, '_> {
    /// The list itself; one that is another with one more is that one, where nobody reads it any more.
    pub fn taken(&mut self, e: &E) -> String {
        if let (Kind::Op(Op::Last, v), Some(i)) = (&uncast(e).kind, list_in(e)) {
            if self.scope.of.get(&i).is_some_and(|n| self.is_last(n)) {
                // It has its number among the places, as where the list is lent.
                self.m.at(e.span);
                let (all, x) = (self.unused("all"), self.own(&v[1]));
                return format!("{{ let mut {all} = {}; {all}.push({x}); {all} }}", self.own(&v[0]));
            }
        }
        self.own(e)
    }

    /// Before `d`, with which the step ends or after which `rest` ends it: each list of the place that `d` gives away, and that nobody
    /// reads any more, is taken out of the place. All else of the place that is still read gets a value of its own, for the place is
    /// not looked into again.
    pub fn take_out(&mut self, d: &Do, rest: &[Do], deep: usize) {
        let Some(from) = self.from.filter(|_| self.changes == ITSELF && !self.again) else { return };
        let terms: Vec<&E> = match d {
            Do::Let(_, e) => vec![e],
            Do::Lets(_, v) | Do::Next(_, v) => v.iter().collect(),
            Do::Say(w) => w.iter().flat_map(|w| &w.1).collect(),
            _ => return,
        };
        let mut given = vec![];
        terms.iter().for_each(|e| self.given_away_in(e, &mut given));
        let now: Vec<Id> = terms.iter().flat_map(|e| free(e)).collect();
        let after = reads(rest);
        let name = |i: &Id| self.scope.of.get(i).filter(|n| self.kept.contains(&n.text) && self.at_place.contains_key(i)).map(|n| n.text.clone());
        let once = |n: &String| now.iter().filter(|i| name(i).as_ref() == Some(n)).count() == 1 && !after.iter().any(|i| name(i).as_ref() == Some(n));
        let lists: Vec<(Id, String)> = given.into_iter().filter_map(|i| name(&i).filter(once).map(|n| (i, n))).collect();
        // A reference found on the way can lead into the place.
        let is_loose = |i: &Id| self.scope.of.get(i).is_some_and(|n| n.reference && !self.kept.contains(&n.text));
        if lists.is_empty() || now.iter().chain(&after).any(is_loose) {
            return;
        }
        let others: BTreeSet<(String, bool)> = now.iter().chain(&after).filter_map(|i| Some((name(i)?, copied(self.low.sort(*i))))).filter(|n| lists.iter().all(|l| l.1 != n.0)).collect();
        for (n, is_copied) in &others {
            self.line(deep, &if *is_copied { format!("let {n} = *{n};") } else { format!("let {n} = {n}.clone();") });
        }
        for (i, n) in &lists {
            let Slot::There(field) = self.m.slot(from, *i) else { continue };
            let place = self.m.place_with(from, &[(field, n.clone())]);
            self.line(deep, &format!("let {n} = if let {place} = &mut self.at {{ std::mem::take({n}) }} else {{ vec![] }};"));
        }
        for n in others.into_iter().map(|n| n.0).chain(lists.into_iter().map(|l| l.1)) {
            self.kept.remove(&n);
            self.scope.of.values_mut().filter(|x| x.text == n).for_each(|x| x.reference = false);
        }
    }

    /// The variables that are a list given away in this term.
    fn given_away_in(&self, e: &E, out: &mut Vec<Id>) {
        if let Kind::Call(f, v) = &e.kind {
            out.extend(v.iter().enumerate().filter(|(k, _)| self.m.owns(*f, *k)).filter_map(|(_, e)| list_in(e)));
        }
        inside(e).into_iter().for_each(|e| self.given_away_in(e, out));
    }
}

/// `l` of `l`, and of `l <| x`.
fn list_in(e: &E) -> Option<Id> {
    match &uncast(e).kind {
        Kind::Var(i) => Some(*i),
        Kind::Op(Op::Last, v) => if let Kind::Var(i) = uncast(&v[0]).kind { Some(i) } else { None },
        _ => None,
    }
}
