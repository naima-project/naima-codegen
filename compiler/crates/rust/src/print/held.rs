//! What a place has under several names, or the machine remembers already: a process that hands on what it has, as it is, has
//! nothing to copy.
use core_lang::tree::*;
use std::collections::BTreeMap;
use steps::{Item, Table, Then};

/// Of a place: its variables, and those that the machine remembers wherever it is. Those with one number have one value.
type Same = BTreeMap<Id, usize>;

/// For each place, its variables that need no field, each with the one that has the same value whenever the machine is there: one
/// of the first place, which stands in the machine wherever it is, or else the first such of this place.
///
/// All of one sort are taken for the same until a way into the place speaks against it. What is remembered at every place changes
/// only where a step leads to a place that has it, so elsewhere it is still what it was when it was last written.
pub fn held(t: &Table) -> Vec<BTreeMap<Id, Id>> {
    let Some(first) = t.places.first() else { return vec![] };
    let of = |k: usize| first.vars.iter().chain(t.places[k].vars.iter().filter(|i| !first.vars.contains(i))).copied();
    // Where it begins nothing is known.
    let begins: Same = of(0).enumerate().map(|(n, i)| (i, n)).collect();
    let sorted = |k: usize| parted(of(k).map(|i| (i, format!("{:?}", t.core.vars[i].1))));
    let mut same: Vec<Same> = (0..t.places.len()).map(|k| if k == 0 { begins.clone() } else { sorted(k) }).collect();
    loop {
        let mut changed = false;
        for (from, p) in t.places.iter().enumerate() {
            for s in &t.steps[p.steps.clone()] {
                let mut goes = vec![];
                ways(&s.then, &mut goes);
                let names = names(&s.path);
                for (to, v) in goes.into_iter().filter(|x| x.0 != 0) {
                    let after: BTreeMap<Id, &E> = t.places[to].vars.iter().copied().zip(v).collect();
                    let value = |i: Id| match after.get(&i).map(|e| variable(e, &names)) {
                        // Not written, so as it was.
                        None => (0, same[from][&i]),
                        Some(Some(Value::Before(x))) => same[from].get(&x).map_or((3, i), |n| (0, *n)),
                        Some(Some(Value::New(n))) => (1, n),
                        // Worked out for this one.
                        Some(None) => (2, i),
                    };
                    let left = parted(of(to).map(|i| (i, (same[to][&i], value(i)))));
                    changed |= left != same[to];
                    same[to] = left;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let one = |(k, same): (usize, &Same)| {
        let is_same = |i: &Id| of(k).take_while(|j| j != i).find(|j| same[j] == same[i]).map(|j| (*i, j));
        t.places[k].vars.iter().filter(|i| !first.vars.contains(i)).filter_map(is_same).collect()
    };
    same.iter().enumerate().map(one).collect()
}

/// One number for all that have the same key.
fn parted<K: Ord>(all: impl Iterator<Item = (Id, K)>) -> Same {
    let mut numbers = BTreeMap::new();
    all.map(|(i, k)| {
        let next = numbers.len();
        (i, *numbers.entry(k).or_insert(next))
    }).collect()
}

fn ways<'t>(t: &'t Then, out: &mut Vec<(usize, &'t Vec<E>)>) {
    match t {
        Then::Say(_, _, t) => ways(t, out),
        Then::If(_, a, b) => {
            ways(a, out);
            ways(b, out);
        }
        Then::Go(k, v) => out.push((*k, v)),
        Then::End => {}
    }
}

/// What a variable stands for in a step.
#[derive(Clone, Copy, PartialEq)]
enum Value {
    /// What this variable of the place is before the step.
    Before(Id),
    /// Something found or worked out on the way: each has its number.
    New(usize),
}

/// What the variables are that get a value on the way: they can have the names of those of the place.
fn names(path: &[Item]) -> BTreeMap<Id, Value> {
    let mut names = BTreeMap::new();
    let mut count = 0;
    let mut new = || {
        count += 1;
        Value::New(count)
    };
    for i in path {
        let of: Vec<Value> = match i {
            Item::Let(_, e) => e.iter().map(|e| variable(e, &names).unwrap_or_else(&mut new)).collect(),
            _ => i.binds().iter().map(|_| new()).collect(),
        };
        names.extend(i.binds().iter().copied().zip(of));
    }
    names
}
/// What this term is, if it is a variable and nothing else.
fn variable(e: &E, names: &BTreeMap<Id, Value>) -> Option<Value> {
    let Kind::Var(i) = e.kind else { return None };
    Some(names.get(&i).copied().unwrap_or(Value::Before(i)))
}
