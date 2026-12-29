//! Whether a guess holds in a state that was met; true also where that cannot be told.
use super::{Guess, Is};
use crate::prover::State;
use core_lang::tree::Id;
use meaning::value::{Rest, Value};
use std::collections::BTreeSet;

impl Guess {
    pub fn is_met(&self, s: &State) -> bool {
        if self.reads().iter().any(|i| !s.contains_key(i)) {
            return true;
        }
        match self {
            Guess::Apart(a, b) => elements(s, *a).is_disjoint(&elements(s, *b)),
            Guess::In(a, b, is) => elements(s, *b).contains(&s[a]) == *is,
            Guess::Part(a, b) => elements(s, *a).is_subset(&elements(s, *b)),
            // A row that says what holds anyway leaves no trace in a value.
            Guess::Rows(..) => true,
            Guess::AtMost(a, b) => s[a] <= s[b],
            Guess::When(a, x, b, y) => !is_so(&s[a], *x) || is_so(&s[b], *y),
            Guess::Always(a, x) => is_so(&s[a], *x),
            Guess::Field(a, k, j, x) => !matches!(&s[a], Value::Con(_, l, v) if l == k && !is_so(&v[*j], *x)),
            Guess::Says(a, m, k) => elements(s, *a).into_iter().all(|x| says(&s[m], x, *k)),
            Guess::Row(m, k) => !matches!(&s[m], Value::Map(m) if !m.rows.values().all(|v| v.as_ref().is_ok_and(|v| is_so(v, Is::Made(*k))))),
            Guess::One(a, j) => {
                let all = elements(s, *a);
                let keys: BTreeSet<&Value> = all.iter().filter_map(|v| if let Value::Con(_, _, f) = v { f.get(*j) } else { None }).collect();
                keys.len() == all.len()
            }
        }
    }
}

fn is_so(v: &Value, is: Is) -> bool {
    match (v, is) {
        (Value::Bool(b), Is::Yes) => *b,
        (Value::Bool(b), Is::No) => !*b,
        (Value::Con(_, k, _), Is::Made(j)) => *k == j,
        (Value::Con(_, k, _), Is::Not(j)) => *k != j,
        (Value::Set(v), Is::Empty | Is::Full) => v.is_empty() == (is == Is::Empty),
        (Value::List(v), Is::Empty | Is::Full) => v.is_empty() == (is == Is::Empty),
        _ => true,
    }
}

fn elements(s: &State, i: Id) -> BTreeSet<&Value> {
    match &s[&i] {
        Value::Set(v) => v.iter().collect(),
        Value::List(v) => v.iter().collect(),
        _ => BTreeSet::new(),
    }
}

/// Whether what the map says at `x` is made by `k`.
fn says(map: &Value, x: &Value, k: usize) -> bool {
    let Value::Map(m) = map else { return true };
    let v = match (m.rows.get(std::slice::from_ref(x)), &m.rest) {
        (Some(v), _) | (None, Rest::Same(v)) => v,
        _ => return true,
    };
    v.as_ref().is_ok_and(|v| is_so(v, Is::Made(k)))
}
