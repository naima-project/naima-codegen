//! What comes to an end: maps that call themselves, and what a machine says by itself. Each needs something that gets smaller
//! at every turn; of several, the first that changes has to.
mod calls;
mod rest;

use crate::logic::term::*;
use core_lang::tree::*;
use std::collections::{BTreeMap, BTreeSet};

/// How something is after a turn, against before.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Turn {
    Less,
    Same,
    Other,
}

/// Which turns can come right after which, by their numbers.
type Next = Vec<BTreeSet<usize>>;

/// Takes away the turns that some measure settles, again and again; what is left may go on without end.
/// `by[m][k]`: the measure `m` at the turn `k`.
fn may_go_on(next: &Next, by: &[Vec<Turn>]) -> BTreeSet<usize> {
    let mut todo = rounds(next, &(0..next.len()).collect());
    let mut out = BTreeSet::new();
    while let Some(round) = todo.pop() {
        let good = by.iter().find(|m| round.iter().all(|k| m[*k] != Turn::Other) && round.iter().any(|k| m[*k] == Turn::Less));
        match good {
            Some(m) => todo.extend(rounds(next, &round.iter().copied().filter(|k| m[*k] != Turn::Less).collect())),
            None => out.extend(round),
        }
    }
    out
}

/// The groups of turns, among these, that can follow each other for ever.
fn rounds(next: &Next, on: &BTreeSet<usize>) -> Vec<BTreeSet<usize>> {
    let reach: BTreeMap<usize, BTreeSet<usize>> = on.iter().map(|k| (*k, reached(next, on, *k))).collect();
    let mut out: Vec<BTreeSet<usize>> = vec![];
    for k in on.iter().filter(|k| reach[k].contains(k)) {
        match out.iter_mut().find(|r| r.iter().next().is_some_and(|j| reach[j].contains(k) && reach[k].contains(j))) {
            Some(r) => {
                r.insert(*k);
            }
            None => out.push(BTreeSet::from([*k])),
        }
    }
    out
}
fn reached(next: &Next, on: &BTreeSet<usize>, from: usize) -> BTreeSet<usize> {
    let (mut seen, mut todo) = (BTreeSet::new(), vec![from]);
    while let Some(p) = todo.pop() {
        todo.extend(next[p].iter().filter(|q| on.contains(q) && seen.insert(**q)));
    }
    seen
}

/// Something that cannot get smaller for ever, before and after a turn.
struct Measure {
    before: Term,
    after: Term,
    /// A set that it stays in, before and after: then it is what is missing that gets smaller.
    inside: Option<(Term, Term)>,
}

/// What a measure does at a turn: known at once, or by what is asked.
enum Compared {
    Known(Turn),
    Ask { less: Term, same: Term },
}

impl Measure {
    fn compared(&self, t: &mut Terms) -> Compared {
        let Some((x, y)) = self.inside else { return compared(t, self.before, self.after) };
        let s = t.sort[self.before].clone();
        let (before, after) = (t.sign(Op::Minus, vec![x, self.before], s.clone()), t.sign(Op::Minus, vec![y, self.after], s));
        compared(t, before, after)
    }
}

impl Compared {
    fn turn(self, mut holds: impl FnMut(Term) -> bool) -> Turn {
        match self {
            Compared::Known(turn) => turn,
            Compared::Ask { less, .. } if holds(less) => Turn::Less,
            Compared::Ask { same, .. } if holds(same) => Turn::Same,
            Compared::Ask { .. } => Turn::Other,
        }
    }
}

/// `a` before a turn beside `b` after it.
fn compared(t: &mut Terms, a: Term, b: Term) -> Compared {
    if a == b {
        return Compared::Known(Turn::Same);
    }
    let (less, same) = match t.sort[a].clone() {
        Sort::Set(..) => {
            let part = t.at_most(b, a);
            let equal = t.equal(b, a);
            let other = t.not(equal);
            (t.and(vec![part, other]), part)
        }
        Sort::List(_) => {
            let (x, y) = (t.size_of(b, NAT), t.size_of(a, NAT));
            (t.less(x, y), t.at_most(x, y))
        }
        s @ Sort::Num(Num { low: Low::Int, .. }) => {
            // It has to stay above nothing, or it may go down for ever.
            let (less, same) = (t.less(b, a), t.at_most(b, a));
            let zero = t.num(0, s);
            let above = t.at_most(zero, a);
            (t.and(vec![less, above]), same)
        }
        Sort::Num(_) => (t.less(b, a), t.at_most(b, a)),
        // True before, false after.
        Sort::Bool => {
            let no = t.not(b);
            (t.and(vec![a, no]), t.or(vec![a, no]))
        }
        Sort::Name(_) => return Compared::Known(if is_field_of(t, b, a) { Turn::Less } else { Turn::Other }),
        _ => return Compared::Known(Turn::Other),
    };
    Compared::Ask { less, same }
}
/// Whether `x` is a field of `a`, or a field of one.
fn is_field_of(t: &Terms, mut x: Term, a: Term) -> bool {
    while let Node::App(Form::Field(_), v) = &t.node[x] {
        x = v[0];
        if x == a {
            return true;
        }
    }
    false
}
