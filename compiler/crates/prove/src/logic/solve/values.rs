//! What holds of every value, tried with the values that are spoken of.
use super::classes::Once;
use super::{Solver, DEEP};
use crate::logic::term::*;
use core_lang::tree::*;
use std::collections::{BTreeSet, HashMap};

/// How many values, or groups of them, one statement is tried with.
const MOST: usize = 144;

/// A statement about every value of some sorts. With no sort: there are such values, and they get names.
type Claim = (Term, Vec<Sort>);
/// By sort: values that are spoken of, one of each class.
type Met = HashMap<Sort, Vec<Term>>;

impl Solver<'_, '_> {
    pub fn try_values(&mut self) {
        let claims = self.claims();
        let mut met = self.met();
        let sorts: Vec<&Sort> = claims.iter().flat_map(|c| &c.1).collect();
        self.add_held(&sorts, &mut met);
        self.add_listed(&sorts, &mut met);
        for (t, sorts) in &claims {
            self.t.now = self.t.deep[*t];
            if sorts.is_empty() {
                self.name(*t);
                continue;
            }
            for v in groups(sorts, &met) {
                self.try_with(*t, &v);
            }
        }
    }

    // Which statements.

    fn claims(&self) -> Vec<Claim> {
        self.case.live.iter().flat_map(|t| [self.claim(*t), self.claim_of_set(*t)]).flatten().collect()
    }
    fn claim(&self, t: Term) -> Option<Claim> {
        match (&self.t.node[t], self.truth(t)) {
            (Node::Bind(Binder::Some, ..), Some(true)) => Some((t, vec![])),
            (Node::Bind(Binder::Some, vars, ..), Some(false)) => Some((t, vars.iter().map(|i| self.t.var_sort(*i)).collect())),
            (Node::App(Form::Op(Op::AtMost), v), Some(true)) => match &self.t.sort[v[0]] {
                Sort::Set(e, _) => Some((t, vec![(**e).clone()])),
                _ => None,
            },
            _ => None,
        }
    }
    /// Sets that are equal have the same in them.
    fn claim_of_set(&self, t: Term) -> Option<Claim> {
        let Sort::Set(e, _) = &self.t.sort[t] else { return None };
        let of = self.terms(t);
        (t == self.root(t) && of.len() > 1 && of.iter().any(|m| self.says_what_is_in_it(*m))).then(|| (t, vec![(**e).clone()]))
    }
    /// A set of which it is known what is in it, by what is in others.
    fn says_what_is_in_it(&self, m: Term) -> bool {
        !matches!(self.t.node[m], Node::Free(..) | Node::App(Form::At | Form::Field(_) | Form::Fun(_) | Form::Op(Op::Head | Op::Pick), _))
    }

    // Which values.

    fn met(&self) -> Met {
        let mut met = Met::new();
        for t in &self.case.live {
            for x in self.spoken_of(*t) {
                let r = self.root(*x);
                let v = met.entry(self.t.sort[*x].clone()).or_default();
                if self.t.deep[*x] < DEEP && !v.iter().any(|y| self.root(*y) == r) {
                    v.push(*x);
                }
            }
        }
        met
    }
    /// The values that a term looks for, or sets beside others.
    fn spoken_of(&self, t: Term) -> &[Term] {
        let Node::App(f, v) = &self.t.node[t] else { return &[] };
        match f {
            Form::Op(Op::In) => &v[..1],
            Form::At => &v[1..],
            Form::Put => &v[1..v.len() - 1],
            Form::Set | Form::Fun(_) => v,
            Form::Op(Op::Equal) if !matches!(self.t.sort[v[0]], Sort::Bool | Sort::Set(..) | Sort::Map(..)) => v,
            _ => &[],
        }
    }
    /// What a constructor holds, for a sort of which nothing else is spoken of.
    fn add_held(&self, sorts: &[&Sort], met: &mut Met) {
        for s in sorts.iter().filter(|s| !met.contains_key(s)).copied().collect::<BTreeSet<_>>() {
            let held = self.case.live.iter().filter_map(|t| if let Node::App(Form::Con(..), v) = &self.t.node[*t] { Some(v) } else { None }).flatten();
            let mut v: Vec<Term> = held.copied().filter(|x| self.t.sort[*x] == *s && self.t.deep[*x] < DEEP).collect();
            v.sort();
            v.dedup_by_key(|x| self.root(*x));
            met.insert(s.clone(), v);
        }
    }
    /// Of a sort that only lists its values, all; or it is told that some were left out.
    fn add_listed(&mut self, sorts: &[&Sort], met: &mut Met) {
        let core = self.t.core;
        for s in sorts {
            let all: Vec<Term> = match s {
                Sort::Bool => vec![YES, NO],
                Sort::Name(i) => match &core.sorts[*i].cons {
                    Some(c) if c.iter().all(|c| c.fields.is_empty()) => (0..c.len()).map(|k| self.t.app(Form::Con(*i, k), vec![], (*s).clone())).collect(),
                    _ => continue,
                },
                _ => continue,
            };
            let mut there = met.get(*s).cloned().unwrap_or_default();
            let was = there.len();
            for x in all {
                if there.iter().all(|y| self.root(*y) != self.root(x)) {
                    there.push(x);
                }
            }
            if self.listed {
                met.insert((*s).clone(), there);
            } else {
                self.more |= there.len() > was;
            }
        }
    }

    // What the statement says of them.

    /// `exists x . b` is true: `b` holds of something.
    fn name(&mut self, t: Term) {
        let Node::Bind(_, vars, ..) = self.t.node[t].clone() else { return };
        if self.once(t, t, Once::Named) {
            let v: Vec<Term> = vars.iter().enumerate().map(|(j, i)| self.t.app(Form::Some(j, t), vec![], self.t.var_sort(*i))).collect();
            let b = self.t.open(t, &v);
            self.tell(b);
        }
    }

    fn try_with(&mut self, t: Term, v: &[Term]) {
        self.t.now = v.iter().map(|x| self.t.deep[*x]).max().unwrap_or(0).max(self.t.deep[t]);
        let key = v.iter().fold(0usize, |k, x| k.wrapping_mul(1_000_003).wrapping_add(*x + 1));
        if !self.once(t, key, Once::Tried) {
            return;
        }
        match self.t.node[t].clone() {
            Node::Bind(Binder::Some, ..) => {
                self.t.now = self.t.now.saturating_add(1);
                let b = self.t.open(t, v);
                self.join(b, NO);
            }
            Node::App(Form::Op(Op::AtMost), w) => {
                let (a, b) = (self.t.among(v[0], w[0]), self.t.among(v[0], w[1]));
                let not_a = self.t.not(a);
                let d = self.t.or(vec![not_a, b]);
                self.tell(d);
            }
            _ => {
                // It is in each of the equal sets, or in none.
                let all: Vec<Term> = self.terms(t).iter().filter(|m| self.says_what_is_in_it(**m)).copied().collect();
                let i = self.t.among(v[0], t);
                for m in all {
                    let j = self.t.among(v[0], m);
                    self.join(i, j);
                }
            }
        }
    }
}

/// Every group of values, one of each sort, up to `MOST`.
fn groups(sorts: &[Sort], met: &Met) -> Vec<Vec<Term>> {
    let mut all: Vec<Vec<Term>> = vec![vec![]];
    for s in sorts {
        let of = met.get(s).map_or(&[][..], |v| v);
        all = all.into_iter().flat_map(|v| of.iter().map(move |x| [&v[..], &[*x]].concat())).collect();
        all.truncate(MOST);
    }
    all
}
