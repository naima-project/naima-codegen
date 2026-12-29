//! Maps: a map given as a value, at a key; and a map of the model, by its equations or by what is known of all its values.
use super::classes::Once;
use super::{Solver, DEEP};
use crate::logic::lemma::says;
use crate::logic::term::*;
use core_lang::tree::*;

impl Solver<'_, '_> {
    // A map as a value, by how it is made.

    /// `m` at `k`, which is `t`.
    pub fn at(&mut self, m: Term, k: &[Term], t: Term) -> Option<Term> {
        let s = self.t.sort[t].clone();
        match self.t.node[m].clone() {
            Node::App(Form::Put, v) => {
                let (old, x) = (v[0], *v.last()?);
                let same = v[1..v.len() - 1].iter().zip(k).map(|(a, b)| self.t.equal(*a, *b)).collect();
                let same = self.t.and(same);
                let old = self.t.at(old, k, s.clone());
                Some(self.t.choose(same, x, old, s))
            }
            Node::App(Form::If, v) => {
                let [a, b] = [v[1], v[2]].map(|m| self.t.at(m, k, s.clone()));
                Some(self.t.choose(v[0], a, b, s))
            }
            Node::Bind(Binder::Map, ..) => Some(self.t.open(m, k)),
            _ => None,
        }
    }

    pub fn plain(&mut self, m: Term) -> Option<Term> {
        match self.t.node[m].clone() {
            Node::App(Form::Put, v) => Some(self.t.plain(v[0])),
            Node::App(Form::If, v) => {
                let [a, b] = [v[1], v[2]].map(|m| self.t.plain(m));
                Some(self.t.choose(v[0], a, b, Sort::Bool))
            }
            _ => None,
        }
    }

    /// The rows of `m`, which are `t`.
    pub fn rows(&mut self, m: Term, t: Term) -> Option<Term> {
        let s = self.t.sort[t].clone();
        match self.t.node[m].clone() {
            Node::App(Form::Put, v) => {
                let old = self.t.rows(v[0]);
                let one = self.t.app(Form::Set, vec![v[1]], s.clone());
                Some(self.t.sign(Op::Union, vec![old, one], s))
            }
            Node::App(Form::If, v) => {
                let [a, b] = [v[1], v[2]].map(|m| self.t.rows(m));
                Some(self.t.choose(v[0], a, b, s))
            }
            Node::Bind(Binder::Map, ..) => Some(self.t.nil(&s)),
            _ => None,
        }
    }

    // A map of the model.

    pub fn call(&mut self, t: Term, f: Id, v: &[Term]) {
        let again = self.known.again.get(f) == Some(&true);
        if again && self.t.now < DEEP {
            self.lemmas(t, f, v);
            self.of_joined(t, f, v);
        }
        let Some(cases) = &self.t.core.funs[f].cases else { return };
        let ready = |c: &Case| c.with.iter().zip(v).all(|(p, a)| self.settled(p, *a));
        if self.is_done(t, Once::Opened) || self.t.now >= DEEP || again && !cases.iter().all(ready) {
            return;
        }
        let now = self.t.now;
        self.t.now += again as u8;
        self.once(t, t, Once::Opened);
        self.open(t, cases, v);
        self.t.now = now;
    }

    fn lemmas(&mut self, t: Term, f: Id, v: &[Term]) {
        if self.once(t, t, Once::Lemmas) {
            for q in says(self.t, self.known, f, v, t) {
                self.tell(q);
            }
        }
    }

    /// Of two lists one after the other, what it says of each.
    fn of_joined(&mut self, t: Term, f: Id, v: &[Term]) {
        let Some(op) = self.known.joins.get(&f) else { return };
        for m in self.terms(v[0]).to_vec() {
            let Node::App(Form::Op(how @ (Op::Join | Op::Last)), w) = self.t.node[m].clone() else { continue };
            if self.once(t, m, Once::Joined) {
                let (l, s) = (self.t.sort[v[0]].clone(), self.t.sort[t].clone());
                let nil = self.t.nil(&l);
                let rest = if how == Op::Join { w[1] } else { self.t.sign(Op::First, vec![w[1], nil], l) };
                let [a, b] = [w[0], rest].map(|l| self.t.app(Form::Fun(f), [&[l], &v[1..]].concat(), s.clone()));
                let d = self.t.sign(*op, vec![a, b], s);
                self.join(t, d);
            }
        }
    }

    /// The equations, one after the other: `if(it fits the first, its result, if(it fits the second, ..))`.
    fn open(&mut self, t: Term, cases: &[Case], v: &[Term]) {
        let mut all = vec![];
        for case in cases {
            let mut env = Env::new();
            let fits = self.t.fits_all(&case.with, v, &mut env);
            let mut fits = self.t.and(fits);
            if let Some(w) = &case.when {
                let w = self.t.of(w, &env);
                fits = self.t.and(vec![fits, w]);
            }
            all.push((fits, self.t.of(&case.result, &env)));
        }
        let s = self.t.sort[t].clone();
        let d = all.into_iter().rev().fold(t, |d, (q, r)| self.t.choose(q, r, d, s.clone()));
        self.join(t, d);
    }

    /// Whether the constructors that this pattern looks at are known.
    fn settled(&self, p: &Pattern, a: Term) -> bool {
        match p {
            Pattern::Var(_) | Pattern::Is(_) => true,
            Pattern::Con(_, k, v) => self.has_one_constructor(a) || match self.shape(a) {
                None => false,
                Some((j, w)) => j != *k || v.iter().zip(w).all(|(p, a)| self.settled(p, a)),
            },
            Pattern::First(x, l) => match self.shape(a) {
                None => false,
                Some((0, _)) => true,
                Some((_, w)) => self.settled(x, w[0]) && self.settled(l, w[1]),
            },
        }
    }
}
