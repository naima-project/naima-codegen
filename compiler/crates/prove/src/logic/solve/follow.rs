//! What follows from one term, by what is known of the terms inside it.
use super::classes::Once;
use super::Solver;
use crate::logic::term::*;
use core_lang::tree::*;

impl Solver<'_, '_> {
    pub fn follow(&mut self, t: Term) {
        let Node::App(f, v) = self.t.node[t].clone() else { return };
        let is = if self.t.sort[t] == Sort::Bool { self.truth(t) } else { None };
        match (&f, &v[..]) {
            (Form::Op(Op::Not), [a]) => self.not(t, *a, is),
            (Form::Op(op @ (Op::And | Op::Or)), [a, b]) => self.and(t, *a, *b, is, *op == Op::And),
            (Form::Op(Op::Equal), [a, b]) => self.equal(t, *a, *b, is),
            (Form::If, [q, a, b]) => self.choice(t, *q, *a, *b),
            (Form::Field(at), [e]) => self.field(t, at, *e),
            (Form::Made(by), [e]) => self.made(t, by, *e, is),
            (Form::Op(Op::In), [x, s]) => self.by_how(t, *s, |p, m| p.among(*x, m)),
            (Form::At, [m, k @ ..]) => self.by_how(t, *m, |p, m| p.at(m, k, t)),
            (Form::Plain, [m]) => self.by_how(t, *m, Self::plain),
            (Form::Rows, [m]) => self.by_how(t, *m, |p, m| p.rows(m, t)),
            (Form::Fun(f), _) => self.call(t, *f, &v),
            (Form::Op(op), _) => self.sign_of(t, *op, &v, is),
            _ => {}
        }
    }

    /// What `t` is by how `of` is made: for each term equal to it, once.
    fn by_how(&mut self, t: Term, of: Term, is: impl Fn(&mut Self, Term) -> Option<Term>) {
        for m in self.terms(of).to_vec() {
            if self.once(t, m, Once::ByHow) {
                if let Some(d) = is(self, m) {
                    self.join(t, d);
                }
            }
        }
    }

    fn not(&mut self, t: Term, a: Term, is: Option<bool>) {
        if let Some(x) = self.truth(a) {
            self.join(t, !x as Term);
        }
        if let Some(x) = is {
            self.join(a, !x as Term);
        }
    }

    /// `||` is `&&` with the two truth values exchanged: `all` is the one that both have to be.
    fn and(&mut self, t: Term, a: Term, b: Term, is: Option<bool>, all: bool) {
        let (x, y) = (self.truth(a), self.truth(b));
        if x == Some(!all) || y == Some(!all) {
            self.join(t, !all as Term);
        } else if x == Some(all) {
            self.join(t, b);
        } else if y == Some(all) {
            self.join(t, a);
        } else if is == Some(all) {
            self.join(a, all as Term);
            self.join(b, all as Term);
        } else if self.same(a, b) {
            self.join(t, a);
        }
    }

    fn choice(&mut self, t: Term, q: Term, a: Term, b: Term) {
        match self.truth(q) {
            Some(x) => self.join(t, if x { a } else { b }),
            None if self.same(a, b) => self.join(t, a),
            None => {}
        }
    }

    fn field(&mut self, t: Term, at: &[(usize, usize)], e: Term) {
        if let Some((k, v)) = self.shape(e) {
            if let Some((_, j)) = at.iter().find(|x| x.0 == k) {
                self.join(t, v[*j]);
            }
        } else if self.has_one_constructor(e) {
            self.expand(e, 0);
        }
    }

    fn made(&mut self, t: Term, by: &[usize], e: Term, is: Option<bool>) {
        if let Some((k, _)) = self.shape(e) {
            self.join(t, by.contains(&k) as Term);
        } else if let Some(x) = is {
            let Sort::Name(s) = self.t.sort[e] else { return };
            let all = self.t.core.sorts[s].cons.as_ref().map_or(0, |c| c.len());
            let mut can: Vec<usize> = (0..all).filter(|k| by.contains(k) == x).collect();
            // What the other statements about the same value leave.
            for u in self.uses(e).iter() {
                if let (Node::App(Form::Made(o), v), Some(y)) = (&self.t.node[*u], self.truth(*u)) {
                    if self.same(v[0], e) {
                        can.retain(|k| o.contains(k) == y);
                    }
                }
            }
            match can[..] {
                [] => self.case.never = true,
                [k] => self.expand(e, k),
                _ => {}
            }
        }
    }

    pub fn has_one_constructor(&self, e: Term) -> bool {
        matches!(self.t.sort[e], Sort::Name(s) if self.t.core.sorts[s].cons.as_ref().is_some_and(|c| c.len() == 1))
    }
    /// A value made by a constructor is that constructor of its fields.
    fn expand(&mut self, e: Term, k: usize) {
        let e = self.terms(e).iter().copied().min().unwrap_or(e);
        let Sort::Name(s) = self.t.sort[e] else { return };
        if self.once(e, k, Once::Expanded) {
            let fields = self.t.core.sorts[s].cons.as_ref().map_or(0, |c| c[k].fields.len());
            let v = (0..fields).map(|j| self.t.field(e, k, j)).collect();
            let d = self.t.app(Form::Con(s, k), v, Sort::Name(s));
            self.join(e, d);
        }
    }
}
