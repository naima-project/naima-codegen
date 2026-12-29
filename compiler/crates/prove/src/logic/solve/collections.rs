//! Lists and sets: what is in one, by how it is made; and what follows from the signs on them.
use super::classes::Once;
use super::Solver;
use crate::logic::term::*;
use core_lang::tree::*;

impl Solver<'_, '_> {
    /// `x in s`, by how `s` is made.
    pub fn among(&mut self, x: Term, s: Term) -> Option<Term> {
        match self.t.node[s].clone() {
            Node::App(Form::Set, v) => {
                let v = v.into_iter().map(|y| self.t.equal(x, y)).collect();
                Some(self.t.or(v))
            }
            Node::App(Form::Nil, _) => Some(NO),
            Node::App(Form::Op(op), v) => self.among_sign(x, s, op, v[0], *v.last()?),
            Node::App(Form::If, v) => {
                let (y, z) = (self.t.among(x, v[1]), self.t.among(x, v[2]));
                Some(self.t.choose(v[0], y, z, Sort::Bool))
            }
            Node::Bind(Binder::Such, ..) => Some(self.t.open(s, &[x])),
            Node::App(Form::Elements, v) => Some(self.t.among(x, v[0])),
            Node::App(Form::Off(k), v) => {
                let Sort::Map(_, r) = self.t.sort[v[0]].clone() else { return None };
                let y = self.t.at(v[0], &[x], *r);
                let made = self.t.made_by(vec![k], y);
                let (off, z) = (self.t.not(made), self.t.among(x, v[1]));
                Some(self.t.and(vec![z, off]))
            }
            _ => None,
        }
    }

    /// `x in s`, where `s` is the sign `op` on `a`, or on `a` and `b`.
    fn among_sign(&mut self, x: Term, s: Term, op: Op, a: Term, b: Term) -> Option<Term> {
        Some(match op {
            Op::Union | Op::Join => {
                let (y, z) = (self.t.among(x, a), self.t.among(x, b));
                self.t.or(vec![y, z])
            }
            Op::Meet => {
                let (y, z) = (self.t.among(x, a), self.t.among(x, b));
                self.t.and(vec![y, z])
            }
            Op::Minus => {
                let (y, z) = (self.t.among(x, a), self.t.among(x, b));
                let z = self.t.not(z);
                self.t.and(vec![y, z])
            }
            Op::First => {
                let (y, z) = (self.t.equal(x, a), self.t.among(x, b));
                self.t.or(vec![y, z])
            }
            Op::Last => {
                let (y, z) = (self.t.among(x, a), self.t.equal(x, b));
                self.t.or(vec![y, z])
            }
            Op::Tail | Op::Front => {
                self.rest_is_part(x, s, a);
                return None;
            }
            _ => return None,
        })
    }
    /// What is in the rest is in the whole, where there is a rest.
    fn rest_is_part(&mut self, x: Term, rest: Term, whole: Term) {
        let s = self.t.sort[whole].clone();
        let nil = self.t.nil(&s);
        let (r, w, none) = (self.t.among(x, rest), self.t.among(x, whole), self.t.equal(whole, nil));
        let r = self.t.not(r);
        let d = self.t.or(vec![r, w, none]);
        self.tell(d);
    }

    /// What follows from `t`, the sign `op` on `v`.
    pub fn sign_of(&mut self, t: Term, op: Op, v: &[Term], is: Option<bool>) {
        let of = &self.t.sort[v[0]];
        match (op, of) {
            (Op::AtMost, Sort::Set(..)) => self.part(t, v[0], v[1], is),
            (Op::Less, Sort::Set(..)) => self.less(t, v[0], v[1]),
            (Op::Max | Op::Min, Sort::Num(_)) => self.greater(t, op, v[0], v[1]),
            (Op::Union, _) => self.union(t, v[0], v[1]),
            (Op::Meet, _) => self.meet(t, v[0], v[1]),
            (Op::Minus, _) => self.minus(t, v[0], v[1]),
            (Op::Head | Op::Tail, _) => {
                if let Some((1, w)) = self.shape(v[0]) {
                    self.join(t, w[(op == Op::Tail) as usize]);
                }
            }
            (Op::Last, _) => self.put_last(t, v[0], v[1]),
            (Op::Join, _) => self.joined(t, v[0], v[1]),
            (Op::Pick | Op::End, _) => self.one_of(t, v[0]),
            (Op::Size, _) => self.size(t, v[0]),
            _ => {}
        }
    }

    /// The empty collection of the sort of `t`, spoken of.
    fn empty(&mut self, t: Term) -> Term {
        let nil = self.t.nil(&self.t.sort[t].clone());
        self.live(nil);
        nil
    }

    /// `a <= b` for sets; where it is not so, something is in one and not in the other, and it gets a name.
    fn part(&mut self, t: Term, a: Term, b: Term, is: Option<bool>) {
        if self.same(a, b) {
            self.join(t, YES);
        }
        let Sort::Set(e, _) = self.t.sort[a].clone() else { return };
        if is == Some(false) && self.once(t, t, Once::Meaning) {
            self.t.now += 1;
            let x = self.t.app(Form::Some(0, t), vec![], *e);
            let (in_a, in_b) = (self.t.among(x, a), self.t.among(x, b));
            let not_b = self.t.not(in_b);
            self.tell(in_a);
            self.tell(not_b);
        }
    }
    fn less(&mut self, t: Term, a: Term, b: Term) {
        if self.once(t, t, Once::Meaning) {
            let (part, same) = (self.t.at_most(a, b), self.t.equal(a, b));
            let other = self.t.not(same);
            let d = self.t.and(vec![part, other]);
            self.join(t, d);
        }
    }
    /// The greater of two numbers, or the less.
    fn greater(&mut self, t: Term, op: Op, a: Term, b: Term) {
        if self.once(t, t, Once::Meaning) {
            let q = self.t.at_most(a, b);
            let (x, y) = if op == Op::Max { (b, a) } else { (a, b) };
            let d = self.t.choose(q, x, y, self.t.sort[t].clone());
            self.join(t, d);
        }
    }

    fn union(&mut self, t: Term, a: Term, b: Term) {
        let nil = self.empty(t);
        if self.same(t, nil) {
            self.join(a, nil);
            self.join(b, nil);
        }
        for (x, y) in [(a, b), (b, a)] {
            if self.same(x, nil) || self.same(x, y) {
                self.join(t, y);
            }
        }
    }
    fn meet(&mut self, t: Term, a: Term, b: Term) {
        let nil = self.empty(t);
        if self.same(a, nil) || self.same(b, nil) {
            self.join(t, nil);
        }
    }
    fn minus(&mut self, t: Term, a: Term, b: Term) {
        let nil = self.empty(t);
        if self.same(b, nil) {
            self.join(t, a);
        }
        if self.same(a, nil) || self.same(a, b) {
            self.join(t, nil);
        }
    }

    /// `l <| x` is not empty; and where the beginning of `l` is known it is said from the first on.
    fn put_last(&mut self, t: Term, l: Term, x: Term) {
        let s = self.t.sort[t].clone();
        let nil = self.t.nil(&s);
        let none = self.t.equal(t, nil);
        self.join(none, NO);
        let d = match self.shape(l) {
            Some((0, _)) => self.t.sign(Op::First, vec![x, nil], s),
            Some((_, w)) => {
                let rest = self.t.sign(Op::Last, vec![w[1], x], s.clone());
                self.t.sign(Op::First, vec![w[0], rest], s)
            }
            None => return,
        };
        self.join(t, d);
    }
    fn joined(&mut self, t: Term, a: Term, b: Term) {
        let s = self.t.sort[t].clone();
        let d = match self.shape(a) {
            Some((0, _)) => b,
            Some((_, w)) => {
                let rest = self.t.sign(Op::Join, vec![w[1], b], s.clone());
                self.t.sign(Op::First, vec![w[0], rest], s)
            }
            None if matches!(self.shape(b), Some((0, _))) => a,
            None => return,
        };
        self.join(t, d);
    }
    /// The one that is picked is in it, where there is one.
    fn one_of(&mut self, t: Term, of: Term) {
        if self.once(t, t, Once::Meaning) {
            let nil = self.t.nil(&self.t.sort[of].clone());
            let (none, among) = (self.t.equal(of, nil), self.t.among(t, of));
            let d = self.t.or(vec![none, among]);
            self.tell(d);
        }
    }

    // How many are in it.

    fn size(&mut self, t: Term, of: Term) {
        let (s, sort) = (self.t.sort[t].clone(), self.t.sort[of].clone());
        let nil = self.t.nil(&sort);
        if self.once(t, t, Once::Meaning) {
            let zero = self.t.num(0, s.clone());
            let (none, is_zero) = (self.t.equal(of, nil), self.t.equal(t, zero));
            self.join(none, is_zero);
        }
        if let (Sort::List(_), Some((1, w))) = (&sort, self.shape(of)) {
            if self.once(t, t, Once::Parts) {
                let one = self.t.num(1, s.clone());
                let rest = self.t.size_of(w[1], s.clone());
                let d = self.t.sign(Op::Add, vec![rest, one], s);
                self.join(t, d);
            }
        }
        if matches!(sort, Sort::Set(..)) {
            for m in self.terms(of).to_vec() {
                if self.once(t, m, Once::Size) {
                    self.size_of_set(t, m);
                }
            }
        }
    }

    /// What a set can be larger or smaller by, by how it is made.
    fn size_of_set(&mut self, t: Term, m: Term) {
        let Node::App(f, v) = self.t.node[m].clone() else { return };
        let s = self.t.sort[t].clone();
        let one = self.t.num(1, s.clone());
        match f {
            Form::Set if v.len() == 1 => self.join(t, one),
            Form::Op(op @ (Op::Union | Op::Minus)) => {
                let more = op == Op::Union;
                let before = self.t.size_of(v[0], s.clone());
                let (small, large) = if more { (before, t) } else { (t, before) };
                let d = match self.t.node[v[1]].clone() {
                    Node::App(Form::Set, x) if x.len() == 1 => {
                        let there = self.t.among(x[0], v[0]);
                        let next = self.t.sign(Op::Add, vec![small, one], s);
                        let by_one = self.t.equal(next, large);
                        let same = self.t.equal(t, before);
                        let (y, z) = if more { (same, by_one) } else { (by_one, same) };
                        self.t.choose(there, y, z, Sort::Bool)
                    }
                    _ => self.t.at_most(small, large),
                };
                self.tell(d);
            }
            _ => {}
        }
    }
}
