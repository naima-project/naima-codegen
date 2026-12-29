//! What follows from `a == b`, and from its being false.
use super::classes::Once;
use super::Solver;
use crate::logic::term::*;
use core_lang::tree::*;

impl Solver<'_, '_> {
    pub fn equal(&mut self, t: Term, a: Term, b: Term, is: Option<bool>) {
        if self.same(a, b) {
            return self.join(t, YES);
        }
        if is == Some(true) {
            return self.join(a, b);
        }
        if self.t.sort[a] == Sort::Bool {
            return self.equal_truths(t, a, b);
        }
        if is == Some(false) && self.once(t, t, Once::Meaning) {
            self.case.apart.push((a, b));
        }
        if let (Some(x), Some(y)) = (self.shape(a), self.shape(b)) {
            return self.equal_shapes(t, x, y);
        }
        for (x, y) in [(a, b), (b, a)] {
            if let Some((k, v)) = self.shape(x) {
                self.equal_to_shape(t, k, v.is_empty(), y, is);
            }
        }
        if is == Some(false) && self.once(t, t, Once::Differ) {
            self.differ(t, a, b);
        }
    }

    fn equal_truths(&mut self, t: Term, a: Term, b: Term) {
        let (known, other) = match (self.truth(a), self.truth(b)) {
            (Some(x), Some(y)) => return self.join(t, (x == y) as Term),
            (Some(x), None) => (x, b),
            (None, Some(y)) => (y, a),
            (None, None) => return,
        };
        let same = if known { other } else { self.t.not(other) };
        self.join(t, same);
    }

    /// Two values of which the constructor is known are equal part by part.
    fn equal_shapes(&mut self, t: Term, (j, v): (usize, Vec<Term>), (k, w): (usize, Vec<Term>)) {
        if j != k {
            self.join(t, NO);
        } else if self.once(t, t, Once::Parts) {
            let all = v.into_iter().zip(w).map(|(x, y)| self.t.equal(x, y)).collect();
            let all = self.t.and(all);
            self.join(t, all);
        }
    }

    /// One side is known to be made by `k`, of nothing or of something: the other is too, or it is not equal.
    fn equal_to_shape(&mut self, t: Term, k: usize, of_nothing: bool, y: Term, is: Option<bool>) {
        match self.t.sort[y].clone() {
            Sort::Name(_) => {
                let by = self.t.made_by(vec![k], y);
                if of_nothing {
                    self.join(t, by);
                } else if is == Some(false) && self.once(t, t, Once::Made) {
                    self.live(by);
                }
                if self.truth(by) == Some(false) {
                    self.join(t, NO);
                }
            }
            // A list that is not empty has a first and a rest.
            s @ Sort::List(_) if k == 0 && is == Some(false) && self.once(y, y, Once::Ends) => {
                let Sort::List(e) = &s else { return };
                let first = self.t.sign(Op::Head, vec![y], (**e).clone());
                let rest = self.t.sign(Op::Tail, vec![y], s.clone());
                let both = self.t.sign(Op::First, vec![first, rest], s.clone());
                self.join(y, both);
            }
            _ => {}
        }
    }

    /// Two sets that differ differ in some value, and two maps at some key: it gets a name.
    fn differ(&mut self, t: Term, a: Term, b: Term) {
        let now = self.t.now;
        self.t.now += 1;
        match self.t.sort[a].clone() {
            Sort::Set(e, _) => {
                let x = self.t.app(Form::Some(0, t), vec![], *e);
                let (in_a, in_b) = (self.t.among(x, a), self.t.among(x, b));
                let (not_a, not_b) = (self.t.not(in_a), self.t.not(in_b));
                let (only_a, only_b) = (self.t.and(vec![in_a, not_b]), self.t.and(vec![not_a, in_b]));
                let one = self.t.or(vec![only_a, only_b]);
                self.tell(one);
            }
            Sort::Map(k, r) => {
                let key: Vec<Term> = k.iter().enumerate().map(|(j, s)| self.t.app(Form::Some(j, t), vec![], s.clone())).collect();
                let [x, y] = [a, b].map(|m| self.t.at(m, &key, (*r).clone()));
                let same = self.t.equal(x, y);
                let other = self.t.not(same);
                self.tell(other);
            }
            _ => {}
        }
        self.t.now = now;
    }
}
