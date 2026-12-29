//! Whole numbers: what the terms say of them as linear inequalities, and whether these contradict each other.
use super::Solver;
use crate::logic::linear::{contradict, Line};
use crate::logic::term::*;
use core_lang::tree::*;
use std::collections::BTreeSet;

/// What is said of numbers in one case.
#[derive(Default)]
struct Said {
    zero: Vec<Line>,
    below: Vec<Line>,
    /// The classes that are numbers of a sort.
    of: BTreeSet<Term>,
    /// Whether any term compares numbers or works one out.
    any: bool,
}

impl Solver<'_, '_> {
    /// A difference or a cast that may be out of its sort is first asked about.
    pub fn numbers_contradict(&mut self) -> bool {
        let mut said = Said::default();
        for t in self.case.live.clone() {
            let Node::App(f, v) = self.t.node[t].clone() else { continue };
            if v.first().is_some_and(|a| self.t.low(*a).is_some()) {
                if self.say(t, &f, &v, &mut said) {
                    said.of.extend(v.iter().chain([&t]).filter(|x| self.t.low(**x).is_some()).map(|x| self.root(*x)));
                }
            } else if f == Form::Op(Op::Size) {
                said.of.insert(self.root(t));
            }
        }
        for r in &said.of {
            let low = match self.terms(*r).iter().filter_map(|m| self.t.low(*m)).max() {
                Some(Low::Nat) => 0,
                Some(Low::Pos) => 1,
                _ => continue,
            };
            said.below.extend(Line::num(low).plus(&self.line(*r), -1));
        }
        said.any && contradict(said.zero, said.below)
    }

    /// The class of a term as a line: the number that it is, or a variable.
    fn line(&self, t: Term) -> Line {
        let n = self.terms(t).iter().find_map(|m| self.t.number(*m));
        n.map_or_else(|| Line::var(self.root(t)), |n| {
            let size = n.size.min(1 << 100) as i128;
            Line::num(if n.below { -size } else { size })
        })
    }

    /// What one term says of its numbers; false where it says nothing.
    fn say(&mut self, t: Term, f: &Form, v: &[Term], said: &mut Said) -> bool {
        let l: Vec<Line> = v.iter().take(2).map(|a| self.line(*a)).collect();
        match (f, &l[..]) {
            (Form::Op(op @ (Op::Less | Op::AtMost)), [a, b]) => self.say_compared(t, (*op == Op::Less) as i128, a, b, said),
            (Form::Op(Op::Add | Op::Take | Op::Times) | Form::Cast, _) => self.say_worked_out(t, f, v, &l, said),
            (Form::Op(op @ (Op::Div | Op::Mod)), [a, d]) if d.sum.is_empty() && d.than > 0 && self.t.low(v[0]) != Some(Low::Int) => {
                self.say_divided(t, *op, a, d.than, said);
                true
            }
            _ => false,
        }
    }
    /// `a + n <= b`, where that is decided.
    fn say_compared(&mut self, t: Term, n: i128, a: &Line, b: &Line, said: &mut Said) -> bool {
        said.any = true;
        match self.truth(t) {
            Some(true) => said.below.extend(a.minus(b, n)),
            Some(false) => said.below.extend(b.minus(a, 1 - n)),
            None => return false,
        }
        true
    }
    fn say_worked_out(&mut self, t: Term, f: &Form, v: &[Term], l: &[Line], said: &mut Said) -> bool {
        let is = match (f, l) {
            (Form::Cast, [a]) => Some(a.clone()),
            (Form::Op(Op::Add), [a, b]) => a.plus(b, 1),
            (Form::Op(Op::Take), [a, b]) => a.plus(b, -1),
            (Form::Op(Op::Times), [a, b]) if a.sum.is_empty() => Line::default().plus(b, a.than),
            (Form::Op(Op::Times), [a, b]) if b.sum.is_empty() => Line::default().plus(a, b.than),
            _ => None,
        };
        let Some(is) = is else { return false };
        if !self.is_of_its_sort(t, f, v) {
            return false;
        }
        said.zero.extend(self.line(t).plus(&is, -1));
        said.any = true;
        true
    }
    /// Of `a` over the number `by`: `by * t <= a < by * t + by` for the quotient, `t < by` and `t <= a` for the rest.
    fn say_divided(&mut self, t: Term, op: Op, a: &Line, by: i128, said: &mut Said) {
        let t = self.line(t);
        if op == Op::Div {
            let whole = Line::default().plus(&t, by);
            said.below.extend(whole.as_ref().and_then(|w| w.plus(a, -1)));
            said.below.extend(whole.as_ref().and_then(|w| a.minus(w, 1 - by)));
        } else {
            said.below.extend(t.plus(&Line::num(1), 1 - by));
            said.below.extend(t.plus(a, -1));
        }
        said.any = true;
    }

    /// Whether the number that `t` works out is of its sort; asked as a statement when it is not plain.
    fn is_of_its_sort(&mut self, t: Term, f: &Form, v: &[Term]) -> bool {
        let Some(to) = self.t.low(t) else { return false };
        let of = self.t.sort[v[0]].clone();
        let plain = to == Low::Int || v.iter().filter_map(|a| self.t.low(*a)).min().is_some_and(|l| l >= to);
        let q = match f {
            Form::Cast | Form::Op(Op::Times) if plain => return true,
            Form::Cast => self.t.above(v[0], &of, to),
            Form::Op(op) if *op != Op::Times => self.t.stays(*op, v, to),
            _ => return false,
        };
        self.live(q);
        self.truth(q) == Some(true)
    }
}
