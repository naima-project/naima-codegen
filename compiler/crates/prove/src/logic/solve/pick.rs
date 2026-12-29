//! The statement on which to go on by cases: one that would settle another.
use super::Solver;
use crate::logic::term::*;
use core_lang::tree::*;

impl Solver<'_, '_> {
    /// Of all that may be asked the one of the lowest rank, and then the one with the fewest maps opened to get to it.
    /// `None` where there is nothing to ask, or where it is seen that the case cannot be.
    pub fn pick(&mut self) -> Option<Term> {
        let mut best: Option<((u8, u8, Term), Term)> = None;
        for t in self.case.live.clone() {
            let asks = self.asks(t);
            if self.case.never {
                return None;
            }
            let Some((rank, on)) = asks else { continue };
            let key = (rank, self.t.deep[t], t);
            if best.as_ref().is_none_or(|b| key < b.0) {
                best = Some((key, on));
            }
        }
        best.map(|b| b.1)
    }

    /// What to ask because of this term, and its rank.
    fn asks(&mut self, t: Term) -> Option<(u8, Term)> {
        let Node::App(f, v) = self.t.node[t].clone() else { return None };
        let is = self.truth(t);
        let of = self.t.sort[*v.first()?].clone();
        match (&f, is, &of) {
            (Form::Op(Op::And), Some(false), _) | (Form::Op(Op::Or), Some(true), _) => Some((0, self.unknown(v[0])?)),
            (Form::If, _, _) => {
                let open = self.t.sort[t] == Sort::Bool && is.is_none();
                Some((if open { 2 } else { 1 }, self.unknown(v[0])?))
            }
            (Form::Op(Op::Equal), Some(_), Sort::Bool) => Some((1, self.unknown(v[0])?)),
            (Form::Op(Op::Equal), Some(false), Sort::Num(_)) => self.which_is_less(v[0], v[1]),
            (Form::Op(Op::Equal | Op::Less | Op::AtMost), None, Sort::Num(_)) => Some((3, t)),
            (Form::Made(_), None, _) | (Form::Op(Op::Equal), None, Sort::List(_)) => Some((4, t)),
            _ => None,
        }
    }

    /// Of two numbers that differ one is less.
    fn which_is_less(&mut self, a: Term, b: Term) -> Option<(u8, Term)> {
        let (l, g) = (self.t.less(a, b), self.t.less(b, a));
        self.live(l);
        self.live(g);
        match (self.truth(l), self.truth(g)) {
            (Some(true), _) | (_, Some(true)) => None,
            (Some(false), Some(false)) => {
                self.case.never = true;
                None
            }
            (None, _) => Some((1, l)),
            (_, None) => Some((1, g)),
        }
    }

    /// The first plain statement in this one that is not decided.
    fn unknown(&self, t: Term) -> Option<Term> {
        if self.truth(t).is_some() {
            return None;
        }
        match &self.t.node[t] {
            Node::App(Form::Op(Op::And | Op::Or | Op::Not), v) => v.iter().find_map(|x| self.unknown(*x)).or(Some(t)),
            _ => Some(t),
        }
    }
}
