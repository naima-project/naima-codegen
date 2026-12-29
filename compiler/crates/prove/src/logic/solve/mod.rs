//! Whether some statements can all be true: equalities by classes of equal terms, membership, constructors, whole numbers,
//! and cases. "Never" is a proof. "Perhaps" is no proof of the contrary: it comes with the case that was left open.
mod calls;
mod classes;
mod collections;
mod equal;
mod follow;
mod numbers;
mod pick;
mod values;

use super::lemma::Known;
use super::term::*;
use classes::Case;
use core_lang::tree::*;

/// How deep maps that call themselves, and statements about all values, are opened.
const DEEP: u8 = 3;
/// Cases looked at, and terms looked at, before it gives up. Counted and not timed, so that the answer is always the same.
const CASES: usize = 400;
const LOOKS: usize = 200_000;
/// How much less for what is only tried.
const LESS: usize = 4;

/// `Err` is a case in which all may be true, by what is known in it.
pub type Told = Result<(), Vec<Term>>;

/// Whether these can never be true together. What holds of every value is tried with the values that are spoken of; and if that
/// is not enough, once more with all of each sort that only lists its values, which costs cases that others may need.
pub fn never_all(t: &mut Terms, known: &Known, v: &[Term]) -> Told {
    let (told, more) = never_with(t, known, v, false);
    if told.is_err() && more { never_with(t, known, v, true).0.or(told) } else { told }
}

/// The same, tried once; and whether there were values that were not tried.
fn never_with(t: &mut Terms, known: &Known, v: &[Term], listed: bool) -> (Told, bool) {
    let less = if known.trying { LESS } else { 1 };
    let now = t.now;
    let mut s = Solver { t, known, case: Case::default(), cases: CASES / less, looks: LOOKS / less, listed, more: false };
    s.live(NO);
    s.live(YES);
    v.iter().for_each(|a| s.tell(*a));
    let told = s.split(v);
    let more = s.more;
    t.now = now;
    (told, more)
}

struct Solver<'a, 'c> {
    t: &'a mut Terms<'c>,
    known: &'a Known,
    /// The case being looked at.
    case: Case,
    /// How many cases, and how many terms, may still be looked at.
    cases: usize,
    looks: usize,
    /// Whether all values of a sort that only lists them are tried; and whether some were left out.
    listed: bool,
    more: bool,
}

impl Solver<'_, '_> {
    /// All that follows; and where that is not enough, a statement that is not decided, true and then false.
    fn split(&mut self, asked: &[Term]) -> Told {
        self.settle();
        let on = if !self.case.never && self.cases > 0 && self.looks > 0 { self.pick() } else { None };
        if self.case.never {
            return Ok(());
        }
        let Some(on) = on else { return Err(self.decided(asked)) };
        self.cases -= 1;
        let case = std::mem::take(&mut self.case);
        for v in [YES, NO] {
            self.case = case.clone();
            self.join(on, v);
            self.split(asked)?;
        }
        Ok(())
    }

    /// Everything that follows without asking, until there is no more, or it cannot be.
    fn settle(&mut self) {
        while !self.case.never {
            if let Some((a, b)) = self.case.joins.pop() {
                self.merge(a, b);
            } else if let Some(t) = self.case.todo.pop() {
                if self.looks == 0 {
                    return;
                }
                self.looks -= 1;
                self.t.now = self.t.deep[t];
                self.follow(t);
            } else if self.numbers_contradict() {
                self.case.never = true;
            } else {
                self.try_values();
                if self.case.joins.is_empty() && self.case.todo.is_empty() {
                    return;
                }
            }
        }
    }

    /// The plain statements that are decided in this case, for people.
    fn decided(&mut self, asked: &[Term]) -> Vec<Term> {
        let mut out = vec![];
        for t in self.case.live.clone() {
            let plain = matches!(&self.t.node[t], Node::Free(..) | Node::App(Form::Op(Op::Equal | Op::In | Op::Less | Op::AtMost) | Form::Made(_) | Form::Fun(_), _));
            if !plain || self.t.sort[t] != Sort::Bool || self.t.deep[t] != 0 || asked.contains(&t) {
                continue;
            }
            if let Some(is) = self.truth(t) {
                out.push(if is { t } else { self.t.not(t) });
            }
        }
        out
    }
}
