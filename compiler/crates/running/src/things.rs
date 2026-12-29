//! What is `opaque`, as the interpreter has it: a name alone. Each thing that comes in gets a new one, and one that was given away
//! is there no more, whoever still has its name.
use crate::queue::Joined;
use core_lang::tree::{Id, Sort};
use meaning::value::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use text::source::Span;

#[derive(Default)]
pub struct Things {
    /// How many of each sort have come.
    came: RefCell<BTreeMap<Id, u64>>,
    away: RefCell<BTreeSet<Value>>,
}

impl Joined<'_> {
    /// What comes from outside, each opaque thing with its name.
    pub(crate) fn named(&self, sorts: &[Sort], v: Vec<Value>) -> Vec<Value> {
        v.into_iter().zip(sorts).map(|(v, s)| self.a_name(s).unwrap_or(v)).collect()
    }
    fn a_name(&self, s: &Sort) -> Option<Value> {
        let Sort::Name(i) = s else { return None };
        if !self.wiring.is_opaque(s) {
            return None;
        }
        let mut came = self.things.came.borrow_mut();
        let n = came.entry(*i).or_default();
        *n += 1;
        Some(Value::Con(*i, 0, Rc::new(vec![Value::Num(Int::new(false, u128::from(*n)))])))
    }

    /// These go out: each opaque thing must be there still, and it is not after this, but for those that are only lent.
    pub(crate) fn handed(&self, sorts: &[Sort], lent: &[bool], v: &[Value], at: &[Span]) -> Ran<()> {
        let is_lent = |k: usize| lent.get(k).copied().unwrap_or(false);
        let things = |of: bool| (0..v.len()).filter(move |k| is_lent(*k) == of).filter(|k| self.wiring.is_opaque(&sorts[*k]));
        // What is given goes first: nothing is lent and given in one act.
        for k in things(false).chain(things(true)) {
            let mut away = self.things.away.borrow_mut();
            if away.contains(&v[k]) {
                return fault(at[k], "it was given away, and is here no more");
            }
            if !is_lent(k) {
                away.insert(v[k].clone());
            }
        }
        Ok(())
    }
}
