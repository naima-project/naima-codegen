//! When two values are the same, and when one is less, as mCRL2 has it.
use crate::run::Run;
use crate::value::*;
use std::collections::BTreeSet;
use text::source::Span;

impl Run<'_> {
    pub fn same(&self, a: &Value, b: &Value, span: Span) -> Ran<bool> {
        match (a, b) {
            (Value::List(a), Value::List(b)) => Ok(a.len() == b.len() && self.all_same(a, b, span)?),
            (Value::Con(_, j, a), Value::Con(_, k, b)) => Ok(j == k && self.all_same(a, b, span)?),
            (Value::Map(a), Value::Map(b)) => self.same_map(a, b, span),
            (a, b) => Ok(a == b),
        }
    }

    fn all_same(&self, a: &[Value], b: &[Value], span: Span) -> Ran<bool> {
        Ok(self.differ(a, b, span)?.is_none())
    }
    /// The first two that are not the same.
    fn differ<'v>(&self, a: &'v [Value], b: &'v [Value], span: Span) -> Ran<Option<(&'v Value, &'v Value)>> {
        for (x, y) in a.iter().zip(b) {
            if !self.same(x, y, span)? {
                return Ok(Some((x, y)));
            }
        }
        Ok(None)
    }

    fn same_map(&self, a: &MapValue, b: &MapValue, span: Span) -> Ran<bool> {
        for k in a.rows.keys().chain(b.rows.keys()).collect::<BTreeSet<_>>() {
            if !self.same(&self.at(a, k.clone(), span)?, &self.at(b, k.clone(), span)?, span)? {
                return Ok(false);
            }
        }
        match (&a.rest, &b.rest) {
            (Rest::Same(a), Rest::Same(b)) => self.same(&a.clone()?, &b.clone()?, span),
            (a, b) if a == b => Ok(true),
            _ => undecided(span, "whether two maps say the same at every key, where the keys have no end"),
        }
    }

    /// `<`: of sets it is "part of, and not all".
    pub(crate) fn less(&self, a: &Value, b: &Value, span: Span) -> Ran<bool> {
        match (a, b) {
            (Value::Set(a), Value::Set(b)) => Ok(a.is_subset(b) && a != b),
            (Value::List(a), Value::List(b)) => self.first_less(a, b, span),
            (Value::Con(_, j, a), Value::Con(_, k, b)) => if j == k { self.first_less(a, b, span) } else { Ok(j < k) },
            (Value::Map(_), Value::Map(_)) => undecided(span, "the order of two maps"),
            (a, b) => Ok(a < b),
        }
    }
    fn first_less(&self, a: &[Value], b: &[Value], span: Span) -> Ran<bool> {
        match self.differ(a, b, span)? {
            Some((x, y)) => self.less(x, y, span),
            None => Ok(a.len() < b.len()),
        }
    }
}
