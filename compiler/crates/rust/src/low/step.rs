//! From a step of the table to what is done: what it needs to be possible, and what it does.
use super::{nest, where_, Do, Low};
use core_lang::tree::*;
use steps::plan::{Find, How};
use steps::{values, Item, Step, Then};

impl Low<'_> {
    /// What the step `s` needs to be possible, and where it is, `then`.
    pub fn path(&mut self, s: &Step, came: &[Id], then: Vec<Do>) -> Vec<Do> {
        let all = nest(self.what_came(s, came), then);
        s.path.iter().rev().fold(all, |then, i| match i {
            Item::When(c, true) => vec![Do::If(c.clone(), then, vec![])],
            Item::When(c, false) => vec![Do::If(c.clone(), vec![], then)],
            Item::Let(v, e) => [vec![Do::Lets(v.clone(), e.clone())], then].concat(),
            Item::Choose { vars, finds, .. } if finds.iter().all(one_way) => self.finds(finds, vars, came, then, s.span),
            Item::Choose { vars, finds, .. } => {
                let found = self.finds(finds, vars, came, vec![Do::Found(vars.clone())], s.span);
                vec![Do::Sorted(vars.clone(), found, then)]
            }
        })
    }

    /// What the word says beside its own variables must be what came.
    fn what_came(&self, s: &Step, came: &[Id]) -> Vec<Do> {
        let looked_for = |k: usize| {
            let is = |f: &Find| matches!(f, Find::Came(j, _) if *j == k);
            s.path.iter().any(|i| matches!(i, Item::Choose { finds, .. } if finds.iter().any(is)))
        };
        let word = if s.by == By::Heard { values(&s.word) } else { &[] };
        word.iter().enumerate().filter(|(k, _)| !looked_for(*k)).map(|(k, e)| where_(equal(e, self.var(came[k], e.span)))).collect()
    }

    /// What the step says and where it leads, all at once.
    pub fn does(&self, s: &Step) -> Vec<Do> {
        let first = if s.by == By::Said { vec![Do::Say(s.word.clone())] } else { vec![] };
        [first, then(&s.then)].concat()
    }
}

/// Whether one word can lead through this step in several ways, with different values.
pub fn has_many(s: &Step) -> bool {
    s.path.iter().any(|i| matches!(i, Item::Choose { vars, finds, .. } if !finds.iter().all(one_way) && vars.iter().any(|v| s.keeps.contains(v))))
}

/// Where a find gives one value at most there is nothing to put in order.
fn one_way(f: &Find) -> bool {
    matches!(f, Find::Test(_) | Find::Some(_) | Find::Came(..) | Find::Asked(..) | Find::Each { how: How::Equal, .. })
}

fn then(t: &Then) -> Vec<Do> {
    match t {
        Then::Say(_, w, t) => [vec![Do::Say(w.clone())], then(t)].concat(),
        Then::If(c, a, b) => vec![Do::If(c.clone(), then(a), then(b))],
        Then::Go(k, v) => vec![Do::Next(*k, v.clone())],
        Then::End => vec![Do::End],
    }
}
