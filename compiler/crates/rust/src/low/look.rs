//! From the finds of a plan to what is done: each find a door, one in the other.
use super::{nest, where_, Do, Low};
use core_lang::tree::*;
use core_lang::walk::{free, reads_back, uncast};
use std::collections::VecDeque;
use text::source::Span;
use steps::plan::{self, Find, How};

impl Low<'_> {
    /// The search of `exists`, or of a set; `then` is done for each choice of values for `vars`.
    pub fn search(&mut self, vars: &[Id], that: &E, then: Do) -> Vec<Do> {
        let finds = plan::search(self.core, vars, std::slice::from_ref(that));
        self.finds(&finds, vars, &[], vec![then], that.span)
    }

    /// `open` are the variables with no value yet, `came` the names of the values of a word that came in,
    /// and `that` is where the search is asked for.
    pub(crate) fn finds(&mut self, finds: &[Find], open: &[Id], came: &[Id], then: Vec<Do>, that: Span) -> Vec<Do> {
        let (mut open, mut doors) = (open.to_vec(), vec![]);
        for (k, f) in finds.iter().enumerate() {
            match f {
                // What is never so leads nowhere.
                Find::Test(e) if matches!(e.kind, Kind::Bool(false)) => return nest(doors, vec![]),
                Find::Test(e) => doors.push(where_(e.clone())),
                Find::Came(k, e) => doors.extend(self.take(e, self.var(came[*k], e.span), &mut open)),
                Find::Asked(k, e) => doors.push(Do::Asked(*k, e.clone(), vec![])),
                Find::Each { how: How::Equal, of, from } => doors.extend(self.one(of, from, &mut open)),
                Find::Each { how: How::In, of, from } => doors.extend(self.each(of, from, &mut open)),
                Find::Each { how, of, from } => {
                    let x = self.fresh(WIDE);
                    doors.push(Do::Count(x, from.clone(), *how == How::AtMost, vec![]));
                    doors.extend(self.take(uncast(of), self.var(x, from.span), &mut open));
                }
                Find::All(i) => {
                    open.retain(|j| j != i);
                    doors.push(Do::All(*i, vec![]));
                }
                Find::Near(i, near, far) => {
                    open.retain(|j| j != i);
                    doors.push(Do::Near(*i, near.clone(), far.clone(), vec![]));
                }
                Find::Some(v) => open.extend(v),
                Find::Either(v) => {
                    let sides = v.iter().flat_map(|v| self.finds(&[v, &finds[k + 1..]].concat(), &open, came, then.clone(), that)).collect();
                    return nest(doors, sides);
                }
                Find::Endless(i) => {
                    doors.push(Do::Endless(*i, that));
                    return nest(doors, vec![]);
                }
            }
        }
        nest(doors, then)
    }

    /// The value of `from`, read as `of`.
    fn one(&mut self, of: &E, from: &E, open: &mut Vec<Id>) -> Vec<Do> {
        if plain(of, open).is_some_and(|i| *self.sort(i) == from.sort) {
            return self.take(of, from.clone(), open);
        }
        let x = self.fresh(from.sort.clone());
        [vec![Do::Let(x, from.clone())], self.take(of, self.var(x, from.span), open)].concat()
    }

    /// Each element of `from`, or each value of a map, read as `of`.
    fn each(&mut self, of: &E, from: &E, open: &mut Vec<Id>) -> Vec<Do> {
        let (Sort::List(s) | Sort::Set(s, _) | Sort::Map(_, s)) = &from.sort else { unreachable!("`in` is for what has elements") };
        if let Some(i) = plain(of, open).filter(|i| self.sort(*i) == &**s) {
            open.retain(|j| *j != i);
            return vec![Do::Each(i, from.clone(), vec![])];
        }
        let x = self.fresh((**s).clone());
        [vec![Do::Each(x, from.clone(), vec![])], self.take(of, self.var(x, from.span), open)].concat()
    }

    /// The value `v` read as the term `e`, whose variables in `open` get their values from it.
    fn take(&mut self, e: &E, v: E, open: &mut Vec<Id>) -> Vec<Do> {
        let (mut todo, mut doors) = (VecDeque::from([(e.clone(), v)]), vec![]);
        while let Some((e, v)) = todo.pop_front() {
            match &e.kind {
                Kind::Var(i) if open.contains(i) => {
                    open.retain(|j| j != i);
                    doors.push(if *self.sort(*i) == v.sort { Do::Let(*i, v) } else { Do::Fits(*i, v, vec![]) });
                }
                Kind::Cast(a) if apart(a, open) => todo.push_front((a.clone(), v)),
                Kind::Con(s, k, es) if apart(&e, open) => {
                    let (names, more) = self.fields(*s, *k, es, open);
                    doors.push(Do::Open(v, *s, *k, names, vec![]));
                    more.into_iter().rev().for_each(|m| todo.push_front(m));
                }
                // `[x, y]` is `x |> [y]`.
                Kind::List(es) if apart(&e, open) => {
                    let rest = expr(e.span, e.sort.clone(), Kind::List(es[1..].to_vec()));
                    todo.push_front((expr(e.span, e.sort.clone(), Kind::Op(Op::First, vec![es[0].clone(), rest])), v));
                }
                Kind::Op(Op::First, es) if apart(&e, open) => {
                    let Sort::List(s) = &v.sort else { unreachable!("a list is taken apart") };
                    let (x, l) = (self.fresh((**s).clone()), self.fresh(v.sort.clone()));
                    todo.push_front((es[1].clone(), self.var(l, e.span)));
                    todo.push_front((es[0].clone(), self.var(x, e.span)));
                    doors.push(Do::First(v, x, l, vec![]));
                }
                _ => doors.push(where_(equal(&e, v))),
            }
        }
        doors
    }

    /// A name for each field of a constructor, and the fields that have still to be read as terms.
    fn fields(&mut self, s: Id, k: usize, es: &[E], open: &mut Vec<Id>) -> (Vec<Id>, Vec<(E, E)>) {
        let sorts = self.core.fields(s, k);
        let (mut names, mut more) = (vec![], vec![]);
        for (e, f) in es.iter().zip(sorts) {
            // The field has the variable's own name.
            if let Some(i) = plain(e, open).filter(|i| *self.sort(*i) == f) {
                open.retain(|j| *j != i);
                names.push(i);
                continue;
            }
            let i = self.fresh(f);
            more.push((e.clone(), self.var(i, e.span)));
            names.push(i);
        }
        (names, more)
    }
}

/// The variable that this term is, if it is one that is looked for.
fn plain(e: &E, open: &[Id]) -> Option<Id> {
    if let Kind::Var(i) = e.kind { Some(i).filter(|i| open.contains(i)) } else { None }
}

fn apart(e: &E, open: &[Id]) -> bool {
    reads_back(e, open, &|e| !free(e).iter().any(|i| open.contains(i)))
}
