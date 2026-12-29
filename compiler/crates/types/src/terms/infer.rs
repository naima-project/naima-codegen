//! From a node to the sorts it can have, each once.
use super::signs::signature;
use super::{Node, Terms};
use crate::names::Decl;
use crate::sorts::{join, list, set};
use core_lang::tree::*;
use std::rc::Rc;

fn once<X: PartialEq>(v: impl IntoIterator<Item = X>) -> Vec<X> {
    let mut out = vec![];
    for x in v {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

impl Terms<'_> {
    pub fn infer(&mut self, n: usize) -> Rc<Vec<Sort>> {
        if let Some(r) = self.can.get(&n) {
            return r.clone();
        }
        let out = Rc::new(once(self.sorts_of(n)));
        self.can.insert(n, out.clone());
        out
    }

    fn sorts_of(&mut self, n: usize) -> Vec<Sort> {
        match &*self.node(n) {
            Node::Bad => vec![],
            Node::Var(i) => vec![self.names.core.sort_of(*i)],
            Node::Bool(_) => vec![Sort::Bool],
            Node::Number(k) => vec![if *k == 0 { NAT } else { POS }],
            Node::Name(f) => self.names.seen(f, self.nodes[n].0).iter().map(Decl::as_value).collect(),
            Node::List(v) => self.joined(v).into_iter().map(list).collect(),
            Node::Set(v) => self.joined(v).into_iter().map(|s| set(s, true)).collect(),
            Node::Such(v, b) => self.if_bool(*b, set(self.names.core.sort_of(*v), false)),
            Node::Quant(_, _, b) => self.if_bool(*b, Sort::Bool),
            Node::Op(op, args) => self.signatures(op, args).into_iter().map(|s| s.1).collect(),
            Node::Lambda(v, b) => self.arrows(v, *b),
            Node::Where(v, b) => if self.settle(v) { self.infer(*b).to_vec() } else { vec![] },
            Node::Apply(f, args) => self.called(*f, args).into_iter().map(|c| c.1).collect(),
            Node::Update(f, k, v) => self.updated(*f, *k, *v),
        }
    }

    /// The sorts that all these can be seen in.
    fn joined(&mut self, v: &[usize]) -> Vec<Sort> {
        let mut of = vec![Sort::Any];
        for e in v {
            let can = self.infer(*e);
            of = once(of.iter().flat_map(|a| can.iter().filter_map(|b| join(a, b))));
        }
        of
    }

    fn if_bool(&mut self, condition: usize, then: Sort) -> Vec<Sort> {
        self.check(condition, &Sort::Bool).map(|_| then).into_iter().collect()
    }

    fn arrows(&mut self, v: &[Id], body: usize) -> Vec<Sort> {
        let of = self.names.core.sorts_of(v);
        self.infer(body).iter().map(|r| Sort::Map(of.clone(), Box::new(r.clone()))).collect()
    }

    /// The names of a `whr` take their sorts from what they stand for.
    pub(super) fn settle(&mut self, v: &[(Id, usize)]) -> bool {
        v.iter().all(|(i, e)| {
            let can = self.infer(*e);
            if can.len() == 1 {
                self.names.core.vars[*i].1 = can[0].clone();
            }
            can.len() == 1
        })
    }

    fn updated(&mut self, f: usize, k: usize, v: usize) -> Vec<Sort> {
        let can = self.infer(f);
        let fits = |m: &mut Self, s: &Sort| matches!(s, Sort::Map(a, r) if a.len() == 1 && m.check(k, &a[0]).is_some() && m.check(v, r).is_some());
        can.iter().filter(|s| fits(self, s)).cloned().collect()
    }

    /// For a sign and its arguments: what each argument must be, and what comes out.
    pub(super) fn signatures(&mut self, op: &str, args: &[usize]) -> Vec<(Vec<Sort>, Sort)> {
        let mut given: Vec<Vec<Sort>> = vec![vec![]];
        for a in args {
            let can = self.infer(*a);
            given = given.iter().flat_map(|v| can.iter().map(move |s| [&v[..], std::slice::from_ref(s)].concat())).collect();
        }
        let of = once(given.iter().filter_map(|v| signature(op, v)));
        of.into_iter().filter(|(want, _)| self.all_fit(args, want)).collect()
    }
    fn all_fit(&mut self, args: &[usize], want: &[Sort]) -> bool {
        args.len() == want.len() && args.iter().zip(want).all(|(a, w)| self.check(*a, w).is_some())
    }

    /// The functions that `f` can be, given these arguments, and what comes out; no function for a map that is a value.
    pub(super) fn called(&mut self, f: usize, args: &[usize]) -> Vec<(Option<Decl>, Sort)> {
        let mut out = vec![];
        let of = if let Node::Name(n) = &*self.node(f) { self.names.seen(n, self.nodes[f].0) } else { vec![] };
        for d in &of {
            if self.all_fit(args, &d.params) {
                out.push((Some(d.clone()), d.result.clone()));
            }
        }
        for s in self.infer(f).iter() {
            let Sort::Map(a, r) = s else { continue };
            // A function with a name was tried above.
            let value = of.is_empty() || of.iter().any(|d| d.params.is_empty() && d.result == *s);
            if value && self.all_fit(args, a) {
                out.push((None, (**r).clone()));
            }
        }
        out
    }
}
