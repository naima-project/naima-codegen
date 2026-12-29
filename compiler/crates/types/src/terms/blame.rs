//! From a node that has no sort, or not the one wanted, to the message: about the smallest part of it that is wrong.
use super::{Node, Terms};
use crate::sorts::same;
use core_lang::tree::*;

impl Terms<'_> {
    pub fn blame(&mut self, n: usize, want: Option<&Sort>) {
        for p in self.parts(n) {
            if self.infer(p).is_empty() {
                return self.blame(p, None);
            }
        }
        let is = self.infer(n);
        let node = self.node(n);
        let said = match &*node {
            Node::Bad => return,
            Node::Such(_, b) | Node::Quant(_, _, b) if is.is_empty() => return self.blame(*b, Some(&Sort::Bool)),
            node if is.is_empty() => self.no_sort(n, node),
            _ => None,
        };
        let other = |m: &Self, want| (format!("a {} is wanted here, and this is {}", m.names.core.sort(want), m.either(&is)), instead(&is, want));
        let said = said.or_else(|| want.map(|w| other(self, w)));
        if let Some((what, write)) = said {
            self.names.fault(self.nodes[n].0, what, write);
        }
    }

    fn parts(&self, n: usize) -> Vec<usize> {
        match &*self.node(n) {
            Node::List(v) | Node::Set(v) | Node::Op(_, v) => v.clone(),
            Node::Such(_, b) | Node::Quant(_, _, b) | Node::Lambda(_, b) => vec![*b],
            Node::Where(v, b) => v.iter().map(|x| x.1).chain([*b]).collect(),
            Node::Apply(f, v) => [&[*f], &v[..]].concat(),
            Node::Update(f, k, v) => vec![*f, *k, *v],
            Node::Var(_) | Node::Name(_) | Node::Bool(_) | Node::Number(_) | Node::Bad => vec![],
        }
    }

    /// Each part has a sort, and the whole has none: what is said, and what to write.
    fn no_sort(&mut self, n: usize, node: &Node) -> Option<(String, &'static str)> {
        Some(match node {
            Node::Op(op, v) => {
                let write = match *op {
                    "div" | "/" | "mod" => "a divisor that is a `Pos`, as `2` or `n + 1`; `Nat2Pos(n)` where `n > 0` is known",
                    "!" if matches!(self.infer(v[0]).first(), Some(Sort::Set(..))) => "`!(x in s)`: the complement of a set is not finite",
                    _ => "",
                };
                (format!("`{}` is not for {}", if *op == "neg" { "-" } else { op }, self.given(v)), write)
            }
            Node::Apply(f, v) => {
                let f = self.infer(*f);
                (format!("this is {}, and it is given {}", self.either(&f), self.given(v)), "")
            }
            Node::Update(..) => (format!("no map whose keys and values are such: {}", self.given(&self.parts(n))), ""),
            Node::Where(..) => ("a name of `whr` with more than one sort".into(), "a map of the model, with its sort"),
            Node::List(v) | Node::Set(v) => (format!("elements of different sorts: {}", self.given(v)), ""),
            _ => return None,
        })
    }

    fn either(&self, v: &[Sort]) -> String {
        v.iter().map(|s| self.names.core.sort(s)).collect::<Vec<_>>().join(" or ")
    }
    fn given(&mut self, v: &[usize]) -> String {
        let of = |a: &usize| {
            let s = self.infer(*a);
            self.either(&s)
        };
        v.iter().map(of).collect::<Vec<_>>().join(", ")
    }
}

/// What to write where `want` is wanted.
fn instead(is: &[Sort], want: &Sort) -> &'static str {
    match (is.first(), want) {
        (Some(Sort::Num(a)), Sort::Num(b)) if a.low == Low::Int && b.low == Low::Nat => "`Int2Nat(..)`, where it is known not to be below 0",
        (Some(Sort::Num(_)), Sort::Num(b)) if b.low == Low::Pos => "`Nat2Pos(..)`, where it is known not to be 0",
        (Some(Sort::Set(a, false)), Sort::Set(b, true)) if same(a, b) => "the sort `Set(..)`: mCRL2 has no way from a set `{x: S | ..}` to a finite one; or a map that goes through a finite set with `pick`",
        _ => "",
    }
}
