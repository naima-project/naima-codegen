//! From a term as written to nodes: every name is found here, and signs in a chain get their two sides.
use super::{Node, Terms};
use crate::names::is_own;
use core_lang::tree::*;
use std::rc::Rc;
use syntax::model::tree as t;
use syntax::model::tree::{Binder, ExprKind};
use text::cursor::Name;
use text::source::Span;

impl Terms<'_> {
    pub fn build(&mut self, e: &t::Expr) -> usize {
        let at = self.scope.len();
        let node = match &e.kind {
            ExprKind::Name(n) => self.resolve(n, e.span),
            ExprKind::Number(n) => self.number(n, e.span),
            ExprKind::List(v) => Node::List(self.all(v)),
            ExprKind::Set(v) => Node::Set(self.all(v)),
            ExprKind::Such(n, s, b) => self.comprehension(n, s, b),
            ExprKind::Prefix(op, a) => Node::Op(if *op == "-" { "neg" } else { op }, vec![self.build(a)]),
            ExprKind::Chain(a, v) => return self.chain(a, v),
            ExprKind::Bind(b, vars, body) => self.binder(*b, vars, body),
            ExprKind::Where(b, v) => self.with_names(b, v),
            ExprKind::Apply(f, v) => self.apply(f, v),
            ExprKind::Update(f, k, v) => Node::Update(self.build(f), self.build(k), self.build(v)),
            ExprKind::Bag(_) => Node::Bad,
        };
        self.scope.truncate(at);
        self.put(e.span, node)
    }

    fn put(&mut self, span: Span, n: Node) -> usize {
        self.nodes.push((span, Rc::new(n)));
        self.nodes.len() - 1
    }
    fn all(&mut self, v: &[t::Expr]) -> Vec<usize> {
        v.iter().map(|e| self.build(e)).collect()
    }

    fn resolve(&mut self, n: &str, span: Span) -> Node {
        if let "true" | "false" = n {
            return Node::Bool(n == "true");
        }
        if let Some(i) = self.lookup(n) {
            return Node::Var(i);
        }
        if is_own(n) {
            self.names.fault(span, format!("`{n}` of mCRL2 is not a value"), format!("`lambda x: S . {n}(x)`"));
            return Node::Bad;
        }
        if self.names.funs.contains_key(n) {
            return Node::Name(n.into());
        }
        self.names.unknown("variable, map or constructor", n, span, format!("its declaration; if it is given from outside, `map {n}: S;` says so"));
        Node::Bad
    }

    fn number(&mut self, n: &str, span: Span) -> Node {
        n.parse().map(Node::Number).unwrap_or_else(|_| {
            self.names.refused(span, "a number of more than 128 bits", "a smaller unit");
            Node::Bad
        })
    }

    fn comprehension(&mut self, n: &Name, s: &t::Sort, b: &t::Expr) -> Node {
        let v = self.bind(&[t::Vars { names: vec![n.clone()], sort: s.clone() }]);
        Node::Such(v[0], self.build(b))
    }

    fn binder(&mut self, b: Binder, vars: &[t::Vars], body: &t::Expr) -> Node {
        let v = self.bind(vars);
        let body = self.build(body);
        if b == Binder::Lambda { Node::Lambda(v, body) } else { Node::Quant(b, v, body) }
    }

    /// The names of a `whr` are not in scope in what they stand for.
    fn with_names(&mut self, body: &t::Expr, v: &[(Name, t::Expr)]) -> Node {
        let values: Vec<usize> = v.iter().map(|(_, e)| self.build(e)).collect();
        let from = self.scope.len();
        for (n, _) in v {
            self.clash(&n.text, n.span);
            self.enter(&n.text, Sort::Any);
        }
        let own = self.scope[from..].iter().map(|x| x.1).zip(values).collect();
        Node::Where(own, self.build(body))
    }

    fn apply(&mut self, f: &t::Expr, v: &[t::Expr]) -> Node {
        let args = self.all(v);
        match &f.kind {
            ExprKind::Name(n) if is_own(n) && self.lookup(n).is_none() => self.own(n, f.span, args),
            _ => Node::Apply(self.build(f), args),
        }
    }

    /// A function of mCRL2 itself.
    fn own(&mut self, n: &str, span: Span, args: Vec<usize>) -> Node {
        const MINE: [(&str, usize); 16] = [
            ("if", 3), ("head", 1), ("tail", 1), ("rhead", 1), ("rtail", 1), ("pick", 1), ("succ", 1), ("pred", 1), ("max", 2), ("min", 2), ("Pos2Nat", 1),
            ("Nat2Pos", 1), ("Int2Nat", 1), ("Nat2Int", 1), ("Int2Pos", 1), ("Pos2Int", 1),
        ];
        match MINE.iter().find(|m| m.0 == n) {
            None => self.names.refused(span, format!("the function `{n}` of mCRL2"), "an equation of the model that says the same"),
            Some((op, k)) if *k == args.len() => return Node::Op(op, args),
            Some((_, k)) => self.names.fault(span, format!("`{n}` takes {k}, and here it is given {}", args.len()), ""),
        }
        Node::Bad
    }

    /// `a + b + c`, all of one level: joined from the left, or from the right where mCRL2 does.
    fn chain(&mut self, first: &t::Expr, v: &[(&'static str, t::Expr)]) -> usize {
        let first = self.build(first);
        let rest: Vec<(&'static str, usize)> = v.iter().map(|(op, e)| (*op, self.build(e))).collect();
        let level = v.first().and_then(|(op, _)| t::ops::data(op)).unwrap_or(0);
        if !t::ops::right(level) {
            return rest.into_iter().fold(first, |l, (op, r)| self.two(op, l, r));
        }
        let left = [first].into_iter().chain(rest.iter().map(|x| x.1)).collect::<Vec<_>>();
        rest.iter().zip(left).rev().fold(None, |r, ((op, last), l)| Some(self.two(op, l, r.unwrap_or(*last)))).unwrap_or(first)
    }
    fn two(&mut self, op: &'static str, a: usize, b: usize) -> usize {
        let span = self.nodes[a].0.to(self.nodes[b].0);
        self.put(span, Node::Op(op, vec![a, b]))
    }
}
