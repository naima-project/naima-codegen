//! From a node and the sort wanted to the term of CORE, or nothing: then nothing is said, and `blame` can say why.
use super::signs::{signature, written};
use super::{Node, Terms};
use crate::names::Decl;
use crate::sorts::{cast, fill, fits, list, num, same, set};
use core_lang::tree::*;
use syntax::model::tree::Binder;
use text::source::Span;

impl Terms<'_> {
    pub fn check(&mut self, n: usize, want: &Sort) -> Option<E> {
        let key = (n, want.clone());
        if let Some(r) = self.done.get(&key) {
            return r.clone();
        }
        let r = self.write(n, want).map(|e| cast(e, want));
        self.done.insert(key, r.clone());
        r
    }

    fn write(&mut self, n: usize, want: &Sort) -> Option<E> {
        let span = self.nodes[n].0;
        match &*self.node(n) {
            Node::Bad => None,
            Node::Var(i) => fitting(self.names.core.read(*i, span), want),
            Node::Bool(b) => fitting(expr(span, Sort::Bool, Kind::Bool(*b)), want),
            Node::Number(k) => number(span, *k, want),
            Node::Name(f) => self.name(n, f, want),
            Node::List(v) => self.list(n, v, want),
            Node::Set(v) => self.set(n, v, want),
            Node::Such(v, b) => self.such(span, *v, *b, want),
            Node::Quant(b, v, body) => self.quantified(span, *b, v, *body, want),
            Node::Lambda(v, b) => self.lambda(span, v, *b, want),
            Node::Where(v, b) => self.whr(span, v, *b, want),
            Node::Apply(f, args) => self.applied(n, *f, args, want),
            Node::Update(f, k, v) => self.update(n, *f, *k, *v, want),
            Node::Op(op, args) => self.sign(n, op, args, want),
        }
    }

    fn checks(&mut self, v: &[usize], want: &[Sort]) -> Option<Vec<E>> {
        v.iter().zip(want).map(|(a, w)| self.check(*a, w)).collect()
    }

    /// A map by its name alone is the map of all it gives: `lambda x . f(x)`.
    fn name(&mut self, n: usize, f: &str, want: &Sort) -> Option<E> {
        let span = self.nodes[n].0;
        let of: Vec<Decl> = self.names.seen(f, span).into_iter().filter(|d| fits(&d.as_value(), want)).collect();
        let d = self.one(n, of, |d| (d.as_value() != *want) as usize, Decl::as_value, |t, d| t.names.rank(d, span))?;
        if d.params.is_empty() {
            return Some(d.call(span, vec![], f));
        }
        let (vars, read) = self.names.fresh(&d.params, span);
        Some(expr(span, d.as_value(), Kind::Map(vars, d.call(span, read, f))))
    }

    fn list(&mut self, n: usize, v: &[usize], want: &Sort) -> Option<E> {
        match want {
            Sort::List(of) => self.elements(v, of).map(|(of, v)| expr(self.nodes[n].0, list(of), Kind::List(v))),
            Sort::Any => self.as_inferred(n),
            _ => None,
        }
    }
    fn set(&mut self, n: usize, v: &[usize], want: &Sort) -> Option<E> {
        match want {
            Sort::Set(of, _) => self.elements(v, of).map(|(of, v)| expr(self.nodes[n].0, set(of, true), Kind::Set(v))),
            Sort::Any => self.as_inferred(n),
            _ => None,
        }
    }
    fn as_inferred(&mut self, n: usize) -> Option<E> {
        let s = self.infer(n).first()?.clone();
        self.check(n, &s)
    }
    /// The elements, each in the sort wanted, and that sort with what it leaves open taken from them.
    fn elements(&mut self, v: &[usize], of: &Sort) -> Option<(Sort, Vec<E>)> {
        let v = v.iter().map(|e| self.check(*e, of)).collect::<Option<Vec<E>>>()?;
        Some((v.iter().fold(of.clone(), |s, e| fill(&s, &e.sort)), v))
    }

    fn such(&mut self, span: Span, v: Id, body: usize, want: &Sort) -> Option<E> {
        let body = self.check(body, &Sort::Bool)?;
        fitting(expr(span, set(self.names.core.sort_of(v), false), Kind::Such(v, body)), want)
    }

    /// `forall x . b` is `!(exists x . !b)`.
    fn quantified(&mut self, span: Span, by: Binder, v: &[Id], body: usize, want: &Sort) -> Option<E> {
        if !fits(&Sort::Bool, want) {
            return None;
        }
        let body = self.check(body, &Sort::Bool)?;
        let some = |b: E| expr(span, Sort::Bool, Kind::Some(v.to_vec(), b));
        Some(if by == Binder::Exists { some(body) } else { not(&some(not(&body))) })
    }

    fn lambda(&mut self, span: Span, v: &[Id], body: usize, want: &Sort) -> Option<E> {
        let of = self.names.core.sorts_of(v);
        let result = match want {
            Sort::Map(a, r) if a.len() == of.len() && a.iter().zip(&of).all(|(a, b)| same(a, b)) => (**r).clone(),
            Sort::Any => Sort::Any,
            _ => return None,
        };
        let body = self.check(body, &result)?;
        Some(expr(span, Sort::Map(of, Box::new(body.sort.clone())), Kind::Map(v.to_vec(), body)))
    }

    fn whr(&mut self, span: Span, v: &[(Id, usize)], body: usize, want: &Sort) -> Option<E> {
        if !self.settle(v) {
            return None;
        }
        let mut body = self.check(body, want)?;
        for (i, e) in v.iter().rev() {
            let value = self.check(*e, &self.names.core.sort_of(*i))?;
            body = expr(span, body.sort.clone(), Kind::Let(*i, value, body));
        }
        Some(body)
    }

    fn applied(&mut self, n: usize, f: usize, args: &[usize], want: &Sort) -> Option<E> {
        let span = self.nodes[n].0;
        let of: Vec<_> = self.called(f, args).into_iter().filter(|c| fits(&c.1, want)).collect();
        let can: Vec<_> = args.iter().map(|a| self.infer(*a)).collect();
        let casts = |c: &(Option<Decl>, Sort)| {
            let args = c.0.as_ref().map_or(0, |d| d.params.iter().zip(&can).filter(|(p, c)| !c.contains(p)).count());
            args * 2 + (c.1 != *want) as usize
        };
        let (d, r) = self.one(n, of, casts, |c| c.0.as_ref().map_or(Sort::Any, Decl::as_map), |t, c| c.0.as_ref().map_or(1, |d| t.names.rank(d, span)))?;
        let Some(d) = d else { return self.at(span, f, args, r) };
        let args = self.checks(args, &d.params)?;
        let Node::Name(name) = &*self.node(f) else { return None };
        Some(d.call(span, args, name))
    }
    /// `f` is a value: what this map holds at `args`.
    fn at(&mut self, span: Span, f: usize, args: &[usize], result: Sort) -> Option<E> {
        let can = self.infer(f);
        let (s, of) = can.iter().find_map(|s| match s {
            Sort::Map(a, b) if a.len() == args.len() && **b == result => Some((s, a)),
            _ => None,
        })?;
        let f = self.check(f, s)?;
        Some(expr(span, result, Kind::At(f, self.checks(args, of)?)))
    }

    fn update(&mut self, n: usize, f: usize, k: usize, v: usize, want: &Sort) -> Option<E> {
        let s = self.infer(n).iter().find(|s| fits(s, want))?.clone();
        let Sort::Map(a, r) = &s else { return None };
        let (f, k, v) = (self.check(f, &s)?, self.check(k, &a[0])?, self.check(v, r)?);
        Some(expr(self.nodes[n].0, f.sort.clone(), Kind::Put(f, vec![k], v)))
    }

    fn sign(&mut self, n: usize, op: &'static str, args: &[usize], want: &Sort) -> Option<E> {
        let span = self.nodes[n].0;
        if let Some(w) = through(op, want).or_else(|| self.through_sets(op, args, want)) {
            if let Some(v) = self.checks(args, &w) {
                let want = if op == "-" || op == "*" { signature(op, &w)?.1 } else { want.clone() };
                let s = v[1..].iter().chain([&v[0]]).fold(want, |s, e| if fits(&e.sort, &s) { fill(&s, &e.sort) } else { s });
                return Some(written(span, op, v, s));
            }
            if op == "if" {
                return None;
            }
        }
        let of: Vec<_> = self.signatures(op, args).into_iter().filter(|(_, r)| fits(r, want)).collect();
        let c = self.one(n, of, |c| (c.1 != *want) as usize, |c| Sort::Map(c.0.clone(), Box::new(c.1.clone())), |_, _| 0)?;
        let (w, r) = widened(op, c, want);
        let v = self.checks(args, &w)?;
        Some(written(span, op, v, r))
    }

    /// A set less another, or met with another: of the elements wanted, and each finite or not as it is.
    fn through_sets(&mut self, op: &str, args: &[usize], want: &Sort) -> Option<Vec<Sort>> {
        let (Sort::Set(e, _), "-" | "*") = (want, op) else { return None };
        let finite: Vec<bool> = args.iter().map(|a| matches!(self.infer(*a).first(), Some(Sort::Set(_, true)))).collect();
        let is = finite[0] || op == "*" && finite[1];
        fits(&set((**e).clone(), is), want).then(|| finite.iter().map(|f| set((**e).clone(), *f)).collect())
    }

    /// The reading with the fewest casts, in a wiring among those that go first there; two as good as each other
    /// are a fault.
    fn one<T: Clone>(&mut self, n: usize, mut of: Vec<T>, cost: impl Fn(&T) -> usize, sort: impl Fn(&T) -> Sort, rank: impl Fn(&Self, &T) -> usize) -> Option<T> {
        let first = of.iter().map(|c| rank(self, c)).min()?;
        of.retain(|c| rank(self, c) == first);
        let least = of.iter().map(&cost).min()?;
        let mut best = of.iter().filter(|c| cost(c) == least);
        let first = best.next()?.clone();
        if let Some(other) = best.next() {
            let what = format!("two readings: {} and {}", self.names.core.sort(&sort(&first)), self.names.core.sort(&sort(other)));
            self.names.fault(self.nodes[n].0, what, "another name for one of the two functions");
        }
        Some(first)
    }
}

fn fitting(e: E, want: &Sort) -> Option<E> {
    fits(&e.sort, want).then_some(e)
}

/// A number is written at once in the sort wanted; one that 64 bits do not hold, in 128.
fn number(span: Span, k: u128, want: &Sort) -> Option<E> {
    let big = k > u64::MAX as u128;
    let s = if let Sort::Num(w) = want { num(w.low, w.wide || big) } else { num(Low::Pos, big) };
    fits(if k == 0 { &NAT } else { &POS }, want).then(|| expr(span, s, Kind::Num(k)))
}

/// Where the whole has the sort of its parts: what is asked of each of them when `s` is wanted of the whole.
fn through(op: &str, s: &Sort) -> Option<Vec<Sort>> {
    Some(match (op, s) {
        ("if", s) => vec![Sort::Bool, s.clone(), s.clone()],
        ("++", Sort::List(_)) | ("+", Sort::Set(..)) => vec![s.clone(), s.clone()],
        ("|>", Sort::List(e)) => vec![(**e).clone(), s.clone()],
        ("<|", Sort::List(e)) => vec![s.clone(), (**e).clone()],
        ("tail" | "rtail", Sort::List(_)) => vec![s.clone()],
        _ => return None,
    })
}

/// Where 128 bits are wanted, nothing on the way there is cut to 64.
fn widened(op: &str, (mut args, result): (Vec<Sort>, Sort), want: &Sort) -> (Vec<Sort>, Sort) {
    let wide = |s: &Sort| if let Sort::Num(k) = s { num(k.low, true) } else { s.clone() };
    if !matches!((want, &result), (Sort::Num(Num { wide: true, .. }), Sort::Num(_))) {
        return (args, result);
    }
    if matches!(op, "+" | "*" | "div" | "max" | "min" | "succ" | "pred") {
        args = args.iter().map(wide).collect();
    }
    (args, wide(&result))
}
