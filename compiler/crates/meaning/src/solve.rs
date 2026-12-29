//! Which values make conditions true: what `exists`, `{x | ..}` and `sum` are worked out with.
//!
//! A variable takes its values from a condition that says where they are (`x in s`, `x == e`, `c(x) in s`, `x < n`);
//! without one, from its sort. The conditions are asked in the order written, each as soon as its variables are known.
use crate::eval::wrong;
use crate::run::Run;
use crate::value::*;
use core_lang::elsewhere::Near;
use core_lang::implied::Seen;
use core_lang::tree::*;
use core_lang::walk::{reads_back, uncast};
use std::collections::BTreeSet;
use text::source::Span;

impl Run<'_> {
    /// Each choice of values for `vars` with which all of `that` holds, in order.
    pub fn solve(&self, vars: &[Id], that: &[E], env: &Env, span: Span) -> Ran<BTreeSet<Vec<Value>>> {
        self.solve_with(vars, that, &[], env, span)
    }

    /// The same, where these terms have these values already: a word that came in with them.
    pub(crate) fn solve_with(&self, vars: &[Id], that: &[E], given: &[(E, Value)], env: &Env, span: Span) -> Ran<BTreeSet<Vec<Value>>> {
        let (mut env, mut open) = (env.clone(), vars.to_vec());
        for (e, v) in given {
            if self.apart(e, &open) {
                let Some(with) = self.take(e, v, &open, &env)? else { return Ok(BTreeSet::new()) };
                open.retain(|i| with.get(*i).is_none());
                env = with;
            }
        }
        let mut s = Search { run: self, keep: vars, span, found: BTreeSet::new(), seen: vec![] };
        s.go(open, that, &env)?;
        Ok(s.found)
    }

    /// If this condition says of which values some open variables are, the values for them.
    fn source(&self, e: &E, open: &[Id], env: &Env) -> Ran<Option<Vec<Env>>> {
        let Kind::Op(op, v) = &e.kind else { return Ok(None) };
        let [a, b] = &v[..] else { return Ok(None) };
        let from = |a: &E, b: &E| self.apart(a, open) && self.known(b, open);
        let (a, values) = match op {
            Op::In if from(a, b) => (a, elements(self.eval(b, env)?, e.span)?),
            Op::Equal if from(a, b) => (a, vec![self.eval(b, env)?]),
            Op::Equal if from(b, a) => (b, vec![self.eval(a, env)?]),
            Op::Less | Op::AtMost if from(a, b) && matches!(&uncast(a).sort, Sort::Num(n) if n.low != Low::Int) => {
                let Value::Num(n) = self.eval(b, env)? else { return Ok(None) };
                let end = if n.below { 0 } else { n.size.saturating_add((*op == Op::AtMost) as u128) };
                (a, (0..end).map(|n| Value::Num(Int::new(false, n))).collect())
            }
            _ => return Ok(None),
        };
        let mut out = vec![];
        for v in values {
            out.extend(self.take(a, &v, open, env)?);
        }
        Ok(Some(out))
    }

    /// The keys that these name.
    pub(crate) fn near(&self, near: &[Near], env: &Env, span: Span) -> Ran<BTreeSet<Vec<Value>>> {
        let mut keys = BTreeSet::new();
        for n in near {
            match n {
                Near::Is(e) => drop(keys.insert(vec![self.eval(e, env)?])),
                Near::In(e) => keys.extend(elements(self.eval(e, env)?, span)?.into_iter().map(|x| vec![x])),
                Near::Rows(e, at) => match self.eval(e, env)? {
                    Value::Map(m) if matches!(m.rest, Rest::Rule(..)) => return undecided(span, "a map with a rule for keys without end is asked for its rows"),
                    Value::Map(m) => keys.extend(m.rows.keys().map(|k| at.iter().map(|j| k[*j].clone()).collect::<Vec<_>>())),
                    _ => return wrong(span),
                },
            }
        }
        Ok(keys)
    }

    fn apart(&self, e: &E, open: &[Id]) -> bool {
        reads_back(e, open, &|e| self.known(e, open))
    }

    /// The term `e` read backwards: what its open variables are when it is `v`; nothing when it cannot be `v`.
    fn take(&self, e: &E, v: &Value, open: &[Id], env: &Env) -> Ran<Option<Env>> {
        match (&e.kind, v) {
            (Kind::Var(i), v) if open.contains(i) => match env.get(*i) {
                Some(o) => Ok(self.same(o, v, e.span)?.then(|| env.clone())),
                None => Ok(self.seen(v.clone(), &e.sort, e.span).ok().map(|v| env.with(*i, v))),
            },
            (Kind::Cast(a), v) if self.apart(a, open) => self.take(a, v, open, env),
            (Kind::Con(_, k, _), Value::Con(_, j, _)) if self.apart(e, open) && k != j => Ok(None),
            (Kind::Con(_, _, es), Value::Con(_, _, vs)) if self.apart(e, open) => self.take_all(es, vs, open, env),
            (Kind::List(es), Value::List(vs)) if self.apart(e, open) => if es.len() == vs.len() { self.take_all(es, vs, open, env) } else { Ok(None) },
            (Kind::Op(Op::First, es), Value::List(l)) if self.apart(e, open) => {
                let Some((x, l)) = l.split_first() else { return Ok(None) };
                let Some(env) = self.take(&es[0], x, open, env)? else { return Ok(None) };
                self.take(&es[1], &Value::List(l.to_vec()), open, &env)
            }
            _ => Ok(self.same(&self.eval(e, env)?, v, e.span)?.then(|| env.clone())),
        }
    }

    /// Each term read backwards from the value at its place.
    fn take_all(&self, es: &[E], vs: &[Value], open: &[Id], env: &Env) -> Ran<Option<Env>> {
        let mut env = env.clone();
        for (e, v) in es.iter().zip(vs) {
            let Some(with) = self.take(e, v, open, &env)? else { return Ok(None) };
            env = with;
        }
        Ok(Some(env))
    }
}

fn elements(v: Value, span: Span) -> Ran<Vec<Value>> {
    match v {
        Value::Set(v) => Ok(v.into_iter().collect()),
        Value::List(v) => Ok(v),
        // Of a map: each value that it has.
        Value::Map(m) => {
            let rest = match &m.rest {
                Rest::None => None,
                Rest::Same(v) => Some(v.clone()),
                Rest::Rule(..) => return undecided(span, "a map with a rule for keys without end is asked for its values"),
            };
            Ok(m.rows.values().cloned().chain(rest).collect::<Ran<BTreeSet<_>>>()?.into_iter().collect())
        }
        _ => wrong(span),
    }
}

/// One question: the variables whose values are wanted, where in the model it is asked, and the answers so far.
struct Search<'s, 'a> {
    run: &'s Run<'a>,
    keep: &'s [Id],
    span: Span,
    found: BTreeSet<Vec<Value>>,
    seen: Vec<Seen>,
}

impl Search<'_, '_> {
    /// `open` are the variables without a value yet, `that` the conditions still to be asked.
    fn go(&mut self, mut open: Vec<Id>, that: &[E], env: &Env) -> Ran<()> {
        let run = self.run;
        let mut todo: Vec<E> = that.iter().flat_map(|e| run.conditions(e).to_vec()).collect();
        if let Some(k) = todo.iter().position(|e| run.known(e, &open)) {
            let e = todo.remove(k);
            return if run.holds(&e, env)? { self.go(open, &todo, env) } else { Ok(()) };
        }
        if open.is_empty() {
            self.found.insert(self.keep.iter().filter_map(|i| env.get(*i).cloned()).collect());
            return Ok(());
        }
        for k in 0..todo.len() {
            if let Kind::Some(v, b) = &todo[k].clone().kind {
                // What some `v` makes true is found together with that `v`.
                open.extend(v);
                todo[k] = b.clone();
                return self.go(open, &todo, env);
            }
            if let Some(found) = run.source(&todo[k], &open, env)? {
                return self.each(found, todo.remove(k), &open, &todo);
            }
        }
        if let Some((k, v)) = open.iter().enumerate().find_map(|(k, i)| run.all(&run.core.vars[*i].1).map(|v| (k, v))) {
            let i = open.remove(k);
            return v.iter().try_for_each(|x| self.go(open.clone(), &todo, &env.with(i, x.clone())));
        }
        if let Some((k, bounds)) = run.looked.bounds(run.core, &open, &todo) {
            let (near, far) = &*bounds;
            let keys = run.near(near, env, self.span)?;
            match run.holds(far, env) {
                Ok(false) => {
                    let i = open.remove(k);
                    return keys.into_iter().try_for_each(|x| self.go(open.clone(), &todo, &env.with(i, x[0].clone())));
                }
                Ok(true) => return self.endless(open[k]),
                // Another way may have an end.
                Err(s) if s.undecided => {}
                Err(s) => return Err(s),
            }
        }
        if let Some(k) = todo.iter().position(|e| matches!(&e.kind, Kind::Op(Op::Or, _))) {
            return self.sides(k, &open, &todo, env);
        }
        if let Some((seen, says)) = run.looked.says(run.core, &open, &todo, &self.seen) {
            self.seen.push(seen);
            todo.push(says);
            let r = self.go(open, &todo, env);
            self.seen.pop();
            return r;
        }
        self.endless(open[0])
    }

    fn endless(&self, i: Id) -> Ran<()> {
        let (run, (name, sort)) = (self.run, &self.run.core.vars[i]);
        undecided(self.span, format!("`{name}` can be any `{}`: no condition here says of which finite set it is", run.core.sort(sort)))
    }

    /// The condition `by` gave these values to some of the open variables.
    fn each(&mut self, found: Vec<Env>, by: E, open: &[Id], todo: &[E]) -> Ran<()> {
        for env in found {
            let left = open.iter().copied().filter(|i| env.get(*i).is_none() || !self.run.free(&by).contains(i)).collect();
            self.go(left, todo, &env)?;
        }
        Ok(())
    }

    /// The condition `k` is `a || b`: what makes one side true, and what makes the other.
    fn sides(&mut self, k: usize, open: &[Id], todo: &[E], env: &Env) -> Ran<()> {
        let Kind::Op(_, v) = &todo[k].kind else { return Ok(()) };
        v.iter().try_for_each(|e| {
            let mut one = todo.to_vec();
            one[k] = e.clone();
            self.go(open.to_vec(), &one, env)
        })
    }
}
