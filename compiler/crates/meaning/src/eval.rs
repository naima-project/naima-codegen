//! Terms worked out. Left to right; `if`, `&&` and `||` look no further than they need.
use crate::run::{tuples, Run};
use crate::value::*;
use core_lang::tree::*;
use core_lang::walk::{built, is_opened};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use text::source::Span;

impl Run<'_> {
    pub fn eval(&self, e: &E, env: &Env) -> Ran<Value> {
        match &e.kind {
            Kind::Var(i) => env.get(*i).cloned().map_or_else(|| fault(e.span, format!("`{}` has no value here", self.core.vars[*i].0)), Ok),
            Kind::Bool(b) => Ok(Value::Bool(*b)),
            Kind::Num(n) => self.seen(Value::Num(Int::new(false, *n)), &e.sort, e.span),
            Kind::List(v) => Ok(Value::List(self.each(v, env)?)),
            Kind::Set(v) => set(self.each(v, env)?, e.span),
            Kind::Con(s, k, v) => Ok(Value::Con(*s, *k, Rc::new(self.each(v, env)?))),
            Kind::Field(at, a, name) => self.field(at, self.eval(a, env)?, name, e.span),
            Kind::Made(by, a, _) => made(by, self.eval(a, env)?, e.span),
            Kind::Call(f, v) => self.call(*f, self.each(v, env)?, e.span),
            Kind::Op(op, v) => self.op(e, *op, v, env),
            Kind::Cast(a) => self.seen(self.eval(a, env)?, &e.sort, e.span),
            Kind::If(c, a, b) => self.eval(if self.holds(c, env)? { a } else { b }, env),
            Kind::Let(i, a, b) => self.eval(b, &env.with(*i, self.eval(a, env)?)),
            Kind::Some(v, b) => Ok(Value::Bool(!self.solve(v, std::slice::from_ref(b), env, e.span)?.is_empty())),
            Kind::Such(i, b) => set(self.solve(&[*i], std::slice::from_ref(b), env, e.span)?.into_iter().flatten().collect(), e.span),
            Kind::Map(v, b) => self.lambda(v, b, env),
            Kind::At(f, k) => self.at(&*a_map(self.eval(f, env)?, e.span)?, self.each(k, env)?, e.span),
            Kind::Put(f, k, v) => self.put(a_map(self.eval(f, env)?, e.span)?, self.each(k, env)?, self.eval(v, env)?, e.span),
        }
    }

    pub fn holds(&self, e: &E, env: &Env) -> Ran<bool> {
        Ok(self.eval(e, env)? == Value::Bool(true))
    }
    pub(crate) fn each(&self, v: &[E], env: &Env) -> Ran<Vec<Value>> {
        v.iter().map(|e| self.eval(e, env)).collect()
    }

    /// A value seen in another sort: the same value, if its numbers are in range there.
    pub(crate) fn seen(&self, v: Value, s: &Sort, span: Span) -> Ran<Value> {
        match (&v, s) {
            (Value::Num(n), Sort::Num(k)) if !n.is(*k) => return fault(span, format!("{} is not a `{}`", show(self.core, &v), self.core.sort(s))),
            (Value::List(v), Sort::List(e)) => v.iter().try_for_each(|x| self.seen(x.clone(), e, span).map(drop))?,
            (Value::Set(v), Sort::Set(e, _)) => v.iter().try_for_each(|x| self.seen(x.clone(), e, span).map(drop))?,
            _ => {}
        }
        Ok(v)
    }

    fn field(&self, at: &[(usize, usize)], v: Value, name: &str, span: Span) -> Ran<Value> {
        let Value::Con(_, k, fields) = &v else { return wrong(span) };
        match at.iter().find(|x| x.0 == *k) {
            Some((_, j)) => Ok(fields[*j].clone()),
            None => fault(span, format!("`{}` has no `{name}`", show(self.core, &v))),
        }
    }

    // Maps as values.

    fn lambda(&self, v: &[Id], body: &E, env: &Env) -> Ran<Value> {
        let at = |k: &[Value]| self.eval(body, &v.iter().zip(k).fold(env.clone(), |e, (i, x)| e.with(*i, x.clone())));
        let keys: Option<Vec<_>> = v.iter().map(|i| self.all(&self.core.vars[*i].1)).collect();
        let free = self.free(body);
        let (rows, rest) = match keys {
            Some(k) => (tuples(k.iter().map(|v| v.to_vec())).into_iter().map(|k| (k.clone(), at(&k))).collect(), Rest::None),
            None if !v.iter().any(|i| free.contains(i)) => (BTreeMap::new(), Rest::Same(self.eval(body, env))),
            None => match self.told(v, body, env, &at) {
                Some(told) => told,
                None => (BTreeMap::new(), Rest::Rule(v.to_vec(), Body(body.clone()), env.only(&free))),
            },
        };
        Ok(Value::Map(Rc::new(MapValue { rows, rest })))
    }

    /// The rows where the key is told from the others, and what holds elsewhere: if that can be told.
    fn told(&self, v: &[Id], body: &E, env: &Env, at: &dyn Fn(&[Value]) -> Ran<Value>) -> Option<(Rows, Rest)> {
        let told = self.looked.far(self.core, v, body)?;
        let (near, far) = &*told;
        let keys = self.near(near, env, body.span).ok()?;
        let far = self.eval(far, env);
        let is_told = |v: &Ran<Value>| !matches!((v, &far), (Ok(v), Ok(far)) if self.same(v, far, body.span) == Ok(true));
        let rows = keys.into_iter().map(|k| { let v = at(&k); (k, v) }).filter(|r| is_told(&r.1)).collect();
        Some((rows, Rest::Same(far)))
    }

    /// With no key, what it is where it has no row.
    pub fn at(&self, m: &MapValue, k: Vec<Value>, span: Span) -> Ran<Value> {
        match (m.rows.get(&k), &m.rest) {
            (Some(v), _) => v.clone(),
            (None, Rest::Same(v)) => v.clone(),
            (None, Rest::Rule(v, b, env)) => self.eval(&b.0, &v.iter().zip(k).fold(Env::of(env), |e, (i, x)| e.with(*i, x))),
            (None, Rest::None) => wrong(span),
        }
    }

    fn put(&self, m: Rc<MapValue>, k: Vec<Value>, v: Value, span: Span) -> Ran<Value> {
        let mut m = (*m).clone();
        m.rows.remove(&k);
        // A row that says what holds anyway is no row: so one map is written in one way.
        if m.rest == Rest::None || !self.same(&self.at(&m, k.clone(), span)?, &v, span)? {
            m.rows.insert(k, Ok(v));
        }
        Ok(Value::Map(Rc::new(m)))
    }

    // Maps of the model.

    pub fn call(&self, f: Id, args: Vec<Value>, span: Span) -> Ran<Value> {
        let fun = &self.core.funs[f];
        match &fun.cases {
            Some(cases) => self.called(fun, span, || self.by_equations(fun, cases, &args, span)),
            None if self.outside.is_some() => {
                let said = self.outside.as_ref().and_then(|o| o.says(self, f, &args, span));
                said.unwrap_or_else(|| if self.invented { Ok(crate::invent::invent(self.core, fun, &args)) } else { nobody(fun, span) })
            }
            None if self.invented => Ok(crate::invent::invent(self.core, fun, &args)),
            None => nobody(fun, span),
        }
    }

    /// All the equations that fit must say the same, and one must fit.
    fn by_equations(&self, fun: &Fun, cases: &[Case], args: &[Value], span: Span) -> Ran<Value> {
        let shown = || format!("{}({})", fun.name, args.iter().map(|v| show(self.core, v)).collect::<Vec<_>>().join(", "));
        let mut said: Option<Value> = None;
        for c in cases {
            let Some(env) = self.fits(&mut c.with.iter().zip(args), &Env::default())? else { continue };
            if !c.when.as_ref().map_or(Ok(true), |w| self.holds(w, &env))? {
                continue;
            }
            let v = self.eval(&c.result, &env)?;
            match &said {
                Some(o) if !self.same(o, &v, c.span)? => {
                    return fault(c.span, format!("for `{}` an equation before says {}, and this one {}", shown(), show(self.core, o), show(self.core, &v)));
                }
                Some(_) => {}
                None => said = Some(v),
            }
        }
        said.map_or_else(|| fault(span, format!("no equation says what `{}` is", shown())), Ok)
    }

    /// What the variables of the patterns are, if each value fits its own.
    pub fn fits(&self, v: &mut dyn Iterator<Item = (&Pattern, &Value)>, env: &Env) -> Ran<Option<Env>> {
        let mut env = env.clone();
        for (p, v) in v {
            match self.fit(p, v, &env)? {
                Some(e) => env = e,
                None => return Ok(None),
            }
        }
        Ok(Some(env))
    }

    fn fit(&self, p: &Pattern, v: &Value, env: &Env) -> Ran<Option<Env>> {
        match (p, v) {
            (Pattern::Var(i), v) => Ok(Some(env.with(*i, v.clone()))),
            (Pattern::Is(e), v) => Ok(self.same(&self.eval(e, env)?, v, e.span)?.then(|| env.clone())),
            (Pattern::Con(_, k, ps), Value::Con(_, j, vs)) if k == j => self.fits(&mut ps.iter().zip(vs.iter()), env),
            (Pattern::First(a, b), Value::List(v)) if !v.is_empty() => self.fits(&mut [(&**a, &v[0]), (b, &Value::List(v[1..].to_vec()))].into_iter(), env),
            _ => Ok(None),
        }
    }

    // Signs.

    fn op(&self, e: &E, op: Op, v: &[E], env: &Env) -> Ran<Value> {
        if matches!(op, Op::And | Op::Or) {
            let first = self.holds(&v[0], env)?;
            return if first == (op == Op::Or) { Ok(Value::Bool(first)) } else { self.eval(&v[1], env) };
        }
        if op == Op::Equal && v.iter().any(is_opened) {
            return self.equal(&v[0], &v[1], env, e.span).map(Value::Bool);
        }
        let mut v = self.each(v, env)?.into_iter();
        let (Some(a), b) = (v.next(), v.next()) else { return wrong(e.span) };
        match (op, a, b) {
            (Op::Not, a, _) => Ok(Value::Bool(a != Value::Bool(true))),
            (Op::Equal, a, Some(b)) => self.same(&a, &b, e.span).map(Value::Bool),
            (Op::Less, a, Some(b)) => self.less(&a, &b, e.span).map(Value::Bool),
            (Op::AtMost, a, Some(b)) => Ok(Value::Bool(self.less(&a, &b, e.span)? || self.same(&a, &b, e.span)?)),
            (Op::In, x, Some(Value::Set(v))) => Ok(Value::Bool(v.contains(&x))),
            (Op::In, x, Some(Value::List(v))) => self.any(&v, |y| self.same(&x, y, e.span)).map(Value::Bool),
            (Op::Size, Value::List(v), _) => self.number(e, Some(Int::of(v.len()))),
            (Op::Size, Value::Set(v), _) => self.number(e, Some(Int::of(v.len()))),
            (op, Value::Num(a), Some(Value::Num(b))) => self.on_numbers(e, op, a, b),
            (op, Value::Set(a), b) if op != Op::First => on_sets(e.span, op, a, b),
            (op, a, b) => on_lists(e.span, op, a, b),
        }
    }

    /// Two terms, the constructors before their parts.
    fn equal(&self, a: &E, b: &E, env: &Env, span: Span) -> Ran<bool> {
        match (built(a), built(b)) {
            (Some((j, v)), Some((k, w))) => Ok(j == k && all(v.iter().zip(&w), |(a, b)| self.equal(a, b, env, span))?),
            (None, Some(_)) => self.is_built(&self.eval(a, env)?, b, env, span),
            (Some(_), None) => self.is_built(&self.eval(b, env)?, a, env, span),
            (None, None) => self.same(&self.eval(a, env)?, &self.eval(b, env)?, span),
        }
    }
    fn is_built(&self, a: &Value, e: &E, env: &Env, span: Span) -> Ran<bool> {
        let Some((k, v)) = built(e) else { return self.same(a, &self.eval(e, env)?, span) };
        let (j, of) = match a {
            Value::Con(_, j, of) => (*j, of.to_vec()),
            Value::List(l) if l.is_empty() => (0, vec![]),
            Value::List(l) => (1, vec![l[0].clone(), Value::List(l[1..].to_vec())]),
            _ => return wrong(span),
        };
        Ok(j == k && all(of.iter().zip(&v), |(a, e)| self.is_built(a, e, env, span))?)
    }

    fn any(&self, v: &[Value], is: impl Fn(&Value) -> Ran<bool>) -> Ran<bool> {
        for x in v {
            if is(x)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn on_numbers(&self, e: &E, op: Op, a: Int, b: Int) -> Ran<Value> {
        let n = match op {
            Op::Add => a.plus(b),
            Op::Take => a.plus(b.minus()),
            Op::Times => a.times(b),
            Op::Div | Op::Mod if b.size == 0 => return of_nothing(op, e.span),
            Op::Div => Some(a.over(b.size)),
            Op::Mod => Some(a.left(b.size)),
            Op::Max => Some(a.max(b)),
            Op::Min => Some(a.min(b)),
            _ => return wrong(e.span),
        };
        self.number(e, n)
    }
    fn number(&self, e: &E, n: Option<Int>) -> Ran<Value> {
        match n {
            Some(n) => self.seen(Value::Num(n), &e.sort, e.span),
            None => fault(e.span, "a number of more than 128 bits"),
        }
    }
}

/// Whether it holds of each, and no further than the first of which it does not.
fn all<T>(v: impl IntoIterator<Item = T>, is: impl Fn(T) -> Ran<bool>) -> Ran<bool> {
    for x in v {
        if !is(x)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn on_sets(span: Span, op: Op, a: BTreeSet<Value>, b: Option<Value>) -> Ran<Value> {
    match (op, b) {
        (Op::Union, Some(Value::Set(b))) => set(a.into_iter().chain(b).collect(), span),
        (Op::Minus, Some(Value::Set(b))) => Ok(Value::Set(a.difference(&b).cloned().collect())),
        (Op::Meet, Some(Value::Set(b))) => Ok(Value::Set(a.intersection(&b).cloned().collect())),
        (Op::Pick, _) => a.into_iter().next().map_or_else(|| of_nothing(op, span), Ok),
        _ => wrong(span),
    }
}

fn on_lists(span: Span, op: Op, a: Value, b: Option<Value>) -> Ran<Value> {
    use Value::{List, Num};
    match (op, a, b) {
        (Op::First, x, Some(List(v))) => Ok(List([x].into_iter().chain(v).collect())),
        (Op::Last, List(v), Some(x)) => Ok(List(v.into_iter().chain([x]).collect())),
        (Op::Join, List(a), Some(List(b))) => Ok(List(a.into_iter().chain(b).collect())),
        (Op::Head | Op::End | Op::Tail | Op::Front, List(v), _) if v.is_empty() => of_nothing(op, span),
        (Op::Head, List(v), _) => Ok(v[0].clone()),
        (Op::End, List(v), _) => Ok(v[v.len() - 1].clone()),
        (Op::Tail, List(v), _) => Ok(List(v[1..].to_vec())),
        (Op::Front, List(v), _) => Ok(List(v[..v.len() - 1].to_vec())),
        (Op::Nth, List(v), Some(Num(n))) => {
            let x = usize::try_from(n.size).ok().and_then(|n| v.get(n)).cloned();
            x.map_or_else(|| fault(span, format!("no element {} in a list of {}", n.size, v.len())), Ok)
        }
        _ => wrong(span),
    }
}

fn of_nothing<T>(op: Op, span: Span) -> Ran<T> {
    fault(span, format!("`{}` of nothing", format!("{op:?}").to_lowercase()))
}

fn made(by: &[usize], v: Value, span: Span) -> Ran<Value> {
    let Value::Con(_, k, _) = v else { return wrong(span) };
    Ok(Value::Bool(by.contains(&k)))
}

fn a_map(v: Value, span: Span) -> Ran<Rc<MapValue>> {
    if let Value::Map(m) = v { Ok(m) } else { wrong(span) }
}

/// The set of these values, where it can be told which of them are the same.
fn set(v: Vec<Value>, span: Span) -> Ran<Value> {
    if v.len() > 1 && !v.iter().all(told_apart) {
        return undecided(span, "a set of maps that have a rule for keys without end");
    }
    Ok(Value::Set(v.into_iter().collect()))
}
fn told_apart(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Num(_) => true,
        Value::List(v) => v.iter().all(told_apart),
        Value::Set(v) => v.iter().all(told_apart),
        Value::Con(_, _, v) => v.iter().all(told_apart),
        Value::Map(m) => !matches!(m.rest, Rest::Rule(..)) && m.rows.values().all(|v| v.as_ref().is_ok_and(told_apart)),
    }
}

fn nobody<T>(fun: &Fun, span: Span) -> Ran<T> {
    undecided(span, format!("`{}` is given from outside, and no world says what it is", fun.name))
}

pub(crate) fn wrong<T>(span: Span) -> Ran<T> {
    fault(span, "a fault of this compiler: a value of another sort")
}
