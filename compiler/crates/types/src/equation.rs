//! From the equations as written to the cases of each map: the left side as patterns, the right in the sort of the left.
use crate::names::Names;
use crate::note::notes;
use crate::terms::Terms;
use core_lang::tree::*;
use core_lang::walk::free;
use syntax::model::tree as t;
use text::source::{Source, Span};

pub fn equations(names: &mut Names, source: &Source, f: &t::File) {
    for p in &f.parts {
        if let t::PartKind::Eqns(vars, es) = &p.kind {
            let mut t = Terms::new(names);
            t.bind(vars);
            for e in es {
                equation(&mut t, e);
                notes(&mut t, source, &e.notes, None);
            }
        }
        if !matches!(p.kind, t::PartKind::Proc(..)) {
            notes(&mut Terms::new(names), source, &p.notes, None);
        }
    }
    for f in 0..names.core.funs.len() {
        flatten(names, f);
    }
}

/// Adds a case to the map that the left side is about; or says why it cannot.
fn equation(t: &mut Terms, e: &t::Equation) -> Option<()> {
    let (left, right) = sides(t, e)?;
    let when = match &e.when {
        Some(w) => Some(t.term(w, &Sort::Bool)?),
        None => None,
    };
    let (f, args, result) = applied(t, e.span, left, right);
    let Kind::Call(f, own) = &f.kind else {
        t.names.refused(e.left.span, "an equation for something that is not a map of the model", "`f(..) = ..`, with `f` declared by `map`");
        return None;
    };
    let (mut seen, mut twice) = (vec![], vec![]);
    let with = own.iter().chain(&args).map(|a| pattern(t, a, &mut seen, &mut twice)).collect::<Option<Vec<_>>>()?;
    if let Some(i) = [&result].into_iter().chain(&when).flat_map(free).find(|i| !seen.contains(i)) {
        let name = t.names.core.vars[i].0.clone();
        t.names.refused(e.span, format!("the left side does not say what `{name}` is"), format!("`{name}` among the arguments, or `exists {name}: ..`"));
        return None;
    }
    // First that the values met twice agree, then the author's own condition.
    let when = twice.into_iter().chain(when).reduce(and);
    t.names.core.funs[*f].cases.get_or_insert_default().push(Case { span: e.span, with, when, result });
    Some(())
}

/// Both sides in the first sort of the left that the right can have.
fn sides(t: &mut Terms, e: &t::Equation) -> Option<(E, E)> {
    let left = t.build(&e.left);
    let can = t.infer(left);
    if can.is_empty() {
        t.blame(left, None);
        // The rest is still looked at, for what it names.
        t.build(&e.right);
        e.when.iter().for_each(|w| {
            t.build(w);
        });
        return None;
    }
    let right = t.build(&e.right);
    let sorts: Vec<&Sort> = can.iter().filter(|s| t.check(right, s).is_some()).collect();
    let Some(s) = sorts.first() else {
        t.blame(right, Some(&can[0]));
        return None;
    };
    Some((t.check(left, s)?, t.check(right, s)?))
}

/// The map on the left, the arguments that come after its own, and the result once it has them all. `f(a)(b) = r` gives
/// `b` later than `a`; and `f = r`, where `f` has arguments, is `f(x) = r(x)`.
fn applied(t: &Terms, span: Span, left: E, right: E) -> (E, Vec<E>, E) {
    let (mut head, mut later, mut result) = (left.clone(), vec![], right);
    if let (Kind::Map(vars, body), Sort::Map(_, r)) = (&left.kind, &left.sort) {
        head = body.clone();
        result = expr(span, (**r).clone(), Kind::At(result, t.names.core.read_all(vars, span)));
    }
    while let Kind::At(f, v) = &head.kind {
        later.splice(0..0, v.iter().cloned());
        head = f.clone();
    }
    (head, later, result)
}

/// A pattern: variables, constructors, lists taken apart at one end, and values without variables.
/// A variable met again must have the same value: `twice` holds the condition.
pub fn pattern(t: &mut Terms, e: &E, seen: &mut Vec<Id>, twice: &mut Vec<E>) -> Option<Pattern> {
    let mut all = |t: &mut Terms, v: &[E], seen: &mut Vec<Id>| v.iter().map(|e| pattern(t, e, seen, twice)).collect::<Option<Vec<_>>>();
    Some(match &e.kind {
        Kind::Var(i) if seen.contains(i) => {
            let j = t.names.var(&t.names.core.vars[*i].0.clone(), e.sort.clone());
            twice.push(equal(e, t.names.core.read(j, e.span)));
            Pattern::Var(j)
        }
        Kind::Var(i) => {
            seen.push(*i);
            Pattern::Var(*i)
        }
        Kind::Con(s, k, v) => Pattern::Con(*s, *k, all(t, v, seen)?),
        Kind::Op(Op::First, v) => {
            let mut v = all(t, v, seen)?;
            let (b, a) = (Box::new(v.pop()?), Box::new(v.pop()?));
            Pattern::First(a, b)
        }
        // The tools rewrite a list to `x |> l` first, so an equation with this on its left is never used by them.
        Kind::Op(Op::Last, _) => {
            t.names.refused(e.span, "a list taken apart at its end: the mCRL2 tools never find this", "`rtail(l)` and `rhead(l)` on the right");
            return None;
        }
        Kind::List(v) => {
            let empty = Pattern::Is(expr(e.span, e.sort.clone(), Kind::List(vec![])));
            all(t, v, seen)?.into_iter().rev().fold(empty, |l, x| Pattern::First(Box::new(x), Box::new(l)))
        }
        Kind::Cast(a) if !matches!(a.kind, Kind::Var(_)) => match pattern(t, a, seen, twice)? {
            Pattern::Is(_) => Pattern::Is(e.clone()),
            p => p,
        },
        Kind::Bool(_) | Kind::Num(_) => Pattern::Is(e.clone()),
        Kind::Set(v) if v.is_empty() => Pattern::Is(e.clone()),
        _ => {
            t.names.refused(e.span, "this does not take a value apart, so it cannot stand on the left of an equation", "a variable here, and a condition: `x == .. -> f(x) = ..`");
            return None;
        }
    })
}

/// Where some equation of `f` says `f(a)(b) = r`, `f(a)` becomes `lambda b . g(a, b)`, and `g`, new, has all the
/// equations: so each has one list of arguments.
fn flatten(names: &mut Names, f: Id) {
    let fun = &mut names.core.funs[f];
    let (own, span) = (fun.params.clone(), fun.span);
    let most = fun.cases.iter().flatten().map(|c| c.with.len()).max().unwrap_or(0);
    if most <= own.len() {
        return;
    }
    let Some(mut cases) = fun.cases.take() else { return };
    let name = format!("{}()", fun.name);
    let (lists, result) = later_arguments(fun, most);
    cases.iter_mut().for_each(|c| lengthen(names, span, c, own.len(), &lists));

    let (first, mut read) = names.fresh(&own, span);
    let later: Vec<(Vec<Id>, Vec<E>)> = lists.iter().map(|of| names.fresh(of, span)).collect();
    read.extend(later.iter().flat_map(|x| x.1.clone()));
    let params = read.iter().map(|e| e.sort.clone()).collect();
    let all = expr(span, result.clone(), Kind::Call(names.core.funs.len(), read));
    let body = later.into_iter().zip(lists).rev().fold(all, |body, ((vars, _), of)| {
        let s = Sort::Map(of, Box::new(body.sort.clone()));
        expr(span, s, Kind::Map(vars, body))
    });
    names.core.funs[f].cases = Some(vec![Case { span, with: first.into_iter().map(Pattern::Var).collect(), when: None, result: body }]);
    names.core.funs.push(Fun { name, span, params, result, cases: Some(cases), told: vec![] });
}

/// The lists of arguments after those of `f`, up to `most` in all, and what comes out after them.
fn later_arguments(f: &Fun, most: usize) -> (Vec<Vec<Sort>>, Sort) {
    let (mut lists, mut result, mut count) = (vec![], f.result.clone(), f.params.len());
    while let (true, Sort::Map(of, r)) = (count < most, result.clone()) {
        count += of.len();
        lists.push(of);
        result = *r;
    }
    (lists, result)
}

/// An equation that stops earlier says the rest by reading its result.
fn lengthen(names: &mut Names, span: Span, c: &mut Case, own: usize, lists: &[Vec<Sort>]) {
    let mut at = own;
    for of in lists {
        if let (true, Sort::Map(_, r)) = (c.with.len() == at, c.result.sort.clone()) {
            let (vars, read) = names.fresh(of, span);
            c.result = expr(c.span, *r, Kind::At(c.result.clone(), read));
            c.with.extend(vars.into_iter().map(Pattern::Var));
        }
        at += of.len();
    }
}
