//! What a condition says of its variables by way of a map, or of a set: another condition, that holds wherever it holds. From
//! it values can be found; the condition itself is still asked.
use crate::tree::*;
use crate::walk::{free, reaches, reads_back};

/// What was gone through already: a map has one name for each of its variables, so in one search it is opened once.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Seen {
    Map(Id),
    Only(Id),
    Key(Id),
}

/// The first of these conditions, on variables that are open, that says more when it is opened; and what it says.
pub fn implied(core: &Core, open: &[Id], that: &[E], seen: &[Seen]) -> Option<(Seen, E)> {
    let mut says = that.iter().filter(|e| free(e).iter().any(|i| open.contains(i))).filter_map(|e| one_of(e).or_else(|| a_value(open, e)).or_else(|| by_equations(core, e)));
    says.find(|(s, _)| !seen.contains(s))
}

/// `{x} == s`: `x in s`.
fn one_of(e: &E) -> Option<(Seen, E)> {
    let Kind::Op(Op::Equal, v) = &e.kind else { return None };
    let only = |a: &E, s: &E| match &a.kind {
        Kind::Set(x) if x.len() == 1 => match x[0].kind {
            Kind::Var(i) => Some((Seen::Only(i), expr(e.span, Sort::Bool, Kind::Op(Op::In, vec![x[0].clone(), s.clone()])))),
            _ => None,
        },
        _ => None,
    };
    only(&v[0], &v[1]).or_else(|| only(&v[1], &v[0]))
}

/// `m(key) == c(x)`: `c(x)` is one of the values of `m`, written `c(x) in m`; such a condition is gone through at once.
fn a_value(open: &[Id], e: &E) -> Option<(Seen, E)> {
    let Kind::Op(Op::Equal, v) = &e.kind else { return None };
    let known = |e: &E| !free(e).iter().any(|i| open.contains(i));
    let at = |a: &E, x: &E| match &a.kind {
        Kind::At(m, k) if known(m) && reads_back(x, open, &known) => {
            let i = k.iter().flat_map(free).find(|i| open.contains(i))?;
            Some((Seen::Key(i), expr(e.span, Sort::Bool, Kind::Op(Op::In, vec![x.clone(), m.clone()]))))
        }
        _ => None,
    };
    at(&v[0], &v[1]).or_else(|| at(&v[1], &v[0]))
}

/// `f(a, b)`: one of its equations fits, its condition holds, and what it says is true. Not of a map that comes back to itself.
fn by_equations(core: &Core, e: &E) -> Option<(Seen, E)> {
    let Kind::Call(f, args) = &e.kind else { return None };
    let cases = core.funs[*f].cases.as_ref().filter(|c| !c.is_empty() && !reaches(core, *f, *f))?;
    let sides = cases.iter().map(|c| case(core, c, args, e));
    let or = |a, b| expr(e.span, Sort::Bool, Kind::Op(Op::Or, vec![a, b]));
    sides.reduce(or).map(|s| (Seen::Map(*f), s))
}

fn case(core: &Core, c: &Case, args: &[E], e: &E) -> E {
    let mut vars = vec![];
    let fits = c.with.iter().zip(args).map(|(p, a)| equal(a, written(core, p, a, &mut vars)));
    let all = fits.chain(c.when.clone()).chain([c.result.clone()]).reduce(and).expect("the result is one");
    if vars.is_empty() { all } else { expr(e.span, Sort::Bool, Kind::Some(vars, all)) }
}

/// The pattern as a term; `like` is what it is set beside.
fn written(core: &Core, p: &Pattern, like: &E, vars: &mut Vec<Id>) -> E {
    match p {
        Pattern::Var(i) => {
            vars.push(*i);
            core.read(*i, like.span)
        }
        Pattern::Is(e) => e.clone(),
        Pattern::Con(s, k, v) => {
            let v = v.iter().map(|p| written(core, p, like, vars)).collect();
            expr(like.span, Sort::Name(*s), Kind::Con(*s, *k, v))
        }
        Pattern::First(a, b) => {
            let v = vec![written(core, a, like, vars), written(core, b, like, vars)];
            expr(like.span, like.sort.clone(), Kind::Op(Op::First, v))
        }
    }
}
