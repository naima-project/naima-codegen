//! Which equations of a map exclude each other, by a look at how they are written: distinct constructors, a literal against
//! another, `c` against `!c`. What is not seen here is not said to be false.
use super::Module;
use core_lang::tree::*;
use core_lang::walk::conjuncts;
use std::collections::BTreeMap;

/// For each equation, whether no other fits where it does, and none after it could stop the program there.
pub fn alone(m: &Module, cases: &[Case]) -> Vec<bool> {
    let one = |i: usize| (0..cases.len()).filter(|j| *j != i).all(|j| if i < j { excludes(m, &cases[i], &cases[j]) } else { excludes(m, &cases[j], &cases[i]) });
    (0..cases.len()).map(one).collect()
}

/// Whether `b`, which is looked at after `a`, does not fit where `a` did, and is found not to without a fault.
fn excludes(m: &Module, a: &Case, b: &Case) -> bool {
    if b.with.iter().any(|p| can_stop(m, p)) {
        return false;
    }
    let mut same = BTreeMap::new();
    if a.with.iter().zip(&b.with).any(|(p, q)| differ(p, q, &mut same)) {
        return true;
    }
    let (Some(a), Some(b)) = (&a.when, &b.when) else { return false };
    let known = conjuncts(a);
    // One by one, as they are worked out: what comes before the one that is false is known to be true.
    for c in conjuncts(b) {
        if known.iter().any(|k| is_not(k, &c, &same)) {
            return true;
        }
        if !known.iter().any(|k| equal_terms(k, &c, &same)) {
            return false;
        }
    }
    false
}

/// To compare with a map can stop the program.
fn can_stop(m: &Module, p: &Pattern) -> bool {
    match p {
        Pattern::Var(_) => false,
        Pattern::Is(e) => m.has_map(&e.sort),
        Pattern::Con(_, _, v) => v.iter().any(|p| can_stop(m, p)),
        Pattern::First(a, b) => can_stop(m, a) || can_stop(m, b),
    }
}

/// Whether no value fits both; and which variables of the second stand where one of the first does.
fn differ(p: &Pattern, q: &Pattern, same: &mut BTreeMap<Id, Id>) -> bool {
    match (p, q) {
        (Pattern::Var(i), Pattern::Var(j)) => {
            same.insert(*j, *i);
            false
        }
        (Pattern::Var(_), _) | (_, Pattern::Var(_)) => false,
        (Pattern::Con(_, k, v), Pattern::Con(_, l, w)) => k != l || v.iter().zip(w).any(|(p, q)| differ(p, q, same)),
        (Pattern::First(x, l), Pattern::First(y, k)) => differ(x, y, same) || differ(l, k, same),
        (Pattern::Is(a), Pattern::Is(b)) => differ_as_written(a, b),
        (Pattern::Is(e), p) | (p, Pattern::Is(e)) => match (&e.kind, p) {
            (Kind::Con(_, k, _), Pattern::Con(_, l, _)) => k != l,
            (Kind::List(v), Pattern::First(..)) => v.is_empty(),
            _ => false,
        },
        _ => false,
    }
}

fn differ_as_written(a: &E, b: &E) -> bool {
    match (&a.kind, &b.kind) {
        (Kind::Num(a), Kind::Num(b)) => a != b,
        (Kind::Bool(a), Kind::Bool(b)) => a != b,
        (Kind::Con(_, k, v), Kind::Con(_, l, w)) => k != l || v.iter().zip(w).any(|(a, b)| differ_as_written(a, b)),
        (Kind::List(v), Kind::List(w)) => v.len() != w.len() || v.iter().zip(w).any(|(a, b)| differ_as_written(a, b)),
        _ => false,
    }
}

fn is_not(a: &E, b: &E, same: &BTreeMap<Id, Id>) -> bool {
    let not_of = |e: &E| if let Kind::Op(Op::Not, v) = &e.kind { Some(v[0].clone()) } else { None };
    not_of(a).is_some_and(|a| equal_terms(&a, b, same)) || not_of(b).is_some_and(|b| equal_terms(a, &b, same)) || is_other_way(a, b, same)
}

/// `a < b` against `b <= a` or `b < a`, of numbers.
fn is_other_way(a: &E, b: &E, same: &BTreeMap<Id, Id>) -> bool {
    match (&a.kind, &b.kind) {
        (Kind::Op(o, v), Kind::Op(p, w)) if matches!((o, p), (Op::Less, Op::Less | Op::AtMost) | (Op::AtMost, Op::Less)) => {
            matches!(v[0].sort, Sort::Num(_)) && equal_terms(&v[0], &w[1], same) && equal_terms(&v[1], &w[0], same)
        }
        _ => false,
    }
}

/// Whether the two are written the same. A term with variables of its own is not looked into.
fn equal_terms(a: &E, b: &E, same: &BTreeMap<Id, Id>) -> bool {
    let all = |v: &[E], w: &[E]| v.len() == w.len() && v.iter().zip(w).all(|(a, b)| equal_terms(a, b, same));
    a.sort == b.sort && match (&a.kind, &b.kind) {
        (Kind::Var(i), Kind::Var(j)) => same.get(j) == Some(i),
        (Kind::Bool(a), Kind::Bool(b)) => a == b,
        (Kind::Num(a), Kind::Num(b)) => a == b,
        (Kind::List(v), Kind::List(w)) | (Kind::Set(v), Kind::Set(w)) => all(v, w),
        (Kind::Con(s, k, v), Kind::Con(t, l, w)) => s == t && k == l && all(v, w),
        (Kind::Field(_, a, n), Kind::Field(_, b, o)) => n == o && equal_terms(a, b, same),
        (Kind::Made(k, a, _), Kind::Made(l, b, _)) => k == l && equal_terms(a, b, same),
        (Kind::Call(f, v), Kind::Call(g, w)) => f == g && all(v, w),
        (Kind::Op(o, v), Kind::Op(p, w)) => o == p && all(v, w),
        (Kind::Cast(a), Kind::Cast(b)) => equal_terms(a, b, same),
        (Kind::If(a, b, c), Kind::If(x, y, z)) => equal_terms(a, x, same) && equal_terms(b, y, same) && equal_terms(c, z, same),
        (Kind::At(f, k), Kind::At(g, l)) => equal_terms(f, g, same) && all(k, l),
        (Kind::Put(f, k, v), Kind::Put(g, l, w)) => equal_terms(f, g, same) && all(k, l) && equal_terms(v, w, same),
        _ => false,
    }
}
