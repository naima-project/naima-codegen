//! What is true of every value of a map that calls itself over a list: tried by induction, on each equation, with the same
//! already held of the calls inside. So it holds of every call that comes to an end.
use super::solve::never_all;
use super::term::*;
use core_lang::tree::*;
use core_lang::walk::recursive;
use std::collections::{BTreeMap, BTreeSet};

/// What is known of the maps of a model, once and for all its questions.
#[derive(Clone, Default)]
pub struct Known {
    /// It is only being tried whether something holds, and to give up early costs little.
    pub trying: bool,
    /// Those that can come back to themselves.
    pub again: Vec<bool>,
    /// What is known of the result beside one of the values.
    says: BTreeSet<(Id, usize, Says)>,
    /// Of two lists, one after the other, it says what it says of each, joined by this.
    pub joins: BTreeMap<Id, Op>,
}

/// Of the result, beside the value in one place.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Says {
    /// What is in the result is in the value.
    Part,
    /// The result is no longer than the value.
    NoLonger,
    /// The value is not in the result.
    Without,
}

pub fn known(t: &mut Terms) -> Known {
    let core = t.core;
    let mut k = Known { again: recursive(core), trying: true, ..Known::default() };
    for (f, fun) in core.funs.iter().enumerate() {
        if !k.again[f] || fun.cases.is_none() {
            continue;
        }
        for (j, s) in fun.params.iter().enumerate() {
            for what in may_say(&fun.result, s) {
                k.says.insert((f, j, *what));
                if !holds(t, &k, f, j, *what) {
                    k.says.remove(&(f, j, *what));
                }
            }
        }
        if let Some(op) = signs(fun).iter().find(|op| joins(t, &k, f, **op)) {
            k.joins.insert(f, *op);
        }
    }
    k.trying = false;
    k
}

/// What a lemma says of `f(v) = r`.
pub fn says(t: &mut Terms, k: &Known, f: Id, v: &[Term], r: Term) -> Vec<Term> {
    let of = k.says.range((f, 0, Says::Part)..(f + 1, 0, Says::Part));
    of.map(|(_, j, what)| say(t, *what, v[*j], r)).collect()
}

fn say(t: &mut Terms, what: Says, a: Term, r: Term) -> Term {
    match what {
        Says::Part => {
            let (x, y) = (t.elements(r), t.elements(a));
            t.at_most(x, y)
        }
        Says::NoLonger => {
            let (x, y) = (t.size_of(r, NAT), t.size_of(a, NAT));
            t.at_most(x, y)
        }
        Says::Without => {
            let x = t.among(a, r);
            t.not(x)
        }
    }
}

/// What may be said by the sorts alone.
fn may_say(result: &Sort, value: &Sort) -> &'static [Says] {
    let of = |s: &Sort| if let Sort::List(e) | Sort::Set(e, _) = s { Some((**e).clone()) } else { None };
    match (of(result), of(value)) {
        (Some(r), Some(e)) if r == e => &[Says::Part, Says::NoLonger],
        (Some(r), _) if r == *value => &[Says::Without],
        _ => &[],
    }
}

/// The signs that may join what a map says of two lists.
fn signs(fun: &Fun) -> &'static [Op] {
    match (&fun.params[0], &fun.result) {
        (Sort::List(_), Sort::Bool) => &[Op::Or, Op::And],
        (Sort::List(_), Sort::Set(..)) => &[Op::Union],
        (Sort::List(_), Sort::List(_)) => &[Op::Join],
        _ => &[],
    }
}

/// By each equation, with the same held of the calls in it.
fn holds(t: &mut Terms, k: &Known, f: Id, j: usize, what: Says) -> bool {
    let fun = &t.core.funs[f];
    fun.cases.iter().flatten().all(|c| {
        let v: Vec<Term> = fun.params.iter().map(|s| t.free("v", s)).collect();
        let mut env = Env::new();
        let mut when = t.fits_all(&c.with, &v, &mut env);
        when.extend(c.when.iter().map(|w| t.of(w, &env)));
        let r = t.of(&c.result, &env);
        let goal = say(t, what, v[j], r);
        when.push(t.not(goal));
        never_all(t, k, &when).is_ok()
    })
}

/// `f(a ++ b) == f(a) op f(b)`: for `a` empty, and for `x |> a` when it holds for `a`.
fn joins(t: &mut Terms, k: &Known, f: Id, op: Op) -> bool {
    let fun = &t.core.funs[f];
    let (list, s) = (&fun.params[0], &fun.result);
    let Sort::List(e) = list else { return false };
    let [a, b] = ["a", "b"].map(|n| t.free(n, list));
    let x = t.free("x", e);
    let more: Vec<Term> = fun.params[1..].iter().map(|s| t.free("v", s)).collect();
    let of = |t: &mut Terms, l: Term| t.app(Form::Fun(f), [&[l], &more[..]].concat(), s.clone());
    let nil = t.nil(list);
    let unit = match op {
        Op::Or => NO,
        Op::And => YES,
        _ => t.nil(s),
    };
    let of_nil = of(t, nil);
    let first = t.equal(of_nil, unit);
    let not_first = t.not(first);
    let ab = t.sign(Op::Join, vec![a, b], list.clone());
    let (of_ab, of_a, of_b) = (of(t, ab), of(t, a), of(t, b));
    let both = t.sign(op, vec![of_a, of_b], s.clone());
    let held = t.equal(of_ab, both);
    let [xab, xa] = [ab, a].map(|l| t.sign(Op::First, vec![x, l], list.clone()));
    let (of_xab, of_xa) = (of(t, xab), of(t, xa));
    let both = t.sign(op, vec![of_xa, of_b], s.clone());
    let next = t.equal(of_xab, both);
    let not_next = t.not(next);
    never_all(t, k, &[not_first]).is_ok() && never_all(t, k, &[held, not_next]).is_ok()
}
