//! The `%!` lines: their names found, their terms typed, and each put with the map or the process it speaks of.
use crate::equation::pattern;
use crate::names::What;
use crate::terms::Terms;
use core_lang::tree::*;
use syntax::model::note::{self, Told as Line};
use syntax::model::tree as t;
use syntax::model::tree::ExprKind;
use text::lex::Note;
use text::source::Source;

/// `me` is the process whose parameters are in scope.
pub fn notes(t: &mut Terms, source: &Source, v: &[Note], me: Option<Id>) {
    for n in v {
        match note::read(source, n) {
            Err(m) => t.names.messages.push(*m),
            Ok(told) if matches!(n.word.as_str(), "pure" | "order") => about_a_map(t, n, told),
            Ok(told) => about_a_process(t, n, told, me),
        }
    }
}

fn about_a_map(t: &mut Terms, n: &Note, told: Line) {
    let (name, pure) = (&told.name, n.word == "pure");
    let given = |i: &Id| {
        let f = &t.names.core.funs[*i];
        f.cases.is_none() && (pure || f.params.len() == 2 && f.params[0] == f.params[1] && f.result == Sort::Bool)
    };
    let of = t.names.funs.get(&name.text).into_iter().flatten().filter_map(|d| if let What::Map(i) = d.what { Some(i) } else { None }).find(given);
    let Some(i) = of else {
        let what = if pure { "a map given from outside" } else { "a map `S # S -> Bool` given from outside" };
        return t.names.fault(name.span, format!("`{}` is not {what}", name.text), format!("`map {}: ..;` with no equation", name.text));
    };
    let kind = if pure { ToldKind::Pure(i) } else { ToldKind::Order(i) };
    t.names.core.funs[i].told.push(Told { span: n.span, reason: told.reason, kind });
}

fn about_a_process(t: &mut Terms, n: &Note, told: Line, me: Option<Id>) {
    let Some(me) = me else {
        return t.names.fault(n.span, format!("`%! {}` speaks of a process, and here is none", n.word), "put it before the `proc`, or before one of its alternatives");
    };
    let kind = match &told.that {
        Some(e) => t.term(e, &Sort::Bool).map(|e| if n.word == "fact" { ToldKind::Fact(told.name.text.clone(), e) } else { ToldKind::Carried(told.name.text.clone(), e) }),
        None => ignored(t, &told),
    };
    if let Some(kind) = kind {
        t.names.core.procs[me].told.push(Told { span: n.span, reason: told.reason, kind });
    }
}

/// `ignored a(x, n) when c`: an action, the values it is ignored with, and when.
fn ignored(t: &mut Terms, told: &Line) -> Option<ToldKind> {
    let act = action(t, told)?;
    let (at, sorts) = (t.scope.len(), t.names.core.acts[act].sorts.clone());
    let mut twice = vec![];
    let with = match &told.with {
        None => None,
        Some(v) => Some(values(t, v, &sorts, &mut twice)?),
    };
    let when = match &told.when {
        Some(e) => Some(t.term(e, &Sort::Bool)?),
        None => None,
    };
    t.scope.truncate(at);
    Some(ToldKind::Ignored(act, with, twice.into_iter().chain(when).reduce(and)))
}

fn action(t: &mut Terms, told: &Line) -> Option<Id> {
    let name = &told.name;
    let of = t.names.acts.get(&name.text).cloned().unwrap_or_default();
    if of.is_empty() {
        t.names.unknown("action", &name.text, name.span, "an action of this model");
        return None;
    }
    let of: Vec<Id> = of.into_iter().filter(|a| told.with.as_ref().is_none_or(|w| w.len() == t.names.core.acts[*a].sorts.len())).collect();
    let [act] = of[..] else {
        t.names.fault(name.span, format!("`{}` with this many values is no action, or more than one", name.text), "all the values of the action, or none");
        return None;
    };
    Some(act)
}

/// A name that means nothing yet is a new variable, of the sort that the action has there. One known already, as a
/// parameter of the process, must have the value it has.
fn values(t: &mut Terms, v: &[t::Expr], sorts: &[Sort], twice: &mut Vec<E>) -> Option<Vec<Pattern>> {
    let mut known: Vec<Id> = t.scope.iter().map(|x| x.1).collect();
    v.iter().zip(sorts).for_each(|(e, s)| fresh(t, e, s));
    let v = v.iter().zip(sorts).map(|(e, s)| t.term(e, s)).collect::<Option<Vec<E>>>()?;
    v.iter().map(|e| pattern(t, e, &mut known, twice)).collect()
}

fn fresh(t: &mut Terms, e: &t::Expr, s: &Sort) {
    match &e.kind {
        ExprKind::Name(n) if n != "true" && n != "false" && t.lookup(n).is_none() && !t.names.funs.contains_key(n) => t.enter(n, s.clone()),
        ExprKind::Apply(f, v) => {
            let ExprKind::Name(c) = &f.kind else { return };
            let makes = |w: &What| matches!(w, What::Con(..));
            let of = t.names.funs.get(c).into_iter().flatten().find(|d| makes(&d.what) && d.result == *s && d.params.len() == v.len()).map(|d| d.params.clone());
            for (e, s) in v.iter().zip(of.unwrap_or_default()) {
                fresh(t, e, &s);
            }
        }
        _ => {}
    }
}
