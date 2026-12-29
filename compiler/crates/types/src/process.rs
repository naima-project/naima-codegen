//! From actions and processes as written to CORE: which one a name is, and a process with every argument in its place.
use super::names::Names;
use crate::note::notes;
use crate::terms::Terms;
use core_lang::tree::*;
use std::collections::BTreeSet;
use std::rc::Rc;
use syntax::model::tree as t;
use text::cursor::Name;
use text::source::{Source, Span};

pub fn declare(n: &mut Names, f: &t::File) {
    for p in &f.parts {
        match &p.kind {
            t::PartKind::Act(names, sorts) => actions(n, names, sorts),
            t::PartKind::Proc(name, vars, _) => header(n, name, vars),
            _ => {}
        }
    }
    let both: Vec<(String, Span)> = n.procs.iter().filter(|(p, _)| n.acts.contains_key(*p)).map(|(p, v)| (p.clone(), n.core.procs[v[0]].span)).collect();
    for (p, span) in both {
        n.fault(span, format!("`{p}` is a process and an action"), "a name for each");
    }
}

fn actions(n: &mut Names, names: &[Name], sorts: &[t::Sort]) {
    let sorts: Vec<Sort> = sorts.iter().map(|s| n.sort(s)).collect();
    for a in names {
        if n.acts.get(&a.text).into_iter().flatten().any(|i| n.core.acts[*i].sorts == sorts) {
            n.fault(a.span, format!("the action `{}` is declared twice", a.text), "once is enough");
            continue;
        }
        n.core.acts.push(Act { name: a.text.clone(), span: a.span, sorts: sorts.clone() });
        n.acts.entry(a.text.clone()).or_default().push(n.core.acts.len() - 1);
    }
}

fn header(n: &mut Names, name: &Name, vars: &[t::Vars]) {
    let mut params = vec![];
    for v in vars {
        let s = n.sort(&v.sort);
        v.names.iter().for_each(|x| params.push(n.var(&x.text, s.clone())));
    }
    let sorts = n.core.sorts_of(&params);
    if n.procs.get(&name.text).into_iter().flatten().any(|i| n.core.sorts_of(&n.core.procs[*i].params) == sorts) {
        n.fault(name.span, format!("the process `{}` is declared twice", name.text), "a name for each");
    }
    let body = proc(name.span, ProcKind::Stop);
    n.core.procs.push(ProcDef { name: name.text.clone(), span: name.span, params, body, says: None, told: vec![] });
    n.procs.entry(name.text.clone()).or_default().push(n.core.procs.len() - 1);
}

pub fn bodies(n: &mut Names, source: &Source, f: &t::File) {
    let mut me = 0;
    for p in &f.parts {
        match &p.kind {
            t::PartKind::Proc(_, vars, body) => {
                let params = n.core.procs[me].params.clone();
                let mut b = Body { t: Terms::new(n), source, me: Some(me) };
                // The names are looked at again here, for their faults, and stand for the variables declared.
                b.t.bind(vars);
                b.t.scope.iter_mut().zip(&params).for_each(|(s, i)| s.1 = *i);
                notes(&mut b.t, source, &p.notes, Some(me));
                if let Some(body) = b.process(body) {
                    n.core.procs[me].body = body;
                }
                me += 1;
            }
            t::PartKind::Init(p) => n.core.init = Body { t: Terms::new(n), source, me: None }.process(p),
            _ => {}
        }
    }
}

/// What a process is written in: its variables in scope, and which process it is.
struct Body<'s, 'n> {
    t: Terms<'n>,
    source: &'s Source,
    me: Option<Id>,
}

impl Body<'_, '_> {
    fn process(&mut self, p: &t::Proc) -> Option<Rc<Proc>> {
        notes(&mut self.t, self.source, &p.notes, self.me);
        let kind = match &p.kind {
            t::ProcKind::Delta => ProcKind::Stop,
            t::ProcKind::Tau => ProcKind::Word(vec![]),
            t::ProcKind::Named(n, args) => self.named(n, args)?,
            t::ProcKind::Call(n, args) => self.call(n, args)?,
            t::ProcKind::Chain("+", v) => ProcKind::Choice(self.all(v)?),
            t::ProcKind::Chain(".", v) => return pairs(self.all(v)?, ProcKind::Then),
            t::ProcKind::Chain("||", v) => return pairs(self.all(v)?, ProcKind::Both),
            t::ProcKind::Chain("|", v) => self.together(v)?,
            t::ProcKind::Sum(vars, p) => self.sum(vars, p)?,
            t::ProcKind::If(c, a, b) => self.either(p.span, c, a, b.as_deref())?,
            t::ProcKind::Block(v, p) => ProcKind::Under(self.block(v), self.process(p)?),
            t::ProcKind::Hide(v, p) => ProcKind::Under(self.hide(v), self.process(p)?),
            t::ProcKind::Allow(v, p) => ProcKind::Under(self.allow(v), self.process(p)?),
            t::ProcKind::Rename(v, p) => ProcKind::Under(self.rename(v), self.process(p)?),
            t::ProcKind::Comm(v, p) => ProcKind::Under(self.comm(v), self.process(p)?),
            // Refused already: `||_`, `<<`, `dist`, `@`.
            t::ProcKind::Chain(..) | t::ProcKind::Dist(..) | t::ProcKind::At(..) => return None,
        };
        Some(proc(p.span, kind))
    }

    /// Every one is looked at, for its faults, also where one before it has none to give.
    fn all(&mut self, v: &[t::Proc]) -> Option<Vec<Rc<Proc>>> {
        let v: Vec<_> = v.iter().map(|p| self.process(p)).collect();
        v.into_iter().collect()
    }

    /// `a | b`: several actions in one word.
    fn together(&mut self, v: &[t::Proc]) -> Option<ProcKind> {
        let mut word = vec![];
        for (p, written) in self.all(v)?.iter().zip(v) {
            let ProcKind::Word(w) = &p.kind else {
                self.t.names.refused(written.span, "`|` between processes", "actions only: `a | b`");
                return None;
            };
            word.extend(w.iter().cloned());
        }
        Some(ProcKind::Word(word))
    }

    fn sum(&mut self, vars: &[t::Vars], p: &t::Proc) -> Option<ProcKind> {
        let at = self.t.scope.len();
        let v = self.t.bind(vars);
        let p = self.process(p);
        self.t.scope.truncate(at);
        Some(ProcKind::Sum(v, p?))
    }

    fn either(&mut self, span: Span, c: &t::Expr, a: &t::Proc, b: Option<&t::Proc>) -> Option<ProcKind> {
        let c = self.t.term(c, &Sort::Bool);
        let a = self.process(a);
        let b = b.map_or_else(|| Some(proc(span, ProcKind::Stop)), |b| self.process(b));
        Some(ProcKind::If(c?, a?, b?))
    }

    fn block(&mut self, v: &[Name]) -> Rule {
        self.known(v);
        Rule::Block(texts(v))
    }
    fn hide(&mut self, v: &[Name]) -> Rule {
        self.known(v);
        Rule::Hide(texts(v))
    }
    fn allow(&mut self, v: &[Vec<Name>]) -> Rule {
        v.iter().for_each(|v| self.known(v));
        Rule::Allow(v.iter().map(|v| sorted(v)).collect())
    }

    fn rename(&mut self, v: &[(Name, Name)]) -> Rule {
        let mut seen = BTreeSet::new();
        for (a, b) in v {
            self.known([a, b]);
            self.like(a, b);
            if !seen.insert(&a.text) {
                self.t.names.fault(a.span, format!("`{}` is renamed twice", a.text), "one new name");
            }
        }
        Rule::Rename(v.iter().map(|(a, b)| (a.text.clone(), b.text.clone())).collect())
    }

    fn comm(&mut self, v: &[(Vec<Name>, Name)]) -> Rule {
        let mut seen = BTreeSet::new();
        for (from, to) in v {
            self.known(from.iter().chain([to]));
            from.iter().for_each(|a| self.like(a, to));
            for a in from {
                let once = from.iter().filter(|b| b.text == a.text).count() == 1;
                if once && !seen.insert(&a.text) {
                    self.t.names.fault(a.span, format!("`{}` communicates in two ways", a.text), "an action of its own for each way");
                }
            }
        }
        Rule::Comm(v.iter().map(|(a, b)| (sorted(a), b.text.clone(), a[0].span.to(b.span))).collect())
    }

    fn known<'n>(&mut self, v: impl IntoIterator<Item = &'n Name>) {
        for n in v {
            if !self.t.names.acts.contains_key(&n.text) {
                self.t.names.unknown("action", &n.text, n.span, "its declaration: `act ..;`");
            }
        }
    }

    /// `b` can carry what `a` carries.
    fn like(&mut self, a: &Name, b: &Name) {
        let names = &*self.t.names;
        let sorts = |n: &Name| names.acts.get(&n.text).into_iter().flatten().map(|i| &names.core.acts[*i].sorts).collect::<Vec<_>>();
        let (from, to) = (sorts(a), sorts(b));
        if !from.is_empty() && !to.is_empty() && !from.iter().all(|s| to.contains(s)) {
            self.t.names.fault(a.span, format!("`{}` carries what `{}` cannot", a.text, b.text), "the same sorts for both");
        }
    }

    /// An action, or a process called with all its arguments in order.
    fn named(&mut self, n: &Name, args: &[t::Expr]) -> Option<ProcKind> {
        let of = self.of_name(&n.text);
        if of.is_empty() {
            self.t.names.unknown("action or process", &n.text, n.span, "its declaration: `act ..;` or `proc .. = ..;`");
            self.look_at(args);
            return None;
        }
        let right: Vec<&Named> = of.iter().filter(|o| o.takes.len() == args.len()).collect();
        if right.is_empty() {
            let wants: Vec<String> = of.iter().map(|o| o.takes.len().to_string()).collect();
            self.t.names.fault(n.span, format!("`{}` carries {} values, and here it is given {}", n.text, wants.join(" or "), args.len()), "a value for each");
            return None;
        }
        let nodes: Vec<usize> = args.iter().map(|e| self.t.build(e)).collect();
        let fit = self.that_fits(n, &right, &nodes)?;
        let args = nodes.iter().zip(&fit.takes).map(|(a, s)| self.t.check(*a, s)).collect::<Option<Vec<E>>>()?;
        Some(if fit.is_action { ProcKind::Word(vec![(fit.id, args)]) } else { ProcKind::Call(fit.id, args) })
    }

    fn of_name(&self, n: &str) -> Vec<Named> {
        let names = &self.t.names;
        let acts = names.acts.get(n).into_iter().flatten().map(|i| Named { is_action: true, id: *i, takes: names.core.acts[*i].sorts.clone() });
        let procs = names.procs.get(n).into_iter().flatten().map(|i| Named { is_action: false, id: *i, takes: names.core.sorts_of(&names.core.procs[*i].params) });
        acts.chain(procs).collect()
    }

    /// Of several that fit, the one that sees nothing in another sort.
    fn that_fits<'o>(&mut self, n: &Name, of: &[&'o Named], args: &[usize]) -> Option<&'o Named> {
        let fit: Vec<&Named> = of.iter().copied().filter(|o| args.iter().zip(&o.takes).all(|(a, s)| self.t.check(*a, s).is_some())).collect();
        if fit.is_empty() {
            for (a, s) in args.iter().zip(&of[0].takes) {
                self.t.finish(*a, s);
            }
            return None;
        }
        if fit.len() == 1 {
            return Some(fit[0]);
        }
        let exact: Vec<&Named> = fit.iter().copied().filter(|o| args.iter().zip(&o.takes).all(|(a, s)| self.t.infer(*a).contains(s))).collect();
        let fit = if exact.is_empty() { fit } else { exact };
        if fit.len() > 1 {
            self.t.names.fault(n.span, format!("`{}` can be {} different ones here", n.text, fit.len()), "another name for one of them");
        }
        Some(fit[0])
    }

    /// Terms that go nowhere are still looked at, for what they name.
    fn look_at<'e>(&mut self, v: impl IntoIterator<Item = &'e t::Expr>) {
        for e in v {
            self.t.build(e);
        }
    }

    /// `P(x = e)`: what is not given is the variable of that name here.
    fn call(&mut self, n: &Name, args: &[(Name, t::Expr)]) -> Option<ProcKind> {
        let Some(p) = self.with_these(n, args) else {
            self.look_at(args.iter().map(|x| &x.1));
            return None;
        };
        for (k, (x, _)) in args.iter().enumerate() {
            if args[..k].iter().any(|(y, _)| y.text == x.text) {
                self.t.names.fault(x.span, format!("`{}` is given twice", x.text), "one value for each parameter");
            }
        }
        let params = self.t.names.core.procs[p].params.clone();
        let values: Vec<Option<E>> = params.into_iter().map(|v| self.argument(n, args, v)).collect();
        Some(ProcKind::Call(p, values.into_iter().collect::<Option<_>>()?))
    }

    /// The process `n` that has all these parameters.
    fn with_these(&mut self, n: &Name, args: &[(Name, t::Expr)]) -> Option<Id> {
        let core = &self.t.names.core;
        let has = |i: Id, x: &Name| core.procs[i].params.iter().any(|v| core.vars[*v].0 == x.text);
        let procs = self.t.names.procs.get(&n.text).cloned().unwrap_or_default();
        let of: Vec<Id> = procs.iter().copied().filter(|i| args.iter().all(|(x, _)| has(*i, x))).collect();
        let missing = procs.first().and_then(|i| args.iter().find(|(x, _)| !has(*i, x)));
        if procs.is_empty() {
            self.t.names.unknown("process", &n.text, n.span, "its declaration: `proc .. = ..;`");
        } else if let (true, Some((x, _))) = (of.is_empty(), missing) {
            self.t.names.fault(x.span, format!("the process `{}` has no parameter `{}`", n.text, x.text), "one of its parameters");
        } else if of.len() > 1 {
            self.t.names.fault(n.span, format!("{} processes `{}` have these parameters", of.len(), n.text), "all the arguments in order, or another name for one of them");
        }
        of.first().copied()
    }

    fn argument(&mut self, n: &Name, args: &[(Name, t::Expr)], param: Id) -> Option<E> {
        let (x, s) = self.t.names.core.vars[param].clone();
        if let Some((_, e)) = args.iter().find(|(n, _)| n.text == x) {
            return self.t.term(e, &s);
        }
        if self.t.lookup(&x).is_none() {
            self.t.names.fault(n.span, format!("`{}` leaves `{x}` as it is, and here there is no `{x}`", n.text), format!("`{x} = ..`"));
            return None;
        }
        self.t.term(&t::Expr { span: n.span, kind: t::ExprKind::Name(x) }, &s)
    }
}

/// An action or a process that a name can be, and what it takes.
struct Named {
    is_action: bool,
    id: Id,
    takes: Vec<Sort>,
}

fn pairs(v: Vec<Rc<Proc>>, by: fn(Rc<Proc>, Rc<Proc>) -> ProcKind) -> Option<Rc<Proc>> {
    v.into_iter().rev().reduce(|r, l| proc(l.span.to(r.span), by(l, r)))
}

fn texts(v: &[Name]) -> Vec<String> {
    v.iter().map(|n| n.text.clone()).collect()
}
fn sorted(v: &[Name]) -> Vec<String> {
    let mut v = texts(v);
    v.sort();
    v
}
