//! The machine after a step. Only what changes is written; a set, a list or a map that the step makes a little larger or smaller
//! is changed where it stands. All that is needed is worked out from the state before, and in the order of the text where it
//! can stop.
use super::body::{Body, COPY, ITSELF};
use super::key::key;
use super::name::Named;
use super::role::Slot;
use super::sign::one_in;
use super::sort::copied;
use core_lang::tree::*;
use core_lang::walk::{free, uncast};
use text::source::Span;

/// A value of the state after.
struct Written<'e> {
    field: String,
    /// The variable of the place that has it, where it is not remembered at every place.
    there: Option<Id>,
    is: &'e E,
    /// Where it is what was there, and a little more or less.
    change: Option<Changed<'e>>,
}

/// What a step does to a value that stands there.
#[derive(Clone)]
struct Changed<'e> {
    /// The name of the value.
    name: String,
    /// Only where this holds, or does not: else it stays as it is.
    when: Option<(&'e E, bool)>,
    how: Change<'e>,
}

#[derive(Clone, Copy)]
enum Change<'e> {
    Insert(&'e E),
    Extend(&'e E),
    Remove(&'e E),
    TakeOut(&'e E),
    Push(&'e E),
    PutFirst(&'e E),
    Set(&'e [E], &'e E, Span),
    DropFirst(Span),
    DropLast(Span),
    /// It is another one.
    Becomes(&'e E),
}

/// How a term that is needed for a change is printed.
#[derive(Clone, Copy, PartialEq)]
enum Need {
    Value,
    Lent,
    /// Read again and again: it must have a name.
    Named,
}

impl<'e> Change<'e> {
    fn needs(self) -> Vec<(&'e E, Need)> {
        match self {
            Change::Insert(x) | Change::Extend(x) | Change::Push(x) | Change::PutFirst(x) | Change::Becomes(x) => vec![(x, Need::Value)],
            Change::DropFirst(_) | Change::DropLast(_) => vec![],
            Change::Remove(x) => vec![(x, Need::Lent)],
            Change::TakeOut(x) => vec![(x, if matches!(x.kind, Kind::Var(_)) { Need::Lent } else { Need::Named })],
            Change::Set(k, v, _) => k.iter().chain([v]).map(|e| (e, Need::Value)).collect(),
        }
    }
    /// Whether the change itself can stop, after all that it needs is worked out.
    fn can_stop(self) -> bool {
        matches!(self, Change::Set(..) | Change::DropFirst(_) | Change::DropLast(_))
    }
}

impl<'e> Written<'e> {
    fn how(&self) -> Change<'e> {
        self.change.as_ref().map_or(Change::Becomes(self.is), |c| c.how)
    }
    fn when(&self) -> Option<(&'e E, bool)> {
        self.change.as_ref().and_then(|c| c.when)
    }
}

/// Terms that are worked out together: one that is always needed, or all those that are needed only sometimes.
struct Part<'e> {
    /// For which of the values.
    of: usize,
    when: Option<(&'e E, bool)>,
    needs: Vec<(&'e E, Need)>,
}

impl<'e> Part<'e> {
    fn terms(&self) -> Vec<&'e E> {
        self.when.iter().map(|w| w.0).chain(self.needs.iter().map(|n| n.0)).collect()
    }
}

/// What is needed to write a value, as text: where it is written only sometimes, the head of the block that does it.
#[derive(Clone, Default)]
struct Needed {
    head: Option<String>,
    values: Vec<String>,
}

impl Body<'_, '_> {
    /// What this term does to the value with this name: `None` where it is not that value, changed a little.
    fn change<'e>(&self, e: &'e E, name: &str) -> Option<Changed<'e>> {
        let made = |when, how| Some(Changed { name: name.to_string(), when, how });
        if let Kind::If(c, a, b) = &e.kind {
            let (is, other) = if self.is_still(b, name) { (true, a) } else if self.is_still(a, name) { (false, b) } else { return None };
            return made(Some((c, is)), self.small_change(other, name).unwrap_or(Change::Becomes(other)));
        }
        made(None, self.small_change(e, name)?)
    }
    fn small_change<'e>(&self, e: &'e E, name: &str) -> Option<Change<'e>> {
        let is_it = |a: &E| a.sort == e.sort && self.is_still(a, name);
        let reads_it = |b: &E| free(b).iter().any(|i| self.scope.of.get(i).is_some_and(|n| n.text == name));
        let change = match &e.kind {
            Kind::Put(f, k, v) if is_it(f) => Some(Change::Set(k, v, e.span)),
            Kind::Op(Op::Tail, v) if is_it(uncast(&v[0])) => Some(Change::DropFirst(e.span)),
            Kind::Op(Op::Front, v) if is_it(uncast(&v[0])) => Some(Change::DropLast(e.span)),
            Kind::Op(op, v) if v.len() == 2 => {
                let (a, b) = (uncast(&v[0]), &v[1]);
                match op {
                    Op::Union if is_it(a) => Some(one_in(b).map_or(Change::Extend(b), Change::Insert)),
                    Op::Minus if is_it(a) => Some(one_in(b).map_or(Change::TakeOut(b), Change::Remove)),
                    Op::Join if is_it(a) => Some(Change::Extend(b)),
                    Op::Last if is_it(a) => Some(Change::Push(b)),
                    Op::First if is_it(uncast(b)) => Some(Change::PutFirst(&v[0])),
                    _ => None,
                }
            }
            _ => None,
        };
        // It cannot be read while it is changed.
        change.filter(|c| !matches!(c, Change::Remove(x) | Change::TakeOut(x) if reads_it(x)))
    }

    pub fn next(&mut self, place: usize, v: &[E], deep: usize) {
        let Some(from) = self.from else { return self.begins(place, v, deep) };
        let m = self.m;
        let (mut mine, mut there) = (vec![], vec![]);
        for (i, is) in m.t.places[place].vars.iter().zip(v).filter(|x| !m.held[place].contains_key(x.0)) {
            match m.slot(place, *i) {
                Slot::Mine(field) => {
                    let field = m.mine(&field);
                    let name = format!("{ITSELF}.{field}");
                    if !self.is_still(is, &name) {
                        mine.push(Written { field, there: None, is, change: self.change(is, &name) });
                    }
                }
                Slot::There(field) => there.push(Written { field, there: Some(*i), is, change: None }),
            }
        }
        if place == from {
            for w in &mut there {
                w.change = self.change(w.is, &self.scope_of_place(w.there.unwrap_or_default()));
            }
            there.retain(|w| !self.is_still(w.is, &self.scope_of_place(w.there.unwrap_or_default())));
        }
        let is_many = place == from && !there.is_empty();
        let count = mine.len();
        let mut all: Vec<Written> = mine.into_iter().chain(there).collect();
        let moved = if place == from || self.changes == COPY { vec![] } else { self.moved(from, &mut all) };
        // The change itself may stop: where something else can stop too, the first in the text must be the one that does.
        if all.iter().any(|w| w.how().can_stop()) && all.len() > 1 {
            let stops: Vec<bool> = all.iter().map(|w| self.can_stop(w.is)).collect();
            for (k, w) in all.iter_mut().enumerate() {
                let is_alone = stops.iter().enumerate().all(|(j, s)| j == k || !s);
                if w.how().can_stop() && !is_alone {
                    w.change = None;
                }
            }
        }
        // What was to be changed and is not is copied.
        let moved: Vec<(String, String, bool)> = moved.into_iter().filter(|x| !x.2 || all.iter().any(|w| w.change.as_ref().is_some_and(|c| c.name == x.1))).collect();
        let to: Vec<String> = all[..count].iter().map(|w| format!("{ITSELF}.{}", w.field)).collect();
        let values = self.values_after(&all, &to, &moved, is_many, deep);
        let me = self.changes;
        let deep = if moved.is_empty() {
            deep
        } else {
            // What is in the place left behind and goes on is moved, and not copied.
            let taken: Vec<(String, String)> = moved.iter().map(|(f, n, is_changed)| (f.clone(), if *is_changed { format!("mut {n}") } else { n.clone() })).collect();
            let home = m.place(0, &[]);
            self.line(deep, &format!("if let {} = std::mem::replace(&mut {me}.at, {home}) {{", m.place_with(from, &taken)));
            deep + 1
        };
        for (w, v) in all.iter().zip(&values).take(count) {
            let l = self.write(&format!("{me}.{}", w.field), false, w, v);
            self.line(deep, &l);
        }
        let (there, there_after) = (&all[count..], &values[count..]);
        if place != from {
            let mut fields = vec![];
            for (w, v) in there.iter().zip(there_after) {
                let value = if let Some(c) = &w.change {
                    let l = self.write(&c.name, false, w, v);
                    self.line(deep, &l);
                    c.name.clone()
                } else {
                    v.values[0].clone()
                };
                fields.push(if w.field == value { value } else { format!("{}: {value}", w.field) });
            }
            // It is there already, where something was taken.
            if moved.is_empty() || !m.place(place, &fields).eq(&m.place(0, &[])) {
                self.line(deep, &format!("{me}.at = {};", m.place(place, &fields)));
            }
        } else if !there.is_empty() {
            let names: Vec<(String, String)> = there.iter().enumerate().map(|(k, w)| (w.field.clone(), format!("at{k}"))).collect();
            self.line(deep, &format!("if let {} = &mut {me}.at {{", m.place_with(place, &names)));
            for ((w, v), (_, to)) in there.iter().zip(there_after).zip(&names) {
                let l = self.write(to, true, w, v);
                self.line(deep + 1, &l);
            }
            self.line(deep, "}");
        }
        if !moved.is_empty() {
            self.line(deep - 1, "}");
        }
        self.line(deep - !moved.is_empty() as usize, "return Ok(rt::Did::GoesOn);");
    }

    /// The line that writes it: `to` is where it stands, or `behind` a reference with this name.
    fn write(&mut self, to: &str, behind: bool, w: &Written, needed: &Needed) -> String {
        let l = self.write_it(to, behind, w.how(), &needed.values);
        if let Some(head) = &needed.head { format!("{head} {{ {l} }}") } else { l }
    }
    fn write_it(&mut self, to: &str, behind: bool, how: Change, v: &[String]) -> String {
        match how {
            Change::Becomes(_) => format!("{}{to} = {};", if behind { "*" } else { "" }, v[0]),
            Change::DropFirst(span) | Change::DropLast(span) => {
                let by = if matches!(how, Change::DropFirst(_)) { "drop_first" } else { "drop_last" };
                let t = format!("rt::{by}({}{to}, {})", if behind { "" } else { "&mut " }, self.m.at(span));
                self.tried(t) + ";"
            }
            Change::Insert(_) => format!("{to}.insert({});", v[0]),
            Change::Extend(_) => format!("{to}.extend({});", v[0]),
            Change::Remove(_) => format!("{to}.remove({});", v[0]),
            Change::TakeOut(_) => {
                let x = self.unused("one");
                format!("{to}.retain(|{x}| !{}.contains({x}));", v[0].trim_start_matches('&'))
            }
            Change::Push(_) => format!("{to}.push({});", v[0]),
            Change::PutFirst(_) => format!("{to}.insert(0, {});", v[0]),
            Change::Set(k, _, span) => {
                let t = format!("{to}.set({}, {}, {})", key(v[..k.len()].to_vec()), v[k.len()], self.m.at(span));
                self.tried(t) + ";"
            }
        }
    }

    /// The first state of all.
    fn begins(&mut self, place: usize, v: &[E], deep: usize) {
        let v = self.each(v);
        let field = |(n, v): (String, String)| if n == v { n } else { format!("{n}: {v}") };
        let f: Vec<String> = self.m.fields(place).into_iter().zip(v).map(field).collect();
        self.line(deep, &format!("Ok(Some(<Self as rt::Role>::made({})))", self.m.home(&f)));
    }

    /// Whether working out the term can stop, as it is printed.
    fn can_stop(&mut self, e: &E) -> bool {
        let (scope, stops) = (self.scope.clone(), std::mem::take(&mut self.stops));
        self.own(e);
        self.scope = scope;
        std::mem::replace(&mut self.stops, stops)
    }

    /// Whether the term is just what stands under this name.
    fn is_still(&self, e: &E, name: &str) -> bool {
        matches!(&e.kind, Kind::Var(j) if self.scope.of.get(j).is_some_and(|n| n.text == name && self.kept.contains(name)))
    }
    /// The name by which the place that the step starts from has this variable.
    fn scope_of_place(&self, i: Id) -> String {
        self.at_place.get(&i).cloned().unwrap_or_default()
    }
    /// What the place `from` alone has and the next state takes once, as it is or changed a little: its field, the name it gets,
    /// and whether it is changed.
    fn moved(&self, from: usize, after: &mut [Written]) -> Vec<(String, String, bool)> {
        let mut out = vec![];
        for i in self.m.t.places[from].vars.iter().filter(|i| !self.m.held[from].contains_key(i)) {
            let (Slot::There(field), name) = (self.m.slot(from, *i), self.scope_of_place(*i)) else { continue };
            if copied(self.low.sort(*i)) {
                continue;
            }
            let as_it_is = after.iter().filter(|w| self.is_still(w.is, &name)).count();
            let changed: Vec<usize> = (0..after.len()).filter(|k| after[*k].there.is_some() && self.change(after[*k].is, &name).is_some()).collect();
            match (as_it_is, &changed[..]) {
                (1, _) => out.push((field, name, false)),
                (0, [k]) => {
                    let is = after[*k].is;
                    after[*k].change = self.change(is, &name);
                    out.push((field, name, true));
                }
                _ => {}
            }
        }
        out
    }

    /// The terms that are needed for each value, in this order, `to` being where the first of the values go: each where it is
    /// written; or as a name for it, given before, when a write before it changes what it reads or a fault in it would come too late.
    fn values_after(&mut self, all: &[Written], to: &[String], moved: &[(String, String, bool)], is_many: bool, deep: usize) -> Vec<Needed> {
        let stopped = self.stops;
        let mut parts: Vec<Part> = vec![];
        for (k, w) in all.iter().enumerate() {
            match w.when() {
                Some(when) => parts.push(Part { of: k, when: Some(when), needs: w.how().needs() }),
                None => parts.extend(w.how().needs().into_iter().map(|n| Part { of: k, when: None, needs: vec![n] })),
            }
        }
        let terms: Vec<&E> = parts.iter().flat_map(Part::terms).collect();
        let mut out: Vec<(Needed, Needed, bool, bool)> = vec![];
        for (j, p) in parts.iter().enumerate() {
            if let (None, [(e, how)]) = (p.when, &p.needs[..]) {
                // It goes where it is the whole value: as a key, or as one more element, it is copied, for it goes on.
                let goes_on = matches!(all[p.of].how(), Change::Becomes(_));
                let as_it_is = moved.iter().find(|x| goes_on && !x.2 && self.is_still(e, &x.1)).map(|x| x.1.clone());
                if let Some(name) = as_it_is.or_else(|| self.given_away(e, &terms).filter(|_| *how == Need::Value)) {
                    let n = Needed { head: None, values: vec![name] };
                    out.push((n.clone(), n, false, false));
                    continue;
                }
            }
            let others: Vec<Id> = parts.iter().enumerate().filter(|(i, _)| *i != j).flat_map(|(_, p)| p.terms()).flat_map(free).collect();
            self.stops = false;
            let is_plain = p.when.is_none() && p.needs.iter().all(|n| matches!(n.0.kind, Kind::Bool(_) | Kind::Num(_)));
            // Whether it can stop is known when it is printed: first as if it had to wait.
            let waiting = self.before(others.clone(), |b| b.part_of(p, true));
            let is_spoiled = p.terms().into_iter().any(|e| self.is_spoiled(e, &to[..p.of.min(to.len())]));
            let waits = self.changes == ITSELF && !is_plain && (self.stops && p.of > 0 || !moved.is_empty() || is_many && p.of >= to.len() || is_spoiled) || p.needs.iter().any(|n| n.1 == Need::Named);
            let here = self.before(others, |b| b.part_of(p, false));
            out.push((waiting, here, waits, self.stops));
        }
        self.stops = stopped || out.iter().any(|x| x.3);
        // Faults come in the order of the text.
        let any = out.iter().any(|x| x.2);
        let mut values = vec![Needed::default(); all.len()];
        for ((waiting, here, waits, stops), p) in out.into_iter().zip(&parts) {
            let n = if waits || any && stops { self.named_before(p, waiting, deep) } else { here };
            values[p.of].head = n.head;
            values[p.of].values.extend(n.values);
        }
        values
    }
    /// The text of what is needed; `waits`: all as values, to be given names.
    fn part_of(&mut self, p: &Part, waits: bool) -> Needed {
        let needs: Vec<&E> = p.needs.iter().map(|n| n.0).collect();
        let head = p.when.map(|(c, is)| {
            let c = self.before(needs.iter().flat_map(|e| free(e)).collect::<Vec<_>>(), |b| b.own(c));
            if is { format!("if {c}") } else { format!("if !{c}") }
        });
        let mut values = vec![];
        for (k, (e, how)) in p.needs.iter().enumerate() {
            let after: Vec<Id> = needs[k + 1..].iter().flat_map(|e| free(e)).collect();
            values.push(self.before(after, |b| if *how == Need::Lent && !waits { b.reference(e) } else { b.own(e) }));
        }
        Needed { head, values }
    }
    /// It is worked out here, before anything is written: the names that it gets.
    fn named_before(&mut self, p: &Part, n: Needed, deep: usize) -> Needed {
        let name = self.unused("next");
        let lent = |(n, how): (&String, Need)| if how == Need::Lent { format!("&{n}") } else { n.clone() };
        let Some(head) = n.head else {
            self.line(deep, &format!("let {name} = {};", n.values[0]));
            return Needed { head: None, values: vec![lent((&name, p.needs[0].1))] };
        };
        if n.values.is_empty() {
            self.line(deep, &format!("let {name} = {};", head.trim_start_matches("if ")));
            return Needed { head: Some(format!("if {name}")), values: vec![] };
        }
        self.line(deep, &format!("let {name} = {head} {{ Some({}) }} else {{ None }};", key(n.values)));
        let names: Vec<String> = p.needs.iter().map(|_| self.unused("new")).collect();
        let values = names.iter().zip(&p.needs).map(|(n, x)| lent((n, x.1))).collect();
        Needed { head: Some(format!("if let Some({}) = {name}", key(names))), values }
    }
    /// The name of a value that was made in this step and goes on as it is: it is read nowhere else after, so it is not copied.
    /// Not where another value is read through a reference, which could lead into this one.
    fn given_away(&self, e: &E, of: &[&E]) -> Option<String> {
        let (Kind::Var(i), true) = (&e.kind, self.changes == ITSELF) else { return None };
        let n = self.scope.of.get(i).filter(|n| !n.reference && !self.kept.contains(&n.text) && !copied(&e.sort))?;
        let read: Vec<&Named> = of.iter().flat_map(|e| free(e)).filter_map(|i| self.scope.of.get(&i)).collect();
        let is_loose = |n: &&Named| n.reference && !self.kept.contains(&n.text);
        (!read.iter().any(|n| is_loose(n)) && read.iter().filter(|x| x.text == n.text).count() == 1).then(|| n.text.clone())
    }

    /// Whether the term reads what these writes change. A reference found on the way can lead into any of them.
    fn is_spoiled(&self, e: &E, written: &[String]) -> bool {
        let is = |n: &Named| written.contains(&n.text) || n.reference && !self.kept.contains(&n.text);
        !written.is_empty() && free(e).iter().filter_map(|i| self.scope.of.get(i)).any(is)
    }
}
