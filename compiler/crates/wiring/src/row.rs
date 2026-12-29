//! The routes as rows: what is heard, taken apart, and what is done, target by target.
use crate::term::{Holders, Reads, Speaker};
use crate::tree::{Ask, Does, Fails, Holder, Machine, On, Row, Target, Word, Teller};
use core_lang::tree::*;
use syntax::wiring::tree::{self as written, Left, Line, LineKind, Params, TargetKind, Term, TermKind};
use text::source::Span;
use types::names::Names;

pub struct Rows<'a> {
    pub holders: &'a Holders,
    pub machines: &'a [Machine],
    pub events: &'a [Word],
    pub outputs: &'a [Word],
    pub asks: &'a [Ask],
    /// What each ask brings back.
    pub answers: &'a [Word],
}

/// A word as written: `m[k].a(x)`, `e(x)`.
struct Said<'t> {
    span: Span,
    machine: Option<(Id, &'t [Term])>,
    name: &'t str,
    values: &'t [Term],
}

/// What is known while a row is read.
struct Heard {
    on: On,
    with: Vec<Pattern>,
}

impl Rows<'_> {
    pub fn all(&self, names: &mut Names, reads: &mut Reads, lines: &[Line]) -> Vec<Row> {
        let mut out = vec![];
        for l in lines {
            let LineKind::Route { left, targets } = &l.kind else { continue };
            for one in left {
                let mut s = Speaker::new(names, self.holders, reads);
                out.extend(self.row(&mut s, one, targets));
            }
        }
        out
    }

    /// What each ask tells when it fails, of the values that it was asked with.
    pub fn failing(&self, names: &mut Names, reads: &mut Reads, lines: &[Line]) -> Vec<Option<Fails>> {
        let mut one = |params: &Params, t: &Term, ask: &Ask| {
            let mut s = Speaker::new(names, self.holders, reads);
            params.all.iter().zip(&ask.word.sorts).for_each(|(p, of)| s.t.enter(&p.name.text, of.clone()));
            let given = s.t.scope.iter().map(|x| x.1).collect();
            self.plain(&mut s, t, self.events, "event").map(|(event, with)| Fails { given, event, with })
        };
        let all = lines.iter().filter_map(|l| if let LineKind::Ask { params, fails, .. } = &l.kind { Some((params, fails)) } else { None });
        all.zip(self.asks).map(|((params, fails), ask)| fails.as_ref().and_then(|t| one(params, t, ask))).collect()
    }

    fn row(&self, s: &mut Speaker, left: &Left, targets: &[written::Target]) -> Option<Row> {
        let heard = match &left.answer {
            Some(a) => self.answer(s, &left.word, Some(a))?,
            None => self.heard(s, &left.word)?,
        };
        // What is wrong in each target is said, not only in the first.
        let targets: Vec<Option<Target>> = targets.iter().map(|t| self.target(s, &heard, t)).collect();
        Some(Row { span: left.word.span, on: heard.on, with: heard.with, targets: targets.into_iter().collect::<Option<_>>()? })
    }

    // What is heard.

    fn heard(&self, s: &mut Speaker, word: &Term) -> Option<Heard> {
        let said = self.said(s, word)?;
        if said.machine.is_none() && self.asks.iter().any(|a| a.word.name == said.name) {
            return self.answer(s, word, None);
        }
        let (on, keys) = match said.machine {
            None => (On::Event(self.word(s, &said, self.events, "event")?), &[][..]),
            Some((m, keys)) => (On::Says(m, self.act(s, m, &said, true)?), keys),
        };
        let sorts = match on {
            On::Event(e) => self.events[e].sorts.clone(),
            On::Says(m, a) => [&self.machines[m].keys[..], &self.machines[m].role.core.acts[a].sorts].concat(),
        };
        let given: Vec<&Term> = keys.iter().chain(said.values).collect();
        if given.len() != sorts.len() {
            s.t.names.fault(said.span, format!("this brings {} values, and here are {}", sorts.len(), given.len()), "a name for each, or `_`");
            return None;
        }
        self.taken_apart(s, on, given, &sorts)
    }
    fn taken_apart(&self, s: &mut Speaker, on: On, given: Vec<&Term>, sorts: &[Sort]) -> Option<Heard> {
        let mut seen = vec![];
        let with = given.into_iter().zip(sorts).map(|(p, of)| s.pattern(p, of, &mut seen).map(|p| p.0)).collect::<Option<_>>()?;
        Some(Heard { on, with })
    }

    /// `reads(h, _) = l`: what was asked, and its answer.
    fn answer(&self, s: &mut Speaker, word: &Term, answer: Option<&Term>) -> Option<Heard> {
        let said = self.said(s, word)?;
        let Some(ask) = self.asks.iter().find(|a| said.machine.is_none() && a.word.name == said.name) else {
            s.t.names.fault(word.span, "this is not asked of the outside, and has no answer", format!("its line: `ask {}(..): T`", said.name));
            return None;
        };
        let sorts = &self.answers[ask.answer - self.events.len()].sorts;
        let given: Vec<&Term> = said.values.iter().chain(answer).collect();
        if given.len() != sorts.len() || answer.is_some() == (sorts.len() == ask.word.sorts.len()) {
            let write = if sorts.len() == ask.word.sorts.len() { "it brings nothing but what was asked" } else { "`= x` after it, for what it answers" };
            s.t.names.fault(word.span, format!("`{}` is asked with {} values, and here are {}", said.name, ask.word.sorts.len(), said.values.len()), write);
            return None;
        }
        self.taken_apart(s, On::Event(ask.answer), given, sorts)
    }

    fn said<'t>(&self, s: &mut Speaker, t: &'t Term) -> Option<Said<'t>> {
        let (head, values) = if let TermKind::Call(f, v) = &t.kind { (&**f, &v[..]) } else { (t, &[][..]) };
        match &head.kind {
            TermKind::Name(n) => Some(Said { span: t.span, machine: None, name: n, values }),
            TermKind::Field(m, false, a) => {
                let (name, keys) = if let TermKind::Index(f, k) = &m.kind { (&**f, &k[..]) } else { (&**m, &[][..]) };
                let machine = if let TermKind::Name(n) = &name.kind { self.holders.called(n) } else { None };
                let Some(Holder::Machine(i)) = machine else { return self.no_word(s, t.span) };
                if keys.len() != self.machines[i].keys.len() {
                    s.t.names.fault(m.span, format!("this machine has {} keys, and here are {}", self.machines[i].keys.len(), keys.len()), "`m[k].word(..)`");
                    return None;
                }
                Some(Said { span: t.span, machine: Some((i, keys)), name: &a.text, values })
            }
            _ => self.no_word(s, t.span),
        }
    }
    fn no_word<T>(&self, s: &mut Speaker, span: Span) -> Option<T> {
        s.t.names.fault(span, "this is neither an event nor a word of a machine", "`event(x)` or `machine[k].word(x)`");
        None
    }

    fn word(&self, s: &mut Speaker, said: &Said, of: &[Word], what: &str) -> Option<Id> {
        let found = of.iter().position(|w| w.name == said.name);
        if found.is_none() {
            s.t.names.fault(said.span, format!("no {what} is called `{}`", said.name), format!("its line: `{what} {}(..)`", said.name));
        }
        found
    }

    /// The action of a machine with this name and so many values. `by_itself`: it is one that the machine says.
    fn act(&self, s: &mut Speaker, m: Id, said: &Said, by_itself: bool) -> Option<Id> {
        let (machine, core) = (&self.machines[m], &self.machines[m].role.core);
        let process = &core.procs[machine.role.process];
        let of: Vec<Id> = (0..core.acts.len()).filter(|a| core.acts[*a].name == said.name).collect();
        let Some(first) = of.first() else {
            s.t.names.fault(said.span, format!("`{}` has no word `{}`", machine.name, said.name), "one of the actions of its role");
            return None;
        };
        if process.says.iter().flatten().any(|n| n == said.name) != by_itself {
            let what = if by_itself { "hears this and never says it" } else { "says this and never hears it" };
            s.t.names.fault(said.span, format!("`{}` {what}", machine.name), "what a process says stands in its `faces.txt`");
            return None;
        }
        Some(*of.iter().find(|a| core.acts[**a].sorts.len() == said.values.len()).unwrap_or(first))
    }

    // What is done.

    fn target(&self, s: &mut Speaker, heard: &Heard, t: &written::Target) -> Option<Target> {
        let from = s.t.scope.len();
        let mods = s.mods(&t.mods);
        let does = if mods.is_some() { self.does(s, heard, t) } else { None };
        s.t.scope.truncate(from);
        Some(Target { span: t.span, mods: mods?, does: does? })
    }

    fn does(&self, s: &mut Speaker, heard: &Heard, t: &written::Target) -> Option<Does> {
        let by = if t.inward > 0 { Teller::Around(t.inward) } else { Teller::Itself };
        match &t.kind {
            TargetKind::Out(None) => self.out_as_heard(s, heard, t.span),
            TargetKind::Out(Some(w)) => self.out(s, w),
            TargetKind::Then(w) => self.plain(s, w, self.events, "event").map(|(i, v)| Does::Later(i, v, by)),
            TargetKind::Tell(w) => self.tell(s, w, by),
            TargetKind::Set(place, sign, v) => self.put(s, place, sign, v),
            TargetKind::Gone(place) => self.gone(s, place),
            TargetKind::New(place, v) => self.made(s, place, v.as_deref().unwrap_or(&[]), t.span),
        }
    }

    /// What goes out: said, or asked.
    fn out(&self, s: &mut Speaker, t: &Term) -> Option<Does> {
        let said = self.said(s, t)?;
        match self.asks.iter().position(|a| said.machine.is_none() && a.word.name == said.name) {
            Some(i) => self.asked(s, said, i),
            None => self.plain(s, t, self.outputs, "output").map(|(i, v)| Does::Out(i, v)),
        }
    }

    /// What is lent says so here too, where a reader sees what the act may change.
    fn asked(&self, s: &mut Speaker, said: Said, ask: Id) -> Option<Does> {
        let lends = |t: &Term| matches!(t.kind, TermKind::Prefix("mut", _));
        let lent = &self.asks[ask].lent;
        if let Some((t, l)) = said.values.iter().zip(lent).find(|(t, l)| lends(t) != **l) {
            let (what, write) = if *l { ("this is lent, and may be changed", "`mut` before it") } else { ("this is given, not lent", "no `mut`; or `mut` in the line of the ask") };
            s.t.names.fault(t.span, what, write);
            return None;
        }
        let values: Vec<Term> = said.values.iter().map(|t| if let TermKind::Prefix("mut", t) = &t.kind { (**t).clone() } else { t.clone() }).collect();
        Some(Does::Ask(ask, self.values(s, &Said { values: &values, ..said }, &self.asks[ask].word.sorts)?))
    }

    /// `out` alone says the word that was heard, by the same name.
    fn out_as_heard(&self, s: &mut Speaker, heard: &Heard, span: Span) -> Option<Does> {
        let name = match heard.on {
            On::Event(e) => &self.events.get(e).unwrap_or_else(|| &self.answers[e - self.events.len()]).name,
            On::Says(m, a) => &self.machines[m].role.core.acts[a].name,
        };
        let i = self.word(s, &Said { span, machine: None, name, values: &[] }, self.outputs, "output")?;
        let read = |p: &Pattern| if let Pattern::Var(i) = p { Some(s.t.names.core.read(*i, span)) } else { None };
        let values: Option<Vec<E>> = heard.with.iter().map(read).collect();
        match values {
            Some(v) if v.iter().map(|e| &e.sort).eq(&self.outputs[i].sorts) => Some(Does::Out(i, v)),
            _ => {
                s.t.names.fault(span, "`out` alone says all that was heard, and this output is given something else", format!("`out {name}(..)`"));
                None
            }
        }
    }

    /// A word of the wiring itself, with its values.
    fn plain(&self, s: &mut Speaker, t: &Term, of: &[Word], what: &str) -> Option<(Id, Vec<E>)> {
        let said = self.said(s, t)?;
        if said.machine.is_some() {
            s.t.names.fault(said.span, format!("this is a word of a machine, and here goes an {what}"), "an event whose row tells the machine");
            return None;
        }
        let i = self.word(s, &said, of, what)?;
        Some((i, self.values(s, &said, &of[i].sorts)?))
    }
    fn values(&self, s: &mut Speaker, said: &Said, sorts: &[Sort]) -> Option<Vec<E>> {
        if said.values.len() != sorts.len() {
            s.t.names.fault(said.span, format!("this takes {} values, and here are {}", sorts.len(), said.values.len()), "");
            return None;
        }
        s.terms(said.values, sorts)
    }

    fn tell(&self, s: &mut Speaker, t: &Term, by: Teller) -> Option<Does> {
        let said = self.said(s, t)?;
        let Some((m, keys)) = said.machine else { return self.plain(s, t, self.events, "event").map(|(i, v)| Does::Name(i, v, by)) };
        let a = self.act(s, m, &said, false)?;
        let keys = s.terms(keys, &self.machines[m].keys);
        let values = self.values(s, &said, &self.machines[m].role.core.acts[a].sorts);
        Some(Does::Tell(m, keys?, a, values?))
    }

    /// `t[k]`, or `t` where there is one row: the holder, and the keys.
    fn place(&self, s: &mut Speaker, t: &Term) -> Option<(Holder, Vec<E>)> {
        let (name, keys) = if let TermKind::Index(f, k) = &t.kind { (&**f, &k[..]) } else { (t, &[][..]) };
        let holder = if let TermKind::Name(n) = &name.kind { self.holders.called(n) } else { None };
        let Some(h) = holder else {
            s.t.names.fault(t.span, "nothing is kept here", "a table: `t[k] = ..`");
            return None;
        };
        let sorts = self.holders.keys(h);
        if keys.len() != sorts.len() {
            s.t.names.fault(t.span, format!("this has {} keys, and here are {}", sorts.len(), keys.len()), "");
            return None;
        }
        Some((h, s.terms(keys, sorts)?))
    }

    fn put(&self, s: &mut Speaker, place: &Term, sign: &str, v: &Term) -> Option<Does> {
        let (h, keys) = self.place(s, place)?;
        let Holder::Table(t) = h else {
            s.t.names.fault(place.span, "a machine changes by the words it hears", "`m[k] = new(..)`, `m[k] = none`, or a word to it");
            return None;
        };
        // `t[k] += v` is `t[k] = t[k] + {v}`.
        let whole = |op| {
            let one = Term { span: v.span, kind: TermKind::Set(vec![v.clone()]) };
            Term { span: place.span.to(v.span), kind: TermKind::Chain(Box::new(place.clone()), vec![(op, one)]) }
        };
        let v = match sign {
            "+=" => whole("+"),
            "-=" => whole("-"),
            _ => v.clone(),
        };
        Some(Does::Put { table: t, keys, value: s.term(&v, &self.holders.tables[t].value)?, thin: sign == "-=" })
    }

    fn gone(&self, s: &mut Speaker, place: &Term) -> Option<Does> {
        match self.place(s, place)? {
            (Holder::Table(t), keys) => Some(Does::Drop(t, keys)),
            (Holder::Machine(m), keys) if self.machines[m].made => Some(Does::End(m, keys)),
            _ => {
                s.t.names.fault(place.span, "this machine is there for every key at any time: no row makes it", "`m[k] = new` where it begins");
                None
            }
        }
    }

    fn made(&self, s: &mut Speaker, place: &Term, v: &[Term], span: Span) -> Option<Does> {
        let (h, keys) = self.place(s, place)?;
        let Holder::Machine(m) = h else {
            s.t.names.fault(place.span, "`new` makes a machine, and this is a table", "`t[k] = value`");
            return None;
        };
        let role = &self.machines[m].role;
        let sorts = s.t.names.core.sorts_of(&role.core.procs[role.process].params);
        let start = role.start.as_deref().unwrap_or(&[]);
        if v.len() > sorts.len() || start.len() < sorts.len() && v.len() < sorts.len() {
            s.t.names.fault(span, format!("the process has {} values, and here are {}", sorts.len(), v.len()), "its first values; the others are as its faces open it");
            return None;
        }
        let first = s.terms(v, &sorts)?;
        let rest = start.iter().skip(first.len()).cloned();
        Some(Does::New(m, keys, first.into_iter().chain(rest).collect()))
    }
}
