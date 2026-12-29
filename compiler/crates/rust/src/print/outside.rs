//! What the wiring asks of the outside: the list of the functions to be written by hand, and the types that they are given.
use super::body::Body;
use super::name::Scope;
use super::wiring::Shell;
use super::row::OWN;
use super::wiring::DERIVE;
use super::{list_of, pad, Given, OneLine};
use ::wiring::tree::{Fails, Promise};
use core_lang::tree::*;

impl Shell<'_, '_> {
    pub fn outside(&self) -> String {
        [self.outside_as_functions(), self.what_is_asked(), self.outside_of_a_trial()].concat()
    }

    /// Each ask that is printed, by its number; and those that are one with it.
    fn asks(&self) -> impl Iterator<Item = (usize, Option<&OneLine>)> {
        let of = |k: usize| self.j.one_line.iter().find(|o| o.asks.iter().any(|a| a.0 == k));
        (0..self.w.asks.len()).map(move |k| (k, of(k))).filter(|(k, of)| of.is_none_or(|o| o.asks[0].0 == *k))
    }

    fn outside_as_functions(&self) -> String {
        let one = |(k, of): (usize, Option<&OneLine>)| {
            let n = &self.j.asks[k];
            format!("{}    fn {n}(&mut self, {}ask: rt::Open<{n}>) -> Option<rt::End<Event>>;\n", self.line_of(k, of, "    "), self.handed(k, of))
        };
        let all: String = self.asks().map(one).collect();
        let nothing = if all.is_empty() { "impl Outside for () {}\n" } else { "" };
        format!("/// What is written by hand: {} functions. Each is one call to the outside: it keeps nothing and decides nothing.\n/// `Some(ask.answer(v))` or `Some(ask.fails())` ends the ask at once; `None` where it keeps `ask`, to end it later.\npub trait Outside {{\n{all}}}\n{nothing}\n", self.asks().count())
    }
    fn line_of(&self, k: usize, of: Option<&OneLine>, before: &str) -> String {
        let more = of.map_or(String::new(), |o| format!("{before}/// The same line for {} that ask: `ask.by` says which.\n", o.asks.len()));
        format!("{before}/// `{}`\n{more}", self.w.asks[k].line)
    }

    /// What is opaque comes as the thing itself, before `ask`: lent for this call, or given.
    fn handed(&self, at: usize, of: Option<&OneLine>) -> String {
        let a = &self.w.asks[at];
        let one = |(k, s): (usize, &Sort)| {
            let Sort::Name(i) = s else { return None };
            let t = self.w.types.get(i).filter(|_| self.is_opaque(s))?;
            let of = if self.m.given == Given::Module { self.m.type_of(t) } else { "()".into() };
            Some(format!("{}: {}{of}, ", self.j.asked_with[at][k], if a.lent[k] { "&mut " } else { "" }))
        };
        a.word.sorts.iter().enumerate().skip(of.map_or(0, |o| o.asks[0].2)).filter_map(one).collect()
    }

    fn what_is_asked(&self) -> String {
        self.asks().map(|(k, of)| self.ask_type(k, of)).collect()
    }
    fn ask_type(&self, k: usize, of: Option<&OneLine>) -> String {
        let (name, a, keys) = (&self.j.asks[k], &self.w.asks[k], of.map_or(0, |o| o.asks[0].2));
        let typed = self.j.asked_with[k].iter().zip(&a.word.sorts).skip(keys).map(|(f, s)| format!("pub {f}: {}", self.m.sort(s)));
        let typed: Vec<String> = of.map(|o| format!("pub by: {}", o.by)).into_iter().chain(typed).collect();
        let answer = self.answer(k);
        // Where one line is of several, each has its own text and its own events.
        let each = |lent: bool, one: &dyn Fn(usize, &[String], usize) -> String| match of {
            None => one(k, &self.asked_from(k, 0), 2),
            Some(o) => {
                let arm = |(k, who, keys): &(usize, String, usize)| {
                    let names: Vec<String> = (1..=*keys).map(|k| format!("k{k}")).collect();
                    format!("            {}::{who}{} => {{\n{}            }}\n", o.by, list_of(&names), one(*k, &self.asked_from(*k, *keys), 4))
                };
                format!("        match {}self.by {{\n{}        }}\n", if lent { "&" } else { "" }, o.asks.iter().map(arm).collect::<String>())
            }
        };
        let text = |k: usize, from: &[String], deep: usize| {
            let values: String = from.iter().map(|f| format!(", rt::text({}{f})", if f.starts_with("self.") { "&" } else { "" })).collect();
            format!("{}format!(\"({k}{})\"{values})\n", pad(deep), " {}".repeat(from.len()))
        };
        let answered = |k: usize, from: &[String], deep: usize| {
            let brought: Vec<String> = from.iter().cloned().chain(answer.map(|_| "v".into())).collect();
            let promised = self.w.promises.get(&self.w.asks[k].answer).map_or(String::new(), |p| {
                let names: Vec<String> = (1..=brought.len()).map(|k| format!("w{k}")).collect();
                let given: String = names.iter().zip(&brought).map(|(n, f)| format!("{}let {n} = &{f};\n", pad(deep))).collect();
                given + &self.stops_unless(p, deep)
            });
            format!("{promised}{}Ok({})\n", pad(deep), self.told(self.w.asks[k].answer, &brought))
        };
        let failed = |k: usize, from: &[String], deep: usize| self.w.asks[k].fails.as_ref().map_or(String::new(), |f| self.failing(from, f, deep));
        let fails = if a.fails.is_none() { String::new() } else { format!("impl rt::MayFail for {name} {{\n    fn failed(self) -> rt::Ran<Event> {{\n{}    }}\n}}\n", each(false, &failed)) };
        format!(
            "{}{}pub struct {name} {{ {} }}\n\
            impl rt::Ask for {name} {{\n    type Event = Event;\n    type Answer = {sort};\n    \
            fn text(&self) -> String {{\n{}    }}\n    \
            fn answered(self, {}: {sort}) -> rt::Ran<Event> {{\n{}    }}\n}}\n{fails}\n",
            of.map_or(String::new(), |o| self.who_asks(o)),
            self.line_of(k, of, ""),
            typed.join(", "),
            each(true, &text),
            if answer.is_some() { "v" } else { "_" },
            each(false, &answered),
            sort = answer.map_or("()".into(), |s| self.m.sort(s)),
        )
    }
    /// The sort of what an ask brings, beside what it was asked with.
    fn answer(&self, k: usize) -> Option<&Sort> {
        let a = &self.w.asks[k];
        self.w.events[a.answer].sorts.get(a.word.sorts.len())
    }
    /// Where each value is that it was asked with: the first `keys` have names, `k1`, `k2`..
    fn asked_from(&self, k: usize, keys: usize) -> Vec<String> {
        (1..=keys).map(|k| format!("k{k}")).chain(self.j.asked_with[k][keys..].iter().map(|f| format!("self.{f}"))).collect()
    }
    fn who_asks(&self, o: &OneLine) -> String {
        let one = |(k, who, keys): &(usize, String, usize)| self.m.with_fields(who, &self.w.asks[*k].word.sorts[..*keys]);
        format!("/// Who asks, with its keys.\n{DERIVE}\npub enum {} {{ {} }}\n\n", o.by, o.asks.iter().map(one).collect::<Vec<_>>().join(", "))
    }
    /// What is promised of an event by who tells it: the outside, or a wiring around this one.
    pub fn promised(&self) -> String {
        let one = |(e, p): (&Id, &Promise)| {
            let names: Vec<String> = (1..=p.given.len()).map(|k| format!("w{k}")).collect();
            format!("            {} => {{\n{}            }}\n", self.j.event(*e, &list_of(&names)), self.stops_unless(p, 4))
        };
        format!("        match e {{\n{}            _ => {{}}\n        }}\n        Ok(())\n", self.w.promises.iter().map(one).collect::<String>())
    }
    /// The values are lent as `w1`, `w2`..
    fn stops_unless(&self, p: &Promise, deep: usize) -> String {
        let mut b = Body::new(self.m, Scope::without(OWN));
        p.given.iter().enumerate().for_each(|(k, i)| drop(b.scope.enter(*i, format!("w{}", k + 1), true)));
        let holds = b.own(&p.holds);
        format!("{}if !({holds}) {{ return rt::stop(rt::What::Promise, {}); }}\n", pad(deep), self.m.at(p.span))
    }
    fn failing(&self, from: &[String], f: &Fails, deep: usize) -> String {
        let names: Vec<&str> = ["self"].into_iter().chain(from.iter().filter(|f| !f.starts_with("self.")).map(|f| &**f)).collect();
        let mut b = Body::new(self.m, Scope::without(&names));
        let given: String = from.iter().zip(&f.given).map(|(from, i)| format!("{}let {} = {from};\n", pad(deep), b.name(*i, false))).collect();
        let with: Vec<String> = f.with.iter().map(|e| b.own(e)).collect();
        format!("{given}{}Ok({})\n", pad(deep), self.told(f.event, &with))
    }
    fn told(&self, event: Id, with: &[String]) -> String {
        self.j.event(event, &list_of(with))
    }

    /// Only where the module is a program for a trial.
    fn outside_of_a_trial(&self) -> String {
        if self.m.given == Given::Module {
            return String::new();
        }
        let one = |(k, of): (usize, Option<&OneLine>)| format!("    fn {n}(&mut self, {}ask: rt::Open<{n}>) -> Option<rt::End<Event>> {{\n        self.{}(ask)\n    }}\n", self.handed(k, of), if self.w.asks[k].fails.is_some() { "may_fail" } else { "asked" }, n = self.j.asks[k]);
        format!("impl Outside for rt::serve::Script<Event> {{\n{}}}\n\n", self.asks().map(one).collect::<String>())
    }
}
