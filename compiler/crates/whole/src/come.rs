//! What comes from outside, and how what is asked ends: all that can, of small sorts; or what one run of the interpreter had.
use crate::print::{call, Print, Scope};
use crate::sort::product;
use core_lang::tree::*;
use wiring::tree::Ask;

pub enum Come {
    /// Any of these events with any values that keep its promise; no more than so many, and only while fewer
    /// asks than so many are open, where it is said.
    All { events: Vec<Id>, most: Option<usize>, open: Option<usize> },
    /// Of one run: the events in their order; and the ends of asks, each with how many events had come before.
    Run { events: Vec<String>, ends: Vec<(usize, String, String)> },
}

impl Print<'_> {
    pub fn come(&mut self, c: &Come) {
        let mut may_come = "true".to_string();
        // Counted only where it is asked how many: else there would be no end of worlds.
        let counted = !matches!(c, Come::All { most: None, .. });
        let after = if counted { self.names.one_more.clone() } else { "w".into() };
        self.equations(&[("w".into(), "World".into())], &[("told_one(w)".into(), after)]);
        match c {
            Come::All { events, most, open } => {
                self.may_be_told(events, *most);
                may_come = open.map_or(may_come, |n| format!("#o < {n}"));
                self.w.asks.iter().for_each(|a| self.may_end(a));
            }
            Come::Run { events, ends } => self.as_it_was(events, ends),
        }
        self.equations(&[("o".into(), "List(Ask)".into())], &[("may_come(o)".into(), may_come)]);
        self.equations(&[("w".into(), "World".into())], &[("may_end(no_ask, w)".into(), "[]".into())]);
    }

    fn may_be_told(&mut self, events: &[Id], most: Option<usize>) {
        let w = self.w;
        let mut parts: Vec<String> = vec![];
        for e in events {
            let (event, promise) = (&w.events[*e], w.promises.get(e));
            let of: Vec<Vec<String>> = event.sorts.iter().map(|s| self.values(s, event.span)).collect();
            let all = format!("[{}]", product(&of).iter().map(|v| call(&event.name, v)).collect::<Vec<_>>().join(", "));
            parts.push(match promise {
                None => all,
                Some(p) => {
                    let s = Scope::new(&w.core).with(&p.given);
                    let holds = self.term(&s, &p.holds);
                    let name = self.taken.name("promised");
                    self.map(&name, &["Event".into(), "World".into()], "Bool");
                    let s = s.and("w", "World");
                    self.equations(&s.params, &[(format!("{name}({}, w)", call(&event.name, &s.of(&p.given))), holds)]);
                    self.each(&Scope::new(&w.core).and("w", "World"), ("Event", &all), "List(Event)", "[]", &mut |_, _, x, more| format!("(if({name}({x}, w), [{x}], []) ++ {more})"))
                }
            });
        }
        let all = if parts.is_empty() { "[]".into() } else { parts.join(" ++ ") };
        let is = most.map_or(all.clone(), |n| format!("if({}(w) < {n}, {all}, [])", self.names.came));
        self.equations(&[("w".into(), "World".into())], &[("outside(w)".into(), is)]);
    }

    /// The answers that keep the promise, and what is told when it fails.
    fn may_end(&mut self, a: &Ask) {
        let w = self.w;
        let sorts = &w.events[a.answer].sorts;
        let given: Vec<String> = (1..=a.word.sorts.len()).map(|k| format!("a''{k}")).collect();
        let answers: Vec<Vec<String>> = if sorts.len() > given.len() { self.values(&sorts[given.len()], a.word.span).into_iter().map(|v| vec![v]).collect() } else { vec![vec![]] };
        let mut ends: Vec<String> = vec![];
        for v in answers {
            let all = [&given[..], &v].concat();
            let event = call(&w.events[a.answer].name, &all);
            let Some(p) = w.promises.get(&a.answer) else {
                ends.push(format!("[{event}]"));
                continue;
            };
            let mut s = Scope::new(&w.core);
            s.names.extend(p.given.iter().copied().zip(all));
            ends.push(format!("if({}, [{event}], [])", self.term(&s, &p.holds)));
        }
        if let Some(f) = &a.fails {
            let mut s = Scope::new(&w.core);
            s.names.extend(f.given.iter().copied().zip(given.clone()));
            ends.push(format!("[{}]", call(&w.events[f.event].name, &self.terms(&s, &f.with))));
        }
        let vars: Vec<(String, String)> = given.iter().cloned().zip(self.sorts_of(&a.word.sorts)).chain([("w".into(), "World".into())]).collect();
        self.equations(&vars, &[(format!("may_end({}, w)", call(&a.word.name, &given)), if ends.is_empty() { "[]".into() } else { ends.join(" ++ ") })]);
    }

    fn as_it_was(&mut self, events: &[String], ends: &[(usize, String, String)]) {
        let came = self.names.came.clone();
        let told: Vec<String> = events.iter().enumerate().map(|(k, e)| format!("if({came}(w) == {k}, [{e}], [])")).chain(["[]".into()]).collect();
        self.equations(&[("w".into(), "World".into())], &[("outside(w)".into(), told.join(" ++ "))]);
        for a in &self.w.asks {
            let given: Vec<String> = (1..=a.word.sorts.len()).map(|k| format!("a''{k}")).collect();
            let vars: Vec<(String, String)> = given.iter().cloned().zip(self.sorts_of(&a.word.sorts)).chain([("w".into(), "World".into())]).collect();
            let this = call(&a.word.name, &given);
            let is_this = |x: &str| x == a.word.name || x.starts_with(&format!("{}(", a.word.name));
            let had = ends.iter().filter(|e| is_this(&e.1)).map(|(n, ask, e)| format!("if({came}(w) == {n} && {this} == {ask}, [{e}], [])")).chain(["[]".into()]);
            let is = had.collect::<Vec<_>>().join(" ++ ");
            self.equations(&vars, &[(format!("may_end({this}, w)"), is)]);
        }
    }
}
