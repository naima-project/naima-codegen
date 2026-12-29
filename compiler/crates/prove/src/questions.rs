//! Every question about a machine, one after the other.
use crate::logic::term::*;
use crate::needs::Check;
use crate::prover::{Found, Prover, Said};
use core_lang::tree::*;
use std::collections::BTreeSet;
use steps::{values, Item, Then};
use text::source::Span;

/// What is known of a machine when all was asked.
pub struct Answers {
    pub found: Vec<Found>,
    /// Of each place and each word that the machine hears, whether it is taken.
    pub takes: Vec<(Id, Said)>,
    /// Two things that can both be said in one state: the first in the text is said.
    pub choices: Vec<(Span, Span)>,
    pub facts: Vec<Fact>,
}

/// A `%! fact`, and whether it is seen to hold at the beginning and after every step.
pub struct Fact {
    pub name: String,
    pub span: Span,
    pub is: bool,
}

/// An answer with no case to show.
fn plain(is: bool) -> Said {
    if is { Ok(()) } else { Err(vec![]) }
}

impl Prover<'_, '_> {
    pub fn answers(&mut self) -> Answers {
        Answers { found: self.found(), takes: self.takes(), choices: self.choices(), facts: self.facts() }
    }

    fn found(&mut self) -> Vec<Found> {
        let mut out = vec![];
        for (n, told) in std::mem::take(&mut self.n.own) {
            out.push(Found { check: n.check, span: n.span, by: n.by, what: n.what, told: self.say(told) });
        }
        for s in 0..self.table.steps.len() {
            self.stops(s, &mut out);
        }
        out.extend(self.pairs(true));
        for (f, span, is) in self.n.descent() {
            let what = format!("`{}` may call itself without end: nothing is seen to get smaller here", self.table.core.funs[f].name);
            out.push(Found { check: Check::Descent, span, by: vec![], what, told: plain(is) });
        }
        for (s, is) in self.rests() {
            let what = "the machine may say this by itself without end".into();
            out.push(Found { check: Check::Rest, span: self.table.steps[s].span, by: vec![], what, told: plain(is) });
        }
        out
    }

    /// Whether the program may stop in this step.
    fn stops(&mut self, s: usize, out: &mut Vec<Found>) {
        for n in self.go(s).needs {
            let told = self.follows(self.table.steps[s].at, &n.when, n.goal);
            out.push(Found { check: n.check, span: n.span, by: n.by, what: n.what, told: self.say(told) });
        }
    }

    // Two steps for one word.

    /// `again`: also one step with several values.
    pub fn pairs(&mut self, again: bool) -> Vec<Found> {
        let (table, mut out) = (self.table, vec![]);
        for p in &table.places {
            let heard: Vec<usize> = p.steps.clone().filter(|s| table.steps[*s].by == By::Heard).collect();
            for (k, i) in heard.iter().enumerate() {
                for j in &heard[k..] {
                    let finds = table.steps[*i].path.iter().any(|i| matches!(i, Item::Choose { vars, .. } if !vars.is_empty()));
                    let same_word = table.steps[*i].word.as_ref().map(|w| w.0) == table.steps[*j].word.as_ref().map(|w| w.0);
                    if same_word && (i != j || again && finds) {
                        out.extend(self.pair(*i, *j));
                    }
                }
            }
        }
        out
    }
    /// Whether two steps, or one with other values found, are open for the same word and do different things.
    fn pair(&mut self, i: usize, j: usize) -> Option<Found> {
        let (a, b) = (&self.table.steps[i], &self.table.steps[j]);
        let name = &self.table.core.acts[a.word.as_ref()?.0].name;
        let (l, r) = (self.take(i, ""), self.take(j, "'"));
        let mut when = [l.way.when, r.way.when].concat();
        when.push(self.equal_values(values(&a.word), &l.env, values(&b.word), &r.env));
        let goal = self.same(&a.then, &l.env, &b.then, &r.env);
        let told = self.follows(a.at, &when, goal);
        let (check, what) = if i == j {
            (Check::Again, format!("one step for `{name}` may find several values and do different things with them"))
        } else {
            (Check::Pair, format!("two steps for `{name}` may both be open"))
        };
        Some(Found { check, span: b.span, by: vec![a.span], what, told: self.say(told) })
    }
    /// Whether both leave the same: the same words said, and the same state.
    fn same(&mut self, a: &Then, x: &Env, b: &Then, y: &Env) -> Term {
        match (a, b) {
            (Then::If(c, a1, a2), b) => {
                let c = self.n.t.of(c, x);
                let (l, r) = (self.same(a1, x, b, y), self.same(a2, x, b, y));
                self.n.t.choose(c, l, r, Sort::Bool)
            }
            (a, Then::If(..)) => self.same(b, y, a, x),
            (Then::Say(_, v, a), Then::Say(_, w, b)) => {
                if v.as_ref().map(|v| v.0) != w.as_ref().map(|w| w.0) {
                    return NO;
                }
                let word = self.equal_values(values(v), x, values(w), y);
                if word == NO {
                    return NO;
                }
                let rest = self.same(a, x, b, y);
                self.n.t.and(vec![word, rest])
            }
            (Then::Go(p, v), Then::Go(q, w)) if p == q => self.equal_values(v, x, w, y),
            (Then::End, Then::End) => YES,
            _ => NO,
        }
    }
    fn equal_values(&mut self, v: &[E], x: &Env, w: &[E], y: &Env) -> Term {
        let mut all = vec![];
        for (a, b) in v.iter().zip(w) {
            let (a, b) = (self.n.t.of(a, x), self.n.t.of(b, y));
            all.push(self.n.t.equal(a, b));
        }
        self.n.t.and(all)
    }

    fn choices(&mut self) -> Vec<(Span, Span)> {
        let table = self.table;
        let mut out: Vec<(Span, Span)> = vec![];
        for p in &table.places {
            let said: Vec<usize> = p.steps.clone().filter(|s| table.steps[*s].by == By::Said).collect();
            for (k, a) in said.iter().enumerate() {
                for b in &said[k + 1..] {
                    let (l, r) = (self.take(*a, ""), self.take(*b, "'"));
                    let pair = (table.steps[*a].span, table.steps[*b].span);
                    let is_new = !out.iter().any(|o| (o.0.start, o.1.start) == (pair.0.start, pair.1.start));
                    if is_new && self.follows(table.steps[*a].at, &[l.way.when, r.way.when].concat(), NO).is_err() {
                        out.push(pair);
                    }
                }
            }
        }
        out
    }

    // What the author says that always holds.

    fn facts(&mut self) -> Vec<Fact> {
        let table = self.table;
        let mut out = vec![];
        for i in table.places.iter().filter_map(|p| p.of).collect::<BTreeSet<_>>() {
            for t in &table.core.procs[i].told {
                if let ToldKind::Fact(name, e) = &t.kind {
                    out.push(Fact { name: name.clone(), span: t.span, is: self.always(i, e) });
                }
            }
        }
        out
    }
    /// Whether this holds each time that the whole of the process `i` is left.
    fn always(&mut self, i: Id, e: &E) -> bool {
        let table = self.table;
        let mut is = true;
        if table.places[0].of == Some(i) {
            if let Some(env) = self.first() {
                let goal = self.n.t.of(e, &env);
                is = self.begins_with(goal);
            }
        }
        for s in (0..table.steps.len()).filter(|s| table.steps[*s].by != By::Asked) {
            for end in self.go(s).ends {
                let Some((_, env)) = end.to.filter(|x| table.places[x.0].of == Some(i)) else { continue };
                let goal = self.n.t.of(e, &env);
                is = is && self.follows(table.steps[s].at, &end.when, goal).is_ok();
            }
        }
        is
    }
}
