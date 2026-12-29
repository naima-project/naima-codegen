//! What goes wrong for sure: states that a machine gets to, by its small world or by words made up, with the words that lead
//! there. What is not met here is not proved by that.
pub mod made_up;
pub mod small;

use core_lang::tree::*;
use meaning::step::{Left, Step, Steps, Which, Words};
use meaning::value::{Stop, Value};
use meaning::walk::{remembered, words as shown};
use std::collections::BTreeMap;
use text::source::Span;

/// What was met, by its place in the text; two places for two steps.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Met {
    /// Two steps took a word, and they do different things.
    Two(usize, usize),
    /// It stops here, and why.
    Stop(usize, String),
    /// These steps follow each other for ever.
    Round(Vec<usize>),
    /// Nobody takes this word, and no `%!` line ignores it.
    Lost(Id),
}

/// A state, and the words that lead there.
#[derive(Clone, Debug)]
pub struct Led {
    pub state: String,
    pub words: Vec<String>,
}

#[derive(Default)]
pub struct Seen {
    /// Each with the first way to it.
    pub met: BTreeMap<Met, Led>,
    /// States looked at, and whether there were more.
    pub states: usize,
    pub cut: bool,
}

/// Where the machine is while it is looked at, and how it got there.
struct Here<'a, 'm> {
    steps: &'a Steps<'m>,
    left: &'a Left,
    way: &'a dyn Fn() -> Vec<String>,
}

/// What it said, and where it is then, unless it stopped.
type After = (Vec<Words>, Option<Left>);

impl Here<'_, '_> {
    fn led(&self, by: Option<&Words>) -> Led {
        let core = self.steps.run.core;
        let mut words = (self.way)();
        words.extend(by.map(|w| shown(core, w)));
        Led { state: state(core, self.left), words }
    }
    /// The steps that take a word.
    fn takers(&self, w: &Words) -> Vec<Step> {
        let given: Vec<Option<Value>> = w[0].1.iter().cloned().map(Some).collect();
        self.steps.steps(self.left, Which::Word(&w[0].0, &given))
    }
}

fn state(core: &Core, l: &Left) -> String {
    match l {
        Left::Done => "ended".into(),
        Left::Do(_, v) => remembered(core, v),
        Left::Then(a, _) => state(core, a),
        _ => "?".into(),
    }
}

impl Seen {
    fn add(&mut self, m: Met, led: impl FnOnce() -> Led) {
        self.met.entry(m).or_insert_with(led);
    }
    fn stop(&mut self, s: &Stop, led: impl FnOnce() -> Led) {
        if !s.undecided {
            self.add(Met::Stop(s.at.0, s.what.clone()), led);
        }
    }

    /// What can be seen of one word in one state: a stop, or two steps that do different things.
    fn word(&mut self, here: &Here, w: &Words) {
        let mut takes: Vec<(Span, After)> = vec![];
        for s in here.takers(w) {
            match s.to {
                Err(e) => self.stop(&e, || here.led(Some(w))),
                Ok(to) if s.by == By::Heard && s.words == *w => takes.push((s.span, self.after(here, w, to))),
                Ok(_) => {}
            }
        }
        for (k, (b, after_b)) in takes.iter().enumerate() {
            for (a, after_a) in &takes[..k] {
                if after_a != after_b && after_a.1.is_some() && after_b.1.is_some() {
                    self.add(Met::Two(a.start, b.start), || here.led(Some(w)));
                }
            }
        }
    }

    /// What it says next, as long as it can say one thing alone.
    fn after(&mut self, here: &Here, w: &Words, mut l: Left) -> After {
        const MOST: usize = 64;
        let mut said = vec![];
        for _ in 0..MOST {
            let all = here.steps.steps(&l, Which::Said);
            if let Some(Err(e)) = all.iter().find(|s| s.is_stop()).map(|s| &s.to) {
                self.stop(e, || here.led(Some(w)));
                return (said, None);
            }
            let mut all: Vec<Step> = all.into_iter().filter(|s| s.by == By::Said).collect();
            if all.len() != 1 {
                break;
            }
            let s = all.remove(0);
            match s.to {
                Ok(to) => l = to,
                Err(e) => {
                    self.stop(&e, || here.led(Some(w)));
                    return (said, None);
                }
            }
            if !s.words.is_empty() {
                said.push(s.words);
            }
        }
        (said, Some(l))
    }

    /// Whether nobody takes a word in a state. While it has something to say the word waits.
    fn lost(&mut self, here: &Here, w: &Words) {
        let (name, values) = &w[0];
        if !here.takers(w).is_empty() || here.steps.steps(here.left, Which::Said).iter().any(|s| s.by == By::Said) {
            return;
        }
        if let Ok(false) = here.steps.ignores(here.left, name, values) {
            let act = here.steps.run.core.acts.iter().position(|a| a.name == *name && a.sorts.len() == values.len());
            self.add(Met::Lost(act.unwrap_or(0)), || here.led(Some(w)));
        }
    }
}
