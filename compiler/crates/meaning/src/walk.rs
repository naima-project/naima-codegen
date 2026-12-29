//! The whole transition system, state by state: what is compared with the one of the mCRL2 tools.
use crate::step::{Left, Steps, Which, Words};
use crate::value::{show, Ran, Stop, Value};
use core_lang::tree::{By, Core, Id};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;
use std::hash::Hash;
use std::rc::Rc;

#[derive(Default)]
pub struct Walk {
    /// From, the words, who makes it happen, to. State 0 is the first.
    pub steps: Vec<(usize, Rc<Words>, By, usize)>,
    pub states: usize,
    /// Each place where a run cannot go on, with the first state that gets there.
    pub stops: BTreeMap<Stop, usize>,
    /// States not left, for `most` was reached.
    pub cut: usize,
}

#[derive(PartialEq, Eq, Hash)]
enum Place {
    At(Left),
    /// After the last word of a process that ends: the tools write a word `Terminate` that leads there.
    Ended,
    Stopped,
}

/// Every state that can be reached; no more than `most` are left, when that is asked.
pub fn walk(core: &Core, most: Option<usize>) -> Option<Walk> {
    let steps = Steps::new(core, false);
    let mut w = Walker::default();
    w.reach(steps.start()?, 0);
    let mut at = 0;
    while at < w.places.all.len() {
        if most.is_some_and(|m| at >= m) {
            w.out.cut = w.places.all.len() - at;
            break;
        }
        w.leave(&steps, at);
        at += 1;
    }
    w.out.states = w.places.all.len();
    Some(w.out)
}

/// Things met so far, each kept once, with its number: the first that was met is 0.
pub struct Numbered<T> {
    pub all: Vec<Rc<T>>,
    known: HashMap<Rc<T>, usize>,
}

impl<T: Eq + Hash> Default for Numbered<T> {
    fn default() -> Self {
        Numbered { all: vec![], known: HashMap::new() }
    }
}

impl<T: Eq + Hash> Numbered<T> {
    /// The number of this one, and whether it is new.
    pub fn number(&mut self, one: T) -> (usize, bool) {
        if let Some(n) = self.known.get(&one) {
            return (*n, false);
        }
        let one = Rc::new(one);
        self.known.insert(one.clone(), self.all.len());
        self.all.push(one);
        (self.all.len() - 1, true)
    }
}

/// The places met so far, in the order in which they are left.
#[derive(Default)]
struct Walker {
    out: Walk,
    places: Numbered<Place>,
    /// A word is said by many steps, and kept once.
    words: Numbered<Words>,
}

impl Walker {
    /// The place that a step leads to from the state `from`.
    fn reach(&mut self, to: Ran<Left>, from: usize) -> usize {
        let place = to.map_or_else(
            |e| {
                self.out.stops.entry(*e).or_insert(from);
                Place::Stopped
            },
            Place::At,
        );
        self.places.number(place).0
    }

    fn step(&mut self, from: usize, words: Words, by: By, to: usize) {
        let k = self.words.number(words).0;
        self.out.steps.push((from, self.words.all[k].clone(), by, to));
    }

    fn leave(&mut self, steps: &Steps, at: usize) {
        match &*self.places.all[at].clone() {
            Place::At(Left::Done) => {
                let end = self.places.number(Place::Ended).0;
                self.step(at, vec![("Terminate".into(), vec![])], By::Said, end);
            }
            Place::At(l) => {
                for s in steps.steps(l, Which::All) {
                    let to = self.reach(s.to, at);
                    self.step(at, s.words, s.by, to);
                }
            }
            Place::Ended | Place::Stopped => {}
        }
    }
}

/// The variables of a state with their values.
pub fn remembered(core: &Core, v: &[(Id, Value)]) -> String {
    v.iter().map(|(i, v)| format!("{} = {}", core.vars[*i].0, show(core, v))).collect::<Vec<_>>().join(", ")
}

pub fn words(core: &Core, w: &Words) -> String {
    let one = |(n, v): &(String, Vec<_>)| if v.is_empty() { n.clone() } else { format!("{n}({})", v.iter().map(|v| show(core, v)).collect::<Vec<_>>().join(", ")) };
    if w.is_empty() { "tau".into() } else { w.iter().map(one).collect::<Vec<_>>().join("|") }
}

impl Walk {
    /// The format `.aut` of the mCRL2 tools.
    pub fn aut(&self, core: &Core) -> String {
        let mut o = format!("des (0,{},{})\n", self.steps.len(), self.states);
        for (a, w, _, b) in &self.steps {
            let _ = writeln!(o, "({a},\"{}\",{b})", words(core, w));
        }
        o
    }

    /// The words that lead to a state, by a shortest way.
    pub fn way(&self, core: &Core, to: usize) -> Vec<String> {
        let mut by: BTreeMap<usize, usize> = BTreeMap::new();
        for (k, s) in self.steps.iter().enumerate() {
            if s.3 != 0 {
                by.entry(s.3).or_insert(k); // states are numbered as they are met, breadth first
            }
        }
        let (mut at, mut out) = (to, vec![]);
        while let Some(k) = by.get(&at) {
            out.push(words(core, &self.steps[*k].1));
            at = self.steps[*k].0;
        }
        out.reverse();
        out
    }
}
