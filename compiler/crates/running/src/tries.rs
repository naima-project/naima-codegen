//! Many runs, and what in them should not be: a word that nothing takes, and a stop.
use crate::story::{After, Events, Story};
use crate::{Comes, Event, Moment, Why};
use core_lang::tree::Id;
use meaning::value::Stop;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use wiring::tree::{On, Wiring};

#[derive(Default)]
pub struct Tries {
    pub events: usize,
    pub moments: usize,
    /// Why nobody could tell what comes next, and in how many runs.
    pub undecided: BTreeMap<String, usize>,
    /// What should not be, in words, with events that lead to it: none of them can be left out.
    pub wrong: BTreeMap<String, Events>,
    /// What there are rows for, and no run came to.
    pub never: BTreeSet<On>,
    /// Events for which no row fits: maybe on purpose.
    pub passed: BTreeSet<String>,
}

impl Tries {
    /// `long`: how many events in each; `place`: where a stop is, in words.
    pub fn new(w: &Rc<Wiring>, runs: usize, long: usize, place: &dyn Fn(&Stop) -> String) -> Tries {
        let mut t = Tries { never: w.rows.iter().map(|r| r.on).collect(), ..Tries::default() };
        let mut unmet: BTreeSet<Id> = w.promised_outside().into_iter().collect();
        let mut asked = BTreeSet::new();
        for seed in 1..=runs as u64 {
            let s = Story::made_up(w, seed, long);
            came(&s, &mut unmet, &mut asked);
            t.add(w, s, place);
        }
        // An ask that no run came to is among those of `never`; the others had their chance.
        for e in unmet.iter().filter(|e| w.answered(**e).is_none_or(|a| asked.contains(&a))) {
            t.wrong.insert(format!("no run ever keeps the promise of `{}`: it never came", w.events[*e].name), vec![]);
        }
        t
    }

    fn add(&mut self, w: &Rc<Wiring>, s: Story, place: &dyn Fn(&Stop) -> String) {
        self.events += s.events.len();
        for After { seen, .. } in s.then.iter().flatten() {
            self.moments += seen.len();
            for on in seen.iter().filter_map(about) {
                self.never.remove(&on);
            }
            self.passed.extend(seen.iter().filter_map(|m| if let Moment::Passes(e) = m { Some(kind(w, e)) } else { None }));
        }
        if let Some(Err(e)) = s.then.last().or(Some(&s.begun)).filter(|r| r.as_ref().is_err_and(|e| e.undecided)) {
            *self.undecided.entry(stop(e, place)).or_default() += 1;
        }
        for (what, after) in wrong(w, &s, place) {
            self.wrong.entry(what).or_insert_with_key(|what| shorter(w, s.events[..after].to_vec(), what, place));
        }
    }
}

/// What came from outside as it was promised is `unmet` no more.
fn came(s: &Story, unmet: &mut BTreeSet<Id>, asked: &mut BTreeSet<Id>) {
    for (c, _) in s.events.iter().zip(&s.then).filter(|(_, r)| r.is_ok()) {
        if let Comes::Tells(e, _) = c {
            unmet.remove(e);
        }
    }
    for m in std::iter::once(&s.begun).chain(&s.then).flatten().flat_map(|a| &a.seen) {
        match m {
            Moment::Asks(a, _) => drop(asked.insert(*a)),
            Moment::Ends(_, _, Event::Plain(e, _)) => drop(unmet.remove(e)),
            _ => {}
        }
    }
}

/// What the rows that are run here are about.
fn about(m: &Moment) -> Option<On> {
    match m {
        Moment::Runs(Event::Plain(e, _)) => Some(On::Event(*e)),
        Moment::Says(Event::Word(who, a, _)) => Some(On::Says(who.0, *a)),
        _ => None,
    }
}

/// What is wrong in it, and after how many events.
fn wrong(w: &Wiring, s: &Story, place: &dyn Fn(&Stop) -> String) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    for (k, r) in std::iter::once(&s.begun).chain(&s.then).enumerate() {
        match r {
            Ok(After { seen, .. }) => seen.iter().filter_map(|m| lost(w, m)).for_each(|what| {
                out.entry(what).or_insert(k);
            }),
            Err(e) if e.undecided => {}
            Err(e) => {
                out.entry(stop(e, place)).or_insert(k);
            }
        }
    }
    out
}

fn stop(s: &Stop, place: &dyn Fn(&Stop) -> String) -> String {
    format!("stops at {}: {}", place(s), s.what)
}
fn lost(w: &Wiring, m: &Moment) -> Option<String> {
    match m {
        Moment::Loses(e, Why::Untaken) => Some(format!("nothing takes `{}`", kind(w, e))),
        Moment::Loses(e, Why::Gone) => Some(format!("nobody is there to hear `{}`", kind(w, e))),
        _ => None,
    }
}
/// An event without its values.
fn kind(w: &Wiring, e: &Event) -> String {
    match e {
        Event::Plain(i, _) => w.events[*i].name.clone(),
        Event::Word(m, a, _) => format!("{}.{}", w.machines[m.0].name, w.acts(m.0)[*a].name),
    }
}

/// Without each event that is not needed for this.
fn shorter(w: &Rc<Wiring>, mut events: Events, what: &str, place: &dyn Fn(&Stop) -> String) -> Events {
    let mut k = 0;
    while k < events.len() {
        let mut less = events.clone();
        less.remove(k);
        if wrong(w, &Story::again(w, &less), place).contains_key(what) {
            events = less;
        } else {
            k += 1;
        }
    }
    events
}
