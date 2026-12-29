//! One run of a wiring on events made up, or on events that are known: what followed each.
use crate::outside::{ends, may_come, Comes, Done, TRIES};
use crate::show::comes;
use crate::{Joined, Moment, Ran, State};
use core_lang::tree::Id;
use meaning::invent::{part, roll, value};
use meaning::value::Value;
use std::rc::Rc;
use wiring::tree::Wiring;

/// With so many asks open, the next thing that comes is the end of one: the kitchen of `queue/` says the same.
const MOST_OPEN: usize = 2;

/// What comes in, one after the other.
pub type Events = Vec<Comes>;

pub struct Story {
    /// What happens before anything comes in.
    pub begun: Ran<After>,
    pub events: Events,
    /// What followed each event, and how all is after it. A stop is the last.
    pub then: Vec<Ran<After>>,
    /// What the outside made of what it was asked: at the beginning, and after each event.
    pub done: Vec<Vec<Done>>,
}

/// What an event has done.
pub struct After {
    pub seen: Vec<Moment>,
    pub state: State,
    /// Each question, with values made up, and its answer.
    pub asked: Vec<(Id, Vec<Value>, Ran<Value>)>,
}

impl Story {
    /// So many events, unless something stops before; the same run for the same seed.
    pub fn made_up(w: &Rc<Wiring>, mut seed: u64, long: usize) -> Story {
        Story::told(w, long, |j, before| next(j, before, &mut seed))
    }
    /// The same, and then the outside breaks a promise, where there is one to break: all has to stop.
    pub fn made_up_and_broken(w: &Rc<Wiring>, mut seed: u64, long: usize) -> Story {
        let last = Rc::new(std::cell::Cell::new(false));
        let mut left = long;
        Story::told(w, long + 1, move |j, before| {
            if last.get() {
                return None;
            }
            left -= (left > 0) as usize;
            let more = if left > 0 { next(j, before, &mut seed) } else { None };
            more.or_else(|| {
                last.set(true);
                broken(j, before, &mut seed)
            })
        })
    }
    pub fn again(w: &Rc<Wiring>, events: &Events) -> Story {
        Story::told(w, events.len(), |_, before| events.get(before.len()).cloned())
    }

    fn told(w: &Rc<Wiring>, most: usize, mut next: impl FnMut(&Joined, &Events) -> Option<Comes>) -> Story {
        let j = Joined::new(w, true);
        let begun = j.as_ref().map_err(Clone::clone).and_then(|j| after(j, &vec![], j.begin()));
        let mut story = Story { begun, events: vec![], then: vec![], done: vec![] };
        let Ok(j) = &j else { return story };
        story.done.push(j.done.borrow().clone());
        if story.begun.is_err() {
            return story;
        }
        while story.events.len() < most && story.then.last().is_none_or(|r| r.is_ok()) {
            let Some(c) = next(j, &story.events) else { break };
            story.events.push(c.clone());
            let before = j.done.borrow().len();
            let then = after(j, &story.events, j.tell(c));
            story.done.push(j.done.borrow()[before..].to_vec());
            story.then.push(then);
        }
        story
    }
}

fn after(j: &Joined, before: &Events, seen: Ran<Vec<Moment>>) -> Ran<After> {
    let seen = seen?;
    let mut seed = before.len() as u64 + 1;
    let pool = met(j, before);
    let ask = |q: &Id| {
        let given: Vec<Value> = j.wiring.core.funs[*q].params.iter().map(|s| value(&j.run, s, &pool, &mut seed)).collect();
        let answer = j.ask(*q, given.clone());
        (*q, given, answer)
    };
    Ok(After { seen, state: j.world.now.borrow().clone(), asked: j.wiring.questions.iter().map(ask).collect() })
}

/// For people, or to be told again: an event after the other.
pub fn told(w: &Wiring, events: &Events) -> String {
    events.iter().map(|c| comes(w, c)).collect::<Vec<_>>().join(" . ")
}

fn next(j: &Joined, before: &Events, seed: &mut u64) -> Option<Comes> {
    let open = j.open.borrow();
    // What is asked is not left open for long.
    if open.len() >= MOST_OPEN || !open.is_empty() && roll(seed).is_multiple_of(4) {
        let ask = &open[roll(seed) as usize % open.len()];
        if let Some(done) = ends(j, ask, seed) {
            return Some(Comes::Ends(ask.clone(), done));
        }
    }
    let all = j.wiring.from_outside();
    if all.is_empty() {
        return None;
    }
    let pool = met(j, before);
    j.run.again();
    (0..TRIES).find_map(|_| {
        let e = all[roll(seed) as usize % all.len()];
        let brought: Vec<Value> = j.wiring.events[e].sorts.iter().map(|s| value(&j.run, s, &pool, seed)).collect();
        (may_come(j, e, &brought) != Ok(false)).then_some(Comes::Tells(e, brought))
    })
}

/// What the outside has promised not to tell, or not to answer.
fn broken(j: &Joined, before: &Events, seed: &mut u64) -> Option<Comes> {
    let pool = met(j, before);
    let bad = |e: Id, brought: &[Value]| may_come(j, e, brought) == Ok(false);
    let promised = j.wiring.promised_outside();
    j.run.again();
    (0..TRIES).find_map(|_| {
        let e = *promised.get(roll(seed) as usize % promised.len().max(1))?;
        let mut brought: Vec<Value> = j.wiring.events[e].sorts.iter().map(|s| value(&j.run, s, &pool, seed)).collect();
        let Some(ask) = j.wiring.answered(e) else { return bad(e, &brought).then_some(Comes::Tells(e, brought)) };
        let open = j.open.borrow().iter().find(|o| o.0 == ask)?.clone();
        let answer = (brought.len() > open.1.len()).then(|| brought.pop()).flatten();
        let all: Vec<Value> = open.1.iter().cloned().chain(answer.clone()).collect();
        bad(e, &all).then_some(Comes::Ends(open, Done::Answers(answer)))
    })
}

/// The values that the wiring has met, and their parts.
fn met(j: &Joined, before: &Events) -> Vec<Value> {
    let mut out = vec![];
    let values = |c: &Comes| match c {
        Comes::Tells(_, v) => v.clone(),
        Comes::Ends((_, v), done) => v.iter().chain(if let Done::Answers(v) = done { v.as_ref() } else { None }).cloned().collect(),
    };
    before.iter().rev().flat_map(values).for_each(|v| part(&v, &mut out));
    out.extend(j.world.met());
    out
}
