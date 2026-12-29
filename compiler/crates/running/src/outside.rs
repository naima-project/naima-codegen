//! The outside: what comes in, and what it does when it is asked. Its answers are made up, the same for the same run.
use crate::queue::Joined;
use crate::Event;
use core_lang::tree::{Id, Sort};
use meaning::invent::{part, roll, value};
use meaning::value::*;
use text::source::Span;
use wiring::tree::{Ask, Wiring};

/// What the outside makes of an ask. Each ask has one end; a stop of the program is one too, and nothing follows it.
#[derive(Clone, Debug, PartialEq)]
pub enum Done {
    /// The value of the answer, where it has one.
    Answers(Option<Value>),
    Fails,
    /// It keeps the ask, and ends it at another time.
    Later,
}

/// An ask that the outside keeps, with the values that it was asked with.
pub type Open = (Id, Vec<Value>);

/// What comes from outside.
#[derive(Clone, Debug, PartialEq)]
pub enum Comes {
    Tells(Id, Vec<Value>),
    /// The end of an ask that it has kept. Without one like it, nothing happens.
    Ends(Open, Done),
}

/// The event that this end puts in the queue; none if the ask stays open.
pub(crate) fn end(j: &Joined, (ask, given): &Open, done: Done) -> Ran<Option<Event>> {
    let Ask { answer, fails, .. } = &j.wiring.asks[*ask];
    Ok(match (done, fails) {
        (Done::Answers(v), _) => {
            let of = &j.wiring.events[*answer].sorts[given.len()..];
            let brought: Vec<Value> = given.iter().cloned().chain(j.named(of, v.into_iter().collect())).collect();
            keeps_its_promise(j, *answer, &brought)?;
            Some(Event::Plain(*answer, brought))
        }
        (Done::Fails, Some(f)) => {
            let env = f.given.iter().zip(given).fold(Env::default(), |e, (i, v)| e.with(*i, v.clone()));
            Some(Event::Plain(f.event, f.with.iter().map(|e| j.run.eval(e, &env)).collect::<Ran<_>>()?))
        }
        (Done::Fails, None) | (Done::Later, _) => None,
    })
}

/// Whether the outside promised not to bring these values, for an event or an answer.
pub(crate) fn may_come(j: &Joined, event: Id, brought: &[Value]) -> Ran<bool> {
    let Some(p) = j.wiring.promises.get(&event) else { return Ok(true) };
    let env = p.given.iter().zip(brought).fold(Env::default(), |e, (i, v)| e.with(*i, v.clone()));
    Ok(j.run.eval(&p.holds, &env)? == Value::Bool(true))
}
/// Nothing is dropped in silence: where the promise does not hold, the run stops.
pub(crate) fn keeps_its_promise(j: &Joined, event: Id, brought: &[Value]) -> Ran<()> {
    if may_come(j, event, brought)? {
        return Ok(());
    }
    let span = j.wiring.promises.get(&event).map_or(Span::default(), |p| p.span);
    fault(span, format!("the outside broke its promise: `{}`", j.wiring.events[event].name))
}

/// How often values are made up before it is taken that none keeps the promise.
pub(crate) const TRIES: usize = 60;

/// What it does when it is asked for the n-th time: mostly it answers.
pub(crate) fn does(j: &Joined, ask: &Open, n: usize) -> Done {
    let mut seed = n as u64 * 7 + ask.0 as u64 + 1;
    if roll(&mut seed).is_multiple_of(4) { Done::Later } else { ends(j, ask, &mut seed).unwrap_or(Done::Later) }
}

/// How an ask that is open may end; `None` where no answer is found that keeps what it promises.
pub(crate) fn ends(j: &Joined, (ask, given): &Open, seed: &mut u64) -> Option<Done> {
    if j.wiring.asks[*ask].fails.is_some() && roll(seed).is_multiple_of(4) {
        return Some(Done::Fails);
    }
    let mut pool = j.world.met();
    given.iter().for_each(|v| part(v, &mut pool));
    let event = j.wiring.asks[*ask].answer;
    (0..TRIES).find_map(|_| {
        let v = answer(j.wiring, *ask).map(|s| value(&j.run, s, &pool, seed));
        let brought: Vec<Value> = given.iter().cloned().chain(v.clone()).collect();
        (may_come(j, event, &brought) != Ok(false)).then_some(Done::Answers(v))
    })
}
/// The sort of its answer: what the event has beside what was asked.
fn answer(w: &Wiring, ask: Id) -> Option<&Sort> {
    let a = &w.asks[ask];
    w.events[a.answer].sorts.get(a.word.sorts.len())
}
