//! The queue. Each rule is that of `queue/queue.mcrl2` with the same number.
use crate::outside::{end, keeps_its_promise, Comes, Done, Open};
use crate::things::Things;
use crate::world::{OfNone, World};
use crate::{Event, Moment, Who, Why};
use core_lang::tree::*;
use meaning::run::Run;
use meaning::step::{Left, Steps, Words};
use meaning::value::*;
use std::cell::RefCell;
use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;
use text::source::Span;
use wiring::tree::Wiring;

pub use meaning::value::Ran;

/// How much may happen after one word from outside before nobody waits for the end any more.
const MOST: usize = 20_000;

pub struct Joined<'w> {
    pub wiring: &'w Wiring,
    pub world: Rc<World>,
    /// Where the terms of the rows are worked out.
    pub run: Run<'w>,
    /// The steps of each machine.
    pub(crate) steps: Vec<Steps<'w>>,
    /// What the outside has kept to end it later, in the order asked.
    pub open: RefCell<Vec<Open>>,
    /// What it made of each ask so far.
    pub done: RefCell<Vec<Done>>,
    pub(crate) things: Things,
}

/// What waits for its rows. `bound`: it comes from outside the wiring that has it, so what it promises is looked at.
pub(crate) struct Told {
    pub event: Event,
    pub bound: bool,
}

/// What has still to happen, and what has happened.
#[derive(Default)]
pub(crate) struct Todo {
    pub queue: VecDeque<Told>,
    /// The ends of what was asked, in the order asked: heard when nobody has anything to say.
    pub ended: VecDeque<(Open, Event)>,
    /// Each with the wirings inside that have not come to rest while it waits.
    pub put_off: VecDeque<(Told, Vec<Event>)>,
    /// The wirings inside in which something has happened since they came to rest, each by the event that will say so.
    pub stirred: Vec<Event>,
    /// Who has heard something, and has not spoken since.
    pub due: BTreeSet<Who>,
    pub seen: Vec<Moment>,
}

impl<'w> Joined<'w> {
    /// `invented`: a map that nobody defines is made up. No machine has spoken yet.
    pub fn new(wiring: &'w Rc<Wiring>, invented: bool) -> Ran<Joined<'w>> {
        let role = |m: &'w wiring::tree::Machine| {
            let mut s = Steps::of(&m.role.core, Some(m.role.process), invented);
            s.run.outside = Some(Rc::new(OfNone(wiring.clone())));
            s
        };
        let steps: Vec<Steps> = wiring.machines.iter().map(role).collect();
        let opened = wiring.machines.iter().zip(&steps).map(|(m, s)| if m.made { Ok(None) } else { opened(m, s).map(Some) }).collect::<Ran<_>>()?;
        let world = Rc::new(World::new(wiring.clone(), opened));
        let mut run = Run::new(&wiring.core, invented);
        run.outside = Some(world.clone());
        Ok(Joined { wiring, world, run, steps, open: RefCell::default(), done: RefCell::default(), things: Things::default() })
    }

    /// The machines that are alone of their name say what they have to say at the beginning.
    pub fn begin(&self) -> Ran<Vec<Moment>> {
        let alone = self.wiring.machines.iter().enumerate().filter(|(_, m)| m.keys.is_empty() && !m.made);
        self.until_rest(Todo { due: alone.map(|(i, _)| (i, vec![])).collect(), ..Todo::default() })
    }
    /// Something comes in, and all that follows from it happens. After a fault nothing more may come in.
    pub fn tell(&self, c: Comes) -> Ran<Vec<Moment>> {
        let mut todo = Todo::default();
        match c {
            Comes::Tells(e, v) => {
                let event = Event::Plain(e, self.named(&self.wiring.events[e].sorts, v));
                todo.queue.push_back(Told { event, bound: true });
            }
            Comes::Ends(ask, done) => {
                let at = self.open.borrow().iter().position(|a| *a == ask);
                let (Some(at), Some(e)) = (at, end(self, &ask, done)?) else { return Ok(vec![]) };
                self.open.borrow_mut().remove(at);
                todo.ended.push_back((ask, e));
            }
        }
        self.until_rest(todo)
    }

    /// The answer to a question, or the value of any map of the wiring. It changes nothing.
    pub fn ask(&self, map: Id, given: Vec<Value>) -> Ran<Value> {
        self.run.again();
        self.run.call(map, given, Span::default())
    }

    fn until_rest(&self, mut todo: Todo) -> Ran<Vec<Moment>> {
        self.run.again();
        self.steps.iter().for_each(|s| s.run.again());
        self.all(&mut todo)?;
        Ok(todo.seen)
    }

    fn all(&self, todo: &mut Todo) -> Ran<()> {
        loop {
            if todo.seen.len() > MOST {
                return undecided(Span::default(), format!("more than {MOST} things happened and nothing rests"));
            }
            if let Some(e) = todo.queue.pop_front() {
                self.front(e, todo)?;
            } else if let Some(who) = todo.due.pop_first() {
                self.has_its_turn(who, todo)?; // 3
            } else if let Some(((ask, given), e)) = todo.ended.pop_front() {
                todo.seen.push(Moment::Ends(ask, given, e.clone())); // 4
                todo.queue.push_back(Told { event: e, bound: false });
            } else if let Some(e) = self.at_rest(todo) {
                todo.names(e, false); // 4b
            } else if let Some((e, _)) = todo.put_off.pop_front() {
                todo.seen.push(Moment::Resumes(e.event.clone())); // 5
                todo.queue.push_back(e);
            } else {
                return Ok(());
            }
        }
    }

    /// Something happens in the wirings that this is of.
    fn stirs(&self, e: &Event, todo: &mut Todo) {
        let new: Vec<Event> = self.to_rest(e).into_iter().filter(|s| !todo.stirred.contains(s)).collect();
        todo.stirred.extend(new);
    }
    fn to_rest(&self, e: &Event) -> Vec<Event> {
        let (name, values) = match e {
            Event::Plain(e, v) => (&self.wiring.events[*e].name, v),
            Event::Word((m, keys), ..) => (&self.wiring.machines[*m].name, keys),
        };
        self.of_these(self.wiring.to_rest(name), values)
    }
    pub(crate) fn of_these(&self, all: Vec<Id>, values: &[Value]) -> Vec<Event> {
        all.into_iter().map(|s| Event::Plain(s, values[..self.wiring.events[s].sorts.len()].to_vec())).collect()
    }
    /// 4b. The first of those stirred that has nothing put off, and none inside it that is still to come to rest.
    fn at_rest(&self, todo: &mut Todo) -> Option<Event> {
        let held = |s: &Event| todo.put_off.iter().any(|(_, held)| held.contains(s)) || todo.stirred.iter().any(|o| self.to_rest(o).contains(s));
        let at = todo.stirred.iter().position(|s| !held(s))?;
        Some(todo.stirred.remove(at))
    }

    /// 1. What is at the front leaves the queue: its row is run, or its machine hears it.
    fn front(&self, Told { event: e, bound }: Told, todo: &mut Todo) -> Ran<()> {
        if let (Event::Plain(e, v), true) = (&e, bound) {
            keeps_its_promise(self, *e, v)?;
        }
        if let Event::Word(who, ..) = &e {
            // 5. A machine of a wiring with `prompt` speaks before it hears more.
            if self.wiring.machines[who.0].prompt && todo.due.remove(who) {
                self.has_its_turn(who.clone(), todo)?;
            }
        }
        todo.seen.push(Moment::Runs(e.clone()));
        self.stirs(&e, todo);
        match e {
            Event::Plain(..) => self.rows(e, todo),
            Event::Word(who, a, v) => self.hears(who, a, v, todo),
        }
    }

    fn hears(&self, who: Who, a: Id, v: Vec<Value>, todo: &mut Todo) -> Ran<()> {
        let Some(now) = self.world.machine(&who) else {
            todo.seen.push(Moment::Loses(Event::Word(who, a, v), Why::Gone));
            return Ok(());
        };
        let (steps, word) = (&self.steps[who.0], &self.wiring.acts(who.0)[a].name);
        let Some(next) = steps.taken(&now, word, &v)? else {
            let why = if steps.ignores(&now, word, &v)? { Why::Ignored } else { Why::Untaken };
            todo.seen.push(Moment::Loses(Event::Word(who, a, v), why));
            return Ok(());
        };
        let (next, owes) = steps.decided(next)?;
        self.world.becomes(&who, next);
        todo.due.insert(who.clone());
        if owes {
            todo.due.remove(&who);
            self.speaks(who, todo)?;
        }
        Ok(())
    }

    fn has_its_turn(&self, who: Who, todo: &mut Todo) -> Ran<()> {
        todo.seen.push(Moment::Speaks(who.clone()));
        self.speaks(who, todo)
    }

    /// 3. It says all that it has to say; then the rows of its words are run, one after the other.
    fn speaks(&self, who: Who, todo: &mut Todo) -> Ran<()> {
        let Some(now) = self.world.machine(&who) else { return Ok(()) };
        let (next, said) = self.steps[who.0].rest(now)?;
        self.world.becomes(&who, self.steps[who.0].decided(next)?.0);
        for (a, v) in said.into_iter().map(|w| self.act(who.0, w)) {
            let word = Event::Word(who.clone(), a, v);
            todo.seen.push(Moment::Says(word.clone()));
            self.stirs(&word, todo);
            self.rows(word, todo)?;
        }
        Ok(())
    }
    /// A word of a machine, by the number of its action.
    fn act(&self, machine: Id, mut w: Words) -> (Id, Vec<Value>) {
        let (name, v) = w.remove(0);
        (self.wiring.acts(machine).iter().position(|a| a.name == name && a.sorts.len() == v.len()).unwrap_or(0), v)
    }
}

/// How a machine begins that nobody makes. One of several begins in silence: nobody would know when it says its first word.
fn opened(m: &wiring::tree::Machine, steps: &Steps) -> Ran<Left> {
    let l = steps.decided(steps.start().unwrap_or_else(|| fault(m.span, format!("nobody says how `{}` begins", m.name)))?)?.0;
    if !m.keys.is_empty() && steps.first_said(&l)?.is_some() {
        return fault(m.span, format!("`{}` has something to say as it is opened, and there is one for every key: no row says when it begins", m.name));
    }
    Ok(l)
}
