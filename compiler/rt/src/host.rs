//! The loop of a composed program: the inputs that wait, and one committed step at a time. No I/O, clock or thread; what sleeps
//! and wakes it is in `native` and in `Woken`.
use std::collections::{BTreeMap, VecDeque};

use crate::steps::{take, Cursor, Steps};
use crate::Ran;

#[cfg(not(target_arch = "wasm32"))]
pub mod native;

/// The name of an input that was offered. Later ones are greater.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Ticket(u64, Option<u64>);

/// A committed step. Effects begin here and not before.
#[derive(Debug)]
pub struct Step<'a, A> {
    pub label: &'a [A],
    pub origins: &'a [usize],
    /// The input that was heard: it waits no more.
    pub heard: Option<Ticket>,
}

/// What one turn came to.
#[derive(Debug)]
pub enum Turn<'a, A> {
    Step(Step<'a, A>),
    /// No step now; an input might be heard.
    Waiting,
    /// No step now, and the oldest answer cannot be heard: the program and its effects do not agree. It still waits.
    Unheard(Ticket),
    /// No step, not terminated, and no input can ever be heard now.
    Deadlock,
    Terminated,
}

/// Why `run` returned.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    /// The budget is used up: there may be more to do.
    Budget,
    Waiting,
    Unheard(Ticket),
    Deadlock,
    Terminated,
}

struct Waits<A> {
    source: Option<u64>,
    /// The stamp of the program when it was refused.
    refused: Option<u64>,
    input: A,
}

/// A program and the inputs that wait for it. The queue has no bound and no timeout: an input stays until it is heard or
/// withdrawn.
///
/// Each turn commits at most one step. There are two lanes, the inputs and the steps that need none. When both have something
/// enabled they take turns. The inputs are served in rounds: a round goes once, oldest first, through those that waited when it
/// began. Of one source only the oldest is offered to the program.
///
/// Fairness. Suppose an input is the oldest of its source from when it came, the program could hear it at every turn since, and
/// no turn faults. Let `n` inputs wait when it came, itself among them. Then it is heard within `2 n` turns, whatever the other
/// steps do and however many inputs come later: only those that waited when it came can be heard before it, each once, and
/// between two inputs there is at most one other step. An input that is refused holds back only its own source. Among the steps
/// that need no input the promise is that of `steps`. Which of several receivers hears an input is not promised.
///
/// An answer is an input too, of an effect that ended inside its own step. While one waits nothing else is offered to the program,
/// in the order in which they were given; the steps that need no input take turns with it. The turns until then are not counted
/// above.
pub struct Host<P: Steps> {
    program: P,
    answers: VecDeque<(u64, P::Action)>,
    /// By ticket, those that no other of their source waits before; and behind them, of each source, the others in order.
    first: BTreeMap<u64, Waits<P::Action>>,
    behind: BTreeMap<u64, VecDeque<(u64, P::Action)>>,
    waiting: usize,
    next_ticket: u64,
    /// The round of the inputs: it has passed `after`, and ends before `end`.
    after: u64,
    end: u64,
    prefer_input: bool,
    inner: Cursor,
    outer: Cursor,
    label: Vec<P::Action>,
    origins: Vec<usize>,
}

impl<P: Steps> Host<P> {
    pub fn new(program: P) -> Self {
        Host { program, answers: VecDeque::new(), first: BTreeMap::new(), behind: BTreeMap::new(), waiting: 0, next_ticket: 1, after: 0, end: 1, prefer_input: true, inner: Cursor::default(), outer: Cursor::default(), label: vec![], origins: vec![] }
    }

    pub fn program(&self) -> &P {
        &self.program
    }

    /// How many inputs wait, answers among them.
    pub fn waiting(&self) -> usize {
        self.waiting
    }

    /// An input that waits for no other.
    pub fn offer(&mut self, input: P::Action) -> Ticket {
        self.push(None, input)
    }

    /// An input to be heard after all earlier ones of this source.
    pub fn offer_from(&mut self, source: u64, input: P::Action) -> Ticket {
        self.push(Some(source), input)
    }

    /// The answer of an effect that is over already: to be heard before all that waits, after the answers given earlier.
    pub fn answer(&mut self, input: P::Action) -> Ticket {
        let ticket = self.next_ticket;
        self.next_ticket += 1;
        self.waiting += 1;
        self.answers.push_back((ticket, input));
        Ticket(ticket, None)
    }

    fn push(&mut self, source: Option<u64>, input: P::Action) -> Ticket {
        let ticket = self.next_ticket;
        self.next_ticket += 1;
        self.waiting += 1;
        // A source is in `behind` as long as one of it waits, even with nobody there.
        if let Some(others) = source.and_then(|s| self.behind.get_mut(&s)) {
            others.push_back((ticket, input));
        } else {
            source.map(|s| self.behind.insert(s, VecDeque::new()));
            self.first.insert(ticket, Waits { source, refused: None, input });
        }
        Ticket(ticket, source)
    }

    /// Give back an input that was not heard: it never will be. `None`: it waits no more.
    pub fn withdraw(&mut self, ticket: Ticket) -> Option<P::Action> {
        if let Some(at) = self.answers.iter().position(|w| w.0 == ticket.0) {
            self.waiting -= 1;
            return self.answers.remove(at).map(|w| w.1);
        }
        if self.first.contains_key(&ticket.0) {
            return self.remove(ticket.0).map(|w| w.input);
        }
        let others = self.behind.get_mut(&ticket.1?)?;
        let at = others.binary_search_by_key(&ticket.0, |w| w.0).ok()?;
        self.waiting -= 1;
        others.remove(at).map(|w| w.1)
    }

    /// One that nobody waits before goes, and the next of its source is in its place.
    fn remove(&mut self, ticket: u64) -> Option<Waits<P::Action>> {
        let gone = self.first.remove(&ticket)?;
        self.waiting -= 1;
        if let Some(s) = gone.source {
            match self.behind.get_mut(&s).and_then(VecDeque::pop_front) {
                Some((ticket, input)) => drop(self.first.insert(ticket, Waits { source: Some(s), refused: None, input })),
                None => drop(self.behind.remove(&s)),
            }
        }
        Some(gone)
    }

    /// At most one committed step. After an `Err` the program is as before and every input still waits.
    pub fn turn(&mut self) -> Ran<Turn<'_, P::Action>> {
        if self.program.terminated() {
            return Ok(Turn::Terminated);
        }
        for input_lane in [self.prefer_input, !self.prefer_input] {
            let heard = if input_lane {
                match self.hear()? {
                    None => continue,
                    some => some,
                }
            } else if take(&mut self.program, &mut self.inner, None, &mut self.label, &mut self.origins)? {
                None
            } else {
                continue;
            };
            self.prefer_input = !input_lane;
            return Ok(Turn::Step(Step { label: &self.label, origins: &self.origins, heard }));
        }
        if let Some((ticket, _)) = self.answers.front() {
            return Ok(Turn::Unheard(Ticket(*ticket, None)));
        }
        Ok(if self.program.listens() { Turn::Waiting } else { Turn::Deadlock })
    }

    /// The oldest answer; if there is none, the next input of the round that the program hears; when the round has no more, of a
    /// new one.
    fn hear(&mut self) -> Ran<Option<Ticket>> {
        if let Some((ticket, input)) = self.answers.front() {
            let ticket = Ticket(*ticket, None);
            if !take(&mut self.program, &mut self.outer, Some(input), &mut self.label, &mut self.origins)? {
                return Ok(None);
            }
            self.answers.pop_front();
            self.waiting -= 1;
            return Ok(Some(ticket));
        }
        for new_round in [false, true] {
            if new_round {
                (self.after, self.end) = (0, self.next_ticket);
            }
            for (&ticket, w) in self.first.range_mut(self.after + 1..self.end.max(self.after + 1)) {
                let stamp = self.program.stamp(&w.input);
                if w.refused == Some(stamp) {
                    continue;
                }
                if take(&mut self.program, &mut self.outer, Some(&w.input), &mut self.label, &mut self.origins)? {
                    self.after = ticket;
                    let source = w.source;
                    self.remove(ticket);
                    return Ok(Some(Ticket(ticket, source)));
                }
                w.refused = Some(stamp);
            }
        }
        Ok(None)
    }

    /// Up to `budget` turns, each step given to `observe`, so that the caller has control back.
    pub fn run(&mut self, budget: usize, mut observe: impl FnMut(Step<'_, P::Action>)) -> Ran<Stop> {
        for _ in 0..budget {
            match self.turn()? {
                Turn::Step(step) => observe(step),
                Turn::Waiting => return Ok(Stop::Waiting),
                Turn::Unheard(ticket) => return Ok(Stop::Unheard(ticket)),
                Turn::Deadlock => return Ok(Stop::Deadlock),
                Turn::Terminated => return Ok(Stop::Terminated),
            }
        }
        Ok(Stop::Budget)
    }
}

/// For a loop that lives in the scheduler of another, as in a page: whether to ask that scheduler for a call of `run`. At most
/// one call is asked for at a time, and none while the program waits.
#[derive(Default)]
pub struct Woken {
    asked: bool,
}

impl Woken {
    /// At the start, and after every offer. `true`: ask for a call.
    pub fn wake(&mut self) -> bool {
        !std::mem::replace(&mut self.asked, true)
    }

    /// At the end of the call, before anything else is offered. `true`: ask for another.
    pub fn ran(&mut self, ran: &Ran<Stop>) -> bool {
        self.asked = *ran == Ok(Stop::Budget);
        self.asked
    }
}
