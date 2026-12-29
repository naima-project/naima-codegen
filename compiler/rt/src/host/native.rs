//! The loop asleep on a channel while there is nothing to do, and woken by the inputs that any thread sends.
use std::sync::mpsc::{channel, Receiver, Sender};

use super::{Host, Step, Ticket, Turn};
use crate::steps::Steps;
use crate::Ran;

/// What travels: the input, its source, and the sender's mailbox, so that the loop has one as long as anybody has.
struct Letter<A> {
    source: Option<u64>,
    input: A,
    from: Mailbox<A>,
}

/// Where any thread puts inputs for the loop.
pub struct Mailbox<A>(Sender<Letter<A>>);

impl<A> Clone for Mailbox<A> {
    fn clone(&self) -> Self {
        Mailbox(self.0.clone())
    }
}

impl<A> Mailbox<A> {
    /// As `Host::offer`. The input comes back if nobody will ever read it.
    pub fn offer(&self, input: A) -> Result<(), A> {
        self.send(None, input)
    }

    /// As `Host::offer_from`.
    pub fn offer_from(&self, source: u64, input: A) -> Result<(), A> {
        self.send(Some(source), input)
    }

    fn send(&self, source: Option<u64>, input: A) -> Result<(), A> {
        self.0.send(Letter { source, input, from: self.clone() }).map_err(|lost| lost.0.input)
    }
}

/// The loop's end of the mailboxes.
pub struct Inbox<A> {
    letters: Receiver<Letter<A>>,
    /// The loop's own mailbox, for the effects; given up while it sleeps.
    own: Option<Mailbox<A>>,
}

pub fn mailbox<A>() -> (Mailbox<A>, Inbox<A>) {
    let (sender, letters) = channel();
    let mailbox = Mailbox(sender);
    (mailbox.clone(), Inbox { letters, own: Some(mailbox) })
}

/// Why the loop ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum End {
    Terminated,
    Deadlock,
    /// As `Turn::Unheard`.
    Unheard(Ticket),
    /// It waited and no mailbox was left to wake it.
    Closed,
}

/// How many inputs are taken from the channel between two turns, so that senders cannot hold back the program.
const AT_ONCE: usize = 64;

/// Run until the end, a fault, or nobody left to wake it. `effect` is called with each committed step, with a mailbox for who
/// answers later, and with a list for what it can answer itself: that is heard before all else, as `Host::answer`.
pub fn run<P: Steps>(host: &mut Host<P>, inbox: &mut Inbox<P::Action>, mut effect: impl FnMut(Step<'_, P::Action>, &Mailbox<P::Action>, &mut Vec<P::Action>)) -> Ran<End> {
    let Inbox { letters, own } = inbox;
    let deliver = |host: &mut Host<P>, own: &mut Option<Mailbox<P::Action>>, letter: Letter<P::Action>| {
        match letter.source {
            Some(source) => host.offer_from(source, letter.input),
            None => host.offer(letter.input),
        };
        *own = Some(letter.from);
    };
    let mut answers = vec![];
    loop {
        for letter in letters.try_iter().take(AT_ONCE) {
            deliver(host, own, letter);
        }
        match host.turn()? {
            Turn::Step(step) => {
                effect(step, own.as_ref().expect("given up only asleep"), &mut answers);
                for answer in answers.drain(..) {
                    host.answer(answer);
                }
            }
            Turn::Terminated => return Ok(End::Terminated),
            Turn::Deadlock => return Ok(End::Deadlock),
            Turn::Unheard(ticket) => return Ok(End::Unheard(ticket)),
            Turn::Waiting => {
                *own = None;
                match letters.recv() {
                    Ok(letter) => deliver(host, own, letter),
                    Err(_) => return Ok(End::Closed),
                }
            }
        }
    }
}
