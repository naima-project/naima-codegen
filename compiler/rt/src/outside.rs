//! What a wiring asks of the outside. Each ask has one end: its answer, what is told when it fails, or a stop of the program.
use crate::queue::Wiring;
use crate::{Fault, Ran};
use std::marker::PhantomData;

/// What is asked, with its values. Generated, one for each `ask` of a wiring.
pub trait Ask {
    type Event;
    type Answer;
    /// `(K V V..)`, for a trial.
    fn text(&self) -> String;
    fn answered(self, v: Self::Answer) -> Ran<Self::Event>;
}

/// An ask that has an `else`.
pub trait MayFail: Ask {
    fn failed(self) -> Ran<Self::Event>;
}

/// The end of an ask, made by the ask alone: given back at once, or told to `Running::ends` later.
#[must_use = "what was asked waits for its end"]
pub struct End<E>(pub(crate) Ran<E>);

/// That a run is over and hears nothing more: `Running::close` gives it, or the fault with which a run did not even begin. With it
/// an ask that the outside still keeps is let go.
pub struct Closed<W: Wiring>(PhantomData<fn() -> W>);

impl<W: Wiring> Closed<W> {
    pub(crate) fn new() -> Self {
        Closed(PhantomData)
    }
    /// `Running::begin` has given this fault: there is no run to close, and what it asked may have been kept.
    pub fn never_begun(_: Fault) -> Self {
        Closed::new()
    }
}

/// An ask that has not ended. It is what was asked, and it ends once: it cannot be copied. One that is dropped without an
/// end would be waited for without end, so the program stops there.
#[must_use = "each ask has one end: `answer`, or `fails` where it has an `else`"]
pub struct Open<A: Ask>(Option<A>);

impl<A: Ask> Open<A> {
    pub(crate) fn new(a: A) -> Self {
        Open(Some(a))
    }
    pub fn answer(self, v: A::Answer) -> End<A::Event> {
        self.end(|a| a.answered(v))
    }
    pub fn fails(self) -> End<A::Event>
    where
        A: MayFail,
    {
        self.end(A::failed)
    }

    /// Back from the outside with no end: only once the run is over, when nobody can hear one any more.
    pub fn let_go<W: Wiring<Event = A::Event>>(mut self, _: &Closed<W>) {
        self.0 = None;
    }

    fn end(mut self, how: impl FnOnce(A) -> Ran<A::Event>) -> End<A::Event> {
        match self.0.take() {
            Some(a) => End(how(a)),
            None => unreachable!("it is taken once, by what consumes it"),
        }
    }
}

impl<A: Ask> std::ops::Deref for Open<A> {
    type Target = A;
    fn deref(&self) -> &A {
        match &self.0 {
            Some(a) => a,
            None => unreachable!("it is taken once, by what consumes it"),
        }
    }
}

impl<A: Ask> Drop for Open<A> {
    fn drop(&mut self) {
        if let Some(a) = self.0.as_ref().filter(|_| !std::thread::panicking()) {
            panic!("an ask was dropped without an end: {} {}", std::any::type_name::<A>(), a.text());
        }
    }
}
