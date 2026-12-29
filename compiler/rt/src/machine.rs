//! A machine that runs: it hears a word, and says what it has to say until it has nothing more; and it can be asked.
use crate::{stop, Fault, Ran, Val, What};

/// What is generated for a machine of the model: an actor. It remembers its values, and changes those that a word changes.
/// On a fault it may be left half changed: who runs it lets it hear nothing more, or kept a copy.
pub trait Role: Clone + Ord + 'static {
    const NAME: &'static str;
    /// Places in the model, as (file, line, column): a `Fault` gives a row.
    const AT: &'static [(&'static str, u32, u32)];
    /// The words by name, in the order of `Word`; and which can be asked, with the values that must be given.
    const WORDS: &'static [&'static str];
    type Word: Val;
    /// What it remembers wherever it is, and is made with; and where it is between two steps.
    type Home;
    type Place;
    /// `None` when the model does not say what it begins with.
    fn begin() -> Ran<Option<Self>>;
    fn made(home: Self::Home) -> Self;
    fn place(&self) -> &Self::Place;
    /// What is written as always true in this state.
    fn facts(&self) -> Ran<()>;
    /// It hears a word. What it says at once goes to `out` (`None` is `tau`). Of several steps that fit, all do the same, or it stops.
    /// The word goes to the step that takes it, and comes back where none does.
    fn hears(&mut self, word: Self::Word, out: &mut Vec<Option<Self::Word>>) -> Ran<Did<Self::Word>>;
    /// The next thing that it says by itself: the first in the order of the text, and then of the values.
    fn speaks(&mut self, out: &mut Vec<Option<Self::Word>>) -> Ran<Did>;
    /// Every answer to a question, where `None` is what is asked.
    fn asks(&self, word: u32, given: &mut &str) -> Ran<Option<Vec<Self::Word>>>;
    /// Whether the author wrote that this word is no harm when nothing takes it.
    fn ignores(&self, word: &Self::Word) -> Ran<bool>;
    /// All that it remembers, as text.
    fn see(&self) -> String;
}

/// What became of a word, or of the turn to say one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Did<W = ()> {
    /// No step fits, and nothing has changed: the word that nobody took.
    Nothing(W),
    GoesOn,
    /// The process has ended.
    Ends,
}

impl Did {
    /// The same, of a word.
    pub fn or<W>(self, word: W) -> Did<W> {
        match self {
            Did::Nothing(()) => Did::Nothing(word),
            Did::GoesOn => Did::GoesOn,
            Did::Ends => Did::Ends,
        }
    }
}

/// Steps that can fit at the same time, as far as the compiler knows: the conditions of all are looked at before any is done.
pub struct Steps<R: Role> {
    found: Option<Ran<Done<R>>>,
}
/// The machine after a step, whether it goes on, and what it says.
type Done<R> = (R, Did, Vec<Option<<R as Role>::Word>>);

impl<R: Role> Steps<R> {
    #[allow(clippy::new_without_default)]
    pub fn new() -> Steps<R> {
        Steps { found: None }
    }

    /// A step that fits the word. It must do the same as those before.
    pub fn fits(&mut self, from: &R, does: impl FnOnce(&mut R, &mut Vec<Option<R::Word>>) -> Ran<Did>) {
        self.found = Some(match self.found.take() {
            Some(Err(f)) => Err(f),
            None => done(from, does),
            Some(Ok(before)) => done(from, does).and_then(|next| if next == before { Ok(before) } else { stop(What::TwoSteps, 0) }),
        });
    }
    /// Something that it can say: only the first is said.
    pub fn first(&mut self, from: &R, does: impl FnOnce(&mut R, &mut Vec<Option<R::Word>>) -> Ran<Did>) {
        if self.found.is_none() {
            self.found = Some(done(from, does));
        }
    }

    /// What was found is done.
    pub fn take(self, to: &mut R, out: &mut Vec<Option<R::Word>>) -> Ran<Did> {
        let Some(found) = self.found else { return Ok(Did::Nothing(())) };
        let (next, did, said) = found?;
        *to = next;
        out.extend(said);
        Ok(did)
    }
}

fn done<R: Role>(from: &R, does: impl FnOnce(&mut R, &mut Vec<Option<R::Word>>) -> Ran<Did>) -> Ran<Done<R>> {
    let (mut next, mut out) = (from.clone(), vec![]);
    let did = does(&mut next, &mut out)?;
    Ok((next, did, out))
}

pub struct Machine<R: Role> {
    /// `None` when it ended.
    pub now: Option<R>,
    /// Where it stopped, for a fault: it hears nothing more.
    pub stopped: Option<Fault>,
}

#[derive(Debug, PartialEq)]
pub enum Heard<W> {
    Said(Vec<W>),
    Ignored,
    Untaken,
}

impl<R: Role> Machine<R> {
    pub fn new(from: R) -> Ran<(Machine<R>, Vec<R::Word>)> {
        let (mut now, mut out) = (Some(from), vec![]);
        rest(&mut now, &mut out)?;
        Ok((Machine { now, stopped: None }, words(out)))
    }

    /// On a fault it stops where the last whole event left it, and the words of this one are not said.
    pub fn hear(&mut self, w: &R::Word) -> Ran<Heard<R::Word>> {
        if let Some(f) = self.stopped {
            return Err(f);
        }
        let mut now = self.now.clone();
        match hear(&mut now, w) {
            Ok(heard) => {
                self.now = now;
                Ok(heard)
            }
            Err(f) => {
                self.stopped = Some(f);
                Err(f)
            }
        }
    }
}

/// What was said, without the steps that say nothing.
pub(crate) fn words<W>(out: Vec<Option<W>>) -> Vec<W> {
    out.into_iter().flatten().collect()
}

/// `None` is a process that has ended.
pub(crate) fn hear<R: Role>(now: &mut Option<R>, w: &R::Word) -> Ran<Heard<R::Word>> {
    let mut out = vec![];
    let Some(w) = take(now, w.clone(), &mut out)? else {
        rest(now, &mut out)?;
        return Ok(Heard::Said(words(out)));
    };
    let is_no_harm = now.as_ref().map_or(Ok(false), |s| s.ignores(&w))?;
    Ok(if is_no_harm { Heard::Ignored } else { Heard::Untaken })
}

/// A step takes the word and is done, and what is said in the same step is in `out`; or the word is given back.
pub(crate) fn take<R: Role>(now: &mut Option<R>, w: R::Word, out: &mut Vec<Option<R::Word>>) -> Ran<Option<R::Word>> {
    let Some(s) = now else { return Ok(Some(w)) };
    s.facts()?;
    Ok(match s.hears(w, out)? {
        Did::Nothing(w) => Some(w),
        Did::GoesOn => None,
        Did::Ends => {
            *now = None;
            None
        }
    })
}

/// Says until nothing is left to say. It never rests when it comes back to where it was. To see that, one state is kept and
/// compared, a later one each time the steps are twice as many: a machine that comes back does so again and again, and one that
/// says a few things is never copied.
pub(crate) fn rest<R: Role>(now: &mut Option<R>, out: &mut Vec<Option<R::Word>>) -> Ran<()> {
    const FEW: u64 = 8;
    let (mut before, mut said) = (None, 0u64);
    while let Some(s) = now {
        if before.as_ref() == Some(s) {
            return stop(What::NeverRests, 0);
        }
        s.facts()?;
        if said >= FEW && said.is_power_of_two() {
            before = Some(s.clone());
        }
        match s.speaks(out)? {
            Did::Nothing(()) => return Ok(()),
            Did::GoesOn => said += 1,
            Did::Ends => *now = None,
        }
    }
    Ok(())
}
