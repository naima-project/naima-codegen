//! The order in which things happen in a wiring, written once. The rules are those of `queue/queue.mcrl2`, with the same
//! numbers; what the rows do is generated.
use crate::outside::{Ask, Closed, End, Open};
use crate::{Fault, Lost, Ran, Takes, Val};
use std::collections::{BTreeSet, VecDeque};

/// What is generated for a wiring: its tables and machines, as a value.
pub trait Wiring: Sized {
    /// What is named by a row or comes from outside; and a word of a machine, heard or said, with the keys of the machine.
    type Event: Val;
    /// A machine, with its keys. Their order is the one in which they speak.
    type Who: Val;
    type Out: Val;
    /// What does the things that are asked: one function for each.
    type Outside: ?Sized;
    /// Places in the wiring and in the roles, as (file, line, column): a `Fault` gives a row.
    const AT: &'static [(&'static str, u32, u32)];
    /// Before anything comes in; and the machines that may have something to say.
    fn begin() -> Ran<(Self, Vec<Self::Who>)>;
    /// Whose word this is.
    fn listener(e: &Self::Event) -> Option<Self::Who>;
    /// Whether this machine says what it has to say before it hears more.
    fn prompt(who: &Self::Who) -> bool;
    /// What is promised of an event by who tells it from outside: checked before its rows.
    fn promised(&self, e: &Self::Event) -> Ran<()>;
    /// What comes in may bring things that the wiring has only a name for: here they get it. And those that nobody names go.
    fn comes(&mut self, _: &mut Self::Event) -> Ran<()> {
        Ok(())
    }
    fn forgets(&mut self) {}
    /// The wirings inside that this is something of and whose coming to rest is heard, the innermost first, each by the event that says so.
    fn to_rest(_: &Self::Event) -> Vec<Self::Event> {
        vec![]
    }
    fn hear(&mut self, e: Self::Event) -> Ran<Takes<Self::Event>>;
    fn speak(&mut self, who: &Self::Who) -> Ran<Vec<Self::Event>>;
    /// 2. The rows about this, one after the other. It is given back when none fits.
    fn rows(&mut self, about: Self::Event, then: &mut Then<Self>) -> Ran<Option<Self::Event>>;
    /// For a trial: all that is kept, and the answer to a question.
    fn see(&self) -> String;
    fn ask(&self, question: u32, given: &mut &str) -> Option<Ran<String>>;
}

/// One thing that happens. The names are those of the actions in `queue/queue.mcrl2`.
pub enum Moment<'e, W: Wiring> {
    /// Put at the end of the queue.
    Names(&'e W::Event),
    /// Put behind all that is not at rest.
    PutsOff(&'e W::Event),
    /// Leaves the front of the queue.
    Runs(&'e W::Event),
    Resumes(&'e W::Event),
    Out(W::Out),
    /// The outside is asked, as text, and does it at once.
    Asks(&'e dyn Fn() -> String),
    /// What was asked has ended: its answer, or what is told when it fails, is put in the queue.
    Ends(&'e W::Event),
    /// Its turn has come. One in the middle of a sequence does not wait for it.
    Speaks(&'e W::Who),
    Says(&'e W::Event),
    /// It changes nothing.
    Loses(&'e W::Event, Lost),
    /// No row for it fits these values.
    Passes(&'e W::Event),
}

/// A wiring that runs.
pub struct Running<W: Wiring> {
    world: W,
    /// Where it stopped, for a fault: nothing goes on from a half changed state.
    stopped: Option<Fault>,
}

/// What waits for its rows. `bound`: it comes from outside the wiring that has it, so what it promises is looked at.
struct Told<E> {
    event: E,
    bound: bool,
}

/// With the wirings inside that have not come to rest while it waits.
type PutOff<E> = (Told<E>, Vec<E>);

/// What has still to happen.
pub struct Then<'s, W: Wiring> {
    queue: VecDeque<Told<W::Event>>,
    /// The ends of what was asked, in the order asked: heard when nobody has anything to say.
    ended: VecDeque<W::Event>,
    put_off: VecDeque<PutOff<W::Event>>,
    /// The wirings inside in which something has happened since they came to rest, each by the event that will say so.
    stirred: Vec<W::Event>,
    /// Who has heard something, and has not spoken since.
    due: BTreeSet<W::Who>,
    outside: &'s mut W::Outside,
    see: &'s mut dyn FnMut(Moment<W>),
}

impl<W: Wiring> Running<W> {
    /// `see` is told everything that happens, in order: what goes out, and what was lost.
    pub fn begin(outside: &mut W::Outside, see: &mut dyn FnMut(Moment<W>)) -> Ran<Running<W>> {
        let (mut world, due) = W::begin()?;
        until_rest(&mut world, Then { due: due.into_iter().collect(), ..Then::new(outside, see) })?;
        Ok(Running { world, stopped: None })
    }

    /// Something comes in, and all that follows from it happens.
    pub fn tell(&mut self, mut e: W::Event, outside: &mut W::Outside, see: &mut dyn FnMut(Moment<W>)) -> Ran<()> {
        let came = self.world.comes(&mut e);
        self.goes_on(came, Then { queue: [Told { event: e, bound: true }].into(), ..Then::new(outside, see) })
    }
    /// An ask that the outside has kept has come to its end.
    pub fn ends(&mut self, end: End<W::Event>, outside: &mut W::Outside, see: &mut dyn FnMut(Moment<W>)) -> Ran<()> {
        let mut then = Then::new(outside, see);
        let came = end.0.map(|e| then.ended.push_back(e));
        self.goes_on(came, then)
    }
    /// `came`: a fault in what comes in stops it too.
    fn goes_on(&mut self, came: Ran<()>, then: Then<W>) -> Ran<()> {
        if let Some(f) = self.stopped {
            return Err(f);
        }
        let done = came.and_then(|()| until_rest(&mut self.world, then));
        self.stopped = done.err();
        done
    }

    /// The program closes, also after a fault: nothing comes in any more, and what is still asked is let go with what this gives.
    pub fn close(self) -> Closed<W> {
        Closed::new()
    }

    /// The tables and the machines, to be asked.
    pub fn world(&self) -> &W {
        &self.world
    }
}

fn until_rest<W: Wiring>(world: &mut W, mut then: Then<W>) -> Ran<()> {
    loop {
        if let Some(e) = then.queue.pop_front() {
            front(world, e, &mut then)?;
        } else if let Some(who) = then.due.pop_first() {
            has_its_turn(world, &who, &mut then)?; // 3
        } else if let Some(mut e) = then.ended.pop_front() {
            world.comes(&mut e)?;
            (then.see)(Moment::Ends(&e)); // 4
            then.queue.push_back(Told { event: e, bound: false });
        } else if let Some(e) = then.at_rest() {
            then.names(e, false); // 4b
        } else if let Some((e, _)) = then.put_off.pop_front() {
            (then.see)(Moment::Resumes(&e.event)); // 5
            then.queue.push_back(e);
        } else {
            world.forgets();
            return Ok(());
        }
    }
}

/// 1. What is at the front leaves the queue: its row is run, or its machine hears it.
fn front<W: Wiring>(world: &mut W, Told { event: e, bound }: Told<W::Event>, then: &mut Then<W>) -> Ran<()> {
    if bound {
        world.promised(&e)?;
    }
    let listener = W::listener(&e);
    if let Some(who) = listener.as_ref().filter(|who| W::prompt(who) && then.due.remove(who)) {
        has_its_turn(world, who, then)?; // 5
    }
    (then.see)(Moment::Runs(&e));
    then.stirs(&e);
    let Some(who) = listener else { return rows(world, e, then) };
    match world.hear(e)? {
        Takes::Loses(why, e) => (then.see)(Moment::Loses(&e, why)),
        Takes::Later => drop(then.due.insert(who)),
        Takes::Now(said) => {
            then.due.remove(&who);
            say(world, said, then)?;
        }
    }
    Ok(())
}

fn has_its_turn<W: Wiring>(world: &mut W, who: &W::Who, then: &mut Then<W>) -> Ran<()> {
    (then.see)(Moment::Speaks(who));
    let said = world.speak(who)?;
    say(world, said, then)
}

/// 3. The rows of the words that a machine has said, one after the other.
fn say<W: Wiring>(world: &mut W, said: Vec<W::Event>, then: &mut Then<W>) -> Ran<()> {
    for e in said {
        (then.see)(Moment::Says(&e));
        then.stirs(&e);
        rows(world, e, then)?;
    }
    Ok(())
}

fn rows<W: Wiring>(world: &mut W, about: W::Event, then: &mut Then<W>) -> Ran<()> {
    if let Some(about) = world.rows(about, then)? {
        (then.see)(Moment::Passes(&about));
    }
    Ok(())
}

/// What a row does beside what it changes in the tables.
impl<'s, W: Wiring> Then<'s, W> {
    fn new(outside: &'s mut W::Outside, see: &'s mut dyn FnMut(Moment<W>)) -> Self {
        Then { queue: VecDeque::new(), ended: VecDeque::new(), put_off: VecDeque::new(), stirred: vec![], due: BTreeSet::new(), outside, see }
    }

    /// `bound`: by what the event promises.
    pub fn names(&mut self, e: W::Event, bound: bool) {
        (self.see)(Moment::Names(&e));
        self.queue.push_back(Told { event: e, bound });
    }
    pub fn puts_off(&mut self, e: W::Event, bound: bool) {
        let held = if bound { vec![] } else { W::to_rest(&e) };
        self.waits(e, bound, held);
    }
    /// By a row around the wiring of the event, which is itself in wirings inside: the outermost `held` have not come to rest while it waits.
    pub fn puts_off_within(&mut self, e: W::Event, held: usize) {
        let mut all = W::to_rest(&e);
        let within = all.split_off(all.len().saturating_sub(held));
        self.waits(e, true, within);
    }
    fn waits(&mut self, e: W::Event, bound: bool, held: Vec<W::Event>) {
        (self.see)(Moment::PutsOff(&e));
        self.put_off.push_back((Told { event: e, bound }, held));
    }
    /// Something happens in the wirings that this is of.
    fn stirs(&mut self, e: &W::Event) {
        for s in W::to_rest(e) {
            if !self.stirred.contains(&s) {
                self.stirred.push(s);
            }
        }
    }
    /// 4b. The first of those stirred that has nothing put off, and none inside it that is still to come to rest.
    fn at_rest(&mut self) -> Option<W::Event> {
        let held = |s: &W::Event| self.put_off.iter().any(|(_, held)| held.contains(s)) || self.stirred.iter().any(|o| W::to_rest(o).contains(s));
        let at = self.stirred.iter().position(|s| !held(s))?;
        Some(self.stirred.remove(at))
    }
    pub fn out(&mut self, o: W::Out) {
        (self.see)(Moment::Out(o));
    }
    /// 4. The outside does it now, and gives back its end, or keeps the ask to end it later.
    pub fn asks<A: Ask<Event = W::Event>>(&mut self, a: A, does: impl FnOnce(&mut W::Outside, Open<A>) -> Option<End<W::Event>>) -> Ran<()> {
        (self.see)(Moment::Asks(&|| a.text()));
        if let Some(end) = does(self.outside, Open::new(a)) {
            self.ended.push_back(end.0?);
        }
        Ok(())
    }
    /// It may have something to say as it begins.
    pub fn begins(&mut self, who: W::Who) {
        self.due.insert(who);
    }
    pub fn ends(&mut self, who: &W::Who) {
        self.due.remove(who);
    }
}
