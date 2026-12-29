//! LOW: what is done, one thing after the other, the same for every target. Its terms are those of CORE; a printer turns
//! each into the one of its language. Three things are decided here, once: the order in which values are looked for, how a
//! value is taken apart, and that a step works out all it needs from the state before, and only then makes the state after.
mod equation;
mod look;
mod reads;
mod row;
mod step;
mod together;

pub use reads::reads;
pub use step::has_many;
pub use together::together;

use core_lang::elsewhere::Near;
use core_lang::tree::*;
use steps::Word;
use text::source::Span;
use wiring::tree::Does;

/// Who waits to be told something: one of those of before, or the one that is found now; a process, or a scope.
#[derive(Clone, Copy, Debug)]
pub enum Waits {
    Process(usize),
    Scope(usize),
    ThisProcess,
    ThisScope,
}

/// One who takes part in a joint step is found.
#[derive(Clone, Default, Debug)]
pub struct Meet {
    /// Values that nobody sees: worked out all the same, for one may be a fault.
    pub hidden: Vec<E>,
    /// What it remembers of the search, for the step that it makes: of a process alone, not of a scope.
    pub keeps: Option<(Id, usize, Vec<E>, Span)>,
    /// Whether it is only asked for what it knows by itself, and has still to be told the rest; or was asked so before.
    pub is_half: bool,
    pub was_half: bool,
    /// Those who still lack something, for the next stage.
    pub half: Vec<Waits>,
    /// The numbers that the next stage is given, for others to be beyond: one that is known, or `None`, of this one.
    pub marks: Vec<Option<usize>>,
    /// Whether it is no other than those who take part already.
    pub is_same: bool,
    /// Whether it can be found with several choices of values.
    pub many: bool,
    /// Where the search goes on: the stage, or whoever asked; with these.
    pub then: Option<usize>,
    pub home: bool,
    pub with: Vec<E>,
}

#[derive(Clone, Debug)]
pub enum Do {
    /// A name for a value.
    Let(Id, E),
    /// Several at once: every value is worked out before any name is given.
    Lets(Vec<Id>, Vec<E>),
    If(E, Vec<Do>, Vec<Do>),
    /// Each element of a set or a list, in order; of a map, each value that it has.
    Each(Id, E, Vec<Do>),
    /// `0, 1, ..` to before the number, or with it.
    Count(Id, E, bool, Vec<Do>),
    All(Id, Vec<Do>),
    /// Each of these keys; and if the term is true, those that are meant have no end.
    Near(Id, Vec<Near>, E, Vec<Do>),
    /// If the value was made by this constructor, its fields have these names.
    Open(E, Id, usize, Vec<Id>, Vec<Do>),
    /// If the list is not empty: its first, and the rest.
    First(E, Id, Id, Vec<Do>),
    /// If the number is in range of the variable's sort.
    Fits(Id, E, Vec<Do>),
    /// If the value given with a question is this one, or none was given.
    Asked(usize, E, Vec<Do>),
    /// Each choice of values for these that `Found` meets on the way, once and in order; then what follows, for each.
    Sorted(Vec<Id>, Vec<Do>, Vec<Do>),
    Found(Vec<Id>),
    /// Nothing says of which finite set this variable is.
    Endless(Id, Span),
    /// There is such a value: nobody asks which.
    Exists,
    /// An equation says that this is the value.
    Says(Span, E),
    /// The same, where no other equation can fit.
    Gives(E),
    /// The author wrote that this word is no harm here.
    NoHarm,
    /// The step with this number can be made: what is done with it is not done yet.
    Can(usize),
    Meets(Box<Meet>),
    Say(Word),
    /// For who reads the print: this is done by the step at this line of the text.
    Line(usize),
    /// The state after: every value is worked out from the state before.
    Next(usize, Vec<E>),
    End,
    /// What a row of a wiring does.
    Does(Does),
    /// One more element of the set, or of the list, that is made.
    Adds(E, bool),
    /// The row fits.
    Heard,
}

/// `inside` done where all of `doors` lead, one in the other. A door is a `Do` that has nothing inside yet.
fn nest(doors: Vec<Do>, inside: Vec<Do>) -> Vec<Do> {
    doors.into_iter().rev().fold(inside, |inside, mut door| {
        match &mut door {
            Do::If(_, v, _) | Do::Each(_, _, v) | Do::Count(_, _, _, v) | Do::All(_, v) | Do::Open(_, _, _, _, v) => *v = inside,
            Do::First(_, _, _, v) | Do::Near(_, _, _, v) | Do::Fits(_, _, v) | Do::Asked(_, _, v) => *v = inside,
            _ => return [vec![door], inside].concat(),
        }
        vec![door]
    })
}

/// The door that is open where `e` holds.
fn where_(e: E) -> Do {
    Do::If(e, vec![], vec![])
}

/// What is needed to write LOW: new variables, beside those of CORE.
pub struct Low<'c> {
    pub core: &'c Core,
    more: Vec<Sort>,
}

impl<'c> Low<'c> {
    pub fn new(core: &'c Core) -> Low<'c> {
        Low { core, more: vec![] }
    }
    pub fn sort(&self, i: Id) -> &Sort {
        self.core.vars.get(i).map_or_else(|| &self.more[i - self.core.vars.len()], |v| &v.1)
    }
    pub fn var(&self, i: Id, span: Span) -> E {
        expr(span, self.sort(i).clone(), Kind::Var(i))
    }
    fn fresh(&mut self, s: Sort) -> Id {
        self.more.push(s);
        self.core.vars.len() + self.more.len() - 1
    }
    /// Names for the values of a word, or of a call.
    pub fn came(&mut self, sorts: &[Sort]) -> Vec<Id> {
        sorts.iter().map(|s| self.fresh(s.clone())).collect()
    }
}
