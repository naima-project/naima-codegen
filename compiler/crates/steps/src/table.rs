//! The table of one machine.
use crate::plan::Find;
use core_lang::tree::*;
use core_lang::walk::{alike, free};
use std::rc::Rc;
use text::source::{Message, Span};

pub struct Table<'c> {
    pub core: &'c Core,
    pub places: Vec<Place>,
    pub steps: Vec<Step>,
    /// What the first place begins with; `None` when nobody says.
    pub start: Option<Vec<E>>,
    /// The process this is.
    pub proc: Id,
    pub messages: Vec<Message>,
}

/// Where a process can be between two steps: what is left to do, and the variables that it still reads.
#[derive(Debug)]
pub struct Place {
    pub name: String,
    pub vars: Vec<Id>,
    /// The definition whose whole body this is: its facts hold here.
    pub of: Option<Id>,
    pub steps: std::ops::Range<usize>,
    pub(crate) left: Vec<Rc<Proc>>,
}

/// What a machine says or hears: the action and its values; `None` is `tau`.
pub type Word = Option<(Id, Vec<E>)>;

#[derive(Debug)]
pub struct Step {
    pub span: Span,
    pub at: usize,
    pub by: By,
    pub path: Vec<Item>,
    pub word: Word,
    /// Of a question: the values that must come with it, for nothing here says of which finite set they are.
    pub needs: Vec<usize>,
    pub then: Then,
    /// What the path binds and what comes after reads, in the order of the text.
    pub keeps: Vec<Id>,
}

/// What has to be so before the word, from the outside in.
#[derive(Clone, Debug)]
pub enum Item {
    /// Values for these variables with which all of `that` holds; `finds` says how they are found.
    Choose { vars: Vec<Id>, that: Vec<E>, finds: Vec<Find>, span: Span },
    When(E, bool),
    /// A process entered with no word: its parameters, all at the same time.
    Let(Vec<Id>, Vec<E>),
}

impl Item {
    /// The variables that get a value here.
    pub fn binds(&self) -> &[Id] {
        match self {
            Item::Choose { vars, .. } | Item::Let(vars, _) => vars,
            Item::When(..) => &[],
        }
    }
}

/// What comes after the word, all of it at once.
#[derive(Debug)]
pub enum Then {
    Say(Span, Word, Box<Then>),
    If(E, Box<Then>, Box<Then>),
    /// To this place, whose variables get these values, all read before any is written.
    Go(usize, Vec<E>),
    End,
}

/// The values that come with a word.
pub fn values(w: &Word) -> &[E] {
    w.as_ref().map_or(&[], |w| &w.1)
}

impl Then {
    fn ends(&self) -> bool {
        match self {
            Then::Say(_, _, t) => t.ends(),
            Then::If(_, a, b) => a.ends() || b.ends(),
            Then::Go(..) => false,
            Then::End => true,
        }
    }
    pub fn reads(&self) -> Vec<Id> {
        match self {
            Then::Say(_, w, t) => [values(w).iter().flat_map(free).collect(), t.reads()].concat(),
            Then::If(c, a, b) => [free(c), a.reads(), b.reads()].concat(),
            Then::Go(_, v) => v.iter().flat_map(free).collect(),
            Then::End => vec![],
        }
    }
}

/// This process, and those that it is nothing but a call of, one after the other; each with what it is given, but for the first.
fn calls_on(core: &Core, i: Id) -> impl Iterator<Item = (Id, Option<Vec<E>>)> + '_ {
    let next = move |(i, given): &(Id, Option<Vec<E>>)| {
        let ProcKind::Call(j, v) = &core.procs[*i].body.kind else { return None };
        // What one hands on as it has it is what that one was given.
        let one = |e: &E| match (&e.kind, given) {
            (Kind::Var(x), Some(given)) => core.procs[*i].params.iter().position(|p| p == x).map_or_else(|| e.clone(), |k| given[k].clone()),
            _ => e.clone(),
        };
        Some((*j, Some(v.iter().map(one).collect())))
    };
    std::iter::successors(Some((i, None)), next).take(core.procs.len())
}

impl Place {
    fn span(&self) -> Span {
        self.left.first().map_or(Span::default(), |p| p.span)
    }
}

impl Table<'_> {
    /// By which variable this place has what the parameter `i` of a process is called: that parameter, or the one of the same
    /// name and sort of the process that is here.
    pub fn carries(&self, place: usize, i: Id) -> Option<Id> {
        let alike = alike(self.core, i);
        let mut here = self.places[place].vars.iter().copied().filter(|j| alike.contains(j));
        here.next().filter(|_| here.next().is_none())
    }
    /// Whether a machine at this place is in the situation `proc`: what is left to it is the whole of that process, or of one that is nothing
    /// but a call of it, as `Begin = Off(none)`. In the middle of a sequence it is in none.
    pub fn is_in(&self, place: usize, proc: Id) -> bool {
        self.places[place].of.is_some_and(|i| calls_on(self.core, i).any(|(j, _)| Rc::ptr_eq(&self.core.procs[j].body, &self.core.procs[proc].body)))
    }
    /// What the parameter `param` of `proc` is at this place: a variable of the place, or a term without any. `None` where the place does not
    /// keep it, for nothing there reads it.
    pub fn has_in(&self, place: usize, proc: Id, param: Id) -> Option<E> {
        let p = &self.places[place];
        let (at, given) = calls_on(self.core, p.of?).find(|(j, _)| Rc::ptr_eq(&self.core.procs[*j].body, &self.core.procs[proc].body))?;
        let k = self.core.procs[at].params.iter().position(|i| self.core.vars[*i] == self.core.vars[param])?;
        let e = given.map_or_else(|| self.core.read(self.core.procs[at].params[k], p.span()), |v| v[k].clone());
        let is_kept = if let Kind::Var(i) = &e.kind { p.vars.contains(i) } else { free(&e).is_empty() };
        is_kept.then_some(e)
    }
    /// Whether a machine can be seen at this place: not in the middle of a sequence where it always has something to say, for it
    /// says that before anything else happens.
    pub fn rests_at(&self, place: usize) -> bool {
        let p = &self.places[place];
        let always = |s: &Step| s.by == By::Said && s.path.iter().all(|i| matches!(i, Item::Let(..)));
        p.of.is_some() || !self.steps[p.steps.clone()].iter().any(always)
    }
    /// Whether the process can come to its end by itself.
    pub fn ends(&self) -> bool {
        self.steps.iter().any(|s| s.then.ends())
    }
}
