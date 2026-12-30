//! From what must be said together to who is asked first: a joint action as a chain of stages, each of which finds one
//! participant, with what those before it have told.
//!
//! A stage says which word it looks for and what is known by then; who can say it are its alternatives. Two ways that lead
//! to the same question share the stage that asks it, so the text grows with the offers and not with their products.
use super::soup::{Offer, Oper, Part, Soup, To};
use super::sure::{is_near, unsure, Sure, Takes};
use super::want::{differ, Bag, Budget, Free, Shape, Wants};
use super::Check;
use core_lang::tree::*;
use core_lang::walk::free;
use std::collections::{BTreeMap, BTreeSet};
use steps::plan::{self, Find};
use text::source::{Message, Span};

/// A value of a tuple: which tuple, and which of its values.
pub type Slot = (usize, usize);

/// A label asked of a scope, with the values that whoever asks has already.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Request {
    pub scope: Id,
    pub label: Bag,
    /// What else it may say, as often as it likes, for whoever asks hides it.
    pub hidden: BTreeSet<Id>,
    pub known: BTreeSet<Slot>,
    /// The values that whoever asks can tell only when it has the others: it is given those, and a way to go on.
    pub later: BTreeSet<Slot>,
    /// Of each tuple the first that whoever asks can take in its place, and it in the place of that.
    pub same: Vec<usize>,
    /// Whether it is asked of one instance, or of any.
    pub home: bool,
}

pub struct Asked {
    pub request: Request,
    /// The variable of each value of the label, in order; and of those that are known already.
    pub label: Vec<Id>,
    pub known: Vec<Id>,
    pub later: Vec<Id>,
    /// The stages that begin it.
    pub begins: Vec<Call>,
    /// Whether what is known leads to its first participant without a look at the others.
    keyed: bool,
    /// Whether the same participants can be found in several orders.
    pub twice: bool,
    /// Whether a value can turn out, when it runs, to be anything, and nobody asked here tells it.
    unsure: bool,
    /// The same, where those who are asked for hear the value and do not tell it.
    dares: bool,
    /// The communications that some step of it has: the operator of its scope, and which of its groups.
    pub made: BTreeSet<(usize, usize)>,
    /// A scope and an action that is hidden outside it: a step in which the scope says it more often may not be here.
    pub unsaid: BTreeSet<(Id, Id)>,
}

pub struct Stage {
    pub request: usize,
    /// What it is given: the variables of these values, and the instance of the scope where that is known.
    pub known: Vec<Id>,
    pub home: bool,
    /// Who takes part already, and has still to be told something.
    pub half: Vec<Half>,
    /// Whether whoever asks has told what it could tell only later.
    pub is_told: bool,
    /// How many numbers of participants it is given, that others have to be beyond.
    pub marks: usize,
    pub alts: Vec<Alt>,
    /// Another stage, for those that cannot be asked yet, and the marks that it is given.
    pub also: Option<Call>,
    pub also_marks: Vec<usize>,
    /// Others that go on from the same: see `Joins::more`.
    pub more: Vec<(Call, Vec<usize>)>,
}

/// A stage, and the variables, here, of what it has to know: it may have other names for them.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Call {
    pub stage: usize,
    pub args: Vec<Id>,
}
impl Call {
    fn renamed(mut self, back: &BTreeMap<Id, Id>) -> Call {
        self.args.iter_mut().for_each(|i| *i = *back.get(i).unwrap_or(i));
        self
    }
}

#[derive(Clone)]
pub struct Alt {
    pub who: Who,
    /// The values that it tells.
    pub tells: Vec<(Id, E)>,
    /// The marks that it has to be beyond, and those that the next stage is given: `None` is this participant.
    pub beyond: Vec<usize>,
    pub marks: Vec<Option<usize>>,
    /// How many more of the same kind have to follow it, each beyond the one before.
    pub needs: usize,
    pub then: Go,
}

#[derive(Clone)]
pub enum Who {
    Leaf {
        leaf: Id,
        offer: usize,
        /// The variables that are given a value here.
        open: Vec<Id>,
        finds: Vec<Find>,
        /// With the variables of the values that it is found by.
        index: Option<(usize, Vec<Id>)>,
        /// Whether one that takes part already could be met again.
        again: bool,
        part: Turn,
        /// Only where this is false, or only where it is not: see `sure`.
        far: Option<(bool, E)>,
    },
    /// Its request; the variables here of the values that it is given; and for each value of its label the variable that it
    /// tells, where it does.
    Scope { scope: Id, asks: usize, given: Vec<Id>, tells: Vec<Option<Id>>, again: bool },
    /// The scope that waits, as this one of `half`, is told these.
    Told { which: usize, asks: usize, given: Vec<Id> },
    /// Whoever asks is given what is known, and tells the rest: the variable of each value, and whether it was found already and
    /// must be the same.
    Asker(Vec<(Id, bool)>),
}

/// One of those who take part and wait to be told something.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Half {
    /// An offer, and which word each of its actions is.
    Leaf(Id, usize, Vec<usize>),
    /// A request, and which words its label is; the values that it lacks.
    Scope(usize, Vec<usize>, Vec<Slot>),
}
impl Half {
    fn words(&self) -> &[usize] {
        match self {
            Half::Leaf(_, _, w) | Half::Scope(_, w, _) => w,
        }
    }
}

/// A process is asked once, or twice: for what it knows by itself, and when the others have told what it lacks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Turn {
    Whole,
    First,
    /// Which of those that wait.
    Last(usize),
}

#[derive(Clone)]
pub enum Go {
    Stage(Call),
    /// All are found, if these hold.
    Done(Vec<E>),
}

/// The instances of a leaf that are at the place of an offer, by the values of these arguments, and by their scope.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Index {
    pub leaf: Id,
    pub offer: usize,
    pub home: bool,
    /// Which word of the offer, and which value of it.
    pub by: Vec<Slot>,
}

/// Of how many words besides every choice is tried, for the text grows with the choices; past that it is told.
const MANY: usize = 4;

/// So many are looked through as fast as an index is asked, and an index has to be kept.
const FEW: usize = 32;

pub struct Joins<'s> {
    pub core: &'s mut Core,
    pub soup: &'s Soup,
    wants: Wants<'s>,
    pub budget: Budget,
    pub asked: Vec<Asked>,
    ids: BTreeMap<Request, usize>,
    /// The requests with no end to them.
    failed: BTreeMap<Request, Message>,
    /// The requests that are being worked out: a scope can hold another of its kind.
    open: BTreeSet<usize>,
    pub stages: Vec<Stage>,
    memo: BTreeMap<Key, Check<Option<Call>>>,
    /// The keys of `memo` and of `hubs`, in the order in which they came.
    came: Vec<Result<Key, (usize, State)>>,
    /// The questions that are being answered, each with a stage for its answer where it was asked again meanwhile: who follows whom
    /// may be a chain of any length.
    doing: BTreeMap<Key, Option<usize>>,
    pub indexes: Vec<Index>,
    vars: BTreeMap<(Slot, Sort), Id>,
    /// The scopes that can hold one of their own kind; and in which kinds each scope can be.
    circles: BTreeSet<Id>,
    pub homes: Vec<BTreeSet<Id>>,
    labels: BTreeMap<Id, BTreeSet<Bag>>,
    /// The optimisations that are left out.
    pub without: BTreeSet<String>,
    /// Whether a silent step is offered together with others that have nothing to do with it.
    pub joint: bool,
    /// The scopes of which something may be silent.
    quiet: BTreeSet<Id>,
    /// What `more` has made, or is making.
    hubs: BTreeMap<(usize, State), Option<usize>>,
    sure: Sure,
}

type Key = (usize, State, bool);

/// So many more words than a label is made of can wait at once; where there is no end to them, there is none to the stages.
const WAIT: usize = 48;

/// A question: what is still to be found, and what is known.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct State {
    words: Vec<(Id, usize)>,
    tuples: Vec<Id>,
    alone: Vec<(usize, Id, usize)>,
    todo: BTreeSet<usize>,
    half: Vec<Half>,
    is_told: bool,
    known: BTreeSet<Slot>,
    home: bool,
    /// Who can no more take part: there is one, and it does already.
    gone: BTreeSet<Part>,
    /// For a word that some could not be asked for yet: these.
    only: BTreeMap<usize, BTreeSet<Cand>>,
    /// Of words that could change places with one that has somebody already: who would have come first there.
    less: BTreeMap<usize, Less>,
    marks: usize,
    /// Which of the shapes this is of, and from where on hidden words are taken.
    shape: usize,
    from: usize,
    /// The communications that made its words: see `Asked::made`.
    made: BTreeSet<(usize, usize)>,
    /// Only silent steps of parts are added now, of this part of the scope and those after it.
    floor: Option<usize>,
    /// The word that a silent step begins with, till somebody says it; and who said that of the one before, with its mark: of
    /// those that begin alike, each comes after the one before.
    starter: Option<usize>,
    started: Option<(Cand, usize)>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Cand {
    /// An offer; or only where its values are few, or are not: `Sure::fars`.
    Leaf(Id, usize, Option<(bool, usize)>),
    Scope(Id, Bag),
}
impl Cand {
    fn part(&self) -> Part {
        match self {
            Cand::Leaf(l, ..) => Part::Leaf(*l),
            Cand::Scope(n, _) => Part::Scope(*n),
        }
    }
}

/// Who is not to say a word, for it is met saying the other; and who has to come after the one of this mark.
#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Less {
    not: BTreeSet<Cand>,
    after: BTreeMap<Cand, usize>,
}

/// A candidate that can be asked now, and all that follows.
struct Ready {
    who: Who,
    tells: Vec<(Id, E)>,
    next: State,
    beyond: Vec<usize>,
    needs: usize,
    cost: usize,
    keyed: bool,
}

impl<'s> Joins<'s> {
    pub fn new(core: &'s mut Core, soup: &'s Soup) -> Joins<'s> {
        let mut homes = vec![BTreeSet::new(); soup.scopes.len()];
        for (k, s) in soup.scopes.iter().enumerate() {
            for p in &s.parts {
                if let Part::Scope(j) = p {
                    homes[*j].insert(k);
                }
            }
        }
        let holds = |k: Id| {
            let (mut seen, mut todo) = (BTreeSet::new(), vec![k]);
            while let Some(j) = todo.pop() {
                todo.extend(soup.scopes[j].parts.iter().filter_map(|p| if let Part::Scope(i) = p { Some(*i) } else { None }).filter(|i| seen.insert(*i)));
            }
            seen
        };
        let circles = (0..soup.scopes.len()).filter(|k| holds(*k).contains(k)).collect();
        let hides = |o: &Oper| matches!(o, Oper::Relabel(r) if r.values().any(|t| *t == To::Hidden));
        let is_quiet = |k: &Id| {
            let s = &soup.scopes[*k];
            s.ops.iter().any(hides) || s.parts.iter().any(|p| matches!(p, Part::Leaf(l) if soup.leaves[*l].offers.iter().any(|o| o.says.is_empty())))
        };
        let quiet = (0..soup.scopes.len()).filter(|k| is_quiet(k) || holds(*k).iter().any(is_quiet)).collect();
        Joins {
            wants: Wants::new(soup), core, soup, budget: Budget(1_000_000), asked: vec![], ids: BTreeMap::new(), failed: BTreeMap::new(), open: BTreeSet::new(), stages: vec![], memo: BTreeMap::new(), came: vec![], doing: BTreeMap::new(),
            indexes: vec![], vars: BTreeMap::new(), circles, homes, labels: BTreeMap::new(), without: BTreeSet::new(), joint: false, quiet, hubs: BTreeMap::new(), sure: Sure::default(),
        }
    }

    pub fn labels(&mut self, scope: Id) -> Check<BTreeSet<Bag>> {
        if let Some(l) = self.labels.get(&scope) {
            return Ok(l.clone());
        }
        let l = self.wants.labels(scope, &mut self.budget)?;
        self.labels.insert(scope, l.clone());
        Ok(l)
    }

    pub fn sorts(&self, act: Id) -> &[Sort] {
        &self.core.acts[act].sorts
    }
    /// The variable that stands for a value of a tuple.
    pub fn var(&mut self, s: Slot, sort: &Sort) -> Id {
        let core = &mut *self.core;
        *self.vars.entry((s, sort.clone())).or_insert_with(|| {
            core.vars.push((format!("t{}_{}", s.0, s.1), sort.clone()));
            core.vars.len() - 1
        })
    }
    pub fn slot_var(&mut self, tuples: &[Id], s: Slot) -> Id {
        let sort = self.sorts(tuples[s.0])[s.1].clone();
        self.var(s, &sort)
    }

    // Requests.

    /// The request, worked out; `Err` where a value has no end to its search.
    pub fn ask(&mut self, r: Request) -> Check<usize> {
        if let Some(k) = self.ids.get(&r) {
            return Ok(*k);
        }
        if let Some(m) = self.failed.get(&r) {
            return Err(m.clone());
        }
        let k = self.asked.len();
        self.ids.insert(r.clone(), k);
        self.asked.push(Asked { request: r.clone(), label: vec![], known: vec![], later: vec![], begins: vec![], keyed: true, twice: false, unsure: false, dares: false, made: BTreeSet::new(), unsaid: BTreeSet::new() });
        let all: Vec<Slot> = r.label.iter().enumerate().flat_map(|(t, a)| (0..self.sorts(*a).len()).map(move |j| (t, j))).collect();
        self.asked[k].label = all.iter().map(|s| self.slot_var(&r.label, *s)).collect();
        self.asked[k].known = r.known.iter().map(|s| self.slot_var(&r.label, *s)).collect();
        self.asked[k].later = r.later.iter().map(|s| self.slot_var(&r.label, *s)).collect();
        self.open.insert(k);
        let (takes, dares) = (self.sure.takes, std::mem::take(&mut self.sure.dares));
        let done = self.work_out(k, &r);
        (self.sure.takes, self.sure.dares) = (takes, dares);
        self.open.remove(&k);
        if let Err(m) = &done {
            self.ids.remove(&r);
            self.failed.insert(r, m.clone());
        }
        done.map(|()| k)
    }

    /// Whether anybody can ever answer it.
    pub fn is_dead(&self, k: usize) -> bool {
        self.asked[k].begins.is_empty() && !self.open.contains(&k)
    }

    fn work_out(&mut self, k: usize, r: &Request) -> Check<()> {
        let shapes = self.wants.shapes(r.scope, &r.label, &r.hidden, &mut self.budget)?;
        self.asked[k].twice = !r.hidden.is_empty();
        for (n, shape) in shapes.into_iter().enumerate() {
            let first = |all: &Self, s: &Shape| State {
                words: s.words.clone(), tuples: s.tuples.clone(), alone: s.alone.iter().filter(|a| all.matters(k, s, (a.0, a.1))).copied().collect(), todo: (0..s.words.len()).collect(), half: vec![], is_told: false, known: r.known.clone(), home: r.home,
                gone: BTreeSet::new(), only: BTreeMap::new(), less: BTreeMap::new(), marks: 0, shape: n, from: s.from, made: s.made.iter().copied().collect(), floor: None, starter: None, started: None,
            };
            if !shape.words.is_empty() {
                let s = first(self, &shape);
                self.begin(k, &shape, s)?;
                continue;
            }
            // A silent step: of one part by itself, or of what nobody sees.
            if let Some(s) = self.silent(k, &shape, first(self, &shape))? {
                self.asked[k].begins.push(s);
            }
            for j in 0..shape.free.len() {
                let mut one = shape.with(&shape.free[j]);
                one.from = j;
                let s = State { starter: self.joint.then_some(0), ..first(self, &one) };
                self.begin(k, &one, s)?;
            }
        }
        Ok(())
    }

    fn begin(&mut self, k: usize, shape: &Shape, s: State) -> Check<()> {
        let acts: BTreeSet<Id> = s.words.iter().map(|w| w.0).collect();
        self.asked[k].twice |= acts.len() < s.words.len();
        if let Some(b) = self.begun(k, shape, s, true)? {
            self.asked[k].begins.push(b);
        }
        Ok(())
    }

    fn begun(&mut self, k: usize, shape: &Shape, s: State, first: bool) -> Check<Option<Call>> {
        let mut made = self.stage(k, shape, s.clone(), first);
        // Without the parts not every order is looked for, so that nobody tells the value is not known.
        if made.as_ref().is_err_and(is_endless) && !self.without.contains("parts") {
            self.sure.dares = true;
            let dared = self.stage(k, shape, s, first);
            self.sure.dares = false;
            if dared.is_ok() {
                self.asked[k].dares = true;
                made = dared;
            }
        }
        made
    }

    fn silent(&mut self, k: usize, shape: &Shape, s: State) -> Check<Option<Call>> {
        let alts = self.quiet(k, shape, &s, true)?;
        Ok((!alts.is_empty()).then(|| self.add(Stage { request: k, known: vec![], home: s.home, half: vec![], is_told: false, marks: 0, alts, also: None, also_marks: vec![], more: vec![] })).map(|stage| Call { stage, args: vec![] }))
    }

    /// The silent steps of the parts, each by itself.
    fn quiet(&mut self, k: usize, shape: &Shape, s: &State, first: bool) -> Check<Vec<Alt>> {
        let scope = &self.soup.scopes[self.asked[k].request.scope];
        let mut found = vec![];
        // Nobody else is there to tell a value.
        let sure = (self.sure.takes, self.sure.dares);
        (self.sure.takes, self.sure.dares) = (Takes::Always, true);
        for (i, p) in scope.parts.iter().enumerate().skip(s.floor.unwrap_or(0)).filter(|(_, p)| !s.gone.contains(p)) {
            let had = found.len();
            // Another of the same kind comes after the one before.
            let beyond: Vec<usize> = s.started.iter().filter(|_| s.floor == Some(i)).map(|x| x.1).collect();
            let mark = if matches!(p, Part::Leaf(l) if self.soup.leaves[*l].most == Some(1)) || matches!(p, Part::Scope(n) if self.soup.scopes[*n].one) { None } else { Some((Cand::Scope(0, vec![]), 0)) };
            match *p {
                Part::Leaf(l) => {
                    for (j, _) in self.soup.leaves[l].offers.iter().enumerate().filter(|(_, o)| o.says.is_empty()) {
                        let r = self.leaf(l, j, &[], s.clone(), first, Turn::Whole, false, None)?;
                        found.push(r.ok_or_else(|| self.endless(l, j))?);
                    }
                }
                Part::Scope(n) => found.extend(self.scope(k, n, (&vec![], &BTreeSet::new()), &[], s.clone(), BTreeSet::new())?),
            }
            for r in &mut found[had..] {
                r.beyond.clone_from(&beyond);
                (r.next.floor, r.next.marks, r.next.started) = (Some(i), mark.iter().len(), mark.clone());
            }
        }
        (self.sure.takes, self.sure.dares) = sure;
        let mut alts = vec![];
        for r in found {
            if first {
                self.asked[k].keyed &= r.keyed;
            }
            let Some(conds) = self.done(k, &r.next) else { continue };
            let alt = Alt { who: r.who, tells: r.tells, beyond: r.beyond, marks: vec![], needs: 0, then: Go::Done(conds) };
            let more = self.more(k, shape, &r.next)?;
            alts.extend(more.map(|n| Alt { then: Go::Stage(n), marks: vec![None; r.next.marks], ..alt.clone() }));
            alts.push(alt);
        }
        Ok(alts)
    }

    /// What must hold where nobody else takes part: those that did not meet could not. `None`: they had to.
    fn done(&mut self, k: usize, s: &State) -> Option<Vec<E>> {
        let shape = Shape { alone: s.alone.clone(), ..Shape::default() };
        let differ = differ(self.soup, self.asked[k].request.scope, &shape, |t| !self.sorts(s.tuples[t]).is_empty())?;
        Some(differ.into_iter().map(|same| self.are_not(&s.tuples, &same)).collect())
    }

    /// Whether a silent step can be added to those of this shape.
    fn is_joint(&self, k: usize, shape: &Shape) -> bool {
        self.joint && (!shape.free.is_empty() || self.quiet.contains(&self.asked[k].request.scope))
    }

    /// Where all are found: the stage that adds a silent step which has nothing to do with them. First those that begin with a
    /// hidden word, each no earlier than the one before; then those of the parts, in their order. It leads to itself, for as
    /// many as there are.
    fn more(&mut self, k: usize, shape: &Shape, s: &State) -> Check<Option<Call>> {
        if !self.is_joint(k, shape) {
            return Ok(None);
        }
        let mut s = State { words: vec![], only: BTreeMap::new(), less: BTreeMap::new(), made: BTreeSet::new(), ..s.clone() };
        let (scope, label) = (self.asked[k].request.scope, self.asked[k].request.label.len());
        // One without values that did not meet is there as often as those that it could meet with are asked for.
        while s.tuples.len() > label {
            let t = s.tuples.len() - 1;
            let is_enough = |a: &(usize, Id, usize)| {
                let Oper::Comm(groups) = &self.soup.scopes[scope].ops[a.0] else { unreachable!("nobody meets in another operator") };
                let most = groups.iter().map(|g| g.0.iter().filter(|b| **b == a.1).count()).max().unwrap_or(0);
                s.alone.iter().filter(|b| (b.0, b.1) == (a.0, a.1) && b.2 != t).count() >= most
            };
            let has_values = !self.sorts(s.tuples[t]).is_empty();
            if s.alone.iter().filter(|a| a.2 == t).any(|a| has_values || !is_enough(a)) {
                break;
            }
            s.alone.retain(|a| a.2 != t);
            s.tuples.pop();
        }
        self.forget(k, shape, &mut s)?;
        let back = self.rename(k, &mut s);
        let known: Vec<Id> = s.known.iter().map(|x| self.slot_var(&s.tuples, *x)).collect();
        let call = |stage: usize| Call { stage, args: known.clone() }.renamed(&back);
        if let Some(done) = self.hubs.get(&(k, s.clone())) {
            return Ok(done.map(call));
        }
        let n = self.add(Stage { request: k, known: known.clone(), home: s.home, half: vec![], is_told: s.is_told, marks: s.marks, alts: vec![], also: None, also_marks: vec![], more: vec![] });
        self.hubs.insert((k, s.clone()), Some(n));
        self.came.push(Err((k, s.clone())));
        self.budget.spend(self.soup.scopes[scope].span)?;
        let sure = (std::mem::take(&mut self.sure.takes), std::mem::take(&mut self.sure.dares), std::mem::take(&mut self.sure.met));
        let mut more = vec![];
        for j in (s.from..shape.free.len()).filter(|_| s.floor.is_none()) {
            let f = &shape.free[j];
            if s.tuples.len() >= label + MANY {
                self.asked[k].unsaid.insert((scope, f.words[0]));
                continue;
            }
            let t = s.tuples.len();
            let mut one = s.clone();
            one.from = j;
            one.tuples.push(f.words[0]);
            one.words = f.words.iter().map(|a| (*a, t)).collect();
            one.todo = (0..one.words.len()).collect();
            one.alone.extend(f.alone.iter().filter(|a| self.matters(k, shape, **a)).map(|(i, a)| (*i, *a, t)));
            one.made.extend(&f.made);
            one.starter = Some(0);
            if let Some((c, mark)) = one.started.take().filter(|_| s.from == j) {
                let all = self.candidates(k, shape, &one, 0)?;
                let not = all.iter().take_while(|d| **d != c).cloned().collect();
                if all.contains(&c) {
                    one.less.insert(0, Less { not, after: BTreeMap::from([(c, mark)]) });
                }
            }
            let marks = one.prune();
            more.extend(self.begun(k, shape, one, false)?.map(|c| (c, marks)));
        }
        let alts = self.quiet(k, shape, &s, false)?;
        (self.sure.takes, self.sure.dares, self.sure.met) = sure;
        if alts.is_empty() && more.is_empty() {
            self.hubs.insert((k, s), None);
            return Ok(None);
        }
        (self.stages[n].alts, self.stages[n].more) = (alts, more);
        self.asked[k].twice = true;
        Ok(Some(call(n)))
    }

    fn add(&mut self, s: Stage) -> usize {
        self.stages.push(s);
        self.stages.len() - 1
    }

    // Stages.

    /// The stage that answers this question, or none where nobody ever can.
    fn stage(&mut self, k: usize, shape: &Shape, mut s: State, first: bool) -> Check<Option<Call>> {
        self.forget(k, shape, &mut s)?;
        let back = self.rename(k, &mut s);
        Ok(self.answer(k, shape, s, first)?.map(|c| c.renamed(&back)))
    }

    /// The words and the tuples that are still spoken of, numbered from the first: a question asked a second time with others is
    /// the same. What the variables of its values were called.
    fn rename(&mut self, k: usize, s: &mut State) -> BTreeMap<Id, Id> {
        let label = self.asked[k].request.label.len();
        let words: BTreeSet<usize> = s.todo.iter().chain(s.half.iter().flat_map(|h| h.words())).copied().collect();
        let tuples: BTreeSet<usize> = (0..label).chain(words.iter().map(|w| s.words[*w].1)).chain(s.alone.iter().map(|a| a.2)).collect();
        if words.len() == s.words.len() && tuples.len() == s.tuples.len() {
            return BTreeMap::new();
        }
        let place = |all: BTreeSet<usize>| all.into_iter().zip(0..).collect::<BTreeMap<usize, usize>>();
        let (word, tuple) = (place(words), place(tuples));
        let before: Vec<Id> = s.known.iter().map(|x| self.slot_var(&s.tuples, *x)).collect();
        s.words = word.keys().map(|w| (s.words[*w].0, tuple[&s.words[*w].1])).collect();
        s.tuples = tuple.keys().map(|t| s.tuples[*t]).collect();
        s.todo = s.todo.iter().map(|w| word[w]).collect();
        for h in &mut s.half {
            if let Half::Scope(_, _, lacks) = h {
                lacks.iter_mut().for_each(|x| x.0 = tuple[&x.0]);
            }
            let (Half::Leaf(_, _, w) | Half::Scope(_, w, _)) = h;
            w.iter_mut().for_each(|w| *w = word[w]);
        }
        s.alone.iter_mut().for_each(|a| a.2 = tuple[&a.2]);
        s.known = s.known.iter().map(|x| (tuple[&x.0], x.1)).collect();
        s.only = std::mem::take(&mut s.only).into_iter().map(|(w, c)| (word[&w], c)).collect();
        s.less = std::mem::take(&mut s.less).into_iter().map(|(w, l)| (word[&w], l)).collect();
        s.starter = s.starter.and_then(|w| word.get(&w).copied());
        let after: Vec<Id> = s.known.iter().map(|x| self.slot_var(&s.tuples, *x)).collect();
        after.into_iter().zip(before).filter(|(a, b)| a != b).collect()
    }

    fn answer(&mut self, k: usize, shape: &Shape, s: State, first: bool) -> Check<Option<Call>> {
        let dares = self.sure.dares;
        if dares {
            // An order in which every value is told goes first.
            self.sure.dares = false;
            let made = self.answer(k, shape, s.clone(), first);
            self.sure.dares = true;
            if !made.as_ref().is_err_and(is_endless) {
                return made;
            }
        }
        let key = (k, s.clone(), dares);
        if let Some(done) = self.memo.get(&key).filter(|_| !self.without.contains("sharing")) {
            return done.clone();
        }
        let known: Vec<Id> = s.known.iter().map(|x| self.slot_var(&s.tuples, *x)).collect();
        if let Some(met) = self.doing.get(&key).copied() {
            let stage = met.unwrap_or_else(|| self.add(Stage { request: k, known: known.clone(), home: s.home, half: s.half.clone(), is_told: s.is_told, marks: s.marks, alts: vec![], also: None, also_marks: vec![], more: vec![] }));
            self.doing.insert(key, Some(stage));
            return Ok(Some(Call { stage, args: known }));
        }
        let span = self.soup.scopes[self.asked[k].request.scope].span;
        self.budget.spend(span)?;
        if s.words.len() + s.alone.len() > shape.words.len() + shape.alone.len() + WAIT {
            return Err(Message::refused(span, "a step in which any number of processes wait for each other", "an `allow` with the joint actions that are meant"));
        }
        let (since, marks) = (self.came.len(), s.marks);
        self.doing.insert(key.clone(), None);
        let made = self.make(k, shape, s, first);
        if let Some(Some(n)) = self.doing.remove(&key) {
            match &made {
                Ok(then) => (self.stages[n].also, self.stages[n].also_marks) = (then.clone(), (0..marks).collect()),
                // Those that lead to it lead nowhere.
                Err(_) => {
                    for key in self.came.split_off(since) {
                        match key {
                            Ok(key) => drop(self.memo.remove(&key)),
                            Err(hub) => drop(self.hubs.remove(&hub)),
                        }
                    }
                }
            }
        }
        if made.as_ref().err().is_none_or(is_endless) {
            self.memo.insert(key.clone(), made.clone());
            self.came.push(Ok(key));
        }
        made
    }

    /// What nobody asks about any more is no part of the question.
    fn forget(&mut self, k: usize, shape: &Shape, s: &mut State) -> Check<()> {
        let label = self.asked[k].request.label.len();
        let read: BTreeSet<usize> = s.todo.iter().chain(s.half.iter().flat_map(|h| h.words())).map(|w| s.words[*w].1).chain(s.alone.iter().map(|a| a.2)).chain(0..label).collect();
        s.known.retain(|x| read.contains(&x.0));
        let scope = &self.soup.scopes[self.asked[k].request.scope];
        if self.is_joint(k, shape) {
            // Anybody can still be asked for a silent step.
            s.gone.retain(|p| scope.parts.iter().skip(s.floor.unwrap_or(0)).any(|q| p == q));
            s.only.retain(|w, _| s.todo.contains(w));
            return Ok(());
        }
        let mut acts: BTreeSet<Id> = s.todo.iter().map(|w| s.words[*w].0).collect();
        // One that says a hidden word besides can make another be looked for.
        let open: BTreeSet<Id> = if acts.is_empty() { BTreeSet::new() } else { shape.free.iter().skip(s.from).filter(|f| f.words.len() > 1).flat_map(|f| &f.words).copied().collect() };
        acts.extend(&open);
        s.gone.retain(|p| scope.parts.contains(p) && self.wants.alphabet(*p).iter().any(|a| acts.contains(a)));
        s.only.retain(|w, _| s.todo.contains(w));
        // Who is told of every word that it is not to say it, need not be remembered.
        for p in s.gone.clone() {
            if !self.wants.alphabet(p).is_disjoint(&open) {
                continue;
            }
            s.gone.remove(&p);
            for w in s.todo.clone() {
                let could = !s.less.contains_key(&w) && self.wants.alphabet(p).contains(&s.words[w].0);
                if could || s.less.contains_key(&w) && self.candidates(k, shape, s, w)?.iter().any(|c| c.part() == p) {
                    s.gone.insert(p);
                    break;
                }
            }
        }
        Ok(())
    }

    /// First as if every value that may turn out to be anything were one that a partner has to tell; and where none does, so.
    fn make(&mut self, k: usize, shape: &Shape, s: State, first: bool) -> Check<Option<Call>> {
        let (takes, met) = (std::mem::take(&mut self.sure.takes), std::mem::take(&mut self.sure.met));
        let mut made = self.make_now(k, shape, s.clone(), first);
        if self.sure.met && made.as_ref().is_err_and(|m| m.what.starts_with(ENDLESS)) {
            self.sure.takes = Takes::Last;
            made = self.make_now(k, shape, s.clone(), first);
            self.asked[k].unsure |= made.is_ok();
            if self.sure.dares && made.as_ref().is_err_and(is_endless) {
                self.sure.takes = Takes::Always;
                made = self.make_now(k, shape, s, first);
            }
        }
        (self.sure.takes, self.sure.met) = (takes, met);
        made
    }

    fn make_now(&mut self, k: usize, shape: &Shape, s: State, first: bool) -> Check<Option<Call>> {
        if self.is_to_ask(k, &s) {
            if let Some(ready) = self.asker(k, &s) {
                return self.alternatives(k, shape, &s, vec![ready], None, false);
            }
        }
        // Who can be told now all that it lacks.
        for (n, half) in s.half.iter().enumerate() {
            let mut next = s.clone();
            next.half.remove(n);
            let ready = match half {
                Half::Leaf(l, j, share) => self.leaf(*l, *j, share, next, false, Turn::Last(n), false, None)?,
                Half::Scope(asks, _, lacks) if lacks.iter().all(|x| s.known.contains(x)) => {
                    let given = lacks.iter().map(|x| self.slot_var(&s.tuples, *x)).collect();
                    Some(Ready { who: Who::Told { which: n, asks: *asks, given }, tells: vec![], next, beyond: vec![], needs: 0, cost: 0, keyed: true })
                }
                Half::Scope(..) => None,
            };
            if let Some(ready) = ready {
                return self.alternatives(k, shape, &s, vec![ready], None, false);
            }
        }
        if s.todo.is_empty() {
            return Err(match &s.half[0] {
                Half::Leaf(l, j, _) => self.endless(*l, *j),
                Half::Scope(asks, ..) => Message::refused(self.soup.scopes[self.asked[*asks].request.scope].span, format!("{ENDLESS}what stands under this operator"), "a partner that tells the value"),
            });
        }
        // One who knows a part is asked for what it has at hand; only if that leads nowhere, for each value that it could choose as well.
        let mut late = None;
        for chooses in [false, true] {
            match self.word(k, shape, &s, first, chooses) {
                Err(m) if m.what.starts_with(ENDLESS) => drop(late.get_or_insert(m)),
                done => return done,
            }
        }
        Err(late.expect("both failed"))
    }

    /// Of each word, who can say it now, and who must be told something first.
    fn word(&mut self, k: usize, shape: &Shape, s: &State, first: bool, chooses: bool) -> Check<Option<Call>> {
        let mut choices: Vec<(usize, usize, Vec<(Cand, Ready)>, BTreeSet<Cand>)> = vec![];
        let mut late = None;
        for w in s.todo.iter().copied().collect::<Vec<_>>() {
            // Two words that nothing tells apart: one of them is enough.
            if s.todo.iter().any(|v| *v < w && s.words[*v].0 == s.words[w].0 && !s.only.contains_key(v) && !s.only.contains_key(&w) && s.less.get(v) == s.less.get(&w) && self.are_alike(s, *v, w)) {
                continue;
            }
            let (mut ready, mut later, mut halves) = (vec![], BTreeSet::new(), 0);
            for c in self.candidates(k, shape, s, w)? {
                // Where its values are few they are gone through; where they are not, somebody has to tell the one that is meant.
                if let Some((few, r, many)) = self.in_halves(k, shape, s, w, &c, first)? {
                    ready.push((few, r));
                    later.insert(many);
                    halves += 1;
                    continue;
                }
                match self.try_(k, shape, s, w, &c, first, chooses)? {
                    Ok(v) => ready.extend(v.into_iter().map(|r| (c.clone(), r))),
                    Err(m) => {
                        late.get_or_insert(m);
                        later.insert(c);
                    }
                }
            }
            if ready.is_empty() && later.is_empty() {
                return Ok(None);
            }
            if ready.is_empty() {
                continue;
            }
            let cost = ready.iter().map(|r| r.1.cost).sum::<usize>() + (later.len() - halves) * 1000 + halves * 10;
            choices.push((cost, w, ready, later));
        }
        // The cheapest first; but it can end where each waits for a value of the other, and another word does not.
        choices.sort_by_key(|c| c.0);
        for (_, w, ready, later) in choices {
            match self.choose(k, shape, s, w, ready, later, first) {
                Err(m) if m.what.starts_with(ENDLESS) => drop(late.get_or_insert(m)),
                done => return done,
            }
        }
        Err(late.expect("a word that nobody can say yet"))
    }

    /// An offer of which it is known only when it runs whether its values are few: that where they are, and what stands for it
    /// where they are not. Not of words that can change places, of which who comes first is counted.
    fn in_halves(&mut self, k: usize, shape: &Shape, s: &State, w: usize, c: &Cand, first: bool) -> Check<Option<(Cand, Ready, Cand)>> {
        let Cand::Leaf(l, j, None) = *c else { return Ok(None) };
        if self.sure.takes != Takes::Never || s.less.contains_key(&w) || s.todo.iter().any(|v| *v != w && s.words[*v].0 == s.words[w].0) {
            return Ok(None);
        }
        let acts: Bag = self.soup.leaves[l].offers[j].says.iter().map(|x| x.0).collect();
        let Ok([(share, next)]) = <[_; 1]>::try_from(self.shares(k, shape, s, w, &acts)) else { return Ok(None) };
        self.sure.takes = Takes::Always;
        let whole = self.leaf(l, j, &share, next.clone(), first, Turn::Whole, false, None);
        self.sure.takes = Takes::Never;
        let Some(Ready { who: Who::Leaf { finds, .. }, .. }) = whole? else { return Ok(None) };
        // What says so must be known before any of its values is.
        let of = &self.soup.leaves[l];
        let mut has: BTreeSet<Id> = of.places[of.offers[j].at].iter().copied().collect();
        for x in s.known.clone() {
            has.insert(self.slot_var(&s.tuples, x));
        }
        let Some(n) = self.sure.far(&finds, &has) else { return Ok(None) };
        let few = Some((false, n));
        let Some(r) = self.leaf(l, j, &share, next, first, Turn::Whole, false, few)? else { return Ok(None) };
        Ok(Some((Cand::Leaf(l, j, few), r, Cand::Leaf(l, j, Some((true, n))))))
    }

    /// The stage that looks for this word: those who can say it now, and then the `later`.
    #[allow(clippy::too_many_arguments)]
    fn choose(&mut self, k: usize, shape: &Shape, s: &State, w: usize, ready: Vec<(Cand, Ready)>, later: BTreeSet<Cand>, first: bool) -> Check<Option<Call>> {
        let twins: Vec<usize> = if self.without.contains("orders") { vec![] } else { s.todo.iter().copied().filter(|v| *v != w && self.are_twins(k, s, *v, w)).collect() };
        let also = if later.is_empty() {
            None
        } else {
            let mut s = s.clone();
            s.only.insert(w, later);
            for v in &twins {
                s.less.entry(*v).or_default().not.extend(ready.iter().map(|r| r.0.clone()));
            }
            let marks = s.prune();
            self.stage(k, shape, s, first)?.map(|n| (n, marks))
        };
        // Who comes first in this order takes this word; the others of the step have the words like it.
        let (mut before, mut all) = (BTreeSet::new(), vec![]);
        let everyone = if twins.is_empty() { vec![] } else { self.candidates(k, shape, s, w)? };
        let mut last: Option<Cand> = None;
        for (c, mut r) in ready {
            if last.as_ref() != Some(&c) {
                before.extend(last.replace(c.clone()));
            }
            let mark = r.next.marks;
            // One that is alone of its kind is met once, whatever it says.
            let is_one = r.next.gone.contains(&c.part());
            for v in twins.iter().filter(|v| r.next.todo.contains(v)) {
                let less = r.next.less.entry(*v).or_default();
                less.not.extend(before.iter().cloned());
                if is_one {
                    less.not.extend(everyone.iter().filter(|d| d.part() == c.part()).cloned());
                } else {
                    less.after.insert(c.clone(), mark);
                }
            }
            if !twins.is_empty() && !is_one {
                r.next.marks += 1;
                r.needs = self.follow(k, shape, &r.next, &twins, &c)?;
            }
            if r.next.starter.is_some_and(|v| !r.next.todo.contains(&v)) {
                r.next.starter = None;
                if !is_one && !matches!(c, Cand::Leaf(_, _, Some(_))) {
                    r.next.started = Some((c.clone(), mark));
                    r.next.marks = mark + 1;
                }
            }
            all.push(r);
        }
        self.alternatives(k, shape, s, all, also, first)
    }

    /// The stage of these, with all that follows.
    fn alternatives(&mut self, k: usize, shape: &Shape, s: &State, ready: Vec<Ready>, also: Option<(Call, Vec<usize>)>, first: bool) -> Check<Option<Call>> {
        let mut alts = vec![];
        for mut r in ready {
            let marks = r.next.prune().into_iter().map(|m| (m < s.marks).then_some(m)).collect();
            let mut more = None;
            let then = if r.next.todo.is_empty() && r.next.half.is_empty() && !self.is_to_ask(k, &r.next) {
                let Some(conds) = self.done(k, &r.next) else { continue };
                self.asked[k].made.extend(&r.next.made);
                more = self.more(k, shape, &r.next)?;
                Go::Done(conds)
            } else {
                match self.stage(k, shape, r.next, false)? {
                    Some(n) => Go::Stage(n),
                    None => continue,
                }
            };
            if first {
                self.asked[k].keyed &= r.keyed;
            }
            let alt = Alt { who: r.who, tells: r.tells, beyond: r.beyond, marks, needs: r.needs, then };
            alts.extend(more.map(|n| Alt { then: Go::Stage(n), ..alt.clone() }));
            alts.push(alt);
        }
        if let (true, Some((n, marks))) = (alts.is_empty(), &also) {
            if marks.len() == s.marks {
                return Ok(Some(n.clone()));
            }
        }
        if alts.is_empty() && also.is_none() {
            return Ok(None);
        }
        let (also, also_marks) = also.map_or((None, vec![]), |(n, m)| (Some(n), m));
        let known: Vec<Id> = s.known.iter().map(|x| self.slot_var(&s.tuples, *x)).collect();
        let stage = self.add(Stage { request: k, known: known.clone(), home: s.home, half: s.half.clone(), is_told: s.is_told, marks: s.marks, alts, also, also_marks, more: vec![] });
        Ok(Some(Call { stage, args: known }))
    }

    /// Not all of these tuples have the same values.
    fn are_not(&mut self, tuples: &[Id], same: &[usize]) -> E {
        let (n, span) = (self.sorts(tuples[same[0]]).len(), Span::default());
        let mut read = |t: usize, j: usize| {
            let v = self.slot_var(tuples, (t, j));
            self.core.read(v, span)
        };
        let each: Vec<E> = same.windows(2).flat_map(|w| (0..n).map(|j| equal(&read(w[0], j), read(w[1], j))).collect::<Vec<_>>()).collect();
        not(&each.into_iter().reduce(and).expect("tuples with values"))
    }

    /// Whether whoever asks has still to be given what is known.
    fn is_to_ask(&self, k: usize, s: &State) -> bool {
        !s.is_told && !self.asked[k].request.later.is_empty()
    }
    /// All is found that it wants to have before it tells the rest.
    fn asker(&mut self, k: usize, s: &State) -> Option<Ready> {
        let r = self.asked[k].request.clone();
        let mut first = r.label.iter().enumerate().flat_map(|(t, a)| (0..self.core.acts[*a].sorts.len()).map(move |j| (t, j))).filter(|x| !r.later.contains(x));
        if !s.home || !first.all(|x| s.known.contains(&x)) {
            return None;
        }
        let takes = r.later.iter().map(|x| (self.slot_var(&s.tuples, *x), s.known.contains(x))).collect();
        let mut next = s.clone();
        next.is_told = true;
        next.known.extend(&r.later);
        Some(Ready { who: Who::Asker(takes), tells: vec![], next, beyond: vec![], needs: 0, cost: 0, keyed: true })
    }

    /// How many of this kind have to say these words, for nobody else can.
    fn follow(&mut self, k: usize, shape: &Shape, s: &State, words: &[usize], c: &Cand) -> Check<usize> {
        let Cand::Leaf(l, j, _) = c else { return Ok(0) };
        let mut n = 0;
        for v in words.iter().filter(|v| s.todo.contains(v)) {
            n += self.candidates(k, shape, s, *v)?.iter().all(|d| d == c) as usize;
        }
        let act = s.words[words[0]].0;
        let each = self.soup.leaves[*l].offers[*j].says.iter().filter(|x| x.0 == act).count();
        Ok(n.div_ceil(each.max(1)))
    }

    fn are_alike(&self, s: &State, v: usize, w: usize) -> bool {
        let known = |t: usize| s.known.iter().filter(|x| x.0 == t).map(|x| x.1).collect::<Vec<_>>();
        s.words[v].1 == s.words[w].1 || known(s.words[v].1) == known(s.words[w].1)
    }
    /// Whether nothing would change if these two words, and all that belongs to them, changed places.
    fn are_twins(&self, k: usize, s: &State, v: usize, w: usize) -> bool {
        let (t, u) = (s.words[v].1, s.words[w].1);
        s.words[v].0 == s.words[w].0 && !s.only.contains_key(&v) && !s.only.contains_key(&w) && s.less.get(&v) == s.less.get(&w) && (t == u || self.are_same(k, s, t, u))
    }
    /// The same of two tuples of which nothing is known.
    fn are_same(&self, k: usize, s: &State, t: usize, u: usize) -> bool {
        let r = &self.asked[k].request;
        let of = |t: usize| {
            let mut words: Vec<_> = s.todo.iter().filter(|w| s.words[**w].1 == t).map(|w| (s.words[*w].0, s.only.get(w), s.less.get(w))).collect();
            let mut alone: Vec<_> = s.alone.iter().filter(|a| a.2 == t).map(|a| (a.0, a.1)).collect();
            words.sort_unstable();
            alone.sort_unstable();
            (s.tuples[t], r.same.get(t), words, alone)
        };
        let is_free = |t: usize| !s.known.iter().any(|x| x.0 == t) && !s.half.iter().flat_map(|h| h.words()).any(|w| s.words[*w].1 == t);
        is_free(t) && is_free(u) && of(t) == of(u)
    }

    fn candidates(&mut self, k: usize, shape: &Shape, s: &State, w: usize) -> Check<Vec<Cand>> {
        if let Some(only) = s.only.get(&w) {
            return Ok(only.iter().cloned().collect());
        }
        let (act, scope) = (s.words[w].0, self.asked[k].request.scope);
        let mut out = vec![];
        for p in self.wants.who(scope, act).to_vec().into_iter().filter(|p| !s.gone.contains(p)) {
            match p {
                Part::Leaf(l) => out.extend(self.wants.offers[l][&act].iter().map(|j| Cand::Leaf(l, *j, None))),
                Part::Scope(n) => out.extend(self.bags(k, shape, s, n, act)?.into_iter().map(|b| Cand::Scope(n, b))),
            }
        }
        if let Some(less) = s.less.get(&w) {
            out.retain(|c| !less.not.contains(c));
        }
        Ok(out)
    }

    /// The labels of a scope that could be its share.
    fn bags(&mut self, k: usize, shape: &Shape, s: &State, n: Id, act: Id) -> Check<Vec<Bag>> {
        if self.wants.has_allow(n) {
            return Ok(self.labels(n)?.into_iter().filter(|b| b.contains(&act)).collect());
        }
        let shown = self.wants.alphabet(Part::Scope(n));
        let span = self.soup.scopes[n].span;
        let mut others: Bag = s.todo.iter().map(|w| s.words[*w].0).filter(|a| shown.contains(a)).collect();
        // What nothing depends on is not asked for: `hidden` has it.
        others.extend(shape.free.iter().skip(s.from).filter(|f| !self.is_idle(k, shape, f)).flat_map(|f| &f.words).filter(|a| shown.contains(a)));
        others.sort_unstable();
        others.remove(others.iter().position(|a| *a == act).expect("it is one of them"));
        // What is hidden may be there more than once, for some that met inside; what `hidden` has is not said here again.
        let open: BTreeSet<Id> = shape.free.iter().skip(s.from).filter(|f| !self.is_any(k, shape, f)).flat_map(|f| &f.words).copied().filter(|a| shown.contains(a)).collect();
        let most: Vec<(Id, usize, bool)> = open.iter().map(|a| (*a, self.wants.most(n, *a))).map(|(a, (m, is_sure))| (a, m, is_sure)).collect();
        self.asked[k].unsaid.extend(most.iter().filter(|m| !m.2).map(|m| (n, m.0)));
        for (a, most, _) in most {
            let has = others.iter().filter(|b| **b == a).count() + (a == act) as usize;
            let more = most.saturating_sub(has);
            let fits = more.min(MANY.saturating_sub(others.len()));
            others.extend(std::iter::repeat_n(a, fits));
            if fits < more {
                self.asked[k].unsaid.insert((n, a));
            }
        }
        let mut all = BTreeSet::from([vec![act]]);
        for a in others {
            for mut b in all.clone() {
                self.budget.spend(span)?;
                b.push(a);
                b.sort_unstable();
                all.insert(b);
            }
        }
        Ok(all.into_iter().collect())
    }

    /// One candidate for a word, with each share of the others that it can have. The inner `Err`: something must be known first.
    #[allow(clippy::type_complexity)]
    #[allow(clippy::too_many_arguments)]
    fn try_(&mut self, k: usize, shape: &Shape, s: &State, w: usize, c: &Cand, first: bool, chooses: bool) -> Check<Result<Vec<Ready>, Message>> {
        let acts: Bag = match c {
            Cand::Leaf(l, j, _) => self.soup.leaves[*l].offers[*j].says.iter().map(|x| x.0).collect(),
            Cand::Scope(_, bag) => bag.clone(),
        };
        let mut out = vec![];
        for (share, next) in self.shares(k, shape, s, w, &acts) {
            let less = || share.iter().filter_map(|x| s.less.get(x));
            if less().any(|l| l.not.contains(c)) {
                continue;
            }
            let beyond: Vec<usize> = less().filter_map(|l| l.after.get(c)).copied().collect::<BTreeSet<_>>().into_iter().collect();
            let given = |r: Ready| Ready { beyond: beyond.clone(), ..r };
            match c {
                Cand::Leaf(l, j, far) => {
                    let mut found = self.leaf(*l, *j, &share, next.clone(), first, Turn::Whole, false, *far)?;
                    if found.is_none() && !self.without.contains("parts") {
                        found = self.leaf(*l, *j, &share, next, first, Turn::First, chooses, *far)?;
                    }
                    match found {
                        Some(r) => out.push(given(r)),
                        None => return Ok(Err(self.endless(*l, *j))),
                    }
                }
                Cand::Scope(n, bag) => match self.scope_or_part(k, *n, (bag, &self.hidden(k, shape, s.from, *n, bag)), &share, next) {
                    Ok(r) => out.extend(r.map(given)),
                    Err(m) if m.what.starts_with(ENDLESS) => return Ok(Err(m)),
                    Err(m) => return Err(m),
                },
            }
        }
        Ok(Ok(out))
    }

    fn endless(&self, l: Id, j: usize) -> Message {
        let o = &self.soup.leaves[l].offers[j];
        let names: BTreeSet<&str> = plan::endless(&plan::search(self.core, &o.open, &o.guards)).iter().map(|i| self.core.vars[*i].0.as_str()).collect();
        let names = names.into_iter().collect::<Vec<_>>().join("`, `");
        Message::refused(o.span, format!("{ENDLESS}`{names}`: nothing says of which finite set it is"), "a partner or an input that tells it, or a condition `.. in ..`")
    }

    // Who takes part.

    /// `share`: the word that each action of the offer is. `None`: a search in it has no end with what is known; or, asked only
    /// for what it knows by itself, it has nothing new to tell.
    /// The variables that this offer can choose a value for by itself, whoever takes part with it.
    fn chosen(&mut self, l: Id, j: usize, share: &[usize], s: &State) -> Vec<Id> {
        let leaf = &self.soup.leaves[l];
        let o: &Offer = &leaf.offers[j];
        let mut that = o.guards.clone();
        for (n, w) in share.iter().enumerate() {
            for (a, e) in o.says[n].1.iter().enumerate().filter(|(a, _)| s.known.contains(&(s.words[*w].1, *a))) {
                let v = self.slot_var(&s.tuples, (s.words[*w].1, a));
                that.push(equal(e, self.core.read(v, e.span)));
            }
        }
        let mut vars = o.open.clone();
        loop {
            that.retain(|g| free(g).iter().all(|i| vars.contains(i) || !o.open.contains(i)));
            let finds = plan::search(self.core, &vars, &that);
            let mut no = plan::endless(&finds);
            if self.sure.takes != Takes::Always {
                no.extend(unsure(&finds).into_iter().map(|x| x.0));
            }
            if no.is_empty() {
                return vars;
            }
            vars.retain(|i| !no.contains(i));
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn leaf(&mut self, l: Id, j: usize, share: &[usize], mut next: State, first: bool, turn: Turn, chooses: bool, far: Option<(bool, usize)>) -> Check<Option<Ready>> {
        let bare = std::mem::take(&mut self.sure.bare);
        let chosen = if chooses { self.chosen(l, j, share, &next) } else { vec![] };
        let leaf = &self.soup.leaves[l];
        let o: &Offer = &leaf.offers[j];
        // What the place alone tells.
        let own = |e: &E| free(e).iter().all(|i| leaf.places[o.at].contains(i));
        // And what it chooses as well.
        let has = |e: &E| free(e).iter().all(|i| leaf.places[o.at].contains(i) || chosen.contains(i));
        let mut guards: Vec<E> = o.guards.iter().filter(|g| turn != Turn::First || has(g)).cloned().collect();
        let mut tells: Vec<(Slot, E)> = vec![];
        let (mut by, mut key) = (vec![], vec![]);
        for (n, w) in share.iter().enumerate() {
            let t = next.words[*w].1;
            for (a, e) in o.says[n].1.iter().enumerate() {
                let slot = (t, a);
                if turn == Turn::First && !has(e) {
                    continue;
                }
                if next.known.contains(&slot) {
                    let v = self.slot_var(&next.tuples, slot);
                    guards.push(equal(e, self.core.read(v, e.span)));
                    if own(e) {
                        by.push((n, a));
                        key.push(v);
                    }
                } else if let Some((_, other)) = tells.iter().find(|x| x.0 == slot) {
                    guards.push(equal(e, other.clone()));
                } else {
                    tells.push((slot, e.clone()));
                }
            }
        }
        let open = if turn == Turn::First { chosen.clone() } else { o.open.clone() };
        let mut finds = plan::search(self.core, &open, &guards);
        if matches!(far, Some((false, _))) {
            finds.iter_mut().for_each(is_near);
        } else if !unsure(&finds).is_empty() && (self.sure.takes == Takes::Never || self.sure.takes == Takes::Last && !next.todo.is_empty()) {
            self.sure.met = true;
            self.sure.bare = self.sure.takes == Takes::Last && turn == Turn::Whole;
            return Ok(None);
        }
        if !plan::endless(&finds).is_empty() || turn == Turn::First && tells.is_empty() && !bare {
            return Ok(None);
        }
        if turn == Turn::First {
            next.half.push(Half::Leaf(l, j, share.to_vec()));
        }
        let few = leaf.most.is_some_and(|n| n <= FEW);
        let home = next.home && !self.soup.scopes[leaf.scope].one;
        let is_met = !by.is_empty();
        let keyed = few || home || is_met;
        let index = (!few && !self.without.contains("indexes") && !matches!(turn, Turn::Last(_))).then(|| {
            let one = Index { leaf: l, offer: j, home, by };
            let k = self.indexes.iter().position(|x| *x == one).unwrap_or_else(|| {
                self.indexes.push(one);
                self.indexes.len() - 1
            });
            (k, key)
        });
        next.known.extend(tells.iter().map(|x| x.0));
        next.home = true;
        if leaf.most == Some(1) {
            next.gone.insert(Part::Leaf(l));
        }
        let tells = tells.into_iter().map(|(s, e)| (self.slot_var(&next.tuples, s), e)).collect();
        let cost = if let Some(n) = leaf.most.filter(|_| few) { if is_met { 1 } else { n.max(1) } } else if keyed { 2 } else { 50 } + if turn == Turn::First { 4 } else { 0 } + if chosen.is_empty() { 0 } else { 40 };
        Ok(Some(Ready { who: Who::Leaf { leaf: l, offer: j, open, finds, index, again: !first && leaf.most != Some(1), part: turn, far: far.map(|(is, n)| (is, self.sure.fars[n].clone())) }, tells, next, beyond: vec![], needs: 0, cost, keyed }))
    }

    /// Where it lacks a value to say all, it is asked for as much as it can say without.
    fn scope_or_part(&mut self, k: usize, n: Id, (bag, hidden): (&Bag, &BTreeSet<Id>), share: &[usize], next: State) -> Check<Option<Ready>> {
        let whole = self.scope(k, n, (bag, hidden), share, next.clone(), BTreeSet::new());
        let Err(m) = whole else { return whole };
        if !m.what.starts_with(ENDLESS) || self.without.contains("parts") {
            return Err(m);
        }
        let slots = share.iter().enumerate().flat_map(|(i, w)| (0..self.core.acts[bag[i]].sorts.len()).map(move |a| ((i, a), (*w, a))));
        let lacks: BTreeSet<Slot> = slots.filter(|(_, (w, a))| !next.known.contains(&(next.words[*w].1, *a))).map(|x| x.0).collect();
        let (mut later, mut best) = (lacks.clone(), None);
        for x in lacks {
            let mut fewer = later.clone();
            fewer.remove(&x);
            match self.scope(k, n, (bag, hidden), share, next.clone(), fewer.clone()) {
                Ok(r) => (later, best) = (fewer, Some(r)),
                Err(m) if m.what.starts_with(ENDLESS) => {}
                Err(m) => return Err(m),
            }
        }
        best.ok_or(m)
    }

    /// What a scope may say besides, however often: what is hidden here, and has nobody here to meet. Of what has somebody, but
    /// no values to tell one from another, once in the label stands for all.
    fn hidden(&self, k: usize, shape: &Shape, from: usize, n: Id, bag: &Bag) -> BTreeSet<Id> {
        if self.wants.has_allow(n) {
            return BTreeSet::new();
        }
        let shown = self.wants.alphabet(Part::Scope(n));
        shape.free.iter().skip(from).filter(|f| self.is_any(k, shape, f) && (self.is_idle(k, shape, f) || bag.contains(&f.words[0]))).map(|f| f.words[0]).filter(|a| shown.contains(a)).collect()
    }
    /// Whether nobody whom it could meet can stand alone in the same step: then nothing depends on it, whatever its values.
    fn is_idle(&self, k: usize, shape: &Shape, f: &Free) -> bool {
        f.words.len() == 1 && !f.alone.iter().any(|a| self.matters(k, shape, *a))
    }
    /// Whether one that stands alone here could have had to meet with others that stand alone in the same step.
    fn matters(&self, k: usize, shape: &Shape, (i, a): (usize, Id)) -> bool {
        let Oper::Comm(groups) = &self.soup.scopes[self.asked[k].request.scope].ops[i] else { unreachable!("nobody meets in another operator") };
        let is_there = |b: Id| shape.alone.iter().any(|x| (x.0, x.1) == (i, b)) || shape.free.iter().any(|f| f.alone.contains(&(i, b)));
        groups.iter().any(|g| g.0.contains(&a) && g.0.iter().all(|b| is_there(*b)))
    }
    /// Whether it is no matter how many there are of it, once there is one.
    fn is_any(&self, k: usize, shape: &Shape, f: &Free) -> bool {
        let ops = &self.soup.scopes[self.asked[k].request.scope].ops;
        let once = |x: &(usize, Id)| matches!(&ops[x.0], Oper::Comm(groups) if groups.iter().all(|g| g.0.iter().filter(|a| **a == x.1).count() < 2));
        self.is_idle(k, shape, f) || f.words.len() == 1 && (self.sorts(f.words[0]).is_empty() && f.alone.iter().all(once))
    }

    fn scope(&mut self, k: usize, n: Id, (bag, hidden): (&Bag, &BTreeSet<Id>), share: &[usize], mut next: State, later: BTreeSet<Slot>) -> Check<Option<Ready>> {
        // Its label has a tuple for each word; the values that are known here are known there.
        let slots: Vec<(Slot, Slot)> = share.iter().enumerate().flat_map(|(i, w)| (0..self.sorts(bag[i]).len()).map(move |a| ((i, a), (*w, a)))).map(|(inner, (w, a))| (inner, (next.words[w].1, a))).collect();
        let given: Vec<(Slot, Slot)> = slots.iter().copied().filter(|x| next.known.contains(&x.1)).collect();
        let vars: Vec<Id> = given.iter().map(|x| self.slot_var(&next.tuples, x.1)).collect();
        let tells: Vec<Option<Id>> = slots.iter().filter(|x| !later.contains(&x.0)).map(|x| (!next.known.contains(&x.1)).then(|| self.slot_var(&next.tuples, x.1))).collect();
        let known: BTreeSet<Slot> = given.iter().map(|x| x.0).collect();
        // Two tuples of which nothing is known, and nothing else is wanted, are the same to us.
        let tuple = |i: usize| next.words[share[i]].1;
        let is_only = |i: usize| (0..share.len()).all(|j| i == j || tuple(i) != tuple(j));
        let alike = |i: usize, j: usize| bag[i] == bag[j] && (tuple(i) == tuple(j) || is_only(i) && is_only(j) && self.are_same(k, &next, tuple(i), tuple(j)));
        let same: Vec<usize> = (0..bag.len()).map(|j| if later.is_empty() && !self.without.contains("orders") { (0..j).find(|i| alike(*i, j)).unwrap_or(j) } else { j }).collect();
        // Asked of any instance, the first participant tells which; where that would look at those of other homes, one by one.
        let mine = self.soup.scopes[self.asked[k].request.scope].one && self.homes[n].len() == 1;
        let mut asks = self.ask(Request { scope: n, label: bag.clone(), hidden: hidden.clone(), known: known.clone(), later: later.clone(), same: same.clone(), home: false })?;
        let one = self.soup.scopes[n].one;
        if !one && (self.circles.contains(&n) || next.home && !mine && !self.asked[asks].keyed) {
            asks = self.ask(Request { scope: n, label: bag.clone(), hidden: hidden.clone(), known, later: later.clone(), same, home: true })?;
        }
        if self.is_dead(asks) {
            return Ok(None);
        }
        if self.asked[asks].unsure && self.sure.takes == Takes::Never || self.asked[asks].dares && !self.sure.dares {
            self.sure.met = true;
            return Err(Message::refused(self.soup.scopes[n].span, format!("{ENDLESS}what stands under this operator"), "a partner that tells the value"));
        }
        let keyed = self.asked[asks].keyed;
        next.known.extend(slots.iter().filter(|x| !later.contains(&x.0)).map(|x| x.1));
        if !later.is_empty() {
            next.half.push(Half::Scope(asks, share.to_vec(), slots.iter().filter(|x| later.contains(&x.0)).map(|x| x.1).collect()));
        }
        next.home = true;
        if one {
            next.gone.insert(Part::Scope(n));
        }
        Ok(Some(Ready { who: Who::Scope { scope: n, asks, given: vars, tells, again: !one }, tells: vec![], next, beyond: vec![], needs: 0, cost: if keyed { 3 } else { 60 } + if later.is_empty() { 0 } else { 4 }, keyed }))
    }

    /// Every way in which these actions of one participant are words that are looked for, the word `w` among them. One that is not
    /// looked for must be free, and then who meets it is looked for too.
    fn shares(&self, k: usize, shape: &Shape, s: &State, w: usize, acts: &[Id]) -> Vec<(Vec<usize>, State)> {
        let mut all = vec![(vec![], s.clone())];
        for a in acts {
            let mut more = vec![];
            for (share, s) in all {
                // Of words that could change places the first is enough; not where it has one of what belongs to them already.
                let has = |v: usize| share.iter().any(|x: &usize| s.words[*x].1 == s.words[v].1);
                let is_first = |v: usize| !s.todo.range(..v).any(|u| self.are_twins(k, &s, *u, v) && (s.words[*u].1 == s.words[v].1 || !has(*u) && !has(v)));
                let all = self.without.contains("orders");
                for v in s.todo.iter().filter(|v| s.words[**v].0 == *a && (all || is_first(**v))) {
                    let mut next = s.clone();
                    next.todo.remove(v);
                    more.push(([&share[..], &[*v]].concat(), next));
                }
                for f in shape.free.iter().skip(s.from).filter(|f| f.words.contains(a)) {
                    let mut next = s.clone();
                    let (t, n) = (next.tuples.len(), next.words.len());
                    next.tuples.push(f.words[0]);
                    next.words.extend(f.words.iter().map(|b| (*b, t)));
                    next.alone.extend(f.alone.iter().filter(|a| self.matters(k, shape, **a)).map(|(k, b)| (*k, *b, t)));
                    next.made.extend(&f.made);
                    let own = n + f.words.iter().position(|b| b == a).expect("it is one of them");
                    next.todo.extend((n..next.words.len()).filter(|v| *v != own));
                    more.push(([&share[..], &[own]].concat(), next));
                }
            }
            all = more;
        }
        all.retain(|x| x.0.contains(&w));
        all
    }
}

impl State {
    /// Only the marks that some word has still to do with, in order: which they were.
    fn prune(&mut self) -> Vec<usize> {
        self.less.retain(|w, _| self.todo.contains(w));
        let kept: BTreeSet<usize> = self.less.values().flat_map(|l| l.after.values()).chain(self.started.iter().map(|x| &x.1)).copied().collect();
        let kept: Vec<usize> = kept.into_iter().collect();
        for m in self.less.values_mut().flat_map(|l| l.after.values_mut()).chain(self.started.iter_mut().map(|x| &mut x.1)) {
            *m = kept.iter().position(|k| k == m).expect("just collected");
        }
        self.marks = kept.len();
        kept
    }
}

fn is_endless(m: &Message) -> bool {
    m.what.starts_with(ENDLESS)
}
pub const ENDLESS: &str = "an unbounded sum over ";
