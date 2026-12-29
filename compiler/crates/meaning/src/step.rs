//! Processes: what can happen now, and what is left to do after it.
use crate::rule::allowed;
use crate::run::Run;
use crate::value::*;
use core_lang::tree::*;
use core_lang::walk::{choice, free, goes_on_as_it_was, told_reads};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use text::source::Span;

/// Words said at the same time: none is `tau`, and outside a harness there is never more than one.
pub type Words = Vec<(String, Vec<Value>)>;

#[derive(Clone, Debug)]
pub struct Step {
    pub by: By,
    /// The place of the word in the text.
    pub span: Span,
    pub words: Words,
    /// Which alternative of the text it is, from the outside in.
    pub turn: Vec<usize>,
    /// What is left; or why the program stops here.
    pub to: Ran<Left>,
}

/// The word that a stop is written as, among the words of the model.
const STOP: &str = "!stop";

impl Step {
    /// No step at all: what can happen here cannot be worked out.
    fn stop(e: Box<Stop>) -> Step {
        Step { by: By::Said, span: Span::default(), words: vec![(STOP.into(), vec![])], turn: vec![], to: Err(e) }
    }
    pub fn is_stop(&self) -> bool {
        self.words.first().is_some_and(|w| w.0 == STOP)
    }
}

/// A process with what its variables are, and what comes after it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Left {
    Done,
    Do(Piece, Vec<(Id, Value)>),
    Then(Rc<Left>, Rc<Left>),
    Both(Rc<Left>, Rc<Left>),
    Under(Piece, Rc<Left>),
}

/// A piece of the model, known by its place.
#[derive(Clone, Debug)]
pub struct Piece(pub Rc<Proc>);
impl PartialEq for Piece {
    fn eq(&self, o: &Piece) -> bool {
        Rc::ptr_eq(&self.0, &o.0)
    }
}
impl Eq for Piece {}
impl std::hash::Hash for Piece {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        place(&self.0).hash(h)
    }
}

fn place(p: &Rc<Proc>) -> usize {
    Rc::as_ptr(p) as usize
}

/// Which steps are looked for: all; those the machine says by itself; those with this word, and with these values where
/// they are known. The others are not worked out: a word that comes in brings the values that nobody could list.
#[derive(Clone, Copy)]
pub enum Which<'w> {
    All,
    Said,
    Word(&'w str, &'w [Option<Value>]),
}

/// Where a process stands: the steps looked for, and the definition whose whole body is left. Only there can a step leave
/// all as it is.
#[derive(Clone, Copy)]
struct Look<'w> {
    which: Which<'w>,
    home: Option<Id>,
}

pub struct Steps<'a> {
    pub run: Run<'a>,
    /// For each process, by its place: the variables it reads. The whole of a definition also has those of its facts.
    reads: BTreeMap<usize, Vec<Id>>,
    /// The definition whose body this is.
    whose: BTreeMap<usize, Id>,
    /// What the machine says by itself; `None` when nobody told, and then every word is heard.
    says: Option<Vec<String>>,
}

impl<'a> Steps<'a> {
    /// Those of the process that `init` begins with. `invented`: what is given from outside is made up, as in the programs to try.
    pub fn new(core: &'a Core, invented: bool) -> Steps<'a> {
        Steps::of(core, core.init.as_ref().and_then(first_call), invented)
    }
    /// Those of this process, which may be another one of its model.
    pub fn of(core: &'a Core, process: Option<Id>, invented: bool) -> Steps<'a> {
        let mut s = Steps { run: Run::new(core, invented), reads: BTreeMap::new(), whose: BTreeMap::new(), says: process.and_then(|i| core.procs[i].says.clone()) };
        for (i, p) in core.procs.iter().enumerate() {
            let mut all = s.read(&p.body);
            all.extend(told_reads(&p.told));
            s.reads.insert(place(&p.body), all.into_iter().collect());
            s.whose.insert(place(&p.body), i);
        }
        if let Some(p) = &core.init {
            s.read(p);
        }
        s
    }

    fn read(&mut self, p: &Rc<Proc>) -> BTreeSet<Id> {
        let mut all: BTreeSet<Id> = p.parts().into_iter().flat_map(|p| self.read(p)).collect();
        all.extend(p.terms().into_iter().flat_map(|e| self.run.free(e).to_vec()));
        if let ProcKind::Sum(vars, _) = &p.kind {
            all.retain(|i| !vars.contains(i));
        }
        self.reads.insert(place(p), all.iter().copied().collect());
        all
    }

    pub fn start(&self) -> Option<Ran<Left>> {
        self.run.core.init.as_ref().map(|p| self.begin(p, &Env::default()))
    }

    /// A process at its beginning, with these values.
    pub fn opened(&self, process: Id, values: Vec<Value>) -> Left {
        let def = &self.run.core.procs[process];
        self.later(&def.body, &def.params.iter().zip(values).fold(Env::default(), |e, (i, v)| e.with(*i, v)))
    }

    /// The conditions passed and the definitions entered that no word stands before; and whether it is then in the middle of a
    /// sequence, where what comes next was decided by a word before and not by what the process remembers.
    pub fn decided(&self, l: Left) -> Ran<(Left, bool)> {
        let Left::Do(p, env) = &l else { return Ok((l.clone(), l != Left::Done)) };
        let next = match &p.0.kind {
            _ if self.whose.contains_key(&place(&p.0)) => return Ok((l, false)),
            ProcKind::If(c, a, b) => if self.run.holds(c, &Env::of(env))? { a } else { b },
            ProcKind::Call(..) => &p.0,
            ProcKind::Stop => return Ok((l, false)),
            _ => return Ok((l, true)),
        };
        self.decided(self.begin(next, &Env::of(env))?)
    }

    /// All that can happen, in the order of the text; the values of a `sum` in their own order.
    pub fn steps(&self, l: &Left, which: Which) -> Vec<Step> {
        match l {
            Left::Done => vec![],
            Left::Do(p, env) => self.at_a_piece(p, &Env::of(env), which),
            Left::Then(a, b) => self.steps(a, which).into_iter().map(|s| self.followed(s, b)).collect(),
            Left::Both(a, b) => self.beside(a, b),
            Left::Under(p, q) => self.under(p, q),
        }
    }

    // What is left.

    /// A process about to act: calls are entered, so that what is left is always written in one way.
    fn begin(&self, p: &Rc<Proc>, env: &Env) -> Ran<Left> {
        Ok(match &p.kind {
            ProcKind::Call(i, v) => {
                let def = &self.run.core.procs[*i];
                let env = def.params.iter().zip(self.run.each(v, env)?).fold(Env::default(), |e, (i, v)| e.with(*i, v));
                self.later(&def.body, &env)
            }
            ProcKind::Then(a, b) => Left::Then(Rc::new(self.begin(a, env)?), Rc::new(self.later(b, env))),
            ProcKind::Both(a, b) => Left::Both(Rc::new(self.begin(a, env)?), Rc::new(self.begin(b, env)?)),
            ProcKind::Under(_, q) => Left::Under(Piece(p.clone()), Rc::new(self.begin(q, env)?)),
            _ => self.later(p, env),
        })
    }

    /// A process not yet begun, with the variables it reads.
    fn later(&self, p: &Rc<Proc>, env: &Env) -> Left {
        Left::Do(Piece(p.clone()), env.only(&self.reads[&place(p)]))
    }

    /// The step, and then `b`. What was written to come after is begun only now.
    fn followed(&self, mut s: Step, b: &Rc<Left>) -> Step {
        s.to = s.to.and_then(|l| match (l, &**b) {
            (Left::Done, Left::Do(p, env)) => self.begin(&p.0, &Env::of(env)),
            (Left::Done, b) => Ok(b.clone()),
            (l, _) => Ok(Left::Then(Rc::new(l), b.clone())),
        });
        s
    }

    /// The steps of each side, and those of both together.
    fn beside(&self, a: &Rc<Left>, b: &Rc<Left>) -> Vec<Step> {
        let (left, right) = (self.steps(a, Which::All), self.steps(b, Which::All));
        let whole = |s: &Step| s.to.clone().map(Rc::new);
        let mut out = vec![];
        out.extend(left.iter().map(|s| Step { to: whole(s).map(|l| both(l, b.clone())), ..s.clone() }));
        out.extend(right.iter().map(|s| Step { to: whole(s).map(|r| both(a.clone(), r)), ..s.clone() }));
        for s in left.iter().filter(|s| !s.is_stop()) {
            for t in right.iter().filter(|t| !t.is_stop()) {
                let mut words = [s.words.clone(), t.words.clone()].concat();
                words.sort();
                let to = whole(s).and_then(|l| whole(t).map(|r| both(l, r)));
                out.push(Step { by: s.by.min(t.by), span: s.span, words, turn: vec![], to });
            }
        }
        out
    }

    fn under(&self, p: &Piece, q: &Left) -> Vec<Step> {
        let ProcKind::Under(rule, _) = &p.0.kind else { return vec![] };
        let mut all = self.steps(q, Which::All);
        all.retain_mut(|s| s.is_stop() || allowed(rule, &mut s.words));
        let still = |l| if l == Left::Done { l } else { Left::Under(p.clone(), Rc::new(l)) };
        all.into_iter().map(|s| Step { to: s.to.map(still), ..s }).collect()
    }

    // What a piece of the text can do.

    fn at_a_piece(&self, p: &Piece, env: &Env, which: Which) -> Vec<Step> {
        let home = self.whose.get(&place(&p.0)).copied();
        match home.map_or(Ok(()), |i| self.facts(i, env)) {
            Ok(()) => self.act(&p.0, env, Look { which, home }),
            Err(e) => vec![Step::stop(e)],
        }
    }

    fn facts(&self, i: Id, env: &Env) -> Ran<()> {
        for t in &self.run.core.procs[i].told {
            if let ToldKind::Fact(n, e) = &t.kind {
                if !self.run.holds(e, env)? {
                    return fault(t.span, format!("the fact `{n}` is false here"));
                }
            }
        }
        Ok(())
    }

    fn act(&self, p: &Rc<Proc>, env: &Env, look: Look) -> Vec<Step> {
        if !self.can_begin(p, look, &mut vec![]) {
            return vec![];
        }
        let steps = match &p.kind {
            ProcKind::Stop => Ok(vec![]),
            ProcKind::Word(w) => self.word(w, p.span, env).map(|s| vec![s]),
            ProcKind::Then(a, b) => Ok(self.then(a, b, env, look)),
            ProcKind::Choice(v) => Ok(v.iter().enumerate().flat_map(|(k, p)| self.turn(k, p, env, look)).collect()),
            ProcKind::Sum(..) | ProcKind::If(..) => self.chosen(p, env, look),
            ProcKind::Call(i, _) if self.comes_back(*i) => fault(p.span, format!("`{}` comes back to itself with no word on the way", self.run.core.procs[*i].name)),
            ProcKind::Call(..) | ProcKind::Both(..) | ProcKind::Under(..) => self.begin(p, env).map(|l| self.steps(&l, look.which)),
        };
        steps.unwrap_or_else(|e| vec![Step::stop(e)])
    }

    fn word(&self, w: &[(Id, Vec<E>)], span: Span, env: &Env) -> Ran<Step> {
        let mut words = w.iter().map(|(a, v)| Ok((self.run.core.acts[*a].name.clone(), self.run.each(v, env)?))).collect::<Ran<Words>>()?;
        words.sort();
        Ok(Step { by: self.by(w), span, words, turn: vec![], to: Ok(Left::Done) })
    }

    fn then(&self, a: &Rc<Proc>, b: &Rc<Proc>, env: &Env, look: Look) -> Vec<Step> {
        let rest = Rc::new(self.later(b, env));
        let answer = self.is_answer(a, b, look.home);
        let asked = |s: Step| if answer && s.by == By::Said && s.to.is_ok() { Step { by: By::Asked, ..s } } else { s };
        self.act(a, env, look).into_iter().map(|s| self.followed(asked(s), &rest)).collect()
    }

    /// The steps of the alternative `k`.
    fn turn(&self, k: usize, p: &Rc<Proc>, env: &Env, look: Look) -> Vec<Step> {
        let mut v = self.act(p, env, look);
        v.iter_mut().for_each(|s| s.turn.insert(0, k));
        v
    }

    /// `sum x: S . c -> p`: the conditions right under the `sum` say which values it takes.
    fn chosen(&self, p: &Rc<Proc>, env: &Env, look: Look) -> Ran<Vec<Step>> {
        let (vars, that, q) = choice(p);
        if let (true, ProcKind::If(c, a, b)) = (that.is_empty() && vars.is_empty(), &p.kind) {
            return Ok(if self.run.holds(c, env)? { self.turn(0, a, env, look) } else { self.turn(1, b, env, look) });
        }
        // A word that comes in brings values, other ones to each alternative that can begin with it.
        let mut all = BTreeSet::new();
        for given in brought(self.run.core, q, look.which) {
            all.extend(self.run.solve_with(&vars, &that, &given, env, p.span)?);
        }
        let with = |v: Vec<Value>| vars.iter().zip(v).fold(env.clone(), |e, (i, v)| e.with(*i, v));
        let mut out: Vec<Step> = all.into_iter().flat_map(|v| self.act(q, &with(v), look)).collect();
        // The first in the text goes first, whatever the values.
        out.sort_by(|a, b| a.turn.cmp(&b.turn));
        Ok(out)
    }

    // Which steps are looked for, and who makes them happen.

    /// Whether a step that is looked for can be the first of this process.
    fn can_begin(&self, p: &Proc, look: Look, over: &mut Vec<Id>) -> bool {
        match &p.kind {
            ProcKind::Stop => false,
            ProcKind::Word(w) => match look.which {
                Which::All => true,
                Which::Said => self.by(w) == By::Said,
                Which::Word(n, v) => matches!(&w[..], [(a, e)] if self.run.core.acts[*a].name == n && e.len() == v.len()),
            },
            ProcKind::Call(i, _) => {
                // One that comes back to itself is told so by `act`.
                over.contains(i) || {
                    over.push(*i);
                    let r = self.can_begin(&self.run.core.procs[*i].body, Look { home: Some(*i), ..look }, over);
                    over.pop();
                    r
                }
            }
            // An answer is not said unasked.
            ProcKind::Then(a, b) if matches!(look.which, Which::Said) && self.is_answer(a, b, look.home) => false,
            ProcKind::Then(a, _) | ProcKind::Sum(_, a) => self.can_begin(a, look, over),
            ProcKind::Choice(v) => v.iter().any(|p| self.can_begin(p, look, over)),
            ProcKind::If(_, a, b) => self.can_begin(a, look, over) || self.can_begin(b, look, over),
            ProcKind::Both(..) | ProcKind::Under(..) => true,
        }
    }

    fn by(&self, w: &[(Id, Vec<E>)]) -> By {
        match &self.says {
            _ if w.is_empty() => By::Said,
            Some(s) if w.iter().all(|(a, _)| s.contains(&self.run.core.acts[*a].name)) => By::Said,
            _ => By::Heard,
        }
    }

    /// A word that is ours to say, and after it all is as it was.
    fn is_answer(&self, word: &Proc, then: &Proc, home: Option<Id>) -> bool {
        matches!(&word.kind, ProcKind::Word(w) if !w.is_empty()) && home.is_some_and(|i| goes_on_as_it_was(self.run.core, then, i))
    }

    /// Whether a definition comes back to itself with no word said on the way.
    fn comes_back(&self, i: Id) -> bool {
        fn go(core: &Core, p: &Proc, i: Id, over: &mut Vec<Id>) -> bool {
            match &p.kind {
                ProcKind::Call(j, _) => {
                    *j == i || !over.contains(j) && {
                        over.push(*j);
                        go(core, &core.procs[*j].body, i, over)
                    }
                }
                ProcKind::Then(a, _) => go(core, a, i, over),
                _ => p.parts().into_iter().any(|p| go(core, p, i, over)),
            }
        }
        go(self.run.core, &self.run.core.procs[i].body, i, &mut vec![])
    }

    /// Whether a `%!` line says that this word is no harm when nothing takes it here.
    pub fn ignores(&self, l: &Left, word: &str, values: &[Value]) -> Ran<bool> {
        let (core, mut known) = (self.run.core, vec![]);
        if *l == Left::Done || !remembered(l, &mut known) {
            return Ok(false);
        }
        for t in core.procs.iter().flat_map(|p| &p.told) {
            let ToldKind::Ignored(a, with, when) = &t.kind else { continue };
            let env = Env::of(&known);
            // One that reads other variables speaks of another process.
            let of_this = told_reads(std::slice::from_ref(t)).iter().all(|i| env.get(*i).is_some());
            if core.acts[*a].name != word || core.acts[*a].sorts.len() != values.len() || !of_this {
                continue;
            }
            let Some(env) = self.run.fits(&mut with.iter().flatten().zip(values), &env)? else { continue };
            if when.as_ref().map_or(Ok(true), |w| self.run.holds(w, &env))? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// What one process alone knows, in the middle of a sequence too: of two values of one variable, the nearer. False where it is several.
fn remembered(l: &Left, out: &mut Vec<(Id, Value)>) -> bool {
    match l {
        Left::Done => true,
        Left::Do(_, known) => {
            let new: Vec<_> = known.iter().filter(|k| !out.iter().any(|o| o.0 == k.0)).cloned().collect();
            out.extend(new);
            true
        }
        Left::Then(a, b) => remembered(a, out) && remembered(b, out),
        Left::Both(..) | Left::Under(..) => false,
    }
}

fn both(a: Rc<Left>, b: Rc<Left>) -> Left {
    if *a == Left::Done && *b == Left::Done { Left::Done } else { Left::Both(a, b) }
}

/// What a word that came in says of the terms it is written with, wherever `p` can begin with it.
fn brought(core: &Core, p: &Proc, which: Which) -> Vec<Vec<(E, Value)>> {
    let Which::Word(n, v) = which else { return vec![vec![]] };
    let mut inner = vec![];
    let words = first_words(p, &mut inner);
    let same = words.iter().filter(|w| w.is_none_or(|w| core.acts[w.0].name == n && w.1.len() == v.len()));
    let terms = |w: &(Id, Vec<E>)| w.1.iter().zip(v).filter_map(|(e, v)| Some((e.clone(), v.clone()?))).collect::<Vec<_>>();
    let told = |g: &(E, Value)| !free(&g.0).iter().any(|i| inner.contains(i));
    same.map(|w| w.map_or(vec![], |w| terms(w).into_iter().filter(told).collect())).collect()
}

/// The words that a process can begin with; `None` where that is not written in it. `inner`: the variables bound before them.
fn first_words<'p>(p: &'p Proc, inner: &mut Vec<Id>) -> Vec<Option<&'p (Id, Vec<E>)>> {
    match &p.kind {
        ProcKind::Stop => vec![],
        ProcKind::Word(w) if w.len() == 1 => vec![Some(&w[0])],
        ProcKind::Then(a, _) => first_words(a, inner),
        ProcKind::Choice(v) => v.iter().flat_map(|p| first_words(p, inner)).collect(),
        ProcKind::If(_, a, b) => [first_words(a, inner), first_words(b, inner)].concat(),
        ProcKind::Sum(v, p) => {
            inner.extend(v);
            first_words(p, inner)
        }
        ProcKind::Word(_) | ProcKind::Call(..) | ProcKind::Both(..) | ProcKind::Under(..) => vec![None],
    }
}

fn first_call(p: &Rc<Proc>) -> Option<Id> {
    match &p.kind {
        ProcKind::Call(i, _) => Some(*i),
        ProcKind::Under(_, p) => first_call(p),
        _ => None,
    }
}
