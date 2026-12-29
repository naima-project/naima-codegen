//! From a process of CORE to its table: each place that the machine can be in, and from it every way to the next word.
use crate::plan;
use crate::table::*;
use core_lang::tree::*;
use core_lang::walk::{choice, free, goes_on_as_it_was, told_reads};
use std::collections::BTreeSet;
use std::rc::Rc;
use text::source::{Message, Span};

pub fn machine(m: &Machine) -> Table<'_> {
    table(&m.core, m.process, m.start.as_deref())
}

/// The table of one machine. A process that is no machine alone, as `P || Q`, is refused.
pub fn table<'c>(core: &'c Core, proc: Id, start: Option<&[E]>) -> Table<'c> {
    build(core, proc, start, None)
}

/// Local transitions before role classification, input planning or fusion.
/// Each occurrence of a process in a composition has its own state.
pub struct Offer {
    pub at: usize,
    pub span: Span,
    pub path: Vec<Item>,
    pub actions: Vec<(Id, Vec<E>)>,
    pub next: Next,
    /// The process that the one of the place went on as, with nothing else to choose on the way, and where on the path its values are.
    pub as_one: Option<(Id, usize)>,
}

/// What is left after an offer.
pub enum Next {
    End,
    /// To this place, whose variables get these values.
    Go(usize, Vec<E>),
    /// Processes side by side, in place of the one that made the step.
    Fork(Rc<Proc>),
}

/// Whether a process is several, side by side, as soon as it is there.
pub fn forks(core: &Core, p: &Proc) -> bool {
    fn go(core: &Core, p: &Proc, over: &mut BTreeSet<Id>) -> bool {
        match &p.kind {
            ProcKind::Both(..) | ProcKind::Under(..) => true,
            ProcKind::Call(i, _) => over.insert(*i) && go(core, &core.procs[*i].body, over),
            ProcKind::If(_, a, b) => go(core, a, over) || go(core, b, over),
            _ => false,
        }
    }
    go(core, p, &mut BTreeSet::new())
}

pub fn offers(core: &Core, proc: Id) -> (Table<'_>, Vec<Offer>) {
    let mut out = Vec::new();
    let places = build(core, proc, None, Some(&mut out));
    (places, out)
}

fn build<'c>(core: &'c Core, proc: Id, start: Option<&[E]>, offers: Option<&mut Vec<Offer>>) -> Table<'c> {
    let def = &core.procs[proc];
    let mut m = Maker { offers, from: vec![], at: 0, t: Table { core, places: vec![], steps: vec![], start: None, proc, messages: vec![] }, says: def.says.as_deref().unwrap_or(&[]) };
    m.place(vec![def.body.clone()], def.span);
    m.t.start = start.map(|v| {
        let value = |i: &Id| def.params.iter().position(|p| p == i).map(|k| v[k].clone());
        m.t.places[0].vars.iter().filter_map(value).collect()
    });
    let mut at = 0;
    while at < m.t.places.len() {
        m.at = at;
        let from = m.t.steps.len();
        let left = m.t.places[at].left.clone();
        m.ways(&left, &Way { at, path: vec![], inside: vec![], chose: false, as_one: None });
        m.t.places[at].steps = from..m.t.steps.len();
        at += 1;
    }
    m.t
}

struct Maker<'c, 'a> {
    offers: Option<&'a mut Vec<Offer>>,
    /// Of each place, the one that it was first reached from; and the place whose ways are gone now.
    from: Vec<usize>,
    at: usize,
    t: Table<'c>,
    /// What the machine says by itself.
    says: &'c [String],
}

/// One thing to do after the other.
type Left = [Rc<Proc>];

/// How far a step has come: from which place, through what, and inside which processes entered with no word.
struct Way {
    at: usize,
    path: Vec<Item>,
    inside: Vec<Id>,
    /// Whether something else could have been chosen.
    chose: bool,
    as_one: Option<(Id, usize)>,
}

impl Way {
    fn through(&self, i: Item) -> Way {
        Way { at: self.at, path: [&self.path[..], &[i]].concat(), inside: self.inside.clone(), ..*self }
    }
    fn into(mut self, i: Id) -> Way {
        self.inside.push(i);
        self
    }
}

fn before(p: &Rc<Proc>, rest: &Left) -> Vec<Rc<Proc>> {
    [std::slice::from_ref(p), rest].concat()
}

fn is_same(a: &Left, b: &Left) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| Rc::ptr_eq(a, b))
}

impl Maker<'_, '_> {
    // From a place to the next word.

    /// Every way for the first of `left` to begin; the others come after it.
    fn ways(&mut self, left: &Left, way: &Way) {
        let Some((p, rest)) = left.split_first() else { return };
        match &p.kind {
            ProcKind::Stop => {}
            ProcKind::Word(w) if self.offers.is_some() => {
                let next = self.next(rest, p.span);
                if let Some(out) = &mut self.offers {
                    out.push(Offer { at: way.at, span: p.span, path: way.path.clone(), actions: w.clone(), next, as_one: way.as_one });
                }
            }
            ProcKind::Word(w) if w.len() < 2 => self.step(p.span, w.first(), rest, way),
            ProcKind::Then(a, b) => self.ways(&before(a, &before(b, rest)), way),
            ProcKind::Choice(v) => {
                let way = Way { chose: true, path: way.path.clone(), inside: way.inside.clone(), ..*way };
                v.iter().for_each(|p| self.ways(&before(p, rest), &way));
            }
            ProcKind::Sum(..) | ProcKind::If(..) => self.choose(p, rest, way),
            ProcKind::Call(i, v) => self.enter(p.span, *i, v, rest, way),
            ProcKind::Both(..) | ProcKind::Under(..) if self.offers.is_some() => {
                self.t.messages.push(Message::refused(p.span, "processes side by side where a process has to choose, or before something else in a sequence", "an action before them, and nothing after"));
            }
            ProcKind::Word(_) | ProcKind::Both(..) | ProcKind::Under(..) => {
                self.t.messages.push(Message::refused(p.span, "several processes, or words said at once, in what is to be one machine", "a machine for each process; the wiring joins them"));
            }
        }
    }

    fn step(&mut self, span: Span, w: Option<&(Id, Vec<E>)>, rest: &Left, way: &Way) {
        let by = match self.is_ours(w) {
            true if w.is_some() && self.is_as_it_was(rest, way) => By::Asked,
            true => By::Said,
            false => By::Heard,
        };
        let word = w.cloned();
        let then = self.then(rest, span);
        let read: BTreeSet<Id> = values(&word).iter().flat_map(free).chain(then.reads()).collect();
        let mut keeps: Vec<Id> = vec![];
        for i in way.path.iter().flat_map(Item::binds) {
            if read.contains(i) && !keeps.contains(i) {
                keeps.push(*i);
            }
        }
        let (path, needs) = plan::path(self.t.core, &self.t.places[way.at].vars, &way.path, values(&word), by);
        self.t.steps.push(Step { span, at: way.at, by, path, word, needs, then, keeps });
    }

    fn is_ours(&self, w: Option<&(Id, Vec<E>)>) -> bool {
        w.is_none_or(|(a, _)| self.says.contains(&self.t.core.acts[*a].name))
    }

    /// Whether what is left leads back to the place it came from, with nothing changed: only from the whole of a process.
    fn is_as_it_was(&self, rest: &Left, way: &Way) -> bool {
        let home = &self.t.places[way.at].left;
        let Some((first, after)) = rest.split_first() else { return false };
        way.inside.is_empty() && is_same(after, &home[1..]) && self.whose(&home[0]).is_some_and(|i| goes_on_as_it_was(self.t.core, first, i))
    }

    fn choose(&mut self, p: &Rc<Proc>, rest: &Left, way: &Way) {
        let (vars, that, under) = choice(p);
        if let (true, ProcKind::If(c, a, b)) = (vars.is_empty() && that.is_empty(), &p.kind) {
            self.ways(&before(a, rest), &way.through(Item::When(c.clone(), true)));
            self.ways(&before(b, rest), &way.through(Item::When(c.clone(), false)));
            return;
        }
        let chose = way.chose || !vars.is_empty();
        let item = Item::Choose { vars, that, finds: vec![], span: p.span };
        self.ways(&before(under, rest), &Way { chose, ..way.through(item) });
    }

    fn enter(&mut self, span: Span, i: Id, values: &[E], rest: &Left, way: &Way) {
        let def = &self.t.core.procs[i];
        if way.inside.contains(&i) || self.t.places[way.at].of == Some(i) && rest.is_empty() {
            self.t.messages.push(Message::fault(span, format!("`{}` comes back to itself with no word on the way", def.name), "a word before the call"));
            return;
        }
        let as_one = if way.chose || !rest.is_empty() { way.as_one } else { Some((i, way.path.len())) };
        let way = way.through(Item::Let(def.params.clone(), values.to_vec())).into(i);
        self.ways(&before(&def.body, rest), &Way { as_one, ..way });
    }

    // After the word.

    /// The same of an offer: nothing is done but the word itself.
    fn next(&mut self, left: &Left, span: Span) -> Next {
        let Some((p, rest)) = left.split_first() else { return Next::End };
        match &p.kind {
            ProcKind::Then(a, b) => self.next(&before(a, &before(b, rest)), span),
            _ if forks(self.t.core, p) => {
                if !rest.is_empty() {
                    self.t.messages.push(Message::refused(p.span, "something to do after processes side by side", "the processes last; an action that they do together can begin what follows"));
                }
                Next::Fork(p.clone())
            }
            _ => match self.then(left, span) {
                Then::Go(k, v) => Next::Go(k, v),
                _ => Next::End,
            },
        }
    }

    /// What is done at once: all that this machine says, up to where it has to wait or to choose.
    fn then(&mut self, left: &Left, span: Span) -> Then {
        let Some((p, rest)) = left.split_first() else { return Then::End };
        let core = self.t.core;
        match &p.kind {
            ProcKind::Word(w) if self.offers.is_none() && w.len() < 2 && self.is_ours(w.first()) => Then::Say(p.span, w.first().cloned(), Box::new(self.then(rest, p.span))),
            ProcKind::Then(a, b) => self.then(&before(a, &before(b, rest)), p.span),
            ProcKind::If(c, a, b) if self.offers.is_none() && !matches!(a.kind, ProcKind::Stop) && !matches!(b.kind, ProcKind::Stop) => {
                let mut side = |p: &Rc<Proc>| Box::new(self.then(&before(p, rest), p.span));
                Then::If(c.clone(), side(a), side(b))
            }
            ProcKind::Call(i, v) => {
                let def = &core.procs[*i];
                let given = |i: Id| def.params.iter().position(|p| *p == i).map(|k| v[k].clone());
                self.go(before(&def.body, rest), p.span, |i| given(i).unwrap_or_else(|| core.read(i, p.span)))
            }
            _ => self.go(left.to_vec(), span, |i| core.read(i, p.span)),
        }
    }

    fn go(&mut self, left: Vec<Rc<Proc>>, span: Span, value: impl Fn(Id) -> E) -> Then {
        let k = self.place(left, span);
        Then::Go(k, self.t.places[k].vars.iter().map(|i| value(*i)).collect())
    }

    // Places.

    /// The place where this is left to do.
    fn place(&mut self, left: Vec<Rc<Proc>>, span: Span) -> usize {
        if let Some(k) = self.t.places.iter().position(|p| is_same(&p.left, &left)) {
            return k;
        }
        // On the way here the same was to do, with less after it: so it would grow for ever.
        let grows = |k: usize| {
            let p = &self.t.places[k].left;
            p.len() < left.len() && p.first().zip(left.first()).is_some_and(|(a, b)| Rc::ptr_eq(a, b)) && is_same(&p[1..], &left[left.len() - p.len() + 1..])
        };
        let mut way = (!self.t.places.is_empty()).then_some(self.at);
        while let Some(k) = way.filter(|_| self.offers.is_some()) {
            if grows(k) {
                self.t.messages.push(Message::refused(span, "a process that calls itself, each time with more to do after", "the call last"));
                return 0;
            }
            way = (k > 0).then(|| self.from[k]);
        }
        let first = left.first().and_then(|p| self.whose(p));
        let reads: Vec<BTreeSet<Id>> = left.iter().map(|p| self.reads(p)).collect();
        if let Some(def) = first.map(|i| &self.t.core.procs[i]) {
            if reads[1..].iter().any(|v| def.params.iter().any(|i| v.contains(i))) {
                self.t.messages.push(Message::refused(span, format!("`{}` calls itself, and has something to do after", def.name), "the call last, and what is left to do in its parameters"));
                return 0;
            }
        }
        let name = self.name(left.iter().find_map(|p| self.whose(p)).unwrap_or(self.t.proc));
        let vars = reads.into_iter().flatten().collect::<BTreeSet<Id>>().into_iter().collect();
        self.from.push(self.at);
        self.t.places.push(Place { name, vars, of: first.filter(|_| left.len() == 1), steps: 0..0, left });
        self.t.places.len() - 1
    }

    /// The name of the process, with a number where a place has that name already.
    fn name(&self, i: Id) -> String {
        let name = &self.t.core.procs[i].name;
        let numbered = (2..).map(|n| format!("{name}_{n}"));
        let mut names = std::iter::once(name.clone()).chain(numbered);
        names.find(|n| !self.t.places.iter().any(|p| p.name == *n)).unwrap_or_default()
    }

    /// The definition whose whole body this is.
    fn whose(&self, p: &Rc<Proc>) -> Option<Id> {
        self.t.core.procs.iter().position(|d| Rc::ptr_eq(&d.body, p))
    }

    /// The variables that a process reads; a whole definition also those of its facts.
    fn reads(&self, p: &Rc<Proc>) -> BTreeSet<Id> {
        let facts = self.whose(p).map_or(vec![], |i| told_reads(&self.t.core.procs[i].told));
        p.reads().into_iter().chain(facts).collect()
    }
}
