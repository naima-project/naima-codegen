//! Whether the first step that fits can be done without a look at those after it: known from the form of their conditions alone.
//! It must be sure of two things. No condition after it can stop the machine; and, of a word that is heard, none of the others
//! fits too. Where it is not sure the print looks at all of them, as the meaning says.
use super::Module;
use crate::low::{has_many, Do, Low};
use core_lang::tree::{Low as Range, *};
use core_lang::walk::{calls, free, is_opened, uncast};
use std::collections::{BTreeMap, BTreeSet};
use steps::{values, Item};

/// A term as text: two with the same text have the same value.
type Key = String;

/// Something that holds.
#[derive(Clone, Debug)]
enum Fact {
    Never,
    Holds(Key, bool),
    Same(Key, Key, bool),
    Less(Key, Key),
    AtMost(Key, Key),
    /// Made by one of these constructors.
    Made(Key, BTreeSet<usize>),
    /// All of one of these.
    Either(Vec<Vec<Fact>>),
}

/// What is known on the way to a step.
#[derive(Clone, Default)]
struct Known {
    names: BTreeMap<Id, Key>,
    facts: Vec<Fact>,
    /// The terms worked out so far: once more they cannot stop.
    seen: BTreeSet<Key>,
}

/// The way through the conditions of one step.
#[derive(Clone, Copy, Default)]
struct Way {
    /// It leads nowhere, after what is known already.
    shut: bool,
    /// Before that something can stop the machine.
    stops: bool,
    /// The same inside a loop: a turn that comes later can stop too.
    stops_in_loop: bool,
}

/// How deep cases are told apart, and maps are read for what their equations say.
const DEEP: usize = 4;
const UNFOLD: usize = 2;

pub struct Settler<'m, 'c> {
    m: &'m Module<'c>,
    low: Low<'c>,
    /// The maps that give a value for all that they are given.
    total: BTreeSet<Id>,
    fresh: usize,
}

impl<'m, 'c> Settler<'m, 'c> {
    pub fn new(m: &'m Module<'c>) -> Settler<'m, 'c> {
        let by = asked(m);
        let total = by.keys().copied().collect();
        let mut s = Settler { m, low: Low::new(m.core), total, fresh: 0 };
        // All are taken for total, until nothing speaks against one that is left: only a fault met at some depth is a fault.
        let mut look: Vec<Id> = by.keys().copied().collect();
        while !look.is_empty() {
            let not: BTreeSet<Id> = look.into_iter().filter(|f| !s.is_total(*f)).collect();
            s.total.retain(|f| !not.contains(f));
            look = s.total.iter().copied().filter(|f| !by[f].is_disjoint(&not)).collect();
        }
        s
    }

    /// For the steps of one place and one word, or for those that it says by itself, in the order of the text.
    pub fn first_fits(&mut self, steps: &[usize]) -> bool {
        let m = self.m;
        let steps: Vec<&steps::Step> = steps.iter().map(|s| &m.t.steps[*s]).collect();
        let Some(first) = steps.first() else { return true };
        let heard = first.by == By::Heard;
        let came = self.low.came(first.word.as_ref().map_or(&[], |w| &m.core.acts[w.0].sorts));
        let paths: Vec<Vec<Do>> = steps.iter().map(|s| self.low.path(s, &came, vec![Do::Exists])).collect();
        for (k, s) in steps.iter().enumerate() {
            let mut known = Known::default();
            let way = self.through(&paths[k], &mut known, false);
            if way.stops_in_loop || heard && has_many(s) {
                return false;
            }
            for after in &paths[k + 1..] {
                let way = self.through(after, &mut known.clone(), false);
                if way.stops || heard && !way.shut {
                    return false;
                }
            }
        }
        true
    }

    // The way through what is done.

    /// Every door in turn. `known` grows; after several ways side by side it is what it was before them.
    fn through(&mut self, todo: &[Do], known: &mut Known, in_loop: bool) -> Way {
        let mut way = Way::default();
        let doors = todo.iter().filter(|d| !matches!(d, Do::Let(..) | Do::Lets(..))).count();
        let mut all_shut = doors > 1;
        for d in todo {
            if doors > 1 && !matches!(d, Do::Let(..) | Do::Lets(..)) {
                let one = self.door(d, &mut known.clone(), in_loop, &mut Way::default());
                // Where one of them leads to the step, those after it are not gone through.
                way = Way { shut: false, stops: way.stops || one.stops, stops_in_loop: way.stops_in_loop || one.stops };
                all_shut &= one.shut;
                continue;
            }
            let mut before = way;
            way = self.door(d, known, in_loop, &mut before);
            if way.shut {
                return way;
            }
        }
        Way { shut: way.shut || all_shut || todo.is_empty(), ..way }
    }

    fn door(&mut self, d: &Do, known: &mut Known, in_loop: bool, way: &mut Way) -> Way {
        let mut look = |s: &mut Self, e: &E, known: &mut Known| {
            if !s.is_sure(e, known) {
                way.stops = true;
                way.stops_in_loop |= in_loop;
            }
            s.worked_out(e, known);
            s.key(e, known)
        };
        let mut inner = in_loop;
        let inside = match d {
            Do::Let(i, e) => {
                let k = look(self, e, known);
                known.names.insert(*i, k);
                return *way;
            }
            Do::Lets(v, e) => {
                let keys: Vec<Key> = e.iter().map(|e| look(self, e, known)).collect();
                known.names.extend(v.iter().copied().zip(keys));
                return *way;
            }
            Do::If(c, a, b) => {
                let is = b.is_empty();
                for (part, is) in parts(c, is) {
                    look(self, &part, known);
                    let facts = self.read(&part, is, known);
                    if known.with(facts) {
                        return Way { shut: true, ..*way };
                    }
                }
                if is { a } else { b }
            }
            Do::Open(e, _, k, names, v) => {
                let key = look(self, e, known);
                known.names.extend(names.iter().enumerate().map(|(j, i)| (*i, part_of(&key, *k, j))));
                if known.with(vec![Fact::Made(key, [*k].into())]) {
                    return Way { shut: true, ..*way };
                }
                v
            }
            Do::First(e, x, l, v) => {
                let key = look(self, e, known);
                known.names.extend([(*x, format!("first({key})")), (*l, format!("rest({key})"))]);
                if known.with(vec![empty(key, false)]) {
                    return Way { shut: true, ..*way };
                }
                v
            }
            Do::Fits(i, e, v) => {
                let key = look(self, e, known);
                let key = format!("fits({:?}, {key})", self.low.sort(*i));
                known.names.insert(*i, key.clone());
                if known.with(vec![Fact::Holds(key, true)]) {
                    return Way { shut: true, ..*way };
                }
                v
            }
            Do::Each(i, e, v) => {
                look(self, e, known);
                if matches!(e.sort, Sort::Map(..)) {
                    way.stops = true;
                }
                self.any(*i, known);
                inner = true;
                v
            }
            Do::Count(i, e, _, v) => {
                look(self, e, known);
                self.any(*i, known);
                inner = true;
                v
            }
            Do::All(i, v) => {
                self.any(*i, known);
                inner = true;
                v
            }
            Do::Sorted(vars, found, then) => {
                // Another step can have the same variables, with other values.
                vars.iter().for_each(|i| drop::<Option<Key>>(known.names.remove(i)));
                // Found first, whole; only then is the rest gone through for each.
                let one = self.through(found, known, false);
                way.stops |= one.stops;
                if one.shut {
                    return Way { shut: true, ..*way };
                }
                // Several ways side by side leave nothing known of what they found.
                for i in vars {
                    if !known.names.contains_key(i) {
                        self.any(*i, known);
                    }
                }
                inner = true;
                then
            }
            Do::Near(i, _, _, v) => {
                way.stops = true;
                self.any(*i, known);
                inner = true;
                v
            }
            Do::Endless(..) => return Way { stops: true, ..*way },
            _ => return *way,
        };
        let one = self.through(inside, known, inner);
        Way { shut: one.shut, stops: way.stops || one.stops, stops_in_loop: way.stops_in_loop || one.stops_in_loop }
    }

    /// Some value of which nothing is known.
    fn any(&mut self, i: Id, known: &mut Known) {
        self.fresh += 1;
        known.names.insert(i, format!("any{}", self.fresh));
    }

    // What a condition says.

    fn read(&self, e: &E, is: bool, known: &Known) -> Vec<Fact> {
        self.read_in(e, is, known, UNFOLD)
    }
    /// `more`: how many maps may still be read, one inside the other.
    fn read_in(&self, e: &E, is: bool, known: &Known, more: usize) -> Vec<Fact> {
        let key = |e: &E| self.key(e, known);
        match &e.kind {
            Kind::Bool(b) => if *b == is { vec![] } else { vec![Fact::Never] },
            Kind::Op(Op::Not, v) => self.read_in(&v[0], !is, known, more),
            Kind::Op(op @ (Op::And | Op::Or), v) => {
                let (a, b) = (self.read_in(&v[0], is, known, more), self.read_in(&v[1], is, known, more));
                if (*op == Op::And) == is { [a, b].concat() } else { vec![Fact::Either(vec![a, b])] }
            }
            Kind::If(c, a, b) => {
                let side = |x: &E, of: bool| [self.read_in(c, of, known, more), self.read_in(x, is, known, more)].concat();
                vec![Fact::Either(vec![side(a, true), side(b, false)])]
            }
            Kind::Op(Op::Equal, v) => [self.same(&v[0], &v[1], is, known, more), self.same(&v[1], &v[0], is, known, more), vec![same(key(&v[0]), key(&v[1]), is)]].concat(),
            Kind::Op(op @ (Op::Less | Op::AtMost), v) if matches!(v[0].sort, Sort::Num(_)) => {
                let (a, b) = (key(&v[0]), key(&v[1]));
                let zero = |a: &Key, b: &Key| (is_from_0(&v[0].sort) && b == "#0").then(|| same(a.clone(), b.clone(), true));
                let from_0 = v.iter().filter(|e| is_from_0(&e.sort)).map(|e| Fact::AtMost("#0".into(), key(e))).collect::<Vec<_>>();
                let facts = match (*op == Op::Less, is) {
                    (true, true) => vec![Fact::Less(a, b)],
                    (false, false) => vec![Fact::Less(b, a)],
                    (false, true) => [vec![Fact::AtMost(a.clone(), b.clone())], zero(&a, &b).into_iter().collect()].concat(),
                    (true, false) => [vec![Fact::AtMost(b.clone(), a.clone())], zero(&b, &a).into_iter().collect()].concat(),
                };
                [facts, from_0].concat()
            }
            // One of those written, or none of them.
            Kind::Op(Op::In, v) if matches!(&uncast(&v[1]).kind, Kind::Set(_) | Kind::List(_)) && !self.m.has_map(&v[0].sort) => {
                let (Kind::Set(all) | Kind::List(all)) = &uncast(&v[1]).kind else { return vec![] };
                let one = |x: &E| [self.same(&v[0], x, is, known, more), vec![same(key(&v[0]), key(x), is)]].concat();
                let sides: Vec<Vec<Fact>> = all.iter().map(one).collect();
                [vec![Fact::Holds(key(e), is)], if is { either(sides) } else { sides.concat() }].concat()
            }
            Kind::Op(Op::In, v) if is => vec![Fact::Holds(key(e), true), empty(key(&v[1]), false)],
            Kind::Made(by, a, _) => vec![Fact::Made(key(a), self.constructors(&a.sort).filter(|k| by.contains(k) == is).collect())],
            Kind::Call(f, v) => [vec![Fact::Holds(key(e), is)], self.says(*f, v, known, more, &|e, known, more| self.read_in(e, is, known, more))].concat(),
            _ => vec![Fact::Holds(key(e), is)],
        }
    }

    /// What is known where the map has said something of which `then` gives what is known: one of its equations said it.
    fn says(&self, f: Id, v: &[E], known: &Known, more: usize, then: &dyn Fn(&E, &Known, usize) -> Vec<Fact>) -> Vec<Fact> {
        let Some(cases) = self.m.core.funs[f].cases.as_ref().filter(|_| more > 0 && !self.m.reads_state(f)) else { return vec![] };
        let one = |c: &Case| {
            let (mut inside, mut facts) = (Known { names: known.names.clone(), ..Known::default() }, vec![]);
            for (p, a) in c.with.iter().zip(v) {
                self.fits(p, self.key(a, known), &a.sort, &mut inside, &mut facts);
            }
            facts.extend(c.when.iter().flat_map(|w| self.read_in(w, true, &inside, more - 1)));
            facts.extend(then(&c.result, &inside, more - 1));
            facts
        };
        either(cases.iter().map(one).collect())
    }
    /// The value `key` fits the pattern: what that says, with the names that it gives.
    fn fits(&self, p: &Pattern, key: Key, sort: &Sort, known: &mut Known, facts: &mut Vec<Fact>) {
        match p {
            Pattern::Var(i) => drop(known.names.insert(*i, key)),
            Pattern::Is(e) => facts.push(same(key, self.key(e, known), true)),
            Pattern::Con(s, k, v) => {
                facts.push(Fact::Made(key.clone(), [*k].into()));
                for (j, (p, s)) in v.iter().zip(self.m.core.fields(*s, *k)).enumerate() {
                    self.fits(p, part_of(&key, *k, j), &s, known, facts);
                }
            }
            Pattern::First(x, l) => {
                facts.push(empty(key.clone(), false));
                let Sort::List(of) = sort else { return };
                self.fits(x, format!("first({key})"), of, known, facts);
                self.fits(l, format!("rest({key})"), sort, known, facts);
            }
        }
    }

    /// What is known of `a` when it is, or is not, what is written as `b`.
    fn same(&self, a: &E, b: &E, is: bool, known: &Known, more: usize) -> Vec<Fact> {
        if let (Kind::Call(f, v), Kind::Con(..) | Kind::Bool(_) | Kind::Num(_)) = (&uncast(a).kind, &b.kind) {
            let says = self.says(*f, v, known, more, &|e, inside, more| {
                // `b` has the names of outside.
                let to = Known { names: known.names.clone(), ..Known::default() };
                let other = same(self.key(e, inside), self.key(b, &to), is);
                [vec![other], if free(b).is_empty() { self.same(e, b, is, inside, more) } else { vec![] }].concat()
            });
            return [says, self.made_so(a, b, is, known, more)].concat();
        }
        self.made_so(a, b, is, known, more)
    }
    fn made_so(&self, a: &E, b: &E, is: bool, known: &Known, more: usize) -> Vec<Fact> {
        match &b.kind {
            // Each part is what is written there.
            Kind::Con(_, k, v) if is && !v.is_empty() => {
                let a = self.key(a, known);
                let parts = v.iter().enumerate().map(|(j, e)| same(part_of(&a, *k, j), self.key(e, known), true));
                [Fact::Made(a.clone(), [*k].into())].into_iter().chain(parts).collect()
            }
            Kind::Con(_, k, v) if is || v.is_empty() => vec![Fact::Made(self.key(a, known), self.constructors(&a.sort).filter(|j| (j == k) == is).collect())],
            Kind::List(v) | Kind::Set(v) if is && !v.is_empty() => {
                let a = self.key(a, known);
                let size = (v.len() == 1).then(|| same(size_of(&a), "#1".into(), true));
                [empty(a, false)].into_iter().chain(size).collect()
            }
            Kind::Bool(b) => self.read_in(a, *b == is, known, more),
            _ => vec![],
        }
    }
    fn constructors(&self, s: &Sort) -> std::ops::Range<usize> {
        let Sort::Name(i) = s else { return 0..0 };
        0..self.m.core.sorts[*i].cons.as_ref().map_or(0, |c| c.len())
    }

    /// The conditions of what is done, each turned round: one of them holds where it is not done.
    fn turned(&mut self, todo: &[Do], known: &mut Known, out: &mut Vec<Vec<Fact>>) -> bool {
        for d in todo {
            let inside = match d {
                Do::Let(i, e) => {
                    let k = self.key(e, known);
                    known.names.insert(*i, k);
                    continue;
                }
                Do::Says(..) => return true,
                Do::If(c, a, b) if b.is_empty() => {
                    out.push(self.read(c, false, known));
                    a
                }
                Do::Open(e, _, k, names, v) => {
                    let key = self.key(e, known);
                    known.names.extend(names.iter().enumerate().map(|(j, i)| (*i, part_of(&key, *k, j))));
                    out.push(vec![Fact::Made(key, self.constructors(&e.sort).filter(|j| j != k).collect())]);
                    v
                }
                Do::First(e, x, l, v) => {
                    let key = self.key(e, known);
                    known.names.extend([(*x, format!("first({key})")), (*l, format!("rest({key})"))]);
                    out.push(vec![empty(key, true)]);
                    v
                }
                _ => return false,
            };
            return self.turned(inside, known, out);
        }
        false
    }

    // What can stop.

    /// One equation fits, and one alone, and nothing in it can stop.
    fn is_total(&mut self, f: Id) -> bool {
        let fun = &self.m.core.funs[f];
        let Some(cases) = &fun.cases else { return true };
        let args = self.low.came(&fun.params);
        let mut ways = vec![];
        for c in cases {
            let todo = self.low.equation(c, &args, false);
            let mut known = Known::default();
            let way = self.through(&todo, &mut known, false);
            if way.stops || !way.shut && !self.is_sure(&c.result, &known) {
                return false;
            }
            ways.push((todo, known));
        }
        for (k, (_, known)) in ways.iter().enumerate() {
            if ways[k + 1..].iter().any(|(todo, _)| !self.through(todo, &mut known.clone(), false).shut) {
                return false;
            }
        }
        let mut none = vec![];
        for (todo, _) in &ways {
            let mut turned = vec![];
            if !self.turned(todo, &mut Known::default(), &mut turned) {
                return false;
            }
            none.push(Fact::Either(turned));
        }
        clash(&none, DEEP)
    }

    /// Whether working out this term cannot stop the machine.
    fn is_sure(&mut self, e: &E, known: &Known) -> bool {
        if known.seen.contains(&self.key(e, known)) {
            return true;
        }
        let m = self.m;
        match &e.kind {
            Kind::Var(_) | Kind::Bool(_) | Kind::Num(_) => true,
            Kind::List(v) | Kind::Set(v) | Kind::Con(_, _, v) => self.all_sure(v, known),
            Kind::Field(by, a, _) => {
                let others = self.constructors(&a.sort).filter(|k| !by.iter().any(|b| b.0 == *k)).collect::<BTreeSet<_>>();
                self.is_sure(a, known) && (others.is_empty() || known.excludes(Fact::Made(self.key(a, known), others)))
            }
            Kind::Made(_, a, _) => self.is_sure(a, known),
            Kind::Call(f, v) => self.total.contains(f) && !m.reads_state(*f) && self.all_sure(v, known),
            Kind::Op(op, v) => self.is_sure_sign(*op, v, e, known),
            Kind::Cast(a) => {
                let is_wide_enough = match (&a.sort, &e.sort) {
                    (Sort::Num(from), Sort::Num(to)) => from == to || to.low == Range::Int || from.low != Range::Int && (to.low != Range::Pos || from.low == Range::Pos) && (to.wide || !from.wide),
                    _ => true,
                };
                is_wide_enough && self.is_sure(a, known)
            }
            Kind::If(c, a, b) => self.is_sure(c, known) && self.is_sure_after(a, c, true, known) && self.is_sure_after(b, c, false, known),
            Kind::Let(i, a, b) => {
                let mut inside = known.clone();
                inside.names.insert(*i, self.key(a, known));
                self.is_sure(a, known) && self.is_sure(b, &inside)
            }
            Kind::Some(v, b) => self.is_sure_search(v, b, Do::Exists, known),
            Kind::Such(i, b) => self.is_sure_search(&[*i], b, Do::Found(vec![*i]), known),
            // A fault in it is kept in it, and met where it is read.
            Kind::Map(..) => true,
            Kind::At(..) | Kind::Put(..) => false,
        }
    }
    fn all_sure(&mut self, v: &[E], known: &Known) -> bool {
        v.iter().all(|e| self.is_sure(e, known))
    }
    fn is_sure_after(&mut self, e: &E, c: &E, is: bool, known: &Known) -> bool {
        let mut inside = known.clone();
        inside.with(self.read(c, is, known)) || self.is_sure(e, &inside)
    }
    fn is_sure_search(&mut self, vars: &[Id], that: &E, then: Do, known: &Known) -> bool {
        let todo = self.low.search(vars, that, then);
        !self.through(&todo, &mut known.clone(), false).stops
    }

    fn is_sure_sign(&mut self, op: Op, v: &[E], e: &E, known: &Known) -> bool {
        let m = self.m;
        let key = |k: usize| self.key(&v[k], known);
        let is_there = match op {
            Op::And => return self.is_sure(&v[0], known) && self.is_sure_after(&v[1], &v[0], true, known),
            Op::Or => return self.is_sure(&v[0], known) && self.is_sure_after(&v[1], &v[0], false, known),
            Op::Not | Op::Size | Op::Union | Op::Minus | Op::Meet | Op::Join | Op::First | Op::Last => true,
            Op::Equal => !m.has_map(&v[0].sort),
            Op::Less => !m.has_set(&v[0].sort),
            Op::AtMost => !m.has_set(&v[0].sort) || matches!(v[0].sort, Sort::Set(..)),
            Op::In => !matches!(v[1].sort, Sort::List(_)) || !m.has_map(&v[0].sort),
            Op::Max | Op::Min => v.iter().all(|x| x.sort == e.sort),
            Op::Take => is_from_0(&e.sort) && v.iter().all(|x| x.sort == e.sort) && !matches!(e.sort, Sort::Num(n) if n.low == Range::Pos) && known.excludes(Fact::Less(key(0), key(1))),
            Op::Head | Op::Tail | Op::End | Op::Front | Op::Pick => known.excludes(empty(key(0), true)),
            Op::Add | Op::Times | Op::Div | Op::Mod | Op::Nth => false,
        };
        is_there && self.all_sure(v, known)
    }

    /// The parts of a term that were worked out with it, whatever its values.
    fn worked_out(&self, e: &E, known: &mut Known) {
        let key = self.key(e, known);
        known.seen.insert(key);
        match &e.kind {
            Kind::List(v) | Kind::Set(v) | Kind::Con(_, _, v) | Kind::Call(_, v) => v.iter().for_each(|e| self.worked_out(e, known)),
            Kind::Op(Op::And | Op::Or, v) => self.worked_out(&v[0], known),
            // The parts were read only if the constructor was the same.
            Kind::Op(Op::Equal, v) => v.iter().filter(|e| !is_opened(e)).for_each(|e| self.worked_out(e, known)),
            Kind::Op(_, v) => v.iter().for_each(|e| self.worked_out(e, known)),
            Kind::Field(_, a, _) | Kind::Made(_, a, _) | Kind::Cast(a) | Kind::If(a, _, _) | Kind::Let(_, a, _) => self.worked_out(a, known),
            Kind::At(f, v) => [std::slice::from_ref(f), v].concat().iter().for_each(|e| self.worked_out(e, known)),
            Kind::Put(f, k, v) => [std::slice::from_ref(f), k, std::slice::from_ref(v)].concat().iter().for_each(|e| self.worked_out(e, known)),
            _ => {}
        }
    }

    // Terms as text.

    fn key(&self, e: &E, known: &Known) -> Key {
        let all = |v: &[E]| v.iter().map(|e| self.key(e, known)).collect::<Vec<_>>().join(", ");
        // Inside it the variable is its own.
        let bound = |v: &[Id], b: &E| {
            let mut inside = Known { names: known.names.clone(), ..Known::default() };
            v.iter().for_each(|i| drop(inside.names.remove(i)));
            self.key(b, &inside)
        };
        match &e.kind {
            Kind::Var(i) => known.names.get(i).cloned().unwrap_or_else(|| format!("v{i}")),
            Kind::Bool(b) => format!("#{b}"),
            Kind::Num(n) => format!("#{n}"),
            Kind::List(v) | Kind::Set(v) if v.is_empty() => EMPTY.into(),
            Kind::List(v) => format!("[{}]", all(v)),
            Kind::Set(v) => format!("{{{}}}", all(v)),
            Kind::Con(s, k, v) if v.is_empty() => format!("#{s}.{k}"),
            Kind::Con(s, k, v) => {
                let v: Vec<Key> = v.iter().map(|e| self.key(e, known)).collect();
                // Made of what is known whole, it is known whole.
                format!("{}{s}.{k}({})", if v.iter().all(|k| is_one(k)) { "#" } else { "" }, v.join(", "))
            }
            Kind::Op(Op::Size, v) => size_of(&self.key(&v[0], known)),
            Kind::Field(by, a, n) => match &by[..] {
                [(k, j)] => part_of(&self.key(a, known), *k, *j),
                _ => format!("{n}({})", self.key(a, known)),
            },
            Kind::Made(by, a, _) => format!("made{by:?}({})", self.key(a, known)),
            Kind::Call(f, v) => format!("f{f}({})", all(v)),
            Kind::Op(op, v) => format!("{op:?}<{:?}>({})", e.sort, all(v)),
            // The same value, where there is one.
            Kind::Cast(a) => self.key(a, known),
            Kind::If(c, a, b) => format!("if({})", all(&[c.clone(), a.clone(), b.clone()])),
            Kind::Let(i, a, b) => {
                let mut inside = Known { names: known.names.clone(), ..Known::default() };
                inside.names.insert(*i, self.key(a, known));
                self.key(b, &inside)
            }
            Kind::Some(v, b) => format!("some{v:?}({})", bound(v, b)),
            Kind::Such(i, b) => format!("such{i}({})", bound(&[*i], b)),
            Kind::Map(v, b) => format!("map{v:?}({})", bound(v, b)),
            Kind::At(f, k) => format!("at({}; {})", self.key(f, known), all(k)),
            Kind::Put(f, k, v) => format!("put({}; {}; {})", self.key(f, known), all(k), self.key(v, known)),
        }
    }
}

const EMPTY: &str = "#[]";

/// Whether this is the text of one value: two such texts are two values.
fn is_one(k: &str) -> bool {
    k.starts_with('#')
}
fn size_of(key: &str) -> Key {
    format!("size({key})")
}
/// One of these: those that cannot be are left out, and of one alone there is no choice.
fn either(mut sides: Vec<Vec<Fact>>) -> Vec<Fact> {
    sides.retain(|s| !clash(s, 1));
    match sides.len() {
        0 => vec![Fact::Never],
        1 => sides.remove(0),
        _ => vec![Fact::Either(sides)],
    }
}
fn part_of(key: &str, k: usize, j: usize) -> Key {
    // A part of a value that is known is not itself written as one.
    format!("{}{key}.{k}.{j}", if is_one(key) { "of " } else { "" })
}
fn empty(key: Key, is: bool) -> Fact {
    same(key, EMPTY.into(), is)
}
fn same(a: Key, b: Key, is: bool) -> Fact {
    if a <= b { Fact::Same(a, b, is) } else { Fact::Same(b, a, is) }
}
fn is_from_0(s: &Sort) -> bool {
    matches!(s, Sort::Num(n) if n.low != Range::Int)
}

/// What is looked at one after the other, each with what it must be.
fn parts(e: &E, is: bool) -> Vec<(E, bool)> {
    match &e.kind {
        Kind::Op(Op::Not, v) => parts(&v[0], !is),
        Kind::Op(op @ (Op::And | Op::Or), v) if (*op == Op::And) == is => [parts(&v[0], is), parts(&v[1], is)].concat(),
        _ => vec![(e.clone(), is)],
    }
}

impl Known {
    /// These hold too; whether that cannot be.
    fn with(&mut self, facts: Vec<Fact>) -> bool {
        self.facts.extend(facts);
        clash(&self.facts, DEEP)
    }
    fn excludes(&self, f: Fact) -> bool {
        clash(&[&self.facts[..], &[f]].concat(), DEEP)
    }
}

/// Whether these cannot all hold. `false` says nothing.
fn clash(facts: &[Fact], deep: usize) -> bool {
    let names = Alike::of(facts);
    if names.differ {
        return true;
    }
    let facts: &[Fact] = &facts.iter().map(|f| names.of_fact(f)).collect::<Vec<_>>();
    if out_of_bounds(facts) {
        return true;
    }
    let mut made: BTreeMap<&Key, BTreeSet<usize>> = BTreeMap::new();
    for f in facts {
        match f {
            Fact::Never => return true,
            Fact::Same(a, b, false) if a == b => return true,
            Fact::Made(k, by) => {
                let left = made.entry(k).or_insert_with(|| by.clone());
                left.retain(|x| by.contains(x));
                if left.is_empty() {
                    return true;
                }
            }
            _ => {}
        }
    }
    if facts.iter().enumerate().any(|(k, a)| facts[..k].iter().any(|b| excludes(a, b) || excludes(b, a))) {
        return true;
    }
    let is_open = |f: &Fact| matches!(f, Fact::Either(v) if v.len() < 2 || deep > 0);
    let Some(k) = facts.iter().position(is_open) else { return false };
    let Fact::Either(sides) = &facts[k] else { return false };
    let others = [&facts[..k], &facts[k + 1..]].concat();
    // Of one side there is no choice.
    let deep = if sides.len() > 1 { deep - 1 } else { deep };
    sides.iter().all(|side| clash(&[&others[..], side].concat(), deep))
}

/// The terms that have one value, as far as is said, under one name: that of the value itself, where it is known.
#[derive(Default)]
struct Alike {
    to: BTreeMap<Key, Key>,
    /// Two values are said to be one.
    differ: bool,
}

impl Alike {
    fn of(facts: &[Fact]) -> Alike {
        let mut all = Alike::default();
        for f in facts {
            match f {
                Fact::Holds(k, is) => all.join(k, if *is { "#true" } else { "#false" }),
                Fact::Same(a, b, true) => {
                    all.join(a, b);
                    for (x, y) in [(a, b), (b, a)] {
                        if x == EMPTY {
                            all.join(&size_of(y), "#0");
                        }
                    }
                }
                _ => {}
            }
        }
        // Of two truth values that are not the same, one says the other.
        for f in facts {
            if let Fact::Same(a, b, false) = f {
                for (x, y) in [(a, b), (b, a)] {
                    match all.name(x).as_str() {
                        "#true" => all.join(y, "#false"),
                        "#false" => all.join(y, "#true"),
                        _ => {}
                    }
                }
            }
        }
        all
    }
    fn name(&self, k: &str) -> Key {
        let mut k = k;
        while let Some(to) = self.to.get(k) {
            k = to;
        }
        k.to_string()
    }
    fn join(&mut self, a: &str, b: &str) {
        let (a, b) = (self.name(a), self.name(b));
        if a == b {
            return;
        }
        self.differ |= is_one(&a) && is_one(&b);
        let (from, to) = if is_one(&a) { (b, a) } else { (a, b) };
        self.to.insert(from, to);
    }
    fn of_fact(&self, f: &Fact) -> Fact {
        let name = |k: &Key| self.name(k);
        match f {
            Fact::Same(a, b, false) => same(name(a), name(b), false),
            Fact::Less(a, b) => Fact::Less(name(a), name(b)),
            Fact::AtMost(a, b) => Fact::AtMost(name(a), name(b)),
            Fact::Made(k, by) => {
                let k = name(k);
                // Of a value that is known it is known who made it.
                let maker = k.strip_prefix('#').and_then(|k| k.split_once('.')).and_then(|x| x.1.split('(').next()?.parse::<usize>().ok());
                if maker.is_some_and(|m| !by.contains(&m)) { Fact::Never } else { Fact::Made(k, by.clone()) }
            }
            // What is said of these is in the names; inside a choice nothing is changed.
            _ => f.clone(),
        }
    }
}

/// Whether a number must be more than it may be.
fn out_of_bounds(facts: &[Fact]) -> bool {
    let number = |k: &Key| k.strip_prefix('#').and_then(|k| k.parse::<u128>().ok());
    let mut bounds: BTreeMap<&Key, (u128, u128)> = BTreeMap::new();
    for f in facts {
        let (a, b, more) = match f {
            Fact::Less(a, b) => (a, b, 1),
            Fact::AtMost(a, b) => (a, b, 0),
            _ => continue,
        };
        match (number(a), number(b)) {
            (Some(a), Some(b)) if a.saturating_add(more) > b => return true,
            (Some(a), None) => {
                let low = &mut bounds.entry(b).or_insert((0, u128::MAX)).0;
                *low = (*low).max(a.saturating_add(more));
            }
            (None, Some(b)) => {
                // Below 0 there may be others.
                let Some(b) = b.checked_sub(more) else { continue };
                let high = &mut bounds.entry(a).or_insert((0, u128::MAX)).1;
                *high = (*high).min(b);
            }
            _ => {}
        }
    }
    bounds.values().any(|(low, high)| low > high)
}

fn excludes(a: &Fact, b: &Fact) -> bool {
    match (a, b) {
        (Fact::Holds(a, x), Fact::Holds(b, y)) => a == b && x != y,
        (Fact::Same(a, b, x), Fact::Same(c, d, y)) if x != y => a == c && b == d,
        // One value is not two others.
        (Fact::Same(a, b, true), Fact::Same(c, d, true)) => [(a, b), (b, a)].iter().any(|(a, b)| [(c, d), (d, c)].iter().any(|(c, d)| a == c && is_one(b) && is_one(d) && b != d)),
        (Fact::Less(a, b), Fact::Less(c, d) | Fact::AtMost(c, d)) => a == d && b == c,
        (Fact::Less(a, b), Fact::Same(c, d, true)) => a == c && b == d || a == d && b == c,
        _ => false,
    }
}

/// The maps that the conditions of the steps ask, and those that these ask in turn, each with those that it asks itself.
fn asked(m: &Module) -> BTreeMap<Id, BTreeSet<Id>> {
    let mut next = BTreeSet::new();
    for s in &m.t.steps {
        values(&s.word).iter().for_each(|e| calls(e, &mut next));
        for i in &s.path {
            match i {
                Item::When(e, _) => calls(e, &mut next),
                Item::Let(_, v) | Item::Choose { that: v, .. } => v.iter().for_each(|e| calls(e, &mut next)),
            }
        }
    }
    let mut by = BTreeMap::new();
    while let Some(f) = next.pop_first() {
        let mut own = BTreeSet::new();
        for c in m.core.funs[f].cases.iter().flatten() {
            let with = c.with.iter().filter_map(|p| if let Pattern::Is(e) = p { Some(e) } else { None });
            with.chain(&c.when).chain([&c.result]).for_each(|e| calls(e, &mut own));
        }
        by.insert(f, own.clone());
        next.extend(own.into_iter().filter(|f| !by.contains_key(f)));
    }
    by
}
