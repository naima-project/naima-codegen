//! Where the values of variables come from: from conditions to finds, in the order in which they are to be done. It is the
//! search of `meaning`, decided before anything runs.
use crate::table::Item;
use core_lang::elsewhere::{bounded, Near};
use core_lang::implied::{implied, Seen};
use core_lang::tree::*;
use core_lang::walk::{conjuncts, finite, free, inside, reads_back, uncast};

#[derive(Clone, Debug)]
pub enum Find {
    /// Goes on only where this holds.
    Test(E),
    /// The value that came with the word at this place is written as this term, which gives its variables.
    Came(usize, E),
    /// The same, for a question: only when that value was given.
    Asked(usize, E),
    /// Each value of `from`, written as the term `of`, which gives its variables.
    Each { how: How, of: E, from: E },
    /// The variables of an `exists` are looked for together with the others.
    Some(Vec<Id>),
    /// Every value of its sort.
    All(Id),
    /// Each of the keys that the conditions tell from the others. The term is what the conditions are for any other: when it is
    /// true the values that are meant have no end.
    Near(Id, Vec<Near>, E),
    /// Any of these ways.
    Either(Vec<Vec<Find>>),
    /// Nothing says of which finite set this variable is.
    Endless(Id),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum How {
    In,
    Equal,
    Less,
    AtMost,
}

/// The path with its finds, and the arguments that a question must bring. `known` are the variables of the place.
pub fn path(core: &Core, known: &[Id], path: &[Item], args: &[E], by: By) -> (Vec<Item>, Vec<usize>) {
    let planned = |needs: &[usize]| {
        let arg = |(k, e): (usize, &E)| Arg { at: k, term: e.clone(), always: by == By::Heard || needs.contains(&k) };
        let args = if by == By::Said { vec![] } else { args.iter().enumerate().map(arg).collect() };
        items(core, known, path, &args)
    };
    let mut needs: Vec<usize> = vec![];
    loop {
        let done = planned(&needs);
        // One value more is asked for, the first that helps; when none does, the path stays without an end.
        let helps = |k: &usize| !needs.contains(k) && ends(&planned(&[&needs[..], &[*k]].concat())) < ends(&done);
        match (0..args.len()).filter(|_| by == By::Asked && ends(&done) > 0).find(helps) {
            Some(k) => needs.push(k),
            None => return (done, needs),
        }
    }
}

/// A search on its own: of `exists`, or of a set. Every variable that is not one of `vars` is known.
pub fn search(core: &Core, vars: &[Id], that: &[E]) -> Vec<Find> {
    let mut known: Vec<Id> = that.iter().flat_map(free).collect();
    known.retain(|i| !vars.contains(i));
    find(core, &known, vars, that, &[])
}

/// The variables for which no way is found.
pub fn endless(f: &[Find]) -> Vec<Id> {
    let of = |f: &Find| match f {
        Find::Endless(i) => vec![*i],
        Find::Either(v) => v.iter().flat_map(|v| endless(v)).collect(),
        _ => vec![],
    };
    f.iter().flat_map(of).collect()
}

/// Of variables, constructors and collections of them alone.
fn never_stops(e: &E) -> bool {
    matches!(e.kind, Kind::Var(_) | Kind::Bool(_) | Kind::Num(_) | Kind::Con(..) | Kind::List(_) | Kind::Set(_)) && inside(e).into_iter().all(never_stops)
}

fn ends(path: &[Item]) -> usize {
    path.iter().map(|i| if let Item::Choose { finds, .. } = i { endless(finds).len() } else { 0 }).sum()
}

fn items(core: &Core, known: &[Id], path: &[Item], args: &[Arg]) -> Vec<Item> {
    let mut known = known.to_vec();
    let mut item = |i: &Item| {
        let mut i = i.clone();
        if let Item::Choose { vars, that, finds, .. } = &mut i {
            *finds = find(core, &known, vars, that, args);
        }
        known.extend(i.binds());
        i
    };
    path.iter().map(&mut item).collect()
}

/// A value of the word: its place, how it is written, and whether it always comes, or only when it is asked with.
#[derive(Clone)]
struct Arg {
    at: usize,
    term: E,
    always: bool,
}

fn find(core: &Core, known: &[Id], vars: &[Id], that: &[E], args: &[Arg]) -> Vec<Find> {
    let mut s = Search { core, bound: [known, vars].concat(), open: vars.to_vec(), args: args.to_vec(), todo: that.iter().flat_map(conjuncts).collect(), seen: vec![], out: vec![] };
    s.came();
    s.asked();
    s.go();
    s.out
}

#[derive(Clone)]
struct Search<'c> {
    core: &'c Core,
    /// Every variable that means something here, and which of them have no value yet.
    bound: Vec<Id>,
    open: Vec<Id>,
    args: Vec<Arg>,
    todo: Vec<E>,
    seen: Vec<Seen>,
    out: Vec<Find>,
}

impl Search<'_> {
    fn go(&mut self) {
        loop {
            // Nothing can be meant, whatever the others are.
            if let Some(e) = self.todo.iter().find(|e| matches!(e.kind, Kind::Bool(false))) {
                self.out.push(Find::Test(e.clone()));
                self.open.clear();
                return;
            }
            if self.a_test() {
                continue;
            }
            if self.open.is_empty() {
                return;
            }
            if self.a_condition_that_gives() || self.a_finite_sort() || self.a_few_keys() {
                continue;
            }
            if self.sides() {
                return;
            }
            if self.what_a_map_says() {
                continue;
            }
            self.out.push(Find::Endless(self.open.remove(0)));
        }
    }

    // What came with the word.

    fn came(&mut self) {
        for a in self.args.clone() {
            if a.always && self.reads_back(&a.term) {
                self.close(&a.term);
                self.args.retain(|b| b.at != a.at);
                self.out.push(Find::Came(a.at, a.term));
            }
        }
    }

    /// As soon as a term that is asked for is known, only the value asked for goes on. One that can stop the run waits for the
    /// conditions, which may protect it: it is compared when the answer is made.
    fn asked(&mut self) {
        let (now, later) = std::mem::take(&mut self.args).into_iter().partition(|a| !a.always && self.known(&a.term) && never_stops(&a.term));
        self.args = later;
        self.out.extend(Vec::into_iter(now).map(|a: Arg| Find::Asked(a.at, a.term)));
    }

    // What the conditions say.

    fn a_test(&mut self) -> bool {
        let k = self.todo.iter().position(|e| self.known(e));
        k.map(|k| self.out.push(Find::Test(self.todo.remove(k)))).is_some()
    }

    /// The first condition that says of which values some open variables are.
    fn a_condition_that_gives(&mut self) -> bool {
        for k in 0..self.todo.len() {
            if let Kind::Some(v, b) = &self.todo[k].clone().kind {
                self.open.extend(v);
                self.bound.extend(v);
                self.todo.splice(k..=k, conjuncts(b));
                self.out.push(Find::Some(v.clone()));
                return true;
            }
            if let Some((how, of, from)) = self.source(&self.todo[k]) {
                self.todo.remove(k);
                self.close(&of);
                self.out.push(Find::Each { how, of, from });
                self.asked();
                return true;
            }
        }
        false
    }

    fn source(&self, e: &E) -> Option<(How, E, E)> {
        let Kind::Op(op, v) = &e.kind else { return None };
        let [a, b] = &v[..] else { return None };
        let from = |a: &E, b: &E| self.reads_back(a) && self.known(b);
        let below = |a: &E| matches!(&uncast(a).sort, Sort::Num(n) if n.low != Low::Int);
        let (how, of, from) = match op {
            Op::In if from(a, b) => (How::In, a, b),
            Op::Equal if from(a, b) => (How::Equal, a, b),
            Op::Equal if from(b, a) => (How::Equal, b, a),
            Op::Less if from(a, b) && below(a) => (How::Less, a, b),
            Op::AtMost if from(a, b) && below(a) => (How::AtMost, a, b),
            _ => return None,
        };
        Some((how, of.clone(), from.clone()))
    }

    fn a_finite_sort(&mut self) -> bool {
        let Some(k) = self.open.iter().position(|i| finite(self.core, &self.core.vars[*i].1)) else { return false };
        self.out.push(Find::All(self.open.remove(k)));
        self.asked();
        true
    }

    /// The conditions stay: each key is asked about.
    fn a_few_keys(&mut self) -> bool {
        let few = |(k, i): (usize, &Id)| {
            let (near, far) = bounded(self.core, *i, &self.open, &self.todo)?;
            self.can_be_asked(&far).then_some((k, near, far))
        };
        let Some((k, near, far)) = self.open.iter().enumerate().find_map(few) else { return false };
        self.out.push(Find::Near(self.open.remove(k), near, far));
        self.asked();
        true
    }

    /// Whether all searches in a term have an end.
    fn can_be_asked(&self, e: &E) -> bool {
        let here = if let Kind::Some(v, b) = &e.kind { endless(&search(self.core, v, std::slice::from_ref(b))).is_empty() } else { true };
        here && inside(e).into_iter().all(|e| self.can_be_asked(e))
    }

    /// The condition stays, and what it says by way of a map stands beside it.
    fn what_a_map_says(&mut self) -> bool {
        let Some((seen, says)) = implied(self.core, &self.open, &self.todo, &self.seen) else { return false };
        self.seen.push(seen);
        self.todo.extend(conjuncts(&says));
        true
    }

    /// `a || b`: a search for each side, and then nothing is left.
    fn sides(&mut self) -> bool {
        let Some(k) = self.todo.iter().position(|e| matches!(&e.kind, Kind::Op(Op::Or, _))) else { return false };
        let Kind::Op(_, v) = &self.todo[k].clone().kind else { return false };
        let side = |e: &E| {
            let mut one = Search { out: vec![], ..self.clone() };
            one.todo.splice(k..=k, conjuncts(e));
            one.go();
            one.out
        };
        let each = v.iter().map(side).collect();
        self.out.push(Find::Either(each));
        true
    }

    // Which variables have a value.

    fn known(&self, e: &E) -> bool {
        free(e).iter().all(|i| self.bound.contains(i) && !self.open.contains(i))
    }
    fn reads_back(&self, e: &E) -> bool {
        reads_back(e, &self.open, &|e| self.known(e))
    }
    fn close(&mut self, e: &E) {
        let v = free(e);
        self.open.retain(|i| !v.contains(i));
    }
}
