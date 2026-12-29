//! Where a function that is written with `lambda` can arrive. Exact for what is handed to a map, given back by one or named; all
//! that is kept in a value, in a process or in a word is one place.
use crate::tree::*;
use crate::walk::{bound, inside, named};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Place {
    /// A variable, in this equation: several can be written with the same one. The first number is of the processes.
    Var(Id, usize),
    Result(Id),
    Kept,
    Lambda(usize, usize),
}

pub struct Flow {
    to: BTreeMap<Place, BTreeSet<Place>>,
    /// The equation that is gone through.
    at: usize,
    /// Of each map, the number of its first equation.
    first: Vec<usize>,
}

/// What a term can be, among the things that are followed.
fn from(at: usize, e: &E) -> Vec<Place> {
    match &e.kind {
        Kind::Var(i) => vec![Place::Var(*i, at)],
        Kind::Call(f, _) => vec![Place::Result(*f)],
        Kind::Map(..) => vec![Place::Lambda(e.span.start, e.span.end)],
        Kind::If(_, a, b) => [from(at, a), from(at, b)].concat(),
        Kind::Let(_, _, a) | Kind::Cast(a) | Kind::Put(a, ..) => from(at, a),
        _ => vec![Place::Kept],
    }
}

impl Flow {
    pub fn of(core: &Core) -> Flow {
        let first = core.funs.iter().scan(1, |n, f| Some(std::mem::replace(n, *n + f.cases.iter().flatten().count()))).collect();
        let mut flow = Flow { to: BTreeMap::new(), at: 0, first };
        for (f, fun) in core.funs.iter().enumerate() {
            match &fun.cases {
                None => flow.to(Place::Result(f), [Place::Kept]),
                Some(cases) => cases.iter().for_each(|c| {
                    flow.at += 1;
                    // One that a pattern takes out of another value was kept there; another has what the calls hand to it, if any.
                    for p in &c.with {
                        let is_whole = matches!(p, Pattern::Var(_));
                        named(p).into_iter().for_each(|i| flow.to(Place::Var(i, flow.at), (!is_whole).then_some(Place::Kept)));
                    }
                    c.when.iter().chain([&c.result]).for_each(|e| flow.term(core, e));
                    flow.to(Place::Result(f), from(flow.at, &c.result));
                }),
            }
        }
        flow.at = 0;
        core.procs.iter().for_each(|p| {
            p.params.iter().for_each(|i| flow.to(Place::Var(*i, 0), [Place::Kept]));
            flow.process(core, &p.body);
        });
        core.init.iter().for_each(|p| flow.process(core, p));
        flow
    }

    fn to(&mut self, place: Place, from: impl IntoIterator<Item = Place>) {
        self.to.entry(place).or_default().extend(from);
    }

    fn process(&mut self, core: &Core, p: &Proc) {
        if let ProcKind::Sum(vars, _) = &p.kind {
            vars.iter().for_each(|i| self.to(Place::Var(*i, self.at), [Place::Kept]));
        }
        for e in p.terms() {
            self.term(core, e);
            self.to(Place::Kept, from(self.at, e));
        }
        p.parts().into_iter().for_each(|p| self.process(core, p));
    }

    fn term(&mut self, core: &Core, e: &E) {
        match &e.kind {
            Kind::Let(i, a, _) => self.to(Place::Var(*i, self.at), from(self.at, a)),
            _ => bound(e).iter().for_each(|i| self.to(Place::Var(*i, self.at), [Place::Kept])),
        }
        match &e.kind {
            Kind::Call(f, v) => match &core.funs[*f].cases {
                None => v.iter().for_each(|a| self.to(Place::Kept, from(self.at, a))),
                Some(cases) => cases.iter().enumerate().flat_map(|(n, c)| c.with.iter().zip(v).map(move |x| (n, x))).for_each(|(n, (p, a))| match p {
                    Pattern::Var(i) => self.to(Place::Var(*i, self.first[*f] + n), from(self.at, a)),
                    _ => self.to(Place::Kept, from(self.at, a)),
                }),
            },
            // Read, or gone through already.
            Kind::Let(..) | Kind::If(..) | Kind::Cast(_) => {}
            Kind::At(_, k) => k.iter().for_each(|a| self.to(Place::Kept, from(self.at, a))),
            Kind::Put(_, k, x) => k.iter().chain([x]).for_each(|a| self.to(Place::Kept, from(self.at, a))),
            _ => inside(e).into_iter().for_each(|a| self.to(Place::Kept, from(self.at, a))),
        }
        inside(e).into_iter().for_each(|a| self.term(core, a));
    }

    /// The places in the text of the functions that this term can be; `None` where it reads something that is not of the program as
    /// written.
    pub fn functions(&self, e: &E) -> Option<BTreeSet<(usize, usize)>> {
        let (mut seen, mut all) = (BTreeSet::new(), BTreeSet::new());
        // It does not tell in which equation it stands.
        let mut todo = vec![];
        for p in from(0, e) {
            let Place::Var(i, _) = p else {
                todo.push(p);
                continue;
            };
            let before = todo.len();
            todo.extend(self.to.range(Place::Var(i, 0)..=Place::Var(i, usize::MAX)).map(|x| *x.0));
            if todo.len() == before {
                return None;
            }
        }
        while let Some(p) = todo.pop() {
            if let Place::Lambda(from, to) = p {
                all.insert((from, to));
            } else if seen.insert(p) {
                match self.to.get(&p) {
                    Some(from) => todo.extend(from),
                    None if p == Place::Kept => {}
                    None => return None,
                }
            }
        }
        Some(all)
    }
}
