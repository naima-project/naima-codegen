//! Whether what the machine says by itself comes to an end.
use super::{may_go_on, rounds, Measure, Next, Turn};
use crate::logic::term::*;
use crate::prover::{End, Prover};
use core_lang::tree::*;
use core_lang::walk::free;
use std::collections::BTreeSet;
use std::rc::Rc;
use steps::Item;
use text::source::Span;

/// One way through a step that the machine makes by itself: from where, with which values found, to where.
struct Turned {
    step: usize,
    at: usize,
    when: Vec<Term>,
    found: Env,
    to: usize,
    after: Env,
}

impl Prover<'_, '_> {
    /// The steps that may follow each other for ever by their places, and whether each comes to an end.
    pub fn rests(&mut self) -> Vec<(usize, bool)> {
        let ways = self.alone();
        let next = self.next(&ways);
        let on: BTreeSet<usize> = rounds(&next, &(0..ways.len()).collect()).into_iter().flatten().collect();
        // For the others it says nothing, and nobody asks.
        let of_each = |turn: &mut dyn FnMut(&Turned) -> Turn| ways.iter().enumerate().map(|(k, w)| if on.contains(&k) { turn(w) } else { Turn::Same }).collect::<Vec<_>>();
        let mut by: Vec<Vec<Turn>> = vec![];
        for s in on.iter().map(|k| ways[*k].step).collect::<BTreeSet<_>>() {
            by.push(of_each(&mut |w| self.fewer(s, w)));
        }
        let all = self.what_may_get_smaller(on.iter().map(|k| &ways[*k]));
        for e in &all {
            if may_go_on(&next, &by).is_empty() {
                break;
            }
            by.push(of_each(&mut |w| self.turn(e, None, w)));
            if matches!(e.sort, Sort::Set(..)) {
                for of in all.iter().filter(|x| !Rc::ptr_eq(x, e) && x.sort == e.sort) {
                    by.push(of_each(&mut |w| self.turn(e, Some(of), w)));
                }
            }
        }
        let rest = may_go_on(&next, &by);
        on.iter().map(|k| (ways[*k].step, !rest.contains(k))).collect()
    }

    fn alone(&mut self) -> Vec<Turned> {
        let table = self.table;
        let mut out = vec![];
        for s in (0..table.steps.len()).filter(|s| table.steps[*s].by == By::Said) {
            let gone = self.go(s);
            for End { when, to } in gone.ends {
                if let Some((to, after)) = to {
                    out.push(Turned { step: s, at: table.steps[s].at, when, found: gone.found.clone(), to, after });
                }
            }
        }
        out
    }

    /// Which can come after which: first by the places, and in what is then a round by what holds.
    fn next(&mut self, ways: &[Turned]) -> Next {
        let mut next: Next = ways.iter().map(|a| (0..ways.len()).filter(|b| ways[*b].at == a.to).collect()).collect();
        for r in rounds(&next, &(0..ways.len()).collect()) {
            for a in &r {
                for b in &r {
                    if next[*a].contains(b) && self.cannot_follow(&ways[*a], ways[*b].step) {
                        next[*a].remove(b);
                    }
                }
            }
        }
        next
    }
    fn cannot_follow(&mut self, w: &Turned, step: usize) -> bool {
        let more = self.path(step, &w.after, "'").way.when;
        self.follows(w.at, &[&w.when[..], &more].concat(), NO).is_ok()
    }

    /// Whether after this way a step is open for fewer values, or for no more: each time it is made one is gone, if no step
    /// brings any.
    fn fewer(&mut self, s: usize, w: &Turned) -> Turn {
        let step = &self.table.steps[s];
        if step.at != w.at || w.to != w.at {
            return Turn::Other;
        }
        let mut names = Env::new();
        for v in step.path.iter().filter(|i| matches!(i, Item::Choose { .. })).flat_map(|i| i.binds()) {
            let (n, s) = &self.table.core.vars[*v];
            names.insert(*v, self.n.t.free(n, s));
        }
        let (before, after) = (self.open_for(s, &self.envs[w.at].clone(), &names), self.open_for(s, &w.after, &names));
        let goal = self.n.t.and(before);
        if self.follows(w.at, &[&w.when[..], &after].concat(), goal).is_err() {
            return Turn::Other;
        }
        if s == w.step {
            let again = self.open_for(s, &w.after, &w.found);
            if self.follows(w.at, &[&w.when[..], &again].concat(), NO).is_ok() {
                return Turn::Less;
            }
        }
        Turn::Same
    }

    /// How a term of the state is after this way; `of`: what it lacks of this one.
    fn turn(&mut self, e: &E, of: Option<&E>, w: &Turned) -> Turn {
        let Some((before, after)) = self.before_and_after(e, w) else { return Turn::Other };
        let inside = match of.map(|x| self.before_and_after(x, w)) {
            Some(None) => return Turn::Other,
            x => x.flatten(),
        };
        let compared = Measure { before, after, inside }.compared(&mut self.n.t);
        compared.turn(|goal| self.follows(w.at, &w.when, goal).is_ok())
    }
    fn before_and_after(&mut self, e: &E, w: &Turned) -> Option<(Term, Term)> {
        let before = &self.envs[w.at];
        free(e).iter().all(|i| before.contains_key(i) && w.after.contains_key(i)).then(|| (self.n.t.of(e, before), self.n.t.of(e, &w.after)))
    }

    /// What is remembered: each variable, its fields, and what the conditions of these steps say of the state alone; and of
    /// what is true or false, or one of a few, each value: it is left once, or come to once.
    fn what_may_get_smaller<'w>(&self, ways: impl Iterator<Item = &'w Turned>) -> Vec<E> {
        let table = self.table;
        let ways: Vec<&Turned> = ways.collect();
        let vars: BTreeSet<Id> = ways.iter().flat_map(|w| table.places[w.at].vars.iter().copied()).collect();
        let mut all: Vec<E> = vars.iter().flat_map(|i| self.with_fields(table.core.read(*i, Span::default()))).collect();
        for i in ways.iter().flat_map(|w| &table.steps[w.step].path) {
            match i {
                Item::Choose { that, .. } => that.iter().for_each(|e| said_of_state(e, &mut all)),
                Item::When(e, _) => said_of_state(e, &mut all),
                Item::Let(..) => {}
            }
        }
        let values: Vec<E> = all.iter().flat_map(|e| self.each_value(e)).collect();
        all.extend(values);
        // A set that may have no end can lose an element for ever.
        all.retain(|e| !matches!(e.sort, Sort::Set(_, false)));
        all
    }
    fn with_fields(&self, x: E) -> Vec<E> {
        let mut out = vec![x.clone()];
        let Sort::Name(s) = x.sort else { return out };
        for (k, c) in self.table.core.sorts[s].cons.iter().flatten().enumerate() {
            for (j, (n, f)) in c.fields.iter().enumerate().filter(|f| matches!(f.1.1, Sort::List(_) | Sort::Set(..) | Sort::Num(_))) {
                out.push(expr(Span::default(), f.clone(), Kind::Field(vec![(k, j)], x.clone(), n.clone().unwrap_or_default())));
            }
        }
        out
    }
    fn each_value(&self, e: &E) -> Vec<E> {
        match &e.sort {
            Sort::Name(i) => {
                let n = self.table.core.sorts[*i].cons.as_ref().map_or(0, |c| if c.len() > 1 { c.len() } else { 0 });
                let made = |k| expr(Span::default(), Sort::Bool, Kind::Made(vec![k], e.clone(), String::new()));
                (0..n).map(made).flat_map(|m| [m.clone(), not(&m)]).collect()
            }
            Sort::Bool => vec![not(e)],
            _ => vec![],
        }
    }
}

/// The parts of a condition that may tell what gets smaller: the sets and lists that something is looked for in, and what is
/// true or false. Whether they speak of the state alone is seen where they are used.
fn said_of_state(e: &E, out: &mut Vec<E>) {
    match &e.kind {
        Kind::Op(Op::And | Op::Or | Op::Not, v) => return v.iter().for_each(|e| said_of_state(e, out)),
        Kind::Op(Op::In, v) => out.push(v[1].clone()),
        Kind::Op(Op::Less | Op::AtMost, v) if matches!(v[0].sort, Sort::Num(_)) => {
            out.push(expr(e.span, INT, Kind::Op(Op::Take, vec![v[1].clone(), v[0].clone()])));
        }
        // `x == head(l)`: also `l`.
        Kind::Op(Op::Equal, v) => out.extend(v.iter().filter_map(|x| if let Kind::Op(Op::Head | Op::End | Op::Pick, l) = &x.kind { Some(l[0].clone()) } else { None })),
        _ => {}
    }
    if e.sort == Sort::Bool {
        out.push(e.clone());
    }
}
