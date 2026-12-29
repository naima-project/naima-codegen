//! Room for what is worked out on the way. `Nat` and `Pos` have no greatest value in a model, and 64 bits where a program keeps
//! them; `(a + b) div 2` keeps only the end. So a number that is part of a longer computation is worked out in 128 bits
//! wherever 64 might not do, and must fit only where it is kept: in a field, an argument, a result, an action. There one that
//! does not fit is a fault, as before.
//!
//! A number that is said to be the one of a variable must fit too: that is how a `sum` finds its values, and one that no variable can
//! have must not be taken for one that is not there.
use crate::tree::*;
use crate::walk::{inside, uncast, with_inside};
use std::collections::BTreeMap;
use std::rc::Rc;

pub fn make_room(core: &mut Core) {
    let mut room = Room { lets: BTreeMap::new() };
    core.funs.iter().flat_map(|f| &f.cases).flatten().flat_map(|c| c.when.iter().chain([&c.result])).for_each(|e| room.look(e));
    core.procs.iter().map(|p| &p.body).chain(&core.init).for_each(|p| room.look_in(p));
    for c in core.funs.iter_mut().flat_map(|f| &mut f.cases).flatten() {
        c.when = c.when.as_ref().map(|e| room.kept(e));
        c.result = room.kept(&c.result);
    }
    for p in &mut core.procs {
        p.body = room.proc(&p.body);
    }
    core.init = core.init.as_ref().map(|p| room.proc(p));
    for i in room.lets.keys() {
        core.vars[*i].1 = wide(&core.vars[*i].1);
    }
}

const KEPT: u32 = 64;

struct Room {
    /// What a `whr` names that may not fit, and how many bits it has at most. No variable of a model is bound twice.
    lets: BTreeMap<Id, u32>,
}

fn wide(s: &Sort) -> Sort {
    if let Sort::Num(n) = s { Sort::Num(Num { wide: true, ..*n }) } else { s.clone() }
}
fn is_small(s: &Sort) -> bool {
    matches!(s, Sort::Num(n) if n.low != Low::Int && !n.wide)
}
fn is_number(e: &E) -> bool {
    matches!(e.sort, Sort::Num(_))
}

impl Room {
    fn look_in(&mut self, p: &Proc) {
        p.terms().into_iter().for_each(|e| self.look(e));
        p.parts().into_iter().for_each(|p| self.look_in(p));
    }
    fn look(&mut self, e: &E) {
        if let Kind::Let(i, a, _) = &e.kind {
            self.look(a);
            let bits = self.bits(a);
            if is_small(&a.sort) && bits > KEPT {
                self.lets.insert(*i, bits);
            }
        }
        inside(e).into_iter().for_each(|x| self.look(x));
    }

    fn proc(&self, p: &Rc<Proc>) -> Rc<Proc> {
        let kind = match &p.kind {
            ProcKind::Stop => return p.clone(),
            ProcKind::Word(w) => ProcKind::Word(w.iter().map(|(a, v)| (*a, self.all_kept(v))).collect()),
            ProcKind::Call(f, v) => ProcKind::Call(*f, self.all_kept(v)),
            ProcKind::Then(a, b) => ProcKind::Then(self.proc(a), self.proc(b)),
            ProcKind::Both(a, b) => ProcKind::Both(self.proc(a), self.proc(b)),
            ProcKind::Choice(v) => ProcKind::Choice(v.iter().map(|p| self.proc(p)).collect()),
            ProcKind::Sum(v, a) => ProcKind::Sum(v.clone(), self.proc(a)),
            ProcKind::If(c, a, b) => ProcKind::If(self.kept(c), self.proc(a), self.proc(b)),
            ProcKind::Under(r, a) => ProcKind::Under(r.clone(), self.proc(a)),
        };
        proc(p.span, kind)
    }

    fn all_kept(&self, v: &[E]) -> Vec<E> {
        v.iter().map(|e| self.kept(e)).collect()
    }

    /// The term in the sort that it has.
    fn kept(&self, e: &E) -> E {
        match &e.kind {
            Kind::Var(i) if self.lets.contains_key(i) => expr(e.span, e.sort.clone(), Kind::Cast(self.with_room(e))),
            Kind::Op(Op::Add | Op::Take | Op::Times | Op::Div | Op::Mod | Op::Max | Op::Min | Op::Nth, v) => {
                let v = v.iter().map(|x| self.on_the_way(x)).collect();
                with_inside(e, v)
            }
            Kind::Op(op @ (Op::Equal | Op::Less | Op::AtMost), v) if is_small(&v[0].sort) && is_small(&v[1].sort) => {
                let is_var = |x: &E| matches!(&uncast(x).kind, Kind::Var(i) if !self.lets.contains_key(i));
                if *op == Op::Equal && v.iter().any(is_var) || v.iter().all(|x| self.bits(x) <= KEPT) {
                    return with_inside(e, self.all_kept(v));
                }
                let v = v.iter().map(|x| self.with_room(x)).collect();
                with_inside(e, v)
            }
            Kind::Cast(a) if is_number(e) && is_number(a) => {
                // One that must fit here is as good when it fits before.
                let a = if is_small(&e.sort) && is_small(&a.sort) { self.kept(a) } else { self.on_the_way(a) };
                with_inside(e, vec![a])
            }
            Kind::Let(i, a, b) => {
                let a = self.named(*i, a);
                with_inside(e, vec![a, self.kept(b)])
            }
            _ => {
                let v = inside(e).into_iter().map(|x| self.kept(x)).collect();
                with_inside(e, v)
            }
        }
    }

    /// What a `whr` names, with room where it may need some.
    fn named(&self, i: Id, a: &E) -> E {
        if self.lets.contains_key(&i) { self.with_room(a) } else { self.kept(a) }
    }

    /// The same number, as part of a longer computation.
    fn on_the_way(&self, e: &E) -> E {
        if is_small(&e.sort) && self.bits(e) > KEPT { self.with_room(e) } else { self.kept(e) }
    }

    /// The same number in 128 bits.
    fn with_room(&self, e: &E) -> E {
        let sort = wide(&e.sort);
        let kind = match &e.kind {
            _ if !is_small(&e.sort) => return self.kept(e),
            Kind::Num(_) => e.kind.clone(),
            Kind::Var(i) if self.lets.contains_key(i) => e.kind.clone(),
            _ if self.bits(e) <= KEPT => Kind::Cast(self.kept(e)),
            Kind::Op(op, v) => Kind::Op(*op, v.iter().map(|x| self.on_the_way(x)).collect()),
            Kind::Cast(a) => Kind::Cast(self.on_the_way(a)),
            Kind::If(c, a, b) => Kind::If(self.kept(c), self.with_room(a), self.with_room(b)),
            Kind::Let(i, a, b) => Kind::Let(*i, self.named(*i, a), self.with_room(b)),
            _ => unreachable!("what is kept has 64 bits"),
        };
        expr(e.span, sort, kind)
    }

    /// How many bits the number has at most, when nothing on the way to it is cut.
    fn bits(&self, e: &E) -> u32 {
        let own = if is_small(&e.sort) { KEPT } else { 2 * KEPT };
        let all = |v: &[E]| v.iter().map(|x| self.bits(x)).collect::<Vec<_>>();
        let has_sign = |v: &[E]| v.iter().any(|x| matches!(x.sort, Sort::Num(n) if n.low == Low::Int));
        match &e.kind {
            Kind::Num(k) => u128::BITS - k.leading_zeros(),
            Kind::Var(i) => self.lets.get(i).copied().unwrap_or(own),
            Kind::Op(op, v) => match (op, &all(v)[..]) {
                (Op::Add, [a, b]) => a.max(b) + 1,
                (Op::Take, [a, b]) => a.max(b) + has_sign(v) as u32,
                (Op::Times, [a, b]) => a + b,
                (Op::Div, [a, b]) => if matches!(uncast(&v[1]).kind, Kind::Num(_)) { a.saturating_sub(b.saturating_sub(1)) + has_sign(v) as u32 } else { *a + has_sign(v) as u32 },
                (Op::Mod, [_, b]) => *b,
                (Op::Min, [a, b]) if !has_sign(v) => *a.min(b),
                (Op::Max | Op::Min, [a, b]) => *a.max(b),
                _ => own,
            },
            Kind::Cast(a) if is_number(a) => self.bits(a),
            Kind::If(_, a, b) => self.bits(a).max(self.bits(b)),
            Kind::Let(_, _, b) => self.bits(b),
            _ => own,
        }
    }
}
