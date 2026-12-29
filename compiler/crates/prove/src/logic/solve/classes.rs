//! What is known in one case: classes of terms that are equal, and what is still to be looked at. Two terms with the same
//! form, of terms of the same classes, are equal too.
use super::Solver;
use crate::logic::term::*;
use core_lang::tree::*;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;

/// Tables by terms: the terms are small numbers, and a table is copied for every case.
type Quick<V> = HashMap<Term, V, BuildHasherDefault<Mix>>;

/// A form and the classes of what it is given, and the sort where that decides: two terms with the same are equal.
type Sign = (Form, Vec<Term>, Option<Sort>);

#[derive(Clone, Default)]
pub struct Case {
    /// Of a term that is not the first of its class: one that is nearer to it.
    up: Quick<Term>,
    /// By class: its terms, and the terms that have one of them inside.
    has: Quick<Rc<Vec<Term>>>,
    uses: Quick<Rc<Vec<Term>>>,
    /// Every term spoken of, in the order in which they came.
    pub live: Vec<Term>,
    sign: HashMap<Sign, Term, BuildHasherDefault<Mix>>,
    /// Terms to look at, terms to make equal, and those that are known to differ.
    pub todo: Vec<Term>,
    pub joins: Vec<(Term, Term)>,
    pub apart: Vec<(Term, Term)>,
    done: HashSet<(Term, Term, Once), BuildHasherDefault<Mix>>,
    /// This case cannot be.
    pub never: bool,
}

/// What is said once only, of a term or of a pair of them.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Once {
    /// What the first is, by how the second is made.
    ByHow,
    Expanded,
    Meaning,
    Parts,
    Made,
    Ends,
    Differ,
    Opened,
    Named,
    Tried,
    Lemmas,
    Joined,
    Size,
}

impl Solver<'_, '_> {
    /// The term that stands for the class.
    pub fn root(&self, mut t: Term) -> Term {
        while let Some(u) = self.case.up.get(&t) {
            t = *u;
        }
        t
    }
    /// The terms known to be equal to this one.
    pub fn terms(&self, t: Term) -> &[Term] {
        self.case.has.get(&self.root(t)).map_or(&[], |v| v)
    }
    /// The terms that have this one, or one equal to it, right inside.
    pub fn uses(&self, t: Term) -> Rc<Vec<Term>> {
        self.case.uses.get(&self.root(t)).cloned().unwrap_or_default()
    }
    pub fn truth(&self, t: Term) -> Option<bool> {
        match self.root(t) {
            YES => Some(true),
            NO => Some(false),
            _ => None,
        }
    }
    pub fn same(&self, a: Term, b: Term) -> bool {
        self.root(a) == self.root(b)
    }
    pub fn once(&mut self, a: Term, b: Term, what: Once) -> bool {
        self.case.done.insert((a, b, what))
    }
    pub fn is_done(&self, t: Term, what: Once) -> bool {
        self.case.done.contains(&(t, t, what))
    }
    /// The constructor of a class, if one is known: its number and what is in it.
    pub fn shape(&self, t: Term) -> Option<(usize, Vec<Term>)> {
        self.terms(t).iter().find_map(|m| self.made_of(*m))
    }
    fn made_of(&self, t: Term) -> Option<(usize, Vec<Term>)> {
        self.t.made_of(t).map(|(k, v)| (k, v.to_vec()))
    }

    pub fn join(&mut self, a: Term, b: Term) {
        self.live(a);
        self.live(b);
        self.case.joins.push((a, b));
    }
    pub fn tell(&mut self, t: Term) {
        self.join(t, YES);
    }

    /// Every term that is spoken of has its place, and so have the terms inside it.
    pub fn live(&mut self, t: Term) {
        if self.case.has.contains_key(&t) || self.case.up.contains_key(&t) {
            return;
        }
        self.case.has.insert(t, Rc::new(vec![t]));
        self.case.live.push(t);
        for k in self.t.parts(t) {
            self.live(k);
            let r = self.root(k);
            let uses = Rc::make_mut(self.case.uses.entry(r).or_default());
            if uses.last() != Some(&t) {
                uses.push(t);
            }
        }
        if let Some(n) = self.t.number(t) {
            // The same number is the same in every sort.
            let size = n.size.min(i128::MAX as u128) as i128;
            let i = self.t.num(if n.below { -size } else { size }, INT);
            if i != t {
                self.join(t, i);
            }
        }
        self.sign(t);
        self.case.todo.push(t);
    }

    /// Finds the term with the same form of the same classes.
    fn sign(&mut self, t: Term) {
        let Node::App(f, v) = &self.t.node[t] else { return };
        // Which number a cast or a difference is may depend on its sort.
        let sort = matches!(f, Form::Cast | Form::Op(Op::Take) | Form::Nil | Form::Set).then(|| self.t.sort[t].clone());
        let sign = (f.clone(), v.iter().map(|x| self.root(*x)).collect(), sort);
        let u = *self.case.sign.entry(sign).or_insert(t);
        if u != t {
            self.case.joins.push((t, u));
        }
    }

    /// Two classes become one.
    pub fn merge(&mut self, a: Term, b: Term) {
        let (mut a, mut b) = (self.root(a), self.root(b));
        if a == b {
            return;
        }
        // `a` is kept: the truth values always, else the larger.
        if b <= YES || a > YES && self.terms(b).len() > self.terms(a).len() {
            std::mem::swap(&mut a, &mut b);
        }
        if b <= YES {
            self.case.never = true;
            return;
        }
        let case = &mut self.case;
        case.up.insert(b, a);
        let (has, uses) = (case.has.remove(&b).unwrap_or_default(), case.uses.remove(&b).unwrap_or_default());
        case.todo.extend(has.iter().chain(uses.iter()));
        if a > YES {
            case.todo.extend(case.has[&a].iter().chain(case.uses.get(&a).iter().flat_map(|v| v.iter())));
            if !self.agree(&has, a) {
                self.case.never = true;
                return;
            }
            self.case.has.entry(a).and_modify(|v| Rc::make_mut(v).extend(has.iter()));
        }
        uses.iter().for_each(|u| self.sign(*u));
        Rc::make_mut(self.case.uses.entry(a).or_default()).extend(uses.iter());
        if self.case.apart.iter().any(|(x, y)| self.same(*x, *y)) {
            self.case.never = true;
        }
    }

    /// What two equal classes say of each other; false when that cannot be.
    fn agree(&mut self, has: &[Term], a: Term) -> bool {
        let number = |t: &Term| self.t.number(*t);
        if let (Some(x), Some(y)) = (has.iter().find_map(number), self.terms(a).iter().find_map(number)) {
            return x == y;
        }
        let (Some((j, v)), Some((k, w))) = (has.iter().find_map(|m| self.made_of(*m)), self.shape(a)) else { return true };
        self.case.joins.extend(v.into_iter().zip(w));
        j == k
    }
}

/// A quick hash of small numbers.
#[derive(Default)]
struct Mix(u64);

impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, b: &[u8]) {
        b.iter().for_each(|b| self.write_u64(*b as u64));
    }
    fn write_u8(&mut self, n: u8) {
        self.write_u64(n as u64);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
}
