//! Terms of the decision procedure: those of CORE with every variable replaced, each written once.
//! A partial operation has some value also where it has none, and nobody says which: what is proved so holds as well for a
//! program that stops there.
mod make;
mod read;
mod show;

use core_lang::tree::*;
use meaning::value::{Body, Int};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// A term, by its number in `Terms`.
pub type Term = usize;
pub type Env = BTreeMap<Id, Term>;

pub const NO: Term = 0;
pub const YES: Term = 1;

/// What makes a term of other terms.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Form {
    Con(Id, usize),
    /// The field at one of these places, by its constructor.
    Field(Vec<(usize, usize)>),
    Made(Vec<usize>),
    Fun(Id),
    Op(Op),
    If,
    Cast,
    At,
    Put,
    Set,
    Nil,
    /// The keys of a map that were given a value since it was made.
    Rows,
    /// The rows that nobody wrote say something plain: see `needs`.
    Plain,
    /// What is in a list, as a set.
    Elements,
    /// Those of a set for which a map says something not made by this constructor.
    Off(usize),
    /// Something that makes a statement true, or false: the value a proof speaks of when it says "there is".
    Some(usize, Term),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Binder {
    Some,
    Such,
    Map,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Node {
    Free(usize, String),
    Bool(bool),
    Num(Int),
    App(Form, Vec<Term>),
    /// A body with its own variables, and what the others in it are.
    Bind(Binder, Vec<Id>, Body, Vec<(Id, Term)>),
}

pub struct Terms<'c> {
    pub core: &'c Core,
    pub node: Vec<Node>,
    pub sort: Vec<Sort>,
    /// How many maps that call themselves were opened to get to this term, and to those made now.
    pub deep: Vec<u8>,
    pub now: u8,
    index: HashMap<(Node, Sort), Term>,
    free_in: HashMap<Body, Vec<Id>>,
    names: usize,
    /// Variables that the model does not have, after those that it has.
    more: Vec<(String, Sort)>,
    keyed: HashMap<(Term, usize), Term>,
}

impl<'c> Terms<'c> {
    pub fn new(core: &'c Core) -> Terms<'c> {
        let mut t = Terms { core, node: vec![], sort: vec![], deep: vec![], now: 0, index: HashMap::new(), free_in: HashMap::new(), names: 0, more: vec![], keyed: HashMap::new() };
        t.add(Node::Bool(false), Sort::Bool);
        t.add(Node::Bool(true), Sort::Bool);
        t
    }

    fn add(&mut self, n: Node, s: Sort) -> Term {
        // A set is the same whether it is known to be finite or not.
        let s = if let Sort::Set(e, _) = s { Sort::Set(e, true) } else { s };
        if let Some(t) = self.index.get(&(n.clone(), s.clone())) {
            self.deep[*t] = self.deep[*t].min(self.now);
            return *t;
        }
        self.node.push(n.clone());
        self.sort.push(s.clone());
        self.deep.push(self.now);
        self.index.insert((n, s), self.node.len() - 1);
        self.node.len() - 1
    }

    /// A value of which nothing is known.
    pub fn free(&mut self, name: &str, s: &Sort) -> Term {
        self.names += 1;
        self.add(Node::Free(self.names, name.into()), s.clone())
    }

    /// A variable of our own.
    pub fn var(&mut self, name: &str, s: &Sort) -> Id {
        self.more.push((name.into(), s.clone()));
        self.core.vars.len() + self.more.len() - 1
    }
    fn var_of(&self, i: Id) -> &(String, Sort) {
        self.core.vars.get(i).unwrap_or_else(|| &self.more[i - self.core.vars.len()])
    }
    pub fn var_sort(&self, i: Id) -> Sort {
        self.var_of(i).1.clone()
    }

    // What a term is.

    pub fn number(&self, t: Term) -> Option<Int> {
        if let Node::Num(n) = &self.node[t] { Some(*n) } else { None }
    }
    /// The constructor that makes it, by its number, and what is in it. A list is made by nothing or by a first.
    pub fn made_of(&self, t: Term) -> Option<(usize, &[Term])> {
        match &self.node[t] {
            Node::App(Form::Con(_, k), v) => Some((*k, v)),
            Node::App(Form::Nil, _) => Some((0, &[])),
            Node::App(Form::Op(Op::First), v) => Some((1, v)),
            _ => None,
        }
    }
    /// The range of a term that is a number.
    pub fn low(&self, t: Term) -> Option<Low> {
        if let Sort::Num(n) = self.sort[t] { Some(n.low) } else { None }
    }
    /// The terms right inside.
    pub fn parts(&self, t: Term) -> Vec<Term> {
        match &self.node[t] {
            Node::App(_, v) => v.clone(),
            Node::Bind(_, _, _, with) => with.iter().map(|x| x.1).collect(),
            _ => vec![],
        }
    }
    /// Every term inside a term, and itself.
    pub fn inside(&self, t: Term, out: &mut BTreeSet<Term>) {
        if out.insert(t) {
            self.parts(t).into_iter().for_each(|x| self.inside(x, out));
        }
    }
    /// How long a term is to read, and no more than `most`.
    pub fn size(&self, t: Term, most: usize) -> usize {
        let Node::App(_, v) = &self.node[t] else { return 1 };
        v.iter().fold(1, |n, x| if n < most { n + self.size(*x, most - n) } else { n })
    }
}
