//! The constructs of CORE.
use text::source::Span;
use std::rc::Rc;

/// A place in one of the tables of `Core`.
pub type Id = usize;
pub type E = Rc<Expr>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Low {
    Int,
    Nat,
    Pos,
}

/// `Pos`, `Nat`, and the same of 128 bits (`Wide`); `Int` is exact for the difference of any two of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Num {
    pub low: Low,
    pub wide: bool,
}

pub const POS: Sort = Sort::Num(Num { low: Low::Pos, wide: false });
pub const NAT: Sort = Sort::Num(Num { low: Low::Nat, wide: false });
pub const WIDE: Sort = Sort::Num(Num { low: Low::Nat, wide: true });
pub const INT: Sort = Sort::Num(Num { low: Low::Int, wide: false });

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Sort {
    /// The elements of what is always empty: no value has this sort.
    Any,
    Bool,
    Num(Num),
    List(Box<Sort>),
    /// Finite when true, mCRL2's `FSet`; else its `Set`, which must turn out finite when it is worked out.
    Set(Box<Sort>, bool),
    /// A sort with a name: `Core::sorts`.
    Name(Id),
    Map(Vec<Sort>, Box<Sort>),
}

#[derive(Clone, Debug, Default)]
pub struct Core {
    pub sorts: Vec<SortDef>,
    pub funs: Vec<Fun>,
    pub acts: Vec<Act>,
    pub procs: Vec<ProcDef>,
    /// Every variable of the whole, each with its own number.
    pub vars: Vec<(String, Sort)>,
    pub init: Option<Rc<Proc>>,
}

#[derive(Clone, Debug)]
pub struct SortDef {
    pub name: String,
    pub span: Span,
    /// `None`: given from outside.
    pub cons: Option<Vec<Con>>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Con {
    pub name: String,
    pub fields: Vec<(Option<String>, Sort)>,
}

#[derive(Clone, Debug)]
pub struct Fun {
    pub name: String,
    pub span: Span,
    pub params: Vec<Sort>,
    pub result: Sort,
    /// `None`: given from outside.
    pub cases: Option<Vec<Case>>,
    pub told: Vec<Told>,
}

/// One equation. All those that fit a value must give the same, and one must fit.
#[derive(Clone, Debug)]
pub struct Case {
    pub span: Span,
    pub with: Vec<Pattern>,
    pub when: Option<E>,
    pub result: E,
}

#[derive(Clone, Debug)]
pub enum Pattern {
    Var(Id),
    /// Equal to this value, which has no variables.
    Is(E),
    Con(Id, usize, Vec<Pattern>),
    /// `x |> l`
    First(Box<Pattern>, Box<Pattern>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub span: Span,
    pub sort: Sort,
    pub kind: Kind,
}

pub fn expr(span: Span, sort: Sort, kind: Kind) -> E {
    Rc::new(Expr { span, sort, kind })
}
pub fn not(e: &E) -> E {
    expr(e.span, Sort::Bool, Kind::Op(Op::Not, vec![e.clone()]))
}
/// `a == b`, standing where `a` does.
pub fn equal(a: &E, b: E) -> E {
    expr(a.span, Sort::Bool, Kind::Op(Op::Equal, vec![a.clone(), b]))
}

pub fn and(a: E, b: E) -> E {
    expr(a.span, Sort::Bool, Kind::Op(Op::And, vec![a, b]))
}
pub fn proc(span: Span, kind: ProcKind) -> Rc<Proc> {
    Rc::new(Proc { span, kind })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Op {
    Equal,
    Less,
    AtMost,
    Not,
    And,
    Or,
    Add,
    Take,
    Times,
    Div,
    Mod,
    Max,
    Min,
    Size,
    /// In a list or a set. Where `implied` made it, also in a map: one of its values.
    In,
    Union,
    Minus,
    Meet,
    First,
    Last,
    Join,
    Head,
    Tail,
    End,
    Front,
    Nth,
    Pick,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Kind {
    Var(Id),
    Bool(bool),
    Num(u128),
    List(Vec<E>),
    Set(Vec<E>),
    Con(Id, usize, Vec<E>),
    /// The field of whichever constructor the value has: `(constructor, field)` for each that has it.
    Field(Vec<(usize, usize)>, E, String),
    /// Made by one of these constructors.
    Made(Vec<usize>, E, String),
    Call(Id, Vec<E>),
    Op(Op, Vec<E>),
    /// The same value in this expression's sort; a number out of its range is a fault.
    Cast(E),
    If(E, E, E),
    Let(Id, E, E),
    /// `exists vars . body`
    Some(Vec<Id>, E),
    /// `{ var | body }`
    Such(Id, E),
    /// `lambda vars . body`
    Map(Vec<Id>, E),
    /// A map read at a key, and a map with another value at one key.
    /// With no key, what it has at the keys without a row: only `elsewhere` makes that.
    At(E, Vec<E>),
    Put(E, Vec<E>, E),
}

impl Core {
    pub fn sort_of(&self, i: Id) -> Sort {
        self.vars[i].1.clone()
    }
    /// The sorts of the fields of the constructor `k` of the sort `s`.
    pub fn fields(&self, s: Id, k: usize) -> Vec<Sort> {
        self.sorts[s].cons.iter().flat_map(|c| &c[k].fields).map(|f| f.1.clone()).collect()
    }
    pub fn sorts_of(&self, v: &[Id]) -> Vec<Sort> {
        v.iter().map(|i| self.sort_of(*i)).collect()
    }
    /// The variable `i` read at this place.
    pub fn read(&self, i: Id, span: Span) -> E {
        expr(span, self.sort_of(i), Kind::Var(i))
    }
    pub fn read_all(&self, v: &[Id], span: Span) -> Vec<E> {
        v.iter().map(|i| self.read(*i, span)).collect()
    }
    /// For a trial: each sort that nobody defines has a value for every number, so that nobody can go through it, as nobody
    /// can in the program.
    pub fn make_up_sorts(&mut self) {
        self.make_up(|name| vec![Con { name: name.to_lowercase() + "_", fields: vec![(None, NAT)] }]);
    }
    /// For a walk through all states: each gets four values.
    pub fn make_up_small_sorts(&mut self) {
        self.make_up(|name| (1..=4).map(|k| Con { name: format!("{}{k}", name.to_lowercase()), fields: vec![] }).collect());
    }
    fn make_up(&mut self, cons: impl Fn(&str) -> Vec<Con>) {
        for s in self.sorts.iter_mut().filter(|s| s.cons.is_none()) {
            s.cons = Some(cons(&s.name));
        }
    }
}

#[derive(Clone, Debug)]
pub struct Act {
    pub name: String,
    pub span: Span,
    pub sorts: Vec<Sort>,
}

#[derive(Clone, Debug)]
pub struct ProcDef {
    pub name: String,
    pub span: Span,
    pub params: Vec<Id>,
    pub body: Rc<Proc>,
    /// The names of the actions it says by itself; `None` when nobody told, and then all are only words.
    pub says: Option<Vec<String>>,
    pub told: Vec<Told>,
}

/// A `%!` line, typed.
#[derive(Clone, Debug)]
pub struct Told {
    pub span: Span,
    pub reason: String,
    pub kind: ToldKind,
}

#[derive(Clone, Debug)]
pub enum ToldKind {
    /// Holds in every state of the process, whatever `vars` are.
    Fact(String, E),
    /// The structure of this name realises a definition, as the formula says.
    Carried(String, E),
    /// This word, with these values, is ignored when nothing takes it.
    Ignored(Id, Option<Vec<Pattern>>, Option<E>),
    Pure(Id),
    Order(Id),
}

#[derive(Clone, Debug)]
pub struct Proc {
    pub span: Span,
    pub kind: ProcKind,
}

#[derive(Clone, Debug)]
pub enum ProcKind {
    Stop,
    /// One word; none for `tau`; several at the same time in a harness.
    Word(Vec<(Id, Vec<E>)>),
    /// Every argument is there, in the order of the parameters.
    Call(Id, Vec<E>),
    Then(Rc<Proc>, Rc<Proc>),
    Choice(Vec<Rc<Proc>>),
    Sum(Vec<Id>, Rc<Proc>),
    If(E, Rc<Proc>, Rc<Proc>),
    /// The rest is of worlds and harnesses alone.
    Both(Rc<Proc>, Rc<Proc>),
    Under(Rule, Rc<Proc>),
}

/// Actions by name, whatever their sorts: so they are in mCRL2.
#[derive(Clone, Debug)]
pub enum Rule {
    Block(Vec<String>),
    Hide(Vec<String>),
    Allow(Vec<Vec<String>>),
    Rename(Vec<(String, String)>),
    /// What meets, what it becomes, and where that is said.
    Comm(Vec<(Vec<String>, String, Span)>),
}

/// Who makes a step of a machine happen. *Heard*: a word that comes in. *Said*: the machine speaks by itself. *Asked*: it
/// could be said and leaves everything as it was, so it is an answer, given to who asks and never said alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum By {
    Heard,
    Said,
    Asked,
}

/// One process of a model, and what it begins with where that is said.
#[derive(Clone, Debug)]
pub struct Machine {
    pub core: Core,
    pub process: Id,
    pub start: Option<Vec<E>>,
}

impl Machine {
    pub fn name(&self) -> &str {
        &self.core.procs[self.process].name
    }
}
