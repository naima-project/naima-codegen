//! Values. Their order is the one of sets and of maps: by sort, constructors as declared, then field by field.
use core_lang::tree::*;
use text::source::Span;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// Why a run cannot go on: a fault of the program, or a question that this interpreter cannot decide.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Stop {
    pub at: (usize, usize),
    pub what: String,
    pub undecided: bool,
}

pub type Ran<T> = Result<T, Box<Stop>>;

pub fn fault<T>(span: Span, what: impl Into<String>) -> Ran<T> {
    Err(Box::new(Stop { at: (span.start, span.end), what: what.into(), undecided: false }))
}
pub fn undecided<T>(span: Span, what: impl Into<String>) -> Ran<T> {
    Err(Box::new(Stop { at: (span.start, span.end), what: what.into(), undecided: true }))
}

/// A whole number with its sign; zero has none.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Int {
    pub below: bool,
    pub size: u128,
}

impl Int {
    pub fn new(below: bool, size: u128) -> Int {
        Int { below: below && size > 0, size }
    }
    pub fn of(n: usize) -> Int {
        Int::new(false, n as u128)
    }
    pub fn minus(self) -> Int {
        Int::new(!self.below, self.size)
    }
    /// `None` past 128 bits.
    pub fn plus(self, o: Int) -> Option<Int> {
        if self.below == o.below {
            return self.size.checked_add(o.size).map(|n| Int::new(self.below, n));
        }
        let (a, b) = if self.size >= o.size { (self, o) } else { (o, self) };
        Some(Int::new(a.below, a.size - b.size))
    }
    pub fn times(self, o: Int) -> Option<Int> {
        self.size.checked_mul(o.size).map(|n| Int::new(self.below != o.below, n))
    }
    /// Division rounds down, and what is left is never below 0.
    pub fn over(self, o: u128) -> Int {
        Int::new(self.below, if self.below { self.size.div_ceil(o) } else { self.size / o })
    }
    pub fn left(self, o: u128) -> Int {
        let r = self.size % o;
        Int::new(false, if self.below && r > 0 { o - r } else { r })
    }
    pub fn is(self, n: Num) -> bool {
        let most = if n.wide || n.low == Low::Int { u128::MAX } else { u64::MAX as u128 };
        self.size <= most && (n.low == Low::Int || !self.below) && (n.low != Low::Pos || self.size > 0)
    }
}

impl Ord for Int {
    fn cmp(&self, o: &Int) -> Ordering {
        match (self.below, o.below) {
            (false, false) => self.size.cmp(&o.size),
            (true, true) => o.size.cmp(&self.size),
            (a, _) => if a { Ordering::Less } else { Ordering::Greater },
        }
    }
}
impl PartialOrd for Int {
    fn partial_cmp(&self, o: &Int) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value {
    Bool(bool),
    Num(Int),
    List(Vec<Value>),
    Set(BTreeSet<Value>),
    Con(Id, usize, Rc<Vec<Value>>),
    Map(Rc<MapValue>),
}

pub type Rows = BTreeMap<Vec<Value>, Ran<Value>>;

/// Where the keys are finitely many, a row for each, and nothing else. Else what holds at every key, and the keys that
/// differ from it. A row may be a fault: it is one for who reads it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MapValue {
    pub rows: Rows,
    pub rest: Rest,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Rest {
    None,
    Same(Ran<Value>),
    /// `lambda vars . body`, with what its other variables are.
    Rule(Vec<Id>, Body, Vec<(Id, Value)>),
}

/// A piece of the model, known by its place: the same piece is the same rule.
#[derive(Clone, Debug)]
pub struct Body(pub E);
impl Body {
    fn at(&self) -> usize {
        Rc::as_ptr(&self.0) as usize
    }
}
impl PartialEq for Body {
    fn eq(&self, o: &Body) -> bool {
        self.at() == o.at()
    }
}
impl Eq for Body {}
impl PartialOrd for Body {
    fn partial_cmp(&self, o: &Body) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Body {
    fn cmp(&self, o: &Body) -> Ordering {
        self.at().cmp(&o.at())
    }
}
impl std::hash::Hash for Body {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.at().hash(h)
    }
}

/// What the variables are: the last one bound is found first.
#[derive(Clone, Default)]
pub struct Env(Option<Rc<(Id, Value, Env)>>);

impl Env {
    pub fn of(v: &[(Id, Value)]) -> Env {
        v.iter().fold(Env::default(), |e, (i, v)| e.with(*i, v.clone()))
    }
    pub fn with(&self, i: Id, v: Value) -> Env {
        Env(Some(Rc::new((i, v, self.clone()))))
    }
    pub fn get(&self, i: Id) -> Option<&Value> {
        let mut e = self;
        while let Some(n) = &e.0 {
            if n.0 == i {
                return Some(&n.1);
            }
            e = &n.2;
        }
        None
    }
    pub fn only(&self, v: &[Id]) -> Vec<(Id, Value)> {
        v.iter().filter_map(|i| self.get(*i).map(|x| (*i, x.clone()))).collect()
    }
}

/// As the mCRL2 tools write it.
pub fn show(core: &Core, v: &Value) -> String {
    let all = |v: &mut dyn Iterator<Item = &Value>| v.map(|v| show(core, v)).collect::<Vec<_>>().join(", ");
    match v {
        Value::Bool(b) => b.to_string(),
        Value::Num(n) => format!("{}{}", if n.below { "-" } else { "" }, n.size),
        Value::List(v) => format!("[{}]", all(&mut v.iter())),
        Value::Set(v) => format!("{{{}}}", all(&mut v.iter())),
        Value::Con(s, k, v) => {
            let n = core.sorts[*s].cons.as_ref().map_or("?", |c| &c[*k].name);
            if v.is_empty() { n.into() } else { format!("{n}({})", all(&mut v.iter())) }
        }
        Value::Map(m) => {
            let row = |(k, v): (&Vec<Value>, &Ran<Value>)| format!("{} -> {}", all(&mut k.iter()), v.as_ref().map_or("fault".into(), |v| show(core, v)));
            let rest = match &m.rest {
                Rest::None => "",
                Rest::Same(_) => ", else one value",
                Rest::Rule(..) => ", else a rule",
            };
            format!("map({}{rest})", m.rows.iter().map(row).collect::<Vec<_>>().join(", "))
        }
    }
}
