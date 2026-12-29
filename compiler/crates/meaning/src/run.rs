//! What one run of the interpreter keeps: what it has worked out once about the model, and how deep it is.
use crate::looked::Looked;
use crate::value::*;
use core_lang::tree::*;
use core_lang::walk::{conjuncts, free};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use text::source::Span;
use text::STACK;

/// Who says what a map given from outside is: the world that the machine stands in.
pub trait Outside {
    /// `None`: it does not know this map.
    fn says(&self, run: &Run, map: Id, with: &[Value], span: Span) -> Option<Ran<Value>>;
}

pub struct Run<'a> {
    pub core: &'a Core,
    pub outside: Option<Rc<dyn Outside>>,
    /// In a trial, a map given from outside says something made up.
    pub invented: bool,
    /// Every value of a sort, when they are finitely many.
    all: RefCell<HashMap<Sort, Option<Rc<Vec<Value>>>>>,
    /// The variables and the conditions of a term, known by its place. The conditions live as long as the run: so no
    /// place is ever taken again.
    free: RefCell<HashMap<usize, Rc<Vec<Id>>>>,
    conditions: RefCell<HashMap<usize, Rc<Vec<E>>>>,
    pub(crate) looked: Looked,
    deep: Cell<usize>,
    calls: Cell<u64>,
}

/// The stack that one call of a map of the model may take, with all that it works out on the way to the next.
const CALL: usize = 32 << 10;
/// The calls that a trial may make: with maps made up, one that calls itself twice may go on for longer than anybody waits.
const CALLS: u64 = 100_000;

impl<'a> Run<'a> {
    pub fn new(core: &'a Core, invented: bool) -> Run<'a> {
        Run { core, outside: None, invented, all: RefCell::default(), free: RefCell::default(), conditions: RefCell::default(), looked: Looked::default(), deep: Cell::new(0), calls: Cell::new(0) }
    }

    /// A new trial, with all its calls.
    pub fn again(&self) {
        self.calls.set(0);
    }

    /// `work` as one call more of the map `f`, unless there are too many.
    pub(crate) fn called<T>(&self, f: &Fun, span: Span, work: impl FnOnce() -> Ran<T>) -> Ran<T> {
        if self.deep.get() >= STACK / CALL {
            return undecided(span, format!("`{}` calls itself more than {} deep", f.name, STACK / CALL));
        }
        self.calls.set(self.calls.get() + 1);
        if self.invented && self.calls.get() > CALLS {
            return undecided(span, format!("more than {CALLS} calls in one trial"));
        }
        self.deep.set(self.deep.get() + 1);
        let r = work();
        self.deep.set(self.deep.get() - 1);
        r
    }

    /// The variables that a term reads, in order, each once.
    pub fn free(&self, e: &E) -> Rc<Vec<Id>> {
        let once = || Rc::new(free(e).into_iter().collect::<BTreeSet<Id>>().into_iter().collect());
        self.free.borrow_mut().entry(Rc::as_ptr(e) as usize).or_insert_with(once).clone()
    }

    /// Whether nothing in this term waits for a value.
    pub(crate) fn known(&self, e: &E, open: &[Id]) -> bool {
        !self.free(e).iter().any(|i| open.contains(i))
    }

    /// The conditions that a condition is made of.
    pub(crate) fn conditions(&self, e: &E) -> Rc<Vec<E>> {
        let place = |e: &E| Rc::as_ptr(e) as usize;
        if let Some(v) = self.conditions.borrow().get(&place(e)) {
            return v.clone();
        }
        let v = Rc::new(conjuncts(e));
        // A part has itself as its only part: so none of them is ever made twice.
        let mut kept = self.conditions.borrow_mut();
        kept.extend(v.iter().map(|p| (place(p), Rc::new(vec![p.clone()]))));
        kept.insert(place(e), v.clone());
        v
    }

    /// Every value of a sort, in order; `None` when they have no end, or when the sort is given and nobody says its values.
    pub fn all(&self, s: &Sort) -> Option<Rc<Vec<Value>>> {
        if let Some(r) = self.all.borrow().get(s) {
            return r.clone();
        }
        let r = core_lang::walk::finite(self.core, s).then(|| Rc::new(self.values(s)));
        self.all.borrow_mut().insert(s.clone(), r.clone());
        r
    }

    fn values(&self, s: &Sort) -> Vec<Value> {
        let one = |s: &Sort| self.all(s).map_or(vec![], |v| v.to_vec());
        let mut out: Vec<Value> = match s {
            Sort::Bool => vec![Value::Bool(false), Value::Bool(true)],
            Sort::Any | Sort::Num(_) | Sort::List(_) => vec![],
            Sort::Set(e, _) => subsets(one(e)).into_iter().map(Value::Set).collect(),
            Sort::Name(i) => {
                let cons = self.core.sorts[*i].cons.iter().flatten().enumerate();
                cons.flat_map(|(k, c)| tuples(c.fields.iter().map(|f| one(&f.1))).into_iter().map(move |v| Value::Con(*i, k, Rc::new(v)))).collect()
            }
            Sort::Map(a, r) => tables(tuples(a.iter().map(one)), one(r)),
        };
        out.sort();
        out
    }
}

fn subsets(v: Vec<Value>) -> Vec<BTreeSet<Value>> {
    v.into_iter().fold(vec![BTreeSet::new()], |sets, x| {
        let with = sets.iter().map(|s| s.iter().cloned().chain([x.clone()]).collect()).collect::<Vec<_>>();
        sets.into_iter().chain(with).collect()
    })
}

/// Every map from these keys to these values.
fn tables(keys: Vec<Vec<Value>>, to: Vec<Value>) -> Vec<Value> {
    let map = |v: Vec<Value>| MapValue { rows: keys.iter().cloned().zip(v.into_iter().map(Ok)).collect::<BTreeMap<_, _>>(), rest: Rest::None };
    tuples(keys.iter().map(|_| to.clone())).into_iter().map(|v| Value::Map(Rc::new(map(v)))).collect()
}

/// Every way to take one value from each list.
pub(crate) fn tuples(v: impl Iterator<Item = Vec<Value>>) -> Vec<Vec<Value>> {
    v.fold(vec![vec![]], |all, v| all.iter().flat_map(|t| v.iter().map(move |x| t.iter().cloned().chain([x.clone()]).collect())).collect())
}
