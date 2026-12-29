//! What a wiring keeps for the program and never looks into. In the wiring there is only a name, which can be compared, copied
//! and told; the thing itself lies in one place, and it is lent for one act, given away, or dropped when nobody names it.
use crate::{eat, stop, Fault, Ran, Val, What};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt::{Debug, Formatter};
use std::sync::Arc;

/// The name of a thing; and the thing too, on its way in or out.
pub struct Own<T> {
    name: Arc<u64>,
    thing: Option<Arc<T>>,
}

impl<T> Own<T> {
    /// For an event or an answer that brings it.
    pub fn new(thing: T) -> Own<T> {
        Own { name: Arc::new(0), thing: Some(Arc::new(thing)) }
    }
    /// The thing that an output brings. `None` where a copy of the output is still about.
    pub fn take(self) -> Option<T> {
        self.thing.and_then(Arc::into_inner)
    }
}

impl<T> Clone for Own<T> {
    fn clone(&self) -> Self {
        Own { name: self.name.clone(), thing: self.thing.clone() }
    }
}
impl<T> Debug for Own<T> {
    fn fmt(&self, f: &mut Formatter) -> std::fmt::Result {
        write!(f, "#{}", self.name)
    }
}
impl<T> PartialEq for Own<T> {
    fn eq(&self, o: &Self) -> bool {
        self.name == o.name
    }
}
impl<T> Eq for Own<T> {}
impl<T> PartialOrd for Own<T> {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl<T> Ord for Own<T> {
    fn cmp(&self, o: &Self) -> Ordering {
        self.name.cmp(&o.name)
    }
}
/// A trial knows the name alone, and has no thing.
impl<T: Send + Sync + 'static> Val for Own<T> {
    fn put(&self, o: &mut String) {
        *o += &format!("(0 {})", self.name);
    }
    fn get(s: &mut &str) -> Option<Self> {
        eat(s, "(0")?;
        u64::get(s)?;
        eat(s, ")")?;
        Some(Own { name: Arc::new(0), thing: None })
    }
    fn make(_: &mut u64, _: u32) -> Self {
        Own { name: Arc::new(0), thing: None }
    }
}

/// The things of one type that a wiring has.
pub struct Things<T> {
    came: u64,
    /// By name; and nothing, where it was given away and somebody still names it.
    all: BTreeMap<Arc<u64>, Option<T>>,
}

impl<T> Default for Things<T> {
    fn default() -> Self {
        Things { came: 0, all: BTreeMap::new() }
    }
}

impl<T> Things<T> {
    /// One that comes from outside gets a new name; one that has a name keeps it. `none`: what stands for the thing in a trial.
    pub fn comes(&mut self, o: &mut Own<T>, none: Option<T>, at: u32) -> Ran<()> {
        if *o.name > 0 && o.thing.is_none() {
            return Ok(());
        }
        let Some(thing) = o.thing.take().map_or(none, Arc::into_inner) else { return stop(What::Away, at) };
        self.came += 1;
        o.name = Arc::new(self.came);
        self.all.insert(o.name.clone(), Some(thing));
        Ok(())
    }
    pub fn lends(&mut self, o: &Own<T>, at: u32) -> Ran<&mut T> {
        self.all.get_mut(&o.name).and_then(Option::as_mut).ok_or(Fault { at, what: What::Away })
    }
    pub fn gives(&mut self, o: &Own<T>, at: u32) -> Ran<T> {
        self.all.get_mut(&o.name).and_then(Option::take).ok_or(Fault { at, what: What::Away })
    }
    /// The same, with its name, for an output.
    pub fn gives_out(&mut self, o: &Own<T>, at: u32) -> Ran<Own<T>> {
        self.gives(o, at).map(|t| Own { name: o.name.clone(), thing: Some(Arc::new(t)) })
    }
    /// What nobody names any more goes.
    pub fn forgets(&mut self) {
        self.all.retain(|name, _| Arc::strong_count(name) > 1);
    }
}
