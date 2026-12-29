//! What was found out about conditions without running them, each once. The terms made on the way are kept here for as long as the
//! run lives: a term is known by its place, and so no place is ever taken again.
use core_lang::elsewhere::{bounded, elsewhere, Near};
use core_lang::implied::{implied, Seen};
use core_lang::tree::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

/// The near keys, and what holds elsewhere.
type Bounds = Rc<(Vec<Near>, E)>;
/// The conditions by their places, and the open variables.
type Asked = (Vec<usize>, Vec<Id>);
/// A question put once, and its answer.
type Once<Q, A> = RefCell<HashMap<Q, Option<A>>>;

#[derive(Default)]
pub struct Looked {
    bounds: Once<Asked, (usize, Bounds)>,
    says: Once<(Asked, Vec<Seen>), (Seen, E)>,
    far: Once<usize, Bounds>,
}

impl Looked {
    /// The first of the open variables, by its number among them, that the conditions bound; and by what.
    pub fn bounds(&self, core: &Core, open: &[Id], that: &[E]) -> Option<(usize, Bounds)> {
        let one = || open.iter().enumerate().find_map(|(k, i)| bounded(core, *i, open, that).map(|b| (k, Rc::new(b))));
        self.bounds.borrow_mut().entry(asked(open, that)).or_insert_with(one).clone()
    }

    pub fn says(&self, core: &Core, open: &[Id], that: &[E], seen: &[Seen]) -> Option<(Seen, E)> {
        self.says.borrow_mut().entry((asked(open, that), seen.to_vec())).or_insert_with(|| implied(core, open, that, seen)).clone()
    }

    /// `lambda keys . body` elsewhere, if that can be told.
    pub fn far(&self, core: &Core, keys: &[Id], body: &E) -> Option<Bounds> {
        let one = || {
            let (near, far) = elsewhere(core, keys, &[], body);
            far.map(|f| Rc::new((near, f)))
        };
        self.far.borrow_mut().entry(place(body)).or_insert_with(one).clone()
    }
}

fn asked(open: &[Id], that: &[E]) -> Asked {
    (that.iter().map(place).collect(), open.to_vec())
}
fn place(e: &E) -> usize {
    Rc::as_ptr(e) as usize
}
