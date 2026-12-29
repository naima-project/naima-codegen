//! Values of the program beside those of the wiring: a type that the wiring only gives on, and numbers in the size that the
//! program has for them. Written and read back, a value is the same; one that does not fit is told, and never cut.
use crate::{stop, Int, Ran, Val, What};

/// A value of a type of the program. The wiring compares it, and does nothing else with it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Of<T>(pub T);

impl<T: Clone + Ord + std::fmt::Debug + Send + Sync + 'static> Val for Of<T> {
    fn put(&self, o: &mut String) {
        *o += &format!("{:?}", self.0);
    }
    /// No trial makes up what only the program knows: there the sort has values of its own.
    fn get(_: &mut &str) -> Option<Self> {
        None
    }
    fn make(_: &mut u64, _: u32) -> Self {
        unreachable!("only a trial makes up values")
    }
}

/// A number, in the size that the program writes it in.
pub fn fits<A: TryInto<B>, B>(n: A, at: u32) -> Ran<B> {
    n.try_into().or_else(|_| stop(What::Range, at))
}
pub fn int_fits<B: TryFrom<i128>>(n: Int, at: u32) -> Ran<B> {
    let size = i128::try_from(n.size()).ok();
    size.map(|s| if n.below() { -s } else { s }).and_then(|n| n.try_into().ok()).map_or_else(|| stop(What::Range, at), Ok)
}
/// The same, back. `least`: the first number of the sort.
pub fn number<A: TryInto<B>, B: PartialOrd>(n: A, least: B) -> Option<B> {
    n.try_into().ok().filter(|n| *n >= least)
}
pub fn int<A: TryInto<i128>>(n: A) -> Option<Int> {
    n.try_into().ok().map(|n| Int::new(n < 0, n.unsigned_abs()))
}
