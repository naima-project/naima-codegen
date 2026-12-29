//! What a compiled machine stands on. A fault of the program is never a panic and never another value: it is an `Err` that
//! says where in the model it is, and the machine it happens in stops.
#![forbid(unsafe_code)]
mod form;
mod machine;
mod machines;
mod map;
mod num;
mod outside;
mod own;
mod program;
pub mod host;
pub mod process;
mod queue;
mod range;
mod rows;
pub mod serve;
pub mod soup;
pub mod steps;
mod val;

pub use form::{get_list, get_set, no_zero, place, put_each, put_place, put_set, Form};
pub use machine::{Did, Heard, Machine, Role, Steps};
pub use machines::{Joined, Lost, Machines, Takes};
pub use map::{Map, Rest};
pub use num::fits as in_range;
pub use num::*;
pub use outside::{Ask, Closed, End, MayFail, Open};
pub use own::{Own, Things};
pub use program::{fits, int, int_fits, number, Of};
pub use queue::{Moment, Running, Then, Wiring};
pub use range::{keys_from_1_of_2, keys_from_1_of_3, keys_from_2_of_3, keys_from_1_of_4, keys_from_2_of_4, keys_from_3_of_4};
pub use std::collections::BTreeSet as Set;
pub use val::{eat, invent, roll, text, All, Never, Val};

/// Why a machine stopped, and the place in the model: a row of its `AT`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Fault {
    pub at: u32,
    pub what: What,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum What {
    /// A number out of the range of its sort.
    Range,
    /// The first, the last, the rest or the least of nothing; an element past the end; a division by 0.
    Nothing,
    /// A field that this constructor does not have.
    Field,
    /// No equation says what the value is.
    NoEquation,
    /// Two equations say different things.
    TwoEquations,
    /// The outside brought what it had promised not to bring.
    Promise,
    /// What was given away, or was never here, is lent or given.
    Away,
    /// Something written as always true is false.
    Fact,
    /// Two steps take one word, and they lead to different states.
    TwoSteps,
    /// It says words by itself and comes back to where it was.
    NeverRests,
    /// A question about maps with keys without end that has no answer in finite time.
    Endless,
    /// A table has no row for this key.
    NoRow,
    /// There is no machine with this key.
    NoMachine,
    /// A machine is read that has come to its end, or is on its way to a place where it rests.
    InASequence,
    /// One of many machines has something to say as it begins, and nobody would know when.
    Opens,
}

pub type Ran<T> = Result<T, Fault>;

pub fn stop<T>(what: What, at: u32) -> Ran<T> {
    Err(Fault { at, what })
}

pub fn first<T: Clone>(l: &[T], at: u32) -> Ran<T> {
    l.first().cloned().map_or_else(|| stop(What::Nothing, at), Ok)
}
pub fn end<T: Clone>(l: &[T], at: u32) -> Ran<T> {
    l.last().cloned().map_or_else(|| stop(What::Nothing, at), Ok)
}
pub fn rest<T: Clone>(l: &[T], at: u32) -> Ran<Vec<T>> {
    l.get(1..).map_or_else(|| stop(What::Nothing, at), |l| Ok(l.to_vec()))
}
pub fn front<T: Clone>(l: &[T], at: u32) -> Ran<Vec<T>> {
    if l.is_empty() { stop(What::Nothing, at) } else { Ok(l[..l.len() - 1].to_vec()) }
}
/// `rest` and `front`, of a list that is changed where it stands.
pub fn drop_first<T>(l: &mut Vec<T>, at: u32) -> Ran<()> {
    if l.is_empty() { stop(What::Nothing, at) } else { Ok(drop(l.remove(0))) }
}
pub fn drop_last<T>(l: &mut Vec<T>, at: u32) -> Ran<()> {
    l.pop().map_or_else(|| stop(What::Nothing, at), |_| Ok(()))
}
pub fn nth<T: Clone>(l: &[T], n: u128, at: u32) -> Ran<T> {
    usize::try_from(n).ok().and_then(|n| l.get(n)).cloned().map_or_else(|| stop(What::Nothing, at), Ok)
}
pub fn least<T: Clone>(s: &Set<T>, at: u32) -> Ran<T> {
    s.iter().next().cloned().map_or_else(|| stop(What::Nothing, at), Ok)
}
pub fn put_first<T: Clone>(x: T, l: &[T]) -> Vec<T> {
    std::iter::once(x).chain(l.iter().cloned()).collect()
}
pub fn put_last<T: Clone>(l: &[T], x: T) -> Vec<T> {
    l.iter().cloned().chain([x]).collect()
}
pub fn join<T: Clone>(a: &[T], b: &[T]) -> Vec<T> {
    a.iter().chain(b).cloned().collect()
}
pub fn union<T: Ord + Clone>(a: &Set<T>, b: &Set<T>) -> Set<T> {
    a.union(b).cloned().collect()
}
pub fn minus<T: Ord + Clone>(a: &Set<T>, b: &Set<T>) -> Set<T> {
    a.difference(b).cloned().collect()
}
/// The set and one more, and the set without one.
pub fn with_one<T: Ord + Clone>(a: &Set<T>, x: T) -> Set<T> {
    add_one(a.clone(), x)
}
pub fn without<T: Ord + Clone>(a: &Set<T>, x: &T) -> Set<T> {
    a.iter().filter(|y| *y != x).cloned().collect()
}
/// `union` and `minus` of a set that nobody else has: it is changed, and no other is made.
pub fn add_one<T: Ord>(mut a: Set<T>, x: T) -> Set<T> {
    a.insert(x);
    a
}
pub fn add_all<T: Ord + Clone>(mut a: Set<T>, b: &Set<T>) -> Set<T> {
    a.extend(b.iter().cloned());
    a
}
pub fn take_out_one<T: Ord>(mut a: Set<T>, x: &T) -> Set<T> {
    a.remove(x);
    a
}
pub fn take_out_all<T: Ord>(mut a: Set<T>, b: &Set<T>) -> Set<T> {
    a.retain(|x| !b.contains(x));
    a
}
pub fn meet<T: Ord + Clone>(a: &Set<T>, b: &Set<T>) -> Set<T> {
    a.intersection(b).cloned().collect()
}
/// Whether a list has a value, one by one: a map among its elements is compared key by key.
pub fn among<T: Val>(x: &T, l: &[T], at: u32) -> Ran<bool> {
    for y in l {
        if x.same(y, at)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What the equations of a map have said so far: all that fit must say the same.
pub fn says<T: Val>(said: &mut Option<T>, v: T, at: u32) -> Ran<()> {
    match said {
        Some(o) if !o.same(&v, at)? => stop(What::TwoEquations, at),
        Some(_) => Ok(()),
        None => {
            *said = Some(v);
            Ok(())
        }
    }
}
