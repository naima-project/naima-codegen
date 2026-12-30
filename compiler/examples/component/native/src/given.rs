//! What the native program is given. The host of the component has the same two functions.
include!("../../who.rs");

pub fn greet(who: &Who) -> Who {
    Who(who.0.to_ascii_uppercase())
}

pub fn weigh(all: &[u64], who: &Who) -> u64 {
    all.first().map_or(0, |n| n / 2) + who.0.len() as u64
}
