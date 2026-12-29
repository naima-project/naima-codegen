//! Numbers that cannot wrap: `Pos` and `Nat` are `u64`, the wide ones `u128`, and `Int` is exact for the difference of any two.
use crate::{stop, Ran, What};
use std::cmp::Ordering;

/// A whole number with its sign; zero has none.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Int {
    below: bool,
    size: u128,
}

impl Int {
    pub fn new(below: bool, size: u128) -> Int {
        Int { below: below && size > 0, size }
    }
    pub fn below(self) -> bool {
        self.below
    }
    pub fn size(self) -> u128 {
        self.size
    }
}

impl Ord for Int {
    fn cmp(&self, o: &Int) -> Ordering {
        match (self.below, o.below) {
            (false, false) => self.size.cmp(&o.size),
            (true, true) => o.size.cmp(&self.size),
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
        }
    }
}
impl PartialOrd for Int {
    fn partial_cmp(&self, o: &Int) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

pub trait Num: Copy + Ord {
    fn int(self) -> Int;
    /// `None` when it is out of the range of this type.
    fn of(n: Int) -> Option<Self>;
}
impl Num for u64 {
    fn int(self) -> Int {
        Int::new(false, self as u128)
    }
    fn of(n: Int) -> Option<u64> {
        if n.below { None } else { u64::try_from(n.size).ok() }
    }
}
impl Num for u128 {
    fn int(self) -> Int {
        Int::new(false, self)
    }
    fn of(n: Int) -> Option<u128> {
        if n.below { None } else { Some(n.size) }
    }
}
impl Num for Int {
    fn int(self) -> Int {
        self
    }
    fn of(n: Int) -> Option<Int> {
        Some(n)
    }
}

fn seen<N: Num>(n: Option<Int>, at: u32) -> Ran<N> {
    n.and_then(N::of).map_or_else(|| stop(What::Range, at), Ok)
}

/// The same number in another sort.
pub fn cast<N: Num>(n: impl Num, at: u32) -> Ran<N> {
    seen(Some(n.int()), at)
}
/// The same, where 0 is out of range.
pub fn above_0<N: Num>(n: impl Num, at: u32) -> Ran<N> {
    if n.int().size == 0 { stop(What::Range, at) } else { cast(n, at) }
}
/// The same number in another sort, when it is in range there.
pub fn fits<N: Num>(n: impl Num) -> Option<N> {
    N::of(n.int())
}
/// `0, 1, ..` up to before `n`, or to `n` with it. Of what is below 0 there is none.
pub fn up_to(n: impl Num, with: bool) -> std::ops::Range<u128> {
    let n = n.int();
    0..if n.below { 0 } else { n.size.saturating_add(with as u128) }
}
fn plus(a: Int, b: Int) -> Option<Int> {
    if a.below == b.below {
        return a.size.checked_add(b.size).map(|n| Int::new(a.below, n));
    }
    let (a, b) = if a.size >= b.size { (a, b) } else { (b, a) };
    Some(Int::new(a.below, a.size - b.size))
}
pub fn add<N: Num>(a: impl Num, b: impl Num, at: u32) -> Ran<N> {
    seen(plus(a.int(), b.int()), at)
}
pub fn take<N: Num>(a: impl Num, b: impl Num, at: u32) -> Ran<N> {
    let b = b.int();
    seen(plus(a.int(), Int::new(!b.below, b.size)), at)
}
pub fn times<N: Num>(a: impl Num, b: impl Num, at: u32) -> Ran<N> {
    let (a, b) = (a.int(), b.int());
    seen(a.size.checked_mul(b.size).map(|n| Int::new(a.below != b.below, n)), at)
}
/// How often, and what is left. Most numbers have 64 bits, and those are divided faster.
fn parts(a: u128, b: u128) -> (u128, u128) {
    match (u64::try_from(a), u64::try_from(b)) {
        (Ok(a), Ok(b)) => ((a / b) as u128, (a % b) as u128),
        _ => (a / b, a % b),
    }
}
/// Rounds down.
pub fn div<N: Num>(a: impl Num, b: impl Num, at: u32) -> Ran<N> {
    let (a, b) = (a.int(), b.int().size);
    if b == 0 {
        return stop(What::Nothing, at);
    }
    seen(Some(Int::new(a.below, if a.below { a.size.div_ceil(b) } else { parts(a.size, b).0 })), at)
}
/// What is left, never below 0.
pub fn left<N: Num>(a: impl Num, b: impl Num, at: u32) -> Ran<N> {
    let (a, b) = (a.int(), b.int().size);
    if b == 0 {
        return stop(What::Nothing, at);
    }
    let r = parts(a.size, b).1;
    seen(Some(Int::new(false, if a.below && r > 0 { b - r } else { r })), at)
}
pub fn most<N: Num>(a: impl Num, b: impl Num, at: u32) -> Ran<N> {
    seen(Some(a.int().max(b.int())), at)
}
pub fn fewest<N: Num>(a: impl Num, b: impl Num, at: u32) -> Ran<N> {
    seen(Some(a.int().min(b.int())), at)
}
