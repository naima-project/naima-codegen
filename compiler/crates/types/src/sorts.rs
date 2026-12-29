//! What two sorts have to do with each other: the least that holds both, and where one may stand for another.
use core_lang::tree::{expr, Kind, Low, Num, Sort, E};

pub fn num(low: Low, wide: bool) -> Sort {
    Sort::Num(Num { low, wide: wide && low != Low::Int })
}

pub fn list(s: Sort) -> Sort {
    Sort::List(Box::new(s))
}

pub fn set(s: Sort, finite: bool) -> Sort {
    Sort::Set(Box::new(s), finite)
}

/// The least sort that both can be seen in. In a container this is a guess: `check` then asks each part.
pub fn join(a: &Sort, b: &Sort) -> Option<Sort> {
    Some(match (a, b) {
        (Sort::Any, s) | (s, Sort::Any) => s.clone(),
        (Sort::Num(a), Sort::Num(b)) => num(a.low.min(b.low), a.wide || b.wide),
        (Sort::List(a), Sort::List(b)) => list(join(a, b)?),
        (Sort::Set(a, f), Sort::Set(b, g)) => set(join(a, b)?, *f && *g),
        (Sort::Map(a, r), Sort::Map(b, s)) if a.len() == b.len() => {
            // A map is not seen in another sort, so its parts have one sort each.
            let one = |a: &Sort, b: &Sort| if same(a, b) { join(a, b) } else { None };
            Sort::Map(a.iter().zip(b).map(|(a, b)| one(a, b)).collect::<Option<_>>()?, Box::new(one(r, s)?))
        }
        (a, b) if a == b => a.clone(),
        _ => return None,
    })
}

/// One sort for mCRL2: the width of a number is ours alone, and what is always empty has every sort.
pub fn same(a: &Sort, b: &Sort) -> bool {
    match (a, b) {
        (Sort::Any, _) | (_, Sort::Any) => true,
        (Sort::Num(a), Sort::Num(b)) => a.low == b.low,
        (Sort::List(a), Sort::List(b)) => same(a, b),
        (Sort::Set(a, f), Sort::Set(b, g)) => f == g && same(a, b),
        (Sort::Map(a, r), Sort::Map(b, s)) => a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b)) && same(r, s),
        (a, b) => a == b,
    }
}

/// `a` stands where `b` is wanted: the same, or a number or a finite set seen in a wider sort.
pub fn fits(a: &Sort, b: &Sort) -> bool {
    match (a, b) {
        (Sort::Num(a), Sort::Num(b)) => a.low >= b.low,
        (Sort::Set(a, f), Sort::Set(b, g)) => (*f || !*g) && same(a, b),
        (a, b) => same(a, b),
    }
}

/// The same value in another sort, when it is another.
pub fn cast(e: E, to: &Sort) -> E {
    let to = fill(to, &e.sort);
    if e.sort == to { e } else { expr(e.span, to, Kind::Cast(e)) }
}

/// `want`, with what it leaves open taken from `is`.
pub fn fill(want: &Sort, is: &Sort) -> Sort {
    match (want, is) {
        (Sort::Any, s) => s.clone(),
        (Sort::List(a), Sort::List(b)) => list(fill(a, b)),
        (Sort::Set(a, f), Sort::Set(b, _)) => set(fill(a, b), *f),
        (Sort::Map(a, r), Sort::Map(b, s)) if a.len() == b.len() => Sort::Map(a.iter().zip(b).map(|(a, b)| fill(a, b)).collect(), Box::new(fill(r, s))),
        (w, _) => w.clone(),
    }
}
