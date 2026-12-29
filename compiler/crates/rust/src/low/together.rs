//! Two things done one after the other, whose first conditions are the same: these are looked at once.
use super::Do;

/// `a`, and then `b` where `a` has not led to an end; `None` where they cannot stand in one block.
pub fn together(a: &[Do], b: &[Do]) -> Option<Vec<Do>> {
    match (a, b) {
        // A name for the same value is given once.
        ([x, a @ ..], [y, b @ ..]) if is_name(x) && is_same_name(x, y) => Some([vec![x.clone()], together(a, b)?].concat()),
        _ if a.iter().any(is_name) => None,
        // After an end nothing is done.
        _ if ends(a) => Some(a.to_vec()),
        ([before @ .., x], [y, after @ ..]) => {
            let both = one_door(x, y).map_or_else(|| vec![x.clone(), y.clone()], |d| vec![d]);
            Some([before, &both, after].concat())
        }
        _ => Some([a, b].concat()),
    }
}

/// Whether the function is left with these, wherever they are reached.
fn ends(v: &[Do]) -> bool {
    matches!(v.last(), Some(Do::Next(..) | Do::End))
}
fn is_name(d: &Do) -> bool {
    matches!(d, Do::Let(..) | Do::Lets(..))
}
fn is_same_name(a: &Do, b: &Do) -> bool {
    match (a, b) {
        (Do::Let(i, x), Do::Let(j, y)) => i == j && x == y,
        (Do::Lets(v, x), Do::Lets(w, y)) => v == w && x == y,
        _ => false,
    }
}

/// The two as one, where the same condition leads to both, or one side of it to the first and the other to the second.
fn one_door(a: &Do, b: &Do) -> Option<Do> {
    match (a, b) {
        (Do::If(c, v, w), Do::If(d, x, y)) if c == d => Some(Do::If(c.clone(), together(v, x)?, together(w, y)?)),
        (Do::Open(e, s, k, n, v), Do::Open(f, t, l, o, w)) if (e, s, k, n) == (f, t, l, o) => Some(Do::Open(e.clone(), *s, *k, n.clone(), together(v, w)?)),
        (Do::First(e, x, l, v), Do::First(f, y, k, w)) if (e, x, l) == (f, y, k) => Some(Do::First(e.clone(), *x, *l, together(v, w)?)),
        (Do::Fits(i, e, v), Do::Fits(j, f, w)) if (i, e) == (j, f) => Some(Do::Fits(*i, e.clone(), together(v, w)?)),
        _ => None,
    }
}
