//! Several values, or their sorts, as one of Rust: the key of a table, of a machine or of a map, and what a search has found.

/// Rust compares so many by itself. More are one inside the other, in the same order: there may be any number.
const MOST: usize = 12;

/// `()`, `k`, `(k, l)`: as a value, as a type and as a pattern.
pub fn key(mut v: Vec<String>) -> String {
    if v.len() == 1 {
        return v.remove(0);
    }
    if v.len() > MOST {
        let more = v.split_off(MOST - 1);
        v.push(key(more));
    }
    format!("({})", v.join(", "))
}

/// The one at `k` of the `n` in the key `name`.
pub fn part(name: &str, k: usize, n: usize) -> String {
    match n {
        1 => name.into(),
        _ if n <= MOST || k < MOST - 1 => format!("{name}.{k}"),
        _ => part(&format!("{name}.{}", MOST - 1), k + 1 - MOST, n + 1 - MOST),
    }
}
