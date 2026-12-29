//! Lines that the language had and has no more: how each is written now.
use super::pieces::word;
use text::cursor::{Cursor, Got};
use text::source::Message;

const TODAY: &[(&[&str], &str)] = &[
    (&["given"], "`prim x: T` when it never changes; else `table x: T`, and the event that brings it: `begins(v) -> x = v`"),
    (&["hold"], "`table x: T = v`; for a type of the program that nobody looks into, `rust T = PATH opaque`"),
    (&["effect"], "`ask n(..): T else event(..)`, and `n(..) = v -> ..` for its answer; how it is done is a function of the program"),
    (&["in"], "`event w(x: S)`, and `w(x) -> ..`"),
    (&["born"], "nothing: the row that makes the machine knows that it begins"),
    (&["include", "uses"], "`name = folder`, a wiring inside this one; its words are `name.word`"),
    (&["driven"], "nothing: `compiler rust <role>` prints a role that the program steps itself"),
    (&["foreign", "shape", "public"], "`rust S = PATH: pattern = term | ..`"),
    (&["change"], "`prim f(x: S, ..): S`, and `x = f(x, ..)`"),
    (&["under"], "nothing: another build is another function for the same `ask`"),
    (&["pure"], "nothing: it changed nothing"),
    (&["pub"], "an `event` that is told, or a `question` that is asked"),
    (&["import", "shell", "shared", "impl", "on", "trait", "time", "default", "share", "view", "macro"], "nothing: what stands around the machines is the program that tells the events and answers the asks"),
];

pub fn is_old(w: &str) -> bool {
    TODAY.iter().any(|(old, _)| old.contains(&w))
}

pub fn refused<T>(c: &mut Cursor) -> Got<T> {
    let w = word(c)?;
    let today = TODAY.iter().find(|(old, _)| old.contains(&&*w.text)).map_or("", |t| t.1);
    Err(Box::new(Message::refused(w.span, format!("`{w}` is no longer written"), today)))
}
