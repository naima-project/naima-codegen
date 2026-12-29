// flags:
// One function with no end of keys, and another of the same sort whose rows are gone through: only the first is never asked for them.
let mut s = State::initial()?;
assert!(does(&mut s, Action::put(2))?);
assert!(does(&mut s, Action::has(2))?);
assert!(!does(&mut s, Action::has(1))?);
assert!(does(&mut s, Action::see(vec![0, 1]))?);
