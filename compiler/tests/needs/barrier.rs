// flags:
// 24 alike do one step together: met once, and not in each of their orders.
let mut s = State::initial()?;
for k in 0..24 { assert!(does(&mut s, Action::go(k))?); }
let mut met = 0; assert!(!s.select(|_, _| { met += 1; false })?); assert_eq!(met, 1);
assert!(does(&mut s, Action::all(0))?);
