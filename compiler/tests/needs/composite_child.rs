// flags: --input born
let mut s = State::initial()?; for k in [1, 2] { assert!(hears(&mut s, Action::born(k))?); }
assert!(does(&mut s, Action::a(1))?); assert!(!does(&mut s, Action::b(1))?); assert!(silent(&mut s)?);
assert!(!does(&mut s, Action::b(2))?); assert!(does(&mut s, Action::b(1))?);
