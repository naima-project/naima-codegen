// flags: --input born
let mut s = State::initial()?; for k in [0, 1] { assert!(hears(&mut s, Action::born(k))?); }
assert!(does(&mut s, Action::a(0))?); assert!(silent(&mut s)?); assert!(!does(&mut s, Action::a(1))?);
