// flags: --input born --input inner
let mut s = State::initial()?; for k in [1, 2] { assert!(hears(&mut s, Action::born(k))?); }
assert!(hears(&mut s, Action::inner(1, 5))?); assert!(!hears(&mut s, Action::inner(3, 5))?);
assert!(does(&mut s, Action::c(1, 5))?); assert!(!does(&mut s, Action::c(2, 5))?); assert!(does(&mut s, Action::a(2))?);
