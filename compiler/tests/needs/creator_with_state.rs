// flags: --input born --input over
let mut s = State::initial()?; assert!(hears(&mut s, Action::born(1))?); assert!(!hears(&mut s, Action::born(1))?);
assert!(hears(&mut s, Action::over(1))?); assert!(hears(&mut s, Action::born(1))?); assert!(does(&mut s, Action::a(1))?);
