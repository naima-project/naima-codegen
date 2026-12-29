// flags: --input born --input set
let mut s = State::initial()?;
assert!(!s.select(|_, _| true)?);
assert!(hears(&mut s, Action::born(3))?); assert!(does(&mut s, Action::nobody(3))?); assert!(does(&mut s, Action::done(3))?);
for k in [3, 7, 9] { assert!(hears(&mut s, Action::born(k))?); }
assert!(hears(&mut s, Action::set(1))?);
assert!(!does(&mut s, Action::nobody(3))?); assert!(does(&mut s, Action::nobody(7))?); assert!(!does(&mut s, Action::nobody(9))?);
assert!(hears(&mut s, Action::set(0))?);
assert!(does(&mut s, Action::nobody(9))?); assert!(does(&mut s, Action::nobody(3))?);
