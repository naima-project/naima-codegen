// flags: --input born --input set
let mut s = State::initial()?;
assert!(!s.select(|_, _| true)?);
assert!(hears(&mut s, Action::born(3))?); assert!(does(&mut s, Action::nobody(3))?); assert!(!s.select(|_, _| true)?);
let mut t = s.clone();
assert!(hears(&mut t, Action::set(1))?); assert!(!t.select(|_, _| true)?);
assert!(hears(&mut s, Action::set(0))?);
assert_eq!(s.select(|_, _| true).unwrap_err().what, rt::What::Endless);
