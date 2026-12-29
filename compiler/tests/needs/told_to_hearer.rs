// flags: --input put --input owns
let mut s = State::initial()?; assert!(!s.select(|_, _| true)?);
assert!(hears(&mut s, Action::put(5, 7))?); assert!(hears(&mut s, Action::put(2, 9))?); assert!(hears(&mut s, Action::put(4, 1))?);
assert!(!does(&mut s, Action::answered(4, vec![1]))?);
assert!(does(&mut s, Action::told(2, vec![9]))?); assert!(does(&mut s, Action::passed(5, vec![7]))?);
assert!(hears(&mut s, Action::owns(4))?);
assert!(does(&mut s, Action::answered(4, vec![1]))?);
assert!(!s.select(|_, _| true)?);
