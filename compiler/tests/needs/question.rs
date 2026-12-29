// flags: --input adds --ask see_count
// The form of the call is a proposal: a function by the name of the word, that reads the state and leaves it.
let mut s = State::initial()?; assert!(hears(&mut s, Action::adds(3, 7))?);
assert_eq!(s.see_count(&3)?, Some(7)); assert_eq!(s.see_count(&4)?, Some(0));
// It is never a step by itself.
assert!(!s.select(|_, _| true)?);
