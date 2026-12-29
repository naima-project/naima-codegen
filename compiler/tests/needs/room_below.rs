// flags: --input hears --input tops
let mut s = State::initial()?; let most = u64::MAX;
assert!(hears(&mut s, Action::hears(most - 1))?); assert!(does(&mut s, Action::tells(most - 1))?);
assert!(hears(&mut s, Action::hears(2))?); assert!(does(&mut s, Action::full)?);
assert!(hears(&mut s, Action::hears(1))?); assert!(does(&mut s, Action::tells(most))?);
assert!(hears(&mut s, Action::hears(most))?); assert!(does(&mut s, Action::full)?);
assert!(hears(&mut s, Action::tops(5, 3))?); assert!(!does(&mut s, Action::tells(3))?); assert!(!does(&mut s, Action::tells(6))?); assert!(does(&mut s, Action::tells(5))?);
assert!(hears(&mut s, Action::tops(5, 3))?); assert!(!does(&mut s, Action::tells_two(6))?); assert!(does(&mut s, Action::tells_two(5))?);
