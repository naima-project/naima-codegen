// flags: --input ends
let mut s = State::initial()?; assert!(hears(&mut s, Action::ends(1))?); assert!(hears(&mut s, Action::ends(0))?);
assert!(does(&mut s, Action::good)?);
