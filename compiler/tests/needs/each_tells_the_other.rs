// flags: 
let mut s = State::initial()?; assert!(does(&mut s, Action::told(3, 8))?);
assert!(does(&mut s, Action::done(8))?);
