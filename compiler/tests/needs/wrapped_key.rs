// flags: 
let mut s = State::initial()?; let who = s.select(|l, _| l.len() == 1 && matches!(&l[0], Action::ends(_)))?; assert!(who);
assert!(does(&mut s, Action::done(3))?);
