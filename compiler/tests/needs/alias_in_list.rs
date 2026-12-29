// flags:
let mut s = State::initial()?;
for n in 0..3u64 { assert!(does(&mut s, Action::told(n))?); }
