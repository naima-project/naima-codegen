// flags:
// Each of two in scopes of their own knows what the other lacks.
let mut s = State::initial()?;
for k in [0, 1, 2, 0] { assert!(does(&mut s, Action::reply(k, (k + 1) % 3))?); }
