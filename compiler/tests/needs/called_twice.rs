// flags: --input go
let mut s = State::initial()?; assert!(hears(&mut s, Action::go(1))?);
for a in [Some(1), None, Some(2), Some(1), None] { assert!(match a { Some(k) => does(&mut s, Action::a(k))?, None => silent(&mut s)? }); }
assert!(s.terminated());
