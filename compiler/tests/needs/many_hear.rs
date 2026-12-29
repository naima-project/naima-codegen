// flags:
let mut s = State::initial()?;
for n in [0, 1, 0] {
    assert!(does(&mut s, Action::told(n))?);
    for w in [Action::w9, Action::w1, Action::w2, Action::w3, Action::w4, Action::w5, Action::w6, Action::w7, Action::w8] {
        assert!(!does(&mut s, Action::told(1 - n))?); assert!(does(&mut s, w)?);
    }
}
