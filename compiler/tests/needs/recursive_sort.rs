// flags: --input hears
let mut s = State::initial()?;
for (i, n) in [5u64, 2, 9, 1].into_iter().enumerate() {
    assert!(hears(&mut s, Action::hears(program::Name::plain(n), n))?);
    assert!(does(&mut s, Action::says(program::Name::plain(n), i as u64 + 1))?);
}
