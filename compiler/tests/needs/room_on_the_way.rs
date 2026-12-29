// flags: --input hears --input adds --input thirds
let mut s = State::initial()?; let most = u64::MAX;
for (a, b, n) in [(3, 5, 4), (most, most, most), (most, most - 1, most - 1), (0, 1, 0)] {
    assert!(hears(&mut s, Action::hears(a, b))?); assert!(does(&mut s, Action::tells(n))?);
}
assert!(hears(&mut s, Action::thirds(most))?); assert!(does(&mut s, Action::tells(most))?);
assert!(hears(&mut s, Action::adds(most, 0))?); assert!(does(&mut s, Action::tells(most))?);
assert!(hears(&mut s, Action::adds(most, 1))?);
let fault = s.select(|_, _| true).expect_err("it does not fit");
assert_eq!((fault.what, program::AT[fault.at as usize].1), (rt::What::Range, 7));
