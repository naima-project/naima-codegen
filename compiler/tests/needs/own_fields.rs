// flags: --input hears --input grows --input asks
use program::{Tree, Word_ as Word};
let mut s = State::initial()?;
for (w, n) in [(Word::moved(4), 5), (Word::begun, 0), (Word::named(3, 7), 7), (Word::named(2, 7), 0)] {
    assert!(hears(&mut s, Action::hears(w))?); assert!(does(&mut s, Action::tells(n))?);
}
let leaf = |n| Box::new(Tree::leaf(n));
let node = |a, b| Box::new(Tree::node(a, b));
for (t, n) in [(leaf(4), 0), (node(leaf(1), leaf(4)), 1), (node(leaf(1), leaf(5)), 0), (node(node(leaf(1), leaf(2)), leaf(3)), 2)] {
    assert!(hears(&mut s, Action::grows(*t))?); assert!(does(&mut s, Action::tells(n))?);
}
assert!(hears(&mut s, Action::asks(Word::moved(6)))?); assert!(does(&mut s, Action::sees(6))?);
