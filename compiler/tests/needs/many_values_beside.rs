// flags:
let (mut s, mut cursor, mut label, mut at) = (State::initial()?, rt::steps::Cursor::default(), vec![], vec![]);
let mut seen = std::collections::BTreeSet::new();
for _ in 0..400 { assert!(rt::steps::take(&mut s, &mut cursor, None, &mut label, &mut at)?); seen.extend(label.clone()); }
assert_eq!(seen.len(), 42);
