// flags: --input set --input set2 --ask see_a
let mut s = State::initial()?; assert_eq!(s.see_a()?, Some(0));
assert!(hears(&mut s, Action::set2(0))?); assert_eq!(s.see_a()?, Some(0));
assert!(hears(&mut s, Action::set2(4))?); assert_eq!(s.see_a()?, None);
assert!(does(&mut s, Action::keep(4))?); assert_eq!(s.see_a()?, Some(4));
