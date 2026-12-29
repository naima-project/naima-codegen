// flags: --input early --input late
// Two inputs wait, of which only the second can be heard, and a step is always possible.
let mut host = rt::host::Host::new(State::initial()?);
host.offer(Action::early(1));
let late = host.offer(Action::late(2));
let mut turns = 0;
let heard = loop {
    turns += 1; assert!(turns <= 4, "`late` waits for ever");
    if let rt::host::Turn::Step(s) = host.turn()? { if let Some(t) = s.heard { break t; } }
};
assert_eq!(heard, late);
// What it opened lets the other be heard; and both have their answer.
let mut got = vec![];
host.run(40, |s| got.extend(s.label.iter().filter(|a| matches!(a, Action::got(_))).cloned()))?;
assert_eq!(got, [Action::got(2), Action::got(1)]);
assert_eq!(host.waiting(), 0);
