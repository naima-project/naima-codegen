//! The loop, with small programs written by hand in the way of the compiler's.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::thread;
use std::time::Duration;

use rt::host::native::{self, End};
use rt::host::{Host, Stop, Turn, Woken};
use rt::process::{Process, Selector};
use rt::steps::{Cursor, Steps};
use rt::{Fault, Ran, What};

thread_local!(static ALLOCATIONS: Cell<usize> = const { Cell::new(0) });
struct Counting;
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.with(|n| n.set(n.get() + 1));
        System.alloc(layout)
    }
    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        System.dealloc(pointer, layout)
    }
}
#[global_allocator]
static COUNTING: Counting = Counting;

/// A rule is one alternative: the input it hears, when it is enabled, what it does.
#[derive(Clone, Copy)]
struct Rule {
    name: &'static str,
    hears: bool,
    when: fn(u32) -> bool,
    then: fn(u32) -> Ran<u32>,
}

const END: u32 = 1000;

fn on(name: &'static str, when: fn(u32) -> bool, then: fn(u32) -> Ran<u32>) -> Rule {
    Rule { name, hears: true, when, then }
}
fn inner(name: &'static str, when: fn(u32) -> bool, then: fn(u32) -> Ran<u32>) -> Rule {
    Rule { name, hears: false, when, then }
}

struct Toy {
    rules: Vec<Rule>,
    place: u32,
    version: u64,
    /// The searches made for an input.
    asked: usize,
}

fn toy(rules: &[Rule]) -> Host<Toy> {
    Host::new(Toy { rules: rules.to_vec(), place: 0, version: 0, asked: 0 })
}

impl Process for Toy {
    type Action = &'static str;
    const OPEN: bool = true;
    fn terminated(&self) -> bool {
        self.place == END
    }
    fn choose(&mut self, _: Option<&Self::Action>, _: &mut Selector<'_, Self::Action>) -> Ran<bool> {
        unimplemented!("the loop asks `next`")
    }
}

impl Steps for Toy {
    fn next(&mut self, cursor: &mut Cursor, input: Option<&Self::Action>, label: &mut Vec<Self::Action>, at: &mut Vec<usize>) -> Ran<bool> {
        self.asked += input.is_some() as usize;
        cursor.begin(1);
        for key in cursor.from()..self.rules.len() as u64 {
            let rule = self.rules[key as usize];
            let fits = match input {
                Some(input) => rule.hears && *input == rule.name,
                None => !rule.hears,
            };
            if !cursor.enter(key) {
                continue;
            }
            if fits && (rule.when)(self.place) && cursor.take() {
                cursor.leave();
                let place = (rule.then)(self.place)?;
                self.version += (place != self.place) as u64;
                self.place = place;
                label.clear();
                label.push(rule.name);
                at.clear();
                at.push(key as usize);
                return Ok(true);
            }
            cursor.leave();
        }
        Ok(false)
    }
    fn stamp(&self, _: &Self::Action) -> u64 {
        self.version
    }
    fn listens(&self) -> bool {
        self.rules.iter().any(|r| r.hears && (r.when)(self.place))
    }
}

fn always(_: u32) -> bool {
    true
}
fn never(_: u32) -> bool {
    false
}
fn stay(p: u32) -> Ran<u32> {
    Ok(p)
}

/// What a turn did, as a word and the input it heard.
fn turn(host: &mut Host<Toy>) -> (&'static str, bool) {
    match host.turn().unwrap() {
        Turn::Step(step) => {
            assert_eq!(step.label.len(), 1);
            (step.label[0], step.heard.is_some())
        }
        Turn::Waiting => ("waiting", false),
        Turn::Unheard(_) => ("unheard", false),
        Turn::Deadlock => ("deadlock", false),
        Turn::Terminated => ("terminated", false),
    }
}

#[test]
fn a_refused_head_and_a_busy_program_do_not_starve() {
    let mut host = toy(&[on("early", never, stay), on("late", always, stay), on("busy", always, stay), inner("tick", always, stay)]);
    host.offer("early");
    for _ in 0..3 {
        host.offer("busy");
    }
    let late = host.offer("late");
    let n = host.waiting();
    let mut turns = 0;
    loop {
        turns += 1;
        assert!(turns <= 2 * n);
        match host.turn().unwrap() {
            Turn::Step(step) if step.heard == Some(late) => break,
            _ => {
                host.offer("busy");
            }
        }
    }
    assert!(host.withdraw(late).is_none());
}

#[test]
fn lanes_take_turns() {
    let mut host = toy(&[on("in", always, stay), inner("tick", always, stay)]);
    host.offer("in");
    host.offer("in");
    let steps: Vec<_> = (0..5).map(|_| turn(&mut host).0).collect();
    assert_eq!(steps, ["in", "tick", "in", "tick", "tick"]);
}

#[test]
fn withdrawn_is_never_heard() {
    let mut host = toy(&[on("in", always, stay)]);
    let ticket = host.offer("in");
    assert_eq!(host.withdraw(ticket), Some("in"));
    assert_eq!(host.withdraw(ticket), None);
    assert_eq!(turn(&mut host), ("waiting", false));
}

#[test]
fn order_within_a_source() {
    let mut host = toy(&[on("first", |p| p == 1, |_| Ok(0)), on("second", always, stay), inner("open", |p| p == 0, |_| Ok(1))]);
    host.offer_from(7, "first");
    host.offer_from(7, "second");
    host.offer_from(8, "second");
    // "second" of source 7 could be heard at once, and waits for "first".
    let heard: Vec<_> = (0..4).map(|_| turn(&mut host).0).collect();
    assert_eq!(heard, ["second", "open", "first", "open"]);
    assert_eq!(turn(&mut host).0, "second");
    let held = host.offer_from(9, "first");
    host.offer_from(9, "second");
    host.withdraw(held);
    assert_eq!(turn(&mut host), ("second", true));
}

#[test]
fn the_ends_are_told_apart() {
    let mut host = toy(&[on("end", always, |_| Ok(END))]);
    assert_eq!(turn(&mut host).0, "waiting");
    host.offer("end");
    assert_eq!(turn(&mut host), ("end", true));
    assert_eq!(turn(&mut host).0, "terminated");
    assert_eq!(turn(&mut toy(&[on("in", never, stay)])).0, "deadlock");
    let fault = Fault { at: 0, what: What::Fact };
    let mut host = toy(&[on("bad", always, |_| rt::stop(What::Fact, 0))]);
    let ticket = host.offer("bad");
    assert_eq!(host.turn().unwrap_err(), fault);
    assert_eq!((host.program().place, host.waiting()), (0, 1));
    assert_eq!(host.withdraw(ticket), Some("bad"));
}

#[test]
fn one_label_after_the_commit() {
    let mut host = toy(&[inner("up", |p| p < 3, |p| Ok(p + 1))]);
    let mut seen = 0;
    assert_eq!(host.run(10, |step| seen += step.label.len()).unwrap(), Stop::Deadlock);
    assert_eq!((seen, host.program().place), (3, 3));
}

#[test]
fn a_budget_gives_control_back() {
    let mut host = toy(&[inner("tick", always, stay)]);
    let mut woken = Woken::default();
    assert!(woken.wake());
    assert!(!woken.wake());
    let ran = host.run(100, |_| ());
    assert_eq!(ran, Ok(Stop::Budget));
    assert!(woken.ran(&ran));
    let mut waits = toy(&[on("in", always, stay)]);
    assert!(!woken.ran(&waits.run(100, |_| ())));
    assert!(woken.wake());
}

#[test]
fn refused_inputs_are_not_asked_again() {
    let mut host = toy(&[on("early", never, stay), on("open", always, stay), inner("tick", always, stay)]);
    for _ in 0..5000 {
        host.offer("early");
    }
    host.run(10, |_| ()).unwrap();
    let asked = host.program().asked;
    host.run(100, |_| ()).unwrap();
    assert_eq!((host.program().asked, host.waiting()), (asked, 5000));
}

#[test]
fn a_warm_turn_allocates_nothing() {
    let mut host = toy(&[on("in", always, stay), inner("tick", always, stay)]);
    for _ in 0..200 {
        host.offer_from(1, "in");
    }
    host.run(10, |_| ()).unwrap();
    let before = ALLOCATIONS.with(Cell::get);
    host.run(300, |_| ()).unwrap();
    assert_eq!(ALLOCATIONS.with(Cell::get), before);
}

#[test]
fn native_answers_come_later() {
    let mut host = toy(&[inner("ask", |p| p == 0, |_| Ok(1)), on("answer", |p| p == 1, |_| Ok(END))]);
    let (mailbox, mut inbox) = native::mailbox();
    drop(mailbox);
    let end = native::run(&mut host, &mut inbox, |step, mailbox, _| {
        if step.label == ["ask"] {
            let mailbox = mailbox.clone();
            thread::spawn(move || {
                thread::sleep(Duration::from_millis(20));
                mailbox.offer_from(1, "answer").unwrap();
            });
        }
    });
    assert_eq!(end, Ok(End::Terminated));
}

#[test]
fn native_ends_when_nobody_can_wake_it() {
    let mut host = toy(&[on("in", always, |p| Ok(p + 1))]);
    let (mailbox, mut inbox) = native::mailbox();
    let sender = thread::spawn(move || {
        for _ in 0..200 {
            mailbox.offer("in").unwrap();
        }
    });
    assert_eq!(native::run(&mut host, &mut inbox, |_, _, _| ()), Ok(End::Closed));
    sender.join().unwrap();
    assert_eq!(host.program().place, 200);
}

/// A thing that is opened by an effect, and that anybody may shut.
fn door() -> Host<Toy> {
    toy(&[
        inner("opens", |p| p == 0, |_| Ok(1)),
        on("opened", |p| p == 1, |_| Ok(3)),
        inner("good", |p| p == 3, |_| Ok(2)),
        on("opened", |p| p == 0 || p == 2, stay),
        on("hint", |p| p == 1, |_| Ok(4)),
        inner("late", |p| p == 4, |_| Ok(1)),
        on("shut", |p| p < 3, |_| Ok(0)),
    ])
}

#[test]
fn an_answer_goes_before_what_waited() {
    let mut host = door();
    host.offer("hint");
    let mut words = vec![];
    while let Turn::Step(step) = host.turn().unwrap() {
        let word = step.label[0];
        words.push(word);
        if word == "opens" {
            host.answer("opened");
        }
    }
    assert_eq!(words, ["opens", "opened", "good"]);
    assert_eq!(host.waiting(), 1);
}

/// The first thing opened is shut by another thread before the effect returned.
#[test]
fn an_answer_goes_before_what_followed_from_it() {
    let mut host = door();
    let (mailbox, mut inbox) = native::mailbox();
    drop(mailbox);
    let mut words = vec![];
    let end = native::run(&mut host, &mut inbox, |step, mailbox, answers| {
        words.push(step.label[0]);
        if step.label == ["opens"] {
            if words.len() == 1 {
                let other = mailbox.clone();
                thread::spawn(move || other.offer("shut")).join().unwrap().unwrap();
            }
            answers.push("opened");
        }
    });
    assert_eq!(end, Ok(End::Closed));
    assert_eq!(words, ["opens", "opened", "good", "shut", "opens", "opened", "good"]);
}

#[test]
fn an_answer_that_cannot_be_heard_is_told() {
    let mut host = toy(&[inner("ask", |p| p == 0, |_| Ok(1)), inner("more", |p| p == 1, |_| Ok(2)), on("yes", |p| p == 2, stay), on("no", never, stay), on("other", always, stay)]);
    host.offer("other");
    let (no, _) = (host.answer("no"), host.answer("yes"));
    assert_eq!(turn(&mut host).0, "ask");
    assert_eq!(turn(&mut host).0, "more");
    assert!(matches!(host.turn(), Ok(Turn::Unheard(t)) if t == no));
    assert_eq!(host.withdraw(no), Some("no"));
    assert_eq!(turn(&mut host), ("yes", true));
    assert_eq!(turn(&mut host), ("other", true));
    assert_eq!(host.waiting(), 0);
}
