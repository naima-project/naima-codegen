//! The printed wiring in a program that was there before it: `scripts/wire.py` compiles and runs this. A failed `assert` is a fault.
mod wire;
mod wiring;

use std::collections::BTreeSet;
use std::sync::{atomic::{AtomicU64, Ordering}, Arc};
use wire::{decode, encode, Line, Message, Mode, Named, Span, Tag, Wide};
use wiring::{Event, Group, Opened, Out, Said};

const TRIED: u64 = 20_000;

fn main() {
    let (mut kinds, mut refused) = ([0; 7], 0);
    for seed in 0..TRIED {
        let m = Made(seed).message();
        kinds[encode(&m)[0] as usize] += 1;
        read_and_written(&m);
        written_as_before(seed);
        refused += another_spelling(&m) as u32;
    }
    assert!(kinds.iter().all(|n| *n > 100), "{kinds:?}");
    what_does_not_fit_is_told();
    lines_are_lent_and_given();
    println!("same    {TRIED} messages from the program and {TRIED} from the wiring, of each kind {kinds:?}; {refused} refused, for a message has one spelling; lines lent, given and dropped");
}

// Messages.

/// From the program to the wiring and back: the same bytes.
fn read_and_written(m: &Message) {
    let bytes = encode(m);
    let said = Said::read(decode(&bytes).unwrap()).unwrap();
    assert_eq!(encode(&said.written().unwrap()), bytes, "{m:?}");
}
/// The same message with another value where the form has a constant: the program reads it, the wiring does not take it.
fn another_spelling(m: &Message) -> bool {
    let Message::Hello { number, .. } = m else { return false };
    let bytes = encode(&Message::Hello { version: 0, number: *number });
    assert_eq!(Said::read(decode(&bytes).unwrap()), None, "{m:?}");
    true
}
/// From the wiring: the bytes that the program writes for it by its own code, and read back the same value.
fn written_as_before(seed: u64) {
    let said = Made(seed).said();
    let bytes = encode(&said.written().unwrap());
    assert_eq!(bytes, encode(&by_hand(&said)), "{said:?}");
    assert_eq!(Said::read(decode(&bytes).unwrap()), Some(said));
}

/// What the program did before by hand, in place of `written`.
fn by_hand(s: &Said) -> Message {
    let tags = |s: &BTreeSet<rt::Of<Tag>>| s.iter().map(|t| t.0.clone()).collect::<BTreeSet<Tag>>();
    let span = |wiring::Span::upto(n, m): &wiring::Span| Span {
        upper: *n as u16,
        mode: match m { wiring::Mode::skips => Mode::Skip, wiring::Mode::prints(n) => Mode::Print(*n as u32), wiring::Mode::names_all(s) => Mode::Names(tags(s)) },
    };
    match s {
        Said::hello(n) => Message::Hello { version: 1, number: *n },
        Said::holds(s, n) => Message::Have { tags: tags(s), number: *n as u32 },
        Said::spans(t, l, w) => Message::Spans { of: t.0.clone(), runs: l.iter().map(span).collect(), whole: *w },
        Said::grouped(l) => Message::Groups(l.iter().map(|Group::group(t, s)| (t.0.clone(), tags(s))).collect()),
        Said::moved(n) => Message::Moved(if n.below() { -(n.size() as i64) } else { n.size() as i64 }),
        Said::bye => Message::Bye,
        Said::lacks(s, l) => Message::Lacks { of: s.iter().map(|n| Wide(*n)).collect(), tags: l.iter().map(|t| Named { tag: t.0.clone() }).collect() },
    }
}

fn what_does_not_fit_is_told() {
    let range = |s: Said| matches!(s.written(), Err(rt::Fault { what: rt::What::Range, .. }));
    assert!(range(Said::holds(BTreeSet::new(), 1 << 32)));
    assert!(range(Said::moved(rt::Int::new(true, 1 << 100))));
    // Another version, and a number that the sort has not.
    assert_eq!(Said::read(Message::Hello { version: 2, number: 1 }), None);
    assert_eq!(wiring::Span::read(Span { upper: 0, mode: Mode::Skip }), None);
}

/// Values made up, the same for the same seed: the messages of the program, and those of the wiring.
struct Made(u64);
impl Made {
    fn to(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        ((x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb) >> 31) % n
    }
    fn tag(&mut self) -> Tag { Tag([self.to(3) as u8, 7, 0, self.to(200) as u8]) }
    fn tags(&mut self) -> BTreeSet<Tag> { (0..self.to(5)).map(|_| self.tag()).collect() }
    fn mode(&mut self) -> Mode {
        match self.to(3) { 0 => Mode::Skip, 1 => Mode::Print(self.to(1 << 32) as u32), _ => Mode::Names(self.tags()) }
    }
    /// In order, as a set is written.
    fn numbers(&mut self) -> BTreeSet<u64> { (0..self.to(4)).map(|_| self.to(1 << 40)).collect() }
    fn message(&mut self) -> Message {
        match self.to(7) {
            0 => Message::Hello { version: 1, number: self.to(u64::MAX) },
            1 => Message::Have { tags: self.tags(), number: self.to(1 << 32) as u32 },
            2 => Message::Spans { of: self.tag(), runs: (0..self.to(4)).map(|_| Span { upper: 1 + self.to(65535) as u16, mode: self.mode() }).collect(), whole: self.to(2) == 1 },
            3 => Message::Groups((0..self.to(4)).map(|_| (self.tag(), self.tags())).collect()),
            4 => Message::Moved(self.to(u64::MAX) as i64),
            5 => Message::Lacks { of: self.numbers().into_iter().map(Wide).collect(), tags: (0..self.to(4)).map(|_| Named { tag: self.tag() }).collect() },
            _ => Message::Bye,
        }
    }
    fn of_tags(&mut self) -> BTreeSet<rt::Of<Tag>> { self.tags().into_iter().map(rt::Of).collect() }
    fn said(&mut self) -> Said {
        let span = |m: &mut Made| wiring::Span::upto(1 + m.to(65535), match m.to(3) { 0 => wiring::Mode::skips, 1 => wiring::Mode::prints(m.to(1 << 32)), _ => wiring::Mode::names_all(m.of_tags()) });
        match self.to(7) {
            0 => Said::hello(self.to(u64::MAX)),
            1 => Said::holds(self.of_tags(), self.to(1 << 32)),
            2 => Said::spans(rt::Of(self.tag()), (0..self.to(4)).map(|_| span(self)).collect(), self.to(2) == 1),
            3 => Said::grouped((0..self.to(4)).map(|_| Group::group(rt::Of(self.tag()), self.of_tags())).collect()),
            4 => Said::moved(rt::Int::new(self.to(2) == 1, self.to(1 << 62) as u128)),
            5 => Said::lacks(self.numbers(), (0..self.to(4)).map(|_| rt::Of(self.tag())).collect()),
            _ => Said::bye,
        }
    }
}

// Lines.

/// What is written by hand: it uses the line that it is lent, and keeps nothing.
struct Hands { calls: u64, gone: Arc<AtomicU64> }

impl wiring::Outside for Hands {
    fn calls(&mut self, ask: rt::Open<wiring::calls>) -> Option<rt::End<Event>> {
        self.calls += 1;
        Some(ask.answer(rt::Own::new(line(100 + self.calls, &self.gone))))
    }
    fn opens(&mut self, l: &mut Line, ask: rt::Open<wiring::opens>) -> Option<rt::End<Event>> {
        l.used += 1;
        let said = decode(&ask.b.0).and_then(Said::read).map_or(Opened::not_ours, Opened::says_);
        Some(ask.answer(said))
    }
    fn seals(&mut self, l: &mut Line, ask: rt::Open<wiring::seals>) -> Option<rt::End<Event>> {
        l.used += 1;
        let bytes = [l.number as u8, l.used as u8].into_iter().chain(encode(&ask.m.written().unwrap())).collect();
        Some(ask.answer(rt::Of(bytes)))
    }
    fn shuts(&mut self, l: Line, ask: rt::Open<wiring::shuts>) -> Option<rt::End<Event>> {
        drop(l);
        Some(ask.answer(()))
    }
}

fn line(number: u64, gone: &Arc<AtomicU64>) -> Line { Line { number, used: 0, gone: gone.clone() } }

fn lines_are_lent_and_given() {
    let count = Arc::new(AtomicU64::new(0));
    let gone = || count.load(Ordering::SeqCst);
    let mut hands = Hands { calls: 0, gone: count.clone() };
    let mut running = rt::Running::<wiring::World>::begin(&mut hands, &mut |_| ()).unwrap();
    let mut tell = |e: Event| {
        let mut out = vec![];
        let done = running.tell(e, &mut hands, &mut |m| if let rt::Moment::Out(o) = m { out.push(o) });
        (out, done)
    };
    let opened = |d, number| Event::opened(d, rt::Own::new(line(number, &count)));
    let says = |d| Event::says(d, Said::bye);
    let sent = |d, bytes: &[u8]| Out::sent(d, rt::Of(bytes.to_vec()));

    // Lent twice, it is the same line, and the first act has changed it.
    tell(opened(1, 7)).1.unwrap();
    assert_eq!(tell(says(1)).0, [sent(1, &[7, 1, 5])]);
    assert_eq!(tell(says(1)).0, [sent(1, &[7, 2, 5])]);
    // Given to an ask, which drops it; given to an output, as it is.
    tell(opened(1, 8)).1.unwrap();
    assert_eq!(gone(), 1);
    let Some(Out::handed(1, l)) = tell(Event::leaves(1)).0.pop() else { panic!("a line goes out") };
    let l = l.take().unwrap();
    assert_eq!((l.number, l.used, gone()), (8, 0, 1));
    drop(l);
    // Brought by an answer.
    tell(Event::came(2, rt::Of(vec![]))).1.unwrap();
    assert_eq!(tell(Event::came(2, rt::Of(encode(&Message::Bye)))).0, [Out::heard(2, Said::bye)]);
    assert_eq!(tell(says(2)).0, [sent(2, &[101, 2, 5])]);
    // Dropped as soon as nobody names it, and not before.
    tell(opened(3, 9)).1.unwrap();
    assert_eq!(gone(), 2);
    tell(Event::forgets(3)).1.unwrap();
    assert_eq!(gone(), 2, "`spare` names it");
    tell(opened(4, 10)).1.unwrap();
    assert_eq!(gone(), 3);
    // Given away, and then lent by another who has its name: the program stops there.
    let (out, done) = tell(Event::leaves_twice(4));
    assert!(matches!(done, Err(rt::Fault { what: rt::What::Away, .. })) && matches!(out[..], [Out::handed(4, _)]));
}
