//! What a program has on the wire, written before there was a wiring: its messages, and their bytes. And its line, which counts.
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Tag(pub [u8; 4]);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mode { Skip, Print(u32), Names(BTreeSet<Tag>) }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Span { pub upper: u16, pub mode: Mode }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Message {
    Hello { version: u8, number: u64 },
    Have { tags: BTreeSet<Tag>, number: u32 },
    Spans { of: Tag, runs: Vec<Span>, whole: bool },
    Groups(Vec<(Tag, BTreeSet<Tag>)>),
    Moved(i64),
    Bye,
    Lacks { of: Vec<Wide>, tags: Vec<Named> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Wide(pub u64);
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Named { pub tag: Tag }

pub fn encode(m: &Message) -> Vec<u8> {
    let mut o = vec![];
    match m {
        Message::Hello { version, number } => { o.extend([0, *version]); o.extend(number.to_be_bytes()) }
        Message::Have { tags, number } => { o.push(1); put_tags(&mut o, tags); o.extend(number.to_be_bytes()) }
        Message::Spans { of, runs, whole } => { o.push(2); o.extend(of.0); o.push(runs.len() as u8); runs.iter().for_each(|r| put_span(&mut o, r)); o.push(*whole as u8) }
        Message::Groups(v) => { o.extend([3, v.len() as u8]); v.iter().for_each(|(t, s)| { o.extend(t.0); put_tags(&mut o, s) }) }
        Message::Moved(n) => { o.push(4); o.extend(n.to_be_bytes()) }
        Message::Bye => o.push(5),
        Message::Lacks { of, tags } => { o.extend([6, of.len() as u8]); of.iter().for_each(|w| o.extend(w.0.to_be_bytes())); o.push(tags.len() as u8); tags.iter().for_each(|t| o.extend(t.tag.0)) }
    }
    o
}
fn put_tags(o: &mut Vec<u8>, s: &BTreeSet<Tag>) { o.push(s.len() as u8); s.iter().for_each(|t| o.extend(t.0)) }
fn put_span(o: &mut Vec<u8>, s: &Span) {
    o.extend(s.upper.to_be_bytes());
    match &s.mode {
        Mode::Skip => o.push(0),
        Mode::Print(n) => { o.push(1); o.extend(n.to_be_bytes()) }
        Mode::Names(s) => { o.push(2); put_tags(o, s) }
    }
}

pub fn decode(b: &[u8]) -> Option<Message> {
    let mut b = Bytes(b);
    Some(match b.one()? {
        0 => Message::Hello { version: b.one()?, number: u64::from_be_bytes(b.some()?) },
        1 => Message::Have { tags: b.tags()?, number: u32::from_be_bytes(b.some()?) },
        2 => Message::Spans { of: Tag(b.some()?), runs: (0..b.one()?).map(|_| b.span()).collect::<Option<_>>()?, whole: b.one()? == 1 },
        3 => Message::Groups((0..b.one()?).map(|_| Some((Tag(b.some()?), b.tags()?))).collect::<Option<_>>()?),
        4 => Message::Moved(i64::from_be_bytes(b.some()?)),
        5 => Message::Bye,
        6 => Message::Lacks {
            of: (0..b.one()?).map(|_| b.some().map(|n| Wide(u64::from_be_bytes(n)))).collect::<Option<_>>()?,
            tags: (0..b.one()?).map(|_| b.some().map(|t| Named { tag: Tag(t) })).collect::<Option<_>>()?,
        },
        _ => return None,
    })
}
struct Bytes<'b>(&'b [u8]);
impl Bytes<'_> {
    fn some<const N: usize>(&mut self) -> Option<[u8; N]> { let (a, b) = self.0.split_first_chunk()?; self.0 = b; Some(*a) }
    fn one(&mut self) -> Option<u8> { self.some::<1>().map(|b| b[0]) }
    fn tags(&mut self) -> Option<BTreeSet<Tag>> { (0..self.one()?).map(|_| self.some().map(Tag)).collect() }
    fn span(&mut self) -> Option<Span> {
        let upper = u16::from_be_bytes(self.some()?);
        Some(Span { upper, mode: match self.one()? { 0 => Mode::Skip, 1 => Mode::Print(u32::from_be_bytes(self.some()?)), _ => Mode::Names(self.tags()?) } })
    }
}

/// Neither copied nor compared. Each use of it changes it, and it tells when it goes.
pub struct Line { pub number: u64, pub used: u64, pub gone: std::sync::Arc<std::sync::atomic::AtomicU64> }
impl Drop for Line {
    fn drop(&mut self) { self.gone.fetch_add(1, std::sync::atomic::Ordering::SeqCst); }
}
