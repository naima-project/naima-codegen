//! What was met by running the machine, set beside the questions: by places as text, for the same text is read more than once,
//! with other files beside it.
use crate::needs::Check;
use crate::prover::Found;
use crate::seek::{Led, Met, Seen};
use core_lang::tree::Id;
use std::fmt::Write;
use text::source::Source;

/// `Met`, with its places as text.
#[derive(Debug)]
pub enum Fault {
    Two(String, String),
    Stop(String, String),
    Round(Vec<String>),
    Lost(Id),
}

/// A fault, how it was met, and the way to it.
pub struct Meeting {
    pub fault: Fault,
    how: &'static str,
    led: Led,
}

pub fn place(source: &Source, at: usize) -> String {
    let (l, c) = source.place(at);
    let f = source.file(at).1;
    format!("{}:{l}:{c}", f.rsplit('/').next().unwrap_or(f))
}

/// Adds what was seen, but for what was met already.
pub fn add(all: &mut Vec<Meeting>, source: &Source, seen: Seen, how: &'static str) {
    let before = all.len();
    for (m, led) in seen.met {
        let fault = fault(source, m);
        if !all[..before].iter().any(|x| x.fault.is(&fault)) {
            all.push(Meeting { fault, how, led });
        }
    }
}

fn fault(source: &Source, m: Met) -> Fault {
    match m {
        Met::Two(a, b) => Fault::Two(place(source, a), place(source, b)),
        Met::Stop(a, what) => Fault::Stop(if a == 0 { "?".into() } else { place(source, a) }, what),
        Met::Round(v) => Fault::Round(v.into_iter().map(|a| place(source, a)).collect()),
        Met::Lost(a) => Fault::Lost(a),
    }
}

impl Fault {
    /// The same thing met again, with other values.
    fn is(&self, o: &Fault) -> bool {
        match (self, o) {
            (Fault::Two(a, b), Fault::Two(c, d)) => a == c && b == d,
            (Fault::Stop(a, _), Fault::Stop(b, _)) => a == b,
            (Fault::Round(a), Fault::Round(b)) => a == b,
            (Fault::Lost(a), Fault::Lost(b)) => a == b,
            _ => false,
        }
    }

    /// Whether this is what the question asked about.
    pub fn answers(&self, f: &Found, source: &Source) -> bool {
        let me = place(source, f.span.start);
        let mut by = f.by.iter().map(|s| place(source, s.start));
        match (self, f.check) {
            (Fault::Two(a, b), Check::Pair | Check::Again) => *b == me && by.any(|s| s == *a),
            (Fault::Stop(p, what), Check::Partial) => *p == me && !what.starts_with("no equation"),
            (Fault::Stop(p, what), Check::Overlap) => *p == me && what.contains("an equation before says"),
            (Fault::Stop(p, what), Check::Cover) => what.starts_with("no equation") && by.next_back().is_some_and(|s| s == *p),
            (Fault::Round(v), Check::Rest) => v.contains(&me),
            _ => false,
        }
    }
}

impl Meeting {
    /// For people: how to get there.
    pub fn way(&self) -> String {
        let mut o = String::new();
        if let Fault::Stop(_, what) = &self.fault {
            let _ = writeln!(o, "              {what}");
        }
        let _ = writeln!(o, "              {}, in the state {}", self.how, self.led.state);
        let _ = write!(o, "              after {}", if self.led.words.is_empty() { "nothing".into() } else { self.led.words.join(" . ") });
        o
    }
}
