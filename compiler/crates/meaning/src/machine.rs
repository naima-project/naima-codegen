//! A role run as a machine: it hears a word, and says what it has to say until it has nothing more; and it can be asked.
use crate::step::{Left, Step, Steps, Which, Words};
use crate::value::*;
use core_lang::tree::{By, Core};
use text::source::Span;

pub struct Running<'a> {
    pub steps: Steps<'a>,
    pub now: Left,
}

#[derive(Debug, PartialEq)]
pub enum Heard {
    /// What it said, in order.
    Said(Vec<Words>),
    /// Nothing takes the word, and the author wrote that this is no harm.
    Ignored,
    /// Nothing takes the word, and nobody said that this can be.
    Untaken,
}

impl<'a> Running<'a> {
    /// It says at once what it has to say when it begins.
    /// `invented`: what is given from outside is made up, as in the programs to try.
    pub fn new(core: &'a Core, invented: bool) -> Ran<(Running<'a>, Vec<Words>)> {
        let steps = Steps::new(core, invented);
        let Some(now) = steps.start() else { return fault(Span::default(), "no process to begin with: an `init`, or `open` in faces.txt") };
        let (now, said) = steps.rest(now?)?;
        Ok((Running { steps, now }, said))
    }

    /// On a fault the machine stays where the last whole event left it.
    pub fn hear(&mut self, word: &str, values: &[Value]) -> Ran<Heard> {
        let Some(l) = self.steps.taken(&self.now, word, values)? else {
            return Ok(if self.steps.ignores(&self.now, word, values)? { Heard::Ignored } else { Heard::Untaken });
        };
        let (now, said) = self.steps.rest(l)?;
        self.now = now;
        Ok(Heard::Said(said))
    }

    /// The answers to a question: every way to say this word, where a value that is `None` is what is asked.
    pub fn ask(&self, word: &str, values: &[Option<Value>]) -> Ran<Vec<Vec<Value>>> {
        let mut out = vec![];
        for s in self.steps.steps(&self.now, Which::Word(word, values)) {
            if s.is_stop() {
                s.to?;
            } else if let (By::Asked, [(w, v)]) = (s.by, &s.words[..]) {
                if w == word && v.len() == values.len() && v.iter().zip(values).all(|(v, k)| k.as_ref().is_none_or(|k| k == v)) {
                    out.push(v.clone());
                }
            }
        }
        Ok(out)
    }
}

/// What a machine does between two words, wherever its state is kept.
impl Steps<'_> {
    /// Where the word leads, when a step takes it. Several may, if they lead to one state.
    pub fn taken(&self, now: &Left, word: &str, values: &[Value]) -> Ran<Option<Left>> {
        let known: Vec<Option<Value>> = values.iter().cloned().map(Some).collect();
        let mut takes = vec![];
        for s in self.steps(now, Which::Word(word, &known)) {
            let same = s.by == By::Heard && matches!(&s.words[..], [w] if w.0 == word && w.1 == values);
            if s.is_stop() || same {
                let l = s.to?;
                if !takes.contains(&l) {
                    takes.push(l);
                }
            }
        }
        if takes.len() > 1 {
            return fault(Span::default(), format!("{} steps take `{word}`, and they lead to different states", takes.len()));
        }
        Ok(takes.pop())
    }

    /// Says until nothing is left to say. Of several things, the first in the text.
    pub fn rest(&self, mut now: Left) -> Ran<(Left, Vec<Words>)> {
        let (mut out, mut seen) = (vec![], vec![now.clone()]);
        while let Some(s) = self.first_said(&now)? {
            if !s.words.is_empty() {
                out.push(s.words);
            }
            now = s.to?;
            if seen.contains(&now) {
                return fault(Span::default(), "a machine that never rests: it says words by itself and comes back to where it was");
            }
            seen.push(now.clone());
        }
        Ok((now, out))
    }
    pub fn first_said(&self, now: &Left) -> Ran<Option<Step>> {
        let mut next = None;
        for s in self.steps(now, Which::Said) {
            if s.is_stop() {
                s.to?;
            } else if s.by == By::Said && next.is_none() {
                next = Some(s);
            }
        }
        Ok(next)
    }
}
