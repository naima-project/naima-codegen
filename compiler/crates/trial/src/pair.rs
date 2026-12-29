//! The interpreter and the program at the same point: whether they stop, step and answer alike.
use crate::program::Program;
use crate::{differ, Same};
use core_lang::tree::*;
use meaning::invent::text;
use meaning::step::{Left, Step, Steps, Which, Words};
use meaning::value::*;
use meaning::walk::remembered;
use std::rc::Rc;
use steps::Table;
use text::source::Source;

pub struct Pair<'c> {
    pub steps: Steps<'c>,
    pub source: &'c Source,
    pub core: &'c Core,
    pub table: &'c Table<'c>,
    pub program: Program,
    /// How often the interpreter could not tell what happens.
    pub undecided: usize,
    /// The first of these.
    pub why: Option<Box<Stop>>,
}

impl Pair<'_> {
    pub fn cannot_tell(&mut self, s: &Stop) {
        self.undecided += 1;
        self.why.get_or_insert_with(|| Box::new(s.clone()));
    }

    /// Both stop, at the same place.
    pub fn stops(&mut self, s: &Stop, theirs: &str) -> Same<()> {
        if s.undecided {
            self.cannot_tell(s);
            return Ok(());
        }
        let at = self.at(s);
        if !theirs.starts_with('!') {
            return differ(format!("it stops at {at} ({}), and the program says {theirs:?}", s.what));
        }
        let p = self.program.place(theirs)?;
        if p == at { Ok(()) } else { differ(format!("it stops at {at} ({}), and the program at {p} ({theirs})", s.what)) }
    }

    /// The same steps, in the same order; gives the states after them, ours with the number of theirs. `heard`: the first
    /// word is the one that was given, and the program does not say it.
    pub fn same_steps(&mut self, ours: &[Step], theirs: &str, heard: bool) -> Same<Vec<(Left, usize)>> {
        if let Some(Err(s)) = ours.iter().find(|s| s.is_stop()).map(|s| &s.to) {
            self.stops(s, theirs)?;
            return Ok(vec![]);
        }
        if let ([s], true) = (ours, theirs.starts_with('!')) {
            return Ok(self.comes_to(s.to.clone(), theirs)?.into_iter().collect());
        }
        let all: Vec<&str> = theirs.split_terminator(';').collect();
        if theirs.starts_with('!') || all.len() != ours.len() {
            return differ(format!("steps {:?}, and of the program {theirs:?}", self.words(ours)));
        }
        let mut out = vec![];
        for (s, t) in ours.iter().zip(all) {
            let Some((said, to)) = t.split_once("> ") else { return differ(format!("not understood: {t:?}")) };
            let mut said = words(said);
            if !heard {
                let w = self.word(&s.words);
                if said.is_empty() || said.remove(0) != w {
                    return differ(format!("says {w}, and the program {t:?}"));
                }
            }
            let l = self.after(s.to.clone(), said, t)?;
            if !matches!(&l, Err(s) if s.undecided) {
                out.extend(self.comes_to(l, to)?);
            }
        }
        Ok(out)
    }

    /// Where the interpreter is when it has said these words too, one after the other.
    fn after(&mut self, mut l: Ran<Left>, said: Vec<String>, theirs: &str) -> Same<Ran<Left>> {
        for w in said {
            let next = match &l {
                Ok(l) => self.steps.steps(l, Which::All),
                Err(s) => return differ(format!("stops at {}, and the program goes on: {theirs:?}", self.at(s))),
            };
            match &next[..] {
                [Step { to: Err(s), .. }] if s.undecided => {
                    self.cannot_tell(s);
                    return Ok(Err(s.clone()));
                }
                [n] if self.word(&n.words) == w => l = n.to.clone(),
                n => return differ(format!("goes on with {:?}, and the program says {w}", self.words(n))),
            }
        }
        Ok(l)
    }

    /// Both stop, or both end, or both go on from here.
    fn comes_to(&mut self, l: Ran<Left>, theirs: &str) -> Same<Option<(Left, usize)>> {
        match l {
            Err(s) => self.stops(&s, theirs).map(|()| None),
            Ok(l) if theirs.starts_with('!') => {
                // What comes next may stop here at once.
                let stop = self.steps.steps(&l, Which::All).into_iter().find(|s| s.is_stop()).and_then(|s| s.to.err());
                let Some(stop) = stop else { return differ(format!("goes on, and the program stops at {}: {theirs}", self.program.place(theirs)?)) };
                self.stops(&stop, theirs).map(|()| None)
            }
            Ok(Left::Done) if theirs == "e" => Ok(None),
            Ok(l) => match theirs.parse() {
                Ok(n) => Ok(Some((l, n))),
                Err(_) => differ(format!("does not end, and the program says {theirs:?}")),
            },
        }
    }

    /// The same answers to a question with these values, in the state `n` of theirs.
    pub fn same_answers(&mut self, l: &Left, n: usize, act: Id, given: &[Option<Value>]) -> Same<()> {
        let g = given.iter().map(|g| g.as_ref().map_or("_".into(), text)).collect::<Vec<_>>().join(" ");
        let theirs = self.program.one(format!("ask {n} {act} {g}"))?;
        let name = &self.core.acts[act].name;
        let mut ours = String::new();
        for s in self.steps.steps(l, Which::Word(name, given)) {
            if let (true, Err(s)) = (s.is_stop(), &s.to) {
                return self.stops(s, &theirs);
            }
            if s.by == By::Asked && s.words[0].1.iter().zip(given).all(|(v, g)| g.as_ref().is_none_or(|g| g == v)) {
                ours += &(self.word(&s.words) + " ");
            }
        }
        if theirs == NEEDS_MORE || ours.trim_end() == theirs { Ok(()) } else { differ(format!("asked {name}({g}): {ours}, and the program {theirs}")) }
    }

    // Ours as the program writes it.

    pub fn at(&self, s: &Stop) -> String {
        if s.at == (0, 0) {
            return ":0:0".into();
        }
        let (l, c) = self.source.place(s.at.0);
        let f = self.source.file(s.at.0).1;
        format!("{}:{l}:{c}", f.rsplit('/').next().unwrap_or(f))
    }
    pub fn word(&self, w: &Words) -> String {
        w.first().map_or("tau".into(), |(_, v)| text(&Value::Con(0, self.act(w), Rc::new(v.clone()))))
    }
    fn words(&self, steps: &[Step]) -> Vec<String> {
        steps.iter().map(|s| self.word(&s.words)).collect()
    }
    /// The number of the action of a word.
    pub fn act(&self, w: &Words) -> Id {
        self.core.acts.iter().position(|a| a.name == w[0].0 && a.sorts.len() == w[0].1.len()).unwrap_or(0)
    }
    /// A state, for people.
    pub fn state(&self, l: &Left) -> String {
        match l {
            Left::Done => "ended".into(),
            Left::Do(_, v) => remembered(self.core, v),
            Left::Then(a, b) => format!("{}, and then {}", self.state(a), self.state(b)),
            _ => "?".into(),
        }
    }
}

/// What the program says when it cannot list the values of a question.
pub const NEEDS_MORE: &str = "needs more";

/// `(1 a) tau (2)`, word by word: each may have its own brackets.
fn words(s: &str) -> Vec<String> {
    let (mut out, mut deep, mut one) = (vec![], 0, String::new());
    for c in s.chars().chain([' ']) {
        deep += (c == '(') as i32 - (c == ')') as i32;
        if c != ' ' || deep != 0 {
            one.push(c);
        } else if !one.is_empty() {
            out.push(std::mem::take(&mut one));
        }
    }
    out
}
