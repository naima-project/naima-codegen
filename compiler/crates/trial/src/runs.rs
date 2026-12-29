//! Runs of words made up, outside of the small world.
use crate::pair::Pair;
use crate::{differ, End, Same};
use core_lang::tree::{By, Id};
use meaning::invent::{pool, roll, text, value};
use meaning::machine::{Heard, Running};
use meaning::step::{Left, Words};
use meaning::value::Value;
use meaning::walk::words as shown;
use std::rc::Rc;

/// The words of a run: those that are there, and then so many more, made up as they are needed.
struct Script {
    words: Vec<Words>,
    more: usize,
    seed: u64,
}

/// What became of the words.
#[derive(Default)]
struct Count {
    taken: usize,
    ignored: usize,
    untaken: usize,
    faults: usize,
}

/// Where the two are in a run.
struct Point<'m> {
    ours: Running<'m>,
    theirs: usize,
}

/// The number of a state of the program that has ended.
const ENDED: usize = usize::MAX;

impl<'c> Pair<'c> {
    pub fn runs(&mut self, runs: usize) -> Same<String> {
        const LONG: usize = 30;
        let (mut count, heard) = (Count::default(), self.acts_that_are(By::Heard));
        for k in 0..runs {
            let mut script = Script { words: vec![], more: LONG, seed: k as u64 + 1 };
            if let Err(e) = self.run(&mut script, &heard, &mut count) {
                return Err(self.shorter(script.words, e));
            }
        }
        Ok(format!("{runs} runs, {} words taken, {} ignored, {} not taken, {} faults", count.taken, count.ignored, count.untaken, count.faults))
    }

    /// The difference, without each word that is not needed for one.
    fn shorter(&mut self, mut words: Vec<Words>, mut e: End) -> End {
        let mut k = 0;
        while k < words.len() && matches!(e, End::Differ(_)) {
            let mut less = Script { words: words.clone(), more: 0, seed: 0 };
            less.words.remove(k);
            match self.run(&mut less, &[], &mut Count::default()) {
                Err(d) => (words, e) = (less.words, d),
                Ok(()) => k += 1,
            }
        }
        let way: Vec<String> = words.iter().map(|w| shown(self.core, w)).collect();
        e.with(|d| format!("{d}\n    after: {}", way.join(" . ")))
    }

    /// The actions of the steps of this kind.
    fn acts_that_are(&self, by: By) -> Vec<Id> {
        let mut out: Vec<Id> = self.table.steps.iter().filter(|s| s.by == by).filter_map(|s| s.word.as_ref().map(|w| w.0)).collect();
        out.sort();
        out.dedup();
        out
    }

    /// One run, until it ends or the words do. On a difference the script ends with its word.
    fn run(&mut self, script: &mut Script, heard: &[Id], count: &mut Count) -> Same<()> {
        self.steps.run.again();
        let theirs = self.program.one("run".into())?;
        let (ours, said) = match Running::new(self.core, true) {
            Ok(m) => m,
            Err(s) => return self.stops(&s, &theirs),
        };
        let theirs = self.said(&said, &theirs)?;
        let mut at = Point { ours, theirs };
        for k in 0..script.words.len() + script.more {
            if k == script.words.len() {
                let Some(w) = self.invent(&at, heard, &mut script.seed) else { break };
                script.words.push(w);
            }
            let goes_on = self.hear(&mut at, &script.words[k], count).and_then(|on| if on { self.ask(&at, &mut script.seed).map(|()| true) } else { Ok(false) });
            if goes_on.is_err() {
                script.words.truncate(k + 1);
            }
            if !goes_on? {
                break;
            }
        }
        Ok(())
    }

    fn invent(&self, at: &Point, heard: &[Id], seed: &mut u64) -> Option<Words> {
        if heard.is_empty() {
            return None;
        }
        let a = heard[roll(seed) as usize % heard.len()];
        Some(vec![(self.core.acts[a].name.clone(), self.values(at, a, seed))])
    }
    /// Values for an action, some of them those that the machine remembers.
    fn values(&self, at: &Point, a: Id, seed: &mut u64) -> Vec<Value> {
        let pool = pool(&at.ours.now);
        self.core.acts[a].sorts.iter().map(|s| value(&self.steps.run, s, &pool, seed)).collect()
    }

    /// Both hear a word, and do the same; false where neither goes on.
    fn hear(&mut self, at: &mut Point, w: &Words, count: &mut Count) -> Same<bool> {
        let ours = at.ours.hear(&w[0].0, &w[0].1);
        if let Some(s) = ours.as_ref().err().filter(|s| s.undecided) {
            // A map that calls itself too deep: the program would go down with it.
            self.cannot_tell(s);
            return Ok(false);
        }
        let theirs = self.program.one(format!("hear {} {}", at.theirs, self.word(w)))?;
        match ours {
            Err(s) => {
                count.faults += 1;
                return self.stops(&s, &theirs).map(|()| false);
            }
            Ok(Heard::Said(v)) => {
                count.taken += 1;
                at.theirs = self.said(&v, &theirs)?;
            }
            Ok(h) => {
                *(if h == Heard::Ignored { &mut count.ignored } else { &mut count.untaken }) += 1;
                if !theirs.starts_with(&format!("{h:?} ")) {
                    return differ(format!("{h:?}, and the program {theirs:?}"));
                }
            }
        }
        self.remember(at)?;
        Ok(at.ours.now != Left::Done)
    }

    /// The same words said; gives the number of the state of the program after them.
    fn said(&self, said: &[Words], theirs: &str) -> Same<usize> {
        let ours: String = said.iter().map(|w| self.word(w) + " ").collect();
        match theirs.split_once("> ") {
            Some((t, n)) if t == ours && !theirs.starts_with('!') => Ok(n.parse().unwrap_or(ENDED)),
            _ => differ(format!("says {ours:?}, and the program {theirs:?}")),
        }
    }

    /// The same values remembered, where the whole of the process is left, which is the first place.
    fn remember(&mut self, at: &Point) -> Same<()> {
        let v = match &at.ours.now {
            Left::Do(p, v) if at.theirs != ENDED && Rc::ptr_eq(&p.0, &self.core.procs[self.table.proc].body) => v,
            _ => return Ok(()),
        };
        let theirs = self.program.one(format!("see {}", at.theirs))?;
        let ours = format!("(0{})", v.iter().map(|(_, v)| format!(" {}", text(v))).collect::<String>());
        // A rule has no text, and a row that is a fault names it in its own way.
        if ours == theirs || ours.contains('~') || ours.contains('!') { Ok(()) } else { differ(format!("remembers {ours}, and the program {theirs}")) }
    }

    /// Every question, with values made up.
    fn ask(&mut self, at: &Point, seed: &mut u64) -> Same<()> {
        for act in self.acts_that_are(By::Asked) {
            let given: Vec<Option<Value>> = self.values(at, act, seed).into_iter().map(Some).collect();
            self.same_answers(&at.ours.now, at.theirs, act, &given)?;
        }
        Ok(())
    }
}
