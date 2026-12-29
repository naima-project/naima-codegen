//! Every state of the small world, by pairs: so the two transition systems are the same up to the names of the states.
use crate::pair::{Pair, NEEDS_MORE};
use crate::{differ, Same};
use core_lang::tree::{By, Id};
use meaning::invent::roll;
use meaning::step::{Left, Step, Which, Words};
use meaning::value::Value;
use meaning::walk::{words as shown, Numbered};

/// What was met so far.
struct Tour {
    states: Numbered<Left>,
    /// Of each state, the number that the program has for it.
    theirs: Vec<usize>,
    heard: Numbered<Words>,
    seed: u64,
    steps: usize,
    answers: usize,
}

impl Pair<'_> {
    pub fn small_world(&mut self, most: usize) -> Same<String> {
        let Some(start) = self.steps.start() else { return differ("no beginning".into()) };
        let first = self.program.one("begin".into())?;
        let start = match start {
            Err(s) => {
                self.stops(&s, &first)?;
                return Ok("both stop before they begin".into());
            }
            Ok(l) => l,
        };
        let Ok(n) = first.parse() else { return differ(format!("begins, and the program says {first:?}")) };
        let mut tour = Tour { states: Numbered::default(), theirs: vec![], heard: Numbered::default(), seed: 1, steps: 0, answers: 0 };
        self.meet(&mut tour, start, n)?;
        let mut at = 0;
        while at < tour.theirs.len().min(most) {
            let l = tour.states.all[at].clone();
            let next = self.leave(&mut tour, &l, at).map_err(|e| e.with(|d| format!("{d}\n    in the state {}", self.state(&l))))?;
            for (l, n) in next {
                self.meet(&mut tour, l, n)?;
            }
            at += 1;
        }
        let cut = if at < tour.theirs.len() { format!(", {} left", tour.theirs.len() - at) } else { String::new() };
        Ok(format!("{at} states{cut}, {} steps, {} answers", tour.steps, tour.answers))
    }

    fn meet(&self, tour: &mut Tour, l: Left, n: usize) -> Same<()> {
        let (k, is_new) = tour.states.number(l);
        if is_new {
            tour.theirs.push(n);
        }
        if tour.theirs[k] == n {
            return Ok(());
        }
        differ(format!("one state of the interpreter is two of the program\n    in the state {}", self.state(&tour.states.all[k])))
    }

    /// All that can happen in one state: what it says, what it hears, what it answers. Gives the states after it.
    fn leave(&mut self, tour: &mut Tour, l: &Left, at: usize) -> Same<Vec<(Left, usize)>> {
        let n = tour.theirs[at];
        let all = self.steps.steps(l, Which::All);
        let (words, acts) = (words_to_try(&all, tour), self.questions(&all));
        let mut lines = vec![format!("due {n}")];
        lines.extend(words.iter().map(|w| format!("takes {n} {}", self.word(w))));
        lines.extend(acts.iter().map(|k| format!("ask {n} {k} {}", "_ ".repeat(self.core.acts[*k].sorts.len()))));
        let theirs = self.program.ask(&lines)?;
        let (said, taken, answered) = (&theirs[0], &theirs[1..=words.len()], &theirs[1 + words.len()..]);

        let due: Vec<Step> = self.steps.steps(l, Which::Said).into_iter().filter(|s| s.by == By::Said).collect();
        tour.steps += due.len();
        let mut next = self.same_steps(&first_said(due), said, false)?;
        for (w, theirs) in words.iter().zip(taken) {
            let ours = self.takes(l, w);
            tour.steps += ours.len();
            let Some(ours) = all_the_same(ours) else {
                if theirs.starts_with("!0 ") {
                    continue;
                }
                return differ(format!("on {}: two steps that are not the same, and the program {theirs:?}", shown(self.core, w)));
            };
            next.extend(self.same_steps(&ours, theirs, true).map_err(|e| e.with(|d| format!("on {}: {d}", shown(self.core, w))))?);
        }
        for (act, theirs) in acts.iter().zip(answered) {
            let ours: Vec<&Step> = all.iter().filter(|s| s.by == By::Asked && self.act(&s.words) == *act).collect();
            tour.answers += ours.len();
            self.answers(l, n, *act, &ours, theirs)?;
        }
        Ok(next)
    }

    /// The questions that have an answer here.
    fn questions(&self, all: &[Step]) -> Vec<Id> {
        let mut out = vec![];
        for s in all.iter().filter(|s| !s.is_stop() && s.by == By::Asked) {
            let k = self.act(&s.words);
            if !out.contains(&k) {
                out.push(k);
            }
        }
        out
    }

    fn takes(&self, l: &Left, w: &Words) -> Vec<Step> {
        let given: Vec<Option<Value>> = w[0].1.iter().cloned().map(Some).collect();
        self.steps.steps(l, Which::Word(&w[0].0, &given)).into_iter().filter(|s| s.is_stop() || s.by == By::Heard && s.words == *w).collect()
    }

    /// All the answers at once; and where the program cannot list them, each of ours alone.
    fn answers(&mut self, l: &Left, n: usize, act: Id, ours: &[&Step], theirs: &str) -> Same<()> {
        if theirs != NEEDS_MORE {
            let ours: String = ours.iter().map(|s| self.word(&s.words) + " ").collect();
            return if ours.trim_end() == theirs { Ok(()) } else { differ(format!("asked {}: {ours}, and the program {theirs}", self.core.acts[act].name)) };
        }
        for s in ours {
            let given: Vec<Option<Value>> = s.words[0].1.iter().cloned().map(Some).collect();
            self.same_answers(l, n, act, &given)?;
        }
        Ok(())
    }
}

/// Of what it can say by itself the program says the first. A condition that cannot be worked out stops it all the same.
fn first_said(mut due: Vec<Step>) -> Vec<Step> {
    if !due.iter().any(Step::is_stop) {
        due.truncate(1);
    }
    due
}
/// The program does one step for a word: `None` where two that are not the same take it, and it stops.
fn all_the_same(mut ours: Vec<Step>) -> Option<Vec<Step>> {
    if !ours.iter().any(Step::is_stop) {
        let is_other = |s: &Step| matches!((&s.to, &ours[0].to), (Ok(a), Ok(b)) if a != b);
        if ours.iter().any(is_other) {
            return None;
        }
        ours.truncate(1);
    }
    Some(ours)
}

/// The words heard here, and some of those heard elsewhere, that may not be taken here.
fn words_to_try(all: &[Step], tour: &mut Tour) -> Vec<Words> {
    const MORE: usize = 4;
    let mut words: Vec<Words> = vec![];
    for s in all.iter().filter(|s| !s.is_stop() && s.by == By::Heard) {
        if !words.contains(&s.words) {
            words.push(s.words.clone());
        }
    }
    for w in &words {
        tour.heard.number(w.clone());
    }
    let heard = &tour.heard.all;
    for _ in 0..MORE.min(heard.len()) {
        let w = &heard[roll(&mut tour.seed) as usize % heard.len()];
        if !words.contains(w) {
            words.push((**w).clone());
        }
    }
    words
}
