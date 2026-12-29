//! Runs of words made up, on the model as it is, with what is given from outside made up too.
use super::{Here, Led, Met, Seen};
use core_lang::tree::*;
use meaning::invent::{pool, roll, value};
use meaning::machine::Running;
use meaning::step::{Left, Words};
use meaning::value::Value;
use meaning::walk::words as shown;

/// What the runs meet, each with as few words as lead there.
pub fn made_up(core: &Core, heard: &[Id]) -> Seen {
    const RUNS: u64 = 200;
    const LONG: usize = 30;
    let mut out = Seen { cut: true, ..Seen::default() };
    if heard.is_empty() {
        return out;
    }
    for r in 0..RUNS {
        let (mut seed, mut words) = (r + 1, vec![]);
        let seen = run(core, |m, k| {
            if k < LONG {
                words.push(invent(core, m, heard, &mut seed));
            }
            words.get(k).cloned()
        });
        out.states += seen.states;
        for (m, led) in seen.met {
            if !out.met.keys().any(|k| k.like(&m)) {
                let led = shorter(core, &words, &m, led);
                out.met.insert(m, led);
            }
        }
    }
    out
}

fn invent(core: &Core, m: &Running, heard: &[Id], seed: &mut u64) -> Words {
    let met = pool(&m.now);
    let a = &core.acts[heard[roll(seed) as usize % heard.len()]];
    let v: Vec<Value> = a.sorts.iter().map(|s| value(&m.steps.run, s, &met, seed)).collect();
    vec![(a.name.clone(), v)]
}

/// Without each word that is not needed to get there.
fn shorter(core: &Core, words: &[Words], m: &Met, led: Led) -> Led {
    let mut less = words[..led.words.len().min(words.len())].to_vec();
    let mut best = led;
    let mut k = less.len();
    while k > 0 {
        k -= 1;
        let mut one = less.clone();
        one.remove(k);
        if let Some((_, led)) = run(core, |_, k| one.get(k).cloned()).met.into_iter().find(|x| x.0.like(m)) {
            one.truncate(led.words.len());
            k = k.min(one.len());
            (less, best) = (one, led);
        }
    }
    best
}

/// One run: with the words that `next` gives, until there is none.
fn run(core: &Core, mut next: impl FnMut(&Running, usize) -> Option<Words>) -> Seen {
    let mut out = Seen { cut: true, ..Seen::default() };
    let mut m = match Running::new(core, true) {
        Ok((m, _)) => m,
        Err(e) => {
            out.stop(&e, || Led { state: "before it begins".into(), words: vec![] });
            return out;
        }
    };
    let mut way: Vec<String> = vec![];
    while let Some(w) = next(&m, out.states) {
        let here = Here { steps: &m.steps, left: &m.now, way: &|| way.clone() };
        out.word(&here, &w);
        out.lost(&here, &w);
        out.states += 1;
        if m.hear(&w[0].0, &w[0].1).is_err() || m.now == Left::Done {
            break;
        }
        way.push(shown(core, &w));
    }
    out
}

impl Met {
    /// The same thing, whatever the values.
    fn like(&self, o: &Met) -> bool {
        match (self, o) {
            (Met::Stop(a, _), Met::Stop(b, _)) => a == b,
            (a, b) => a == b,
        }
    }
}
