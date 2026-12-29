//! What `block`, `hide`, `allow`, `rename` and `comm` do to the words said at one time.
use crate::step::Words;
use core_lang::tree::Rule;

/// The words as they are under a rule; false when they may not be.
pub fn allowed(rule: &Rule, words: &mut Words) -> bool {
    match rule {
        Rule::Block(v) => return !words.iter().any(|w| v.contains(&w.0)),
        Rule::Hide(v) => words.retain(|w| !v.contains(&w.0)),
        Rule::Allow(v) => {
            let names: Vec<&String> = words.iter().map(|w| &w.0).collect();
            return names.is_empty() || v.iter().any(|a| a.iter().collect::<Vec<_>>() == names);
        }
        Rule::Rename(v) => {
            for w in words.iter_mut() {
                if let Some((_, to)) = v.iter().find(|r| r.0 == w.0) {
                    w.0 = to.clone();
                }
            }
            words.sort();
        }
        Rule::Comm(v) => {
            let mut made: Words = vec![];
            while let Some((at, to)) = v.iter().find_map(|(from, to, _)| meet(words, from).map(|at| (at, to))) {
                made.push((to.clone(), words[at[0]].1.clone()));
                let mut places = 0..;
                words.retain(|_| places.next().is_some_and(|k| !at.contains(&k)));
            }
            words.extend(made);
            words.sort();
        }
    }
    true
}

/// Where the words `from` stand, all with the same values.
fn meet(words: &Words, from: &[String]) -> Option<Vec<usize>> {
    words.iter().filter(|w| w.0 == from[0]).find_map(|first| {
        let mut at: Vec<usize> = vec![];
        for n in from {
            at.push((0..words.len()).find(|k| !at.contains(k) && words[*k].0 == *n && words[*k].1 == first.1)?);
        }
        Some(at)
    })
}
