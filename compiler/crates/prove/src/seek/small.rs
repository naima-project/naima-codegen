//! A machine in its small world: every state, up to a number of them, and every word of that world in each.
use super::{Here, Led, Met, Seen};
use crate::prover::State;
use core_lang::tree::*;
use meaning::step::{Left, Piece, Steps, Which, Words};
use meaning::walk::{words as shown, Numbered};
use std::rc::Rc;

/// The states that were left, each with where it came from, by which words, and what it says alone.
struct World {
    states: Numbered<Left>,
    from: Vec<(usize, Words)>,
    /// The step that the machine makes first by itself: to which state, and its place in the text.
    says: Vec<Option<(usize, usize)>>,
    heard: Vec<Words>,
}

impl World {
    fn way(&self, core: &Core, mut k: usize) -> Vec<String> {
        let mut v = vec![];
        while k != 0 {
            v.push(shown(core, &self.from[k].1));
            k = self.from[k].0;
        }
        v.reverse();
        v
    }

    /// Goes from one state to all that come after it.
    fn leave(&mut self, steps: &Steps, out: &mut Seen, at: usize) {
        let l = self.states.all[at].clone();
        self.says.push(None);
        for s in steps.steps(&l, Which::All) {
            let to = match s.to {
                Err(e) => {
                    out.stop(&e, || Here { steps, left: &l, way: &|| self.way(steps.run.core, at) }.led(None));
                    continue;
                }
                Ok(to) => to,
            };
            if s.by == By::Heard && !self.heard.contains(&s.words) {
                self.heard.push(s.words.clone());
            }
            let (n, is_new) = self.states.number(to);
            if is_new {
                self.from.push((at, s.words));
            }
            if s.by == By::Said {
                self.says[at].get_or_insert((n, s.span.start));
            }
        }
    }
}

/// `whole` is the same model with no bounds, where a word that is not taken is lost: here it may be only outside the bounds.
/// Also the first states in which the whole of the machine is left, by breadth.
pub fn small(core: &Core, whole: &Core, proc: Id) -> (Seen, Vec<State>) {
    const MOST: usize = 3000;
    let steps = Steps::new(core, false);
    let mut out = Seen::default();
    let first = match steps.start() {
        None => return (out, vec![]),
        Some(Err(e)) => {
            out.stop(&e, || Led { state: "before it begins".into(), words: vec![] });
            return (out, vec![]);
        }
        Some(Ok(l)) => l,
    };
    let mut world = World { states: Numbered::default(), from: vec![(0, vec![])], says: vec![], heard: vec![] };
    world.states.number(first);
    while out.states < world.states.all.len().min(MOST) {
        let at = out.states;
        world.leave(&steps, &mut out, at);
        out.states += 1;
    }
    out.cut = out.states < world.states.all.len();
    // The bounds add no variable, so a number is of the same variable in both.
    let whole = Some(whole).filter(|w| w.vars == core.vars && w.procs.len() > proc);
    every_word(&world, &steps, whole.map(|w| Steps::new(w, false)).as_ref(), proc, &mut out);
    (0..out.states).for_each(|k| round(&world, &steps, k, &mut out));
    let states = if whole.is_some() { states_of_whole(&world, &core.procs[proc].body) } else { vec![] };
    (out, states)
}

fn every_word(world: &World, steps: &Steps, whole: Option<&Steps>, proc: Id, out: &mut Seen) {
    let core = steps.run.core;
    for (k, left) in world.states.all[..out.states].iter().enumerate() {
        let way = || world.way(core, k);
        // The same state in the model with no bounds.
        let same = match (whole, &**left) {
            (Some(w), Left::Do(p, v)) if Rc::ptr_eq(&p.0, &core.procs[proc].body) => Some((w, Left::Do(Piece(w.run.core.procs[proc].body.clone()), v.clone()))),
            _ => None,
        };
        for w in &world.heard {
            out.word(&Here { steps, left, way: &way }, w);
            if let Some((steps, left)) = &same {
                out.lost(&Here { steps, left, way: &way }, w);
            }
        }
    }
}

/// Follows the first thing that it says, as it does, until it has nothing to say or comes back to where it was.
fn round(world: &World, steps: &Steps, k: usize, out: &mut Seen) {
    let (mut p, mut places, mut seen) = (k, vec![], vec![]);
    while let Some((next, place)) = world.says.get(p).copied().flatten() {
        if let Some(i) = seen.iter().position(|x| *x == p) {
            let mut round = places.split_off(i);
            round.sort();
            round.dedup();
            out.add(Met::Round(round), || Here { steps, left: &world.states.all[p], way: &|| world.way(steps.run.core, p) }.led(None));
            return;
        }
        seen.push(p);
        places.push(place);
        p = next;
    }
}

fn states_of_whole(world: &World, body: &Rc<Proc>) -> Vec<State> {
    const MOST: usize = 400;
    let state = |l: &Rc<Left>| match &**l {
        Left::Do(p, v) if Rc::ptr_eq(&p.0, body) => Some(v.iter().cloned().collect()),
        _ => None,
    };
    world.states.all.iter().take(MOST).filter_map(state).collect()
}
