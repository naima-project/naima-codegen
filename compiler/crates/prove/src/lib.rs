//! What is proved of a machine before any code is made of it: in goes its table of steps, out come the questions of STEP.md
//! with their answers, as text.
mod ends;
mod guess;
mod logic;
mod meeting;
mod needs;
mod prover;
mod questions;
mod report;
mod seek;
mod takes;

use core_lang::tree::{By, Id, Machine};
use prover::Prover;
use seek::made_up::made_up;
use seek::small::small;
use std::collections::BTreeSet;
use steps::Table;
use text::source::{Message, Source};

/// Two steps of one place that hear the same word, where it is not seen that never both fit, nor that both do the same: a run
/// that comes there with both is a fault.
pub fn heard_twice(table: &Table) -> Vec<Message> {
    let heard = |p: &steps::Place| p.steps.clone().filter(|s| table.steps[*s].by == By::Heard).filter_map(|s| table.steps[s].word.as_ref().map(|w| w.0)).collect::<Vec<_>>();
    let is_twice = |v: Vec<Id>| v.iter().collect::<BTreeSet<_>>().len() < v.len();
    if !table.places.iter().any(|p| is_twice(heard(p))) {
        return vec![];
    }
    // Most exclude each other by what stands before them: then nothing more has to be found out.
    if Prover::quick(table).pairs(false).iter().all(|f| f.told.is_ok()) {
        return vec![];
    }
    let mut met = BTreeSet::new();
    let open = Prover::new(table, &[]).pairs(false).into_iter().filter(|f| f.told.is_err() && met.insert((f.span.start, f.by[0].start)));
    let write = "conditions that exclude each other, as `(c) -> .. + (!c) -> ..`; `compiler prove` shows a case";
    open.map(|f| Message::refused(f.span, format!("{}, as far as is seen: then the run stops", f.what), write)).collect()
}

/// A machine, and the text that its places are in.
pub struct Read<'a> {
    pub machine: &'a Machine,
    pub source: &'a Source,
}

/// Every question about a machine: the text, and whether something is refuted or open. `within`: the same machine in its small
/// world, where one is given; `shapes`: the sorts of which only its world says what is inside; `all`: what is proved is said too.
pub fn machine(whole: &Read, table: &Table, within: Option<&Read>, shapes: &[String], all: bool) -> (String, bool) {
    let core = &whole.machine.core;
    let (mut met, mut states, mut some) = (vec![], (0, false), vec![]);
    let mut without_end = BTreeSet::new();
    if let Some(w) = within {
        let (seen, first) = small(&w.machine.core, core, whole.machine.process);
        (states, some) = ((seen.states, seen.cut), first);
        meeting::add(&mut met, w.source, seen, "in its small world");
        without_end = takes::without_end(&steps::table(&w.machine.core, w.machine.process, None));
    }
    if whole.machine.start.is_some() {
        let mut core = core.clone();
        core.make_up_small_sorts();
        let heard: Vec<usize> = takes::heard(table).into_iter().collect();
        meeting::add(&mut met, whole.source, made_up(&core, &heard), "with words made up");
    }
    let answers = Prover::new(table, &some).answers();
    report::report(&report::Said { table, source: whole.source, answers, met, states, without_end, shapes }, all)
}
