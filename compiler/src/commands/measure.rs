//! `measure`: how much of a program is still for the hand to do, from the same reading as its print. Each line is a key, a number and, for
//! some or with `--names`, names.
use super::{code, shown};
use crate::args::Args;
use crate::{cannot_read, Answer};
use std::collections::{BTreeMap, BTreeSet};
use wiring::tree::{Does, On, Taken, Wiring};
use wiring::{load_apart, Joined};

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &["--names"], &["--outside", "--page"]).ok_or(None)?;
    let j = load_apart(args.path().ok_or(None)?, args.value("--outside").map(|p| p.as_ref())).map_err(cannot_read)?;
    if !j.messages.is_empty() {
        return Ok((shown(&j.messages, &j.source), code(&j.messages)));
    }
    let page: Vec<&str> = args.value("--page").map_or(vec![], |p| p.split(',').filter(|p| !p.is_empty()).collect());
    let is_there = |name: &str| page.iter().any(|p| name.strip_prefix(p).is_some_and(|rest| rest.is_empty() || rest.starts_with('.')));
    let counted = Counted::of(&j);
    let mut o = counted.told("all", args.has("--names"), &|_| true);
    if !page.is_empty() {
        o += &counted.told("page", args.has("--names"), &is_there);
        o += &counted.told("rest", args.has("--names"), &|n| !is_there(n));
    }
    if let Some(t) = j.taken.iter().max_by_key(|t| t.lines) {
        o += &format!("longest {} {}\n", t.lines, t.path.display());
    }
    Ok((o, 0))
}

/// What is counted, by its name in the whole; of what is one for several places, each of them.
struct Counted {
    functions: Vec<(String, Vec<String>)>,
    /// Whether a row that can be run says it.
    outputs: Vec<(String, bool)>,
    events: Vec<Event>,
    texts: Vec<Text>,
}

/// One file, and what stands before its names, for each time that it is taken in.
struct Text {
    path: String,
    parts: Vec<String>,
    prims: Vec<(String, String)>,
    funs: Vec<String>,
}

struct Event {
    name: String,
    /// The file and the line that declare it.
    line: (String, usize),
    /// It is of a wiring with the line `ask job`: what the one who does a job for a keeper hears, and nobody tells it by hand.
    of_a_job: bool,
}

/// The outputs that some row can say, once those events that nobody tells are left out: a job that is taken in for its forms alone has a row that
/// says how it ends, and never begins.
fn can_go_out(w: &Wiring, comes: &BTreeSet<usize>) -> BTreeSet<usize> {
    let mut events = comes.clone();
    events.extend(w.comes_to_rest.keys());
    // One that is alone is there from the beginning, and may speak of itself.
    let mut machines: BTreeSet<usize> = (0..w.machines.len()).filter(|m| !w.machines[*m].made && w.machines[*m].keys.is_empty()).collect();
    let mut out = BTreeSet::new();
    loop {
        let before = (events.len(), machines.len(), out.len());
        for r in &w.rows {
            let is_run = match r.on {
                On::Event(e) => events.contains(&e),
                On::Says(m, _) => machines.contains(&m),
            };
            for t in r.targets.iter().filter(|_| is_run) {
                match &t.does {
                    Does::Out(o, _) => drop(out.insert(*o)),
                    Does::Ask(a, _) => events.extend([w.asks[*a].answer].into_iter().chain(w.asks[*a].fails.as_ref().map(|f| f.event))),
                    Does::Name(e, ..) | Does::Later(e, ..) => drop(events.insert(*e)),
                    Does::Tell(m, ..) | Does::New(m, ..) => drop(machines.insert(*m)),
                    Does::Put { .. } | Does::Drop(..) | Does::End(..) => {}
                }
            }
        }
        if before == (events.len(), machines.len(), out.len()) {
            return out;
        }
    }
}

impl Counted {
    fn of(j: &Joined) -> Counted {
        let w: &Wiring = &j.wiring;
        // The path of a file begins otherwise for each wiring that takes it in.
        let line = |at: usize| {
            let path = std::path::Path::new(j.source.file(at).1);
            (path.canonicalize().map_or(path.display().to_string(), |p| p.display().to_string()), j.source.place(at).0)
        };
        let mut texts: BTreeMap<String, Text> = BTreeMap::new();
        for t in &j.taken {
            let Taken { path, part, prims, funs, .. } = t;
            let path = path.display().to_string();
            texts.entry(path.clone()).or_insert_with(|| Text { path, parts: vec![], prims: prims.clone(), funs: funs.clone() }).parts.push(part.trim_end_matches('.').into());
        }
        let jobs: BTreeSet<String> = w.asks.iter().filter(|a| a.word.name.rsplit('.').next() == Some("job")).map(|a| line(a.word.span.start).0).collect();
        let event = |e: usize| {
            let line = line(w.events[e].span.start);
            Event { name: w.events[e].name.clone(), of_a_job: jobs.contains(&line.0), line }
        };
        let outside = w.from_outside();
        let events: Vec<Event> = outside.iter().map(|e| event(*e)).collect();
        let said = can_go_out(w, &outside.iter().zip(&events).filter(|x| !x.1.of_a_job).map(|x| *x.0).collect());
        Counted {
            events,
            functions: rust::functions(w).into_iter().map(|(n, asks)| (n, asks.into_iter().map(|a| w.asks[a].word.name.clone()).collect())).collect(),
            outputs: w.outputs.iter().enumerate().map(|(k, o)| (o.name.clone(), said.contains(&k))).collect(),
            texts: texts.into_values().collect(),
        }
    }

    /// `is`: whether what has this name in the whole is counted. What is one for several places is counted where one of them is; so in
    /// `page` and in `rest` too, where it is in both.
    fn told(&self, of: &str, all_names: bool, is: &dyn Fn(&str) -> bool) -> String {
        let mut o = String::new();
        let mut one = |key: &str, count: usize, names: Vec<&str>, always: bool| {
            let names = if always || all_names { names.iter().map(|n| format!(" {n}")).collect() } else { String::new() };
            o += &format!("{of}.{key} {count}{names}\n");
        };
        let functions: Vec<&str> = self.functions.iter().filter(|f| f.1.iter().any(|n| is(n))).map(|f| &*f.0).collect();
        one("functions", functions.len(), functions, true);
        let outputs: Vec<&(String, bool)> = self.outputs.iter().filter(|x| is(&x.0)).collect();
        let that = |s: bool| -> Vec<&str> { outputs.iter().filter(|x| x.1 == s).map(|x| &*x.0).collect() };
        one("out", outputs.len(), vec![], false);
        one("out.said", that(true).len(), that(true), false);
        one("out.never", that(false).len(), that(false), false);
        let events: Vec<&Event> = self.events.iter().filter(|e| is(&e.name)).collect();
        let (jobs, hand): (Vec<&Event>, Vec<&Event>) = events.iter().partition(|e| e.of_a_job);
        let lines = |v: &[&Event]| v.iter().map(|e| e.line.clone()).collect::<BTreeSet<_>>().len();
        one("outside", events.len(), vec![], false);
        one("outside.of_jobs", jobs.len(), vec![], false);
        one("outside.by_hand", hand.len(), hand.iter().map(|e| &*e.name).collect(), false);
        one("outside.by_hand.lines", lines(&hand), vec![], false);
        let texts: Vec<&Text> = self.texts.iter().filter(|t| t.parts.iter().any(|p| is(p))).collect();
        let mut alike: BTreeMap<&(String, String), usize> = BTreeMap::new();
        texts.iter().flat_map(|t| &t.prims).for_each(|p| *alike.entry(p).or_default() += 1);
        one("prims", alike.values().sum(), alike.keys().map(|p| &*p.0).collect(), false);
        let again: BTreeSet<&str> = alike.iter().filter(|a| *a.1 > 1).map(|a| &*a.0.0).collect();
        one("prims.again", again.len(), again.into_iter().collect(), false);
        let funs: Vec<&str> = texts.iter().flat_map(|t| &t.funs).map(|f| &**f).collect();
        one("funs", funs.len(), funs, false);
        one("wirings", texts.len(), texts.iter().map(|t| &*t.path).collect(), false);
        one("wirings.times", texts.iter().flat_map(|t| &t.parts).filter(|p| is(p)).count(), vec![], false);
        o
    }
}
