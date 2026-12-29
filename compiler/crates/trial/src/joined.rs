//! The program made of a wiring beside the interpreter: the same runs, event by event. What happens is the same, in the same
//! order; then the same is kept, and every question has the same answer.
use crate::program::Program;
use crate::{differ, End, Same};
use core_lang::tree::Id;
use meaning::invent::text;
use meaning::step::Left;
use meaning::value::*;
use running::{After, Comes, Done, Event, Events, Moment, Ran, State, Story};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use text::source::Source;
use wiring::tree::Wiring;

/// The two beside each other.
struct Beside<'c> {
    w: &'c Rc<Wiring>,
    source: &'c Source,
    program: Program,
    count: Count,
}

/// What was compared.
#[derive(Default)]
struct Count {
    runs: usize,
    events: usize,
    moments: usize,
    answers: usize,
    stops: usize,
    undecided: usize,
    places: BTreeMap<String, Place>,
}

/// Where runs stopped, and at what: how many times in an event, and in which questions.
#[derive(Default)]
struct Place {
    events: usize,
    questions: usize,
    asked: BTreeSet<String>,
}

/// So many places are told, those with the most stops.
const PLACES: usize = 15;

/// What is the same, or what differs. `program`: the file to run, made of this wiring; `long`: how many events in each run.
pub fn wiring(w: &Rc<Wiring>, source: &Source, program: &std::path::Path, runs: usize, long: usize) -> std::io::Result<Result<String, String>> {
    let mut b = Beside { w, source, program: Program::new(program)?, count: Count::default() };
    let kept = (1..=runs as u64).map(|seed| Story::made_up(w, seed, long));
    let broken = (1..=if w.promises.is_empty() { 0 } else { runs as u64 }).map(|seed| Story::made_up_and_broken(w, seed, seed as usize % long + 1));
    for story in kept.chain(broken) {
        match b.same(&story) {
            Ok(()) => {}
            Err(End::Differ(d)) => return Ok(Err(b.shorter(story.events, d))),
            Err(End::Broken(e)) => return Err(e),
        }
    }
    let c = b.count;
    let mut places: Vec<(&String, &Place)> = c.places.iter().collect();
    places.sort_by_key(|(_, p)| std::cmp::Reverse(p.events + p.questions));
    let told = |(at, p): &(&String, &Place)| format!("\nstops   {} in events, {} in questions, at {at}{}", p.events, p.questions, p.asked.iter().map(|q| format!(" ?{q}")).collect::<String>());
    let places: String = places.iter().take(PLACES).map(told).collect();
    Ok(Ok(format!("{} runs, {} events, {} things that happened, {} answers, {} stops, {} runs the interpreter could not end{places}", c.runs, c.events, c.moments, c.answers, c.stops, c.undecided)))
}

impl Beside<'_> {
    /// The difference, without each event that is not needed for one.
    fn shorter(&mut self, mut events: Events, mut difference: String) -> String {
        let mut k = 0;
        while k < events.len() {
            let mut less = events.clone();
            less.remove(k);
            match self.same(&Story::again(self.w, &less)) {
                Err(End::Differ(d)) => (events, difference) = (less, d),
                _ => k += 1,
            }
        }
        format!("{difference}\n    after: {}", running::told(self.w, &events))
    }

    /// One run. What the interpreter could not tell is not asked of the program, which might not end either.
    fn same(&mut self, story: &Story) -> Same<()> {
        self.count.runs += 1;
        let commands = std::iter::once("begin".to_string()).chain(story.events.iter().map(comes));
        // With each, what the outside makes of what it is asked meanwhile.
        let lines = commands.zip(&story.done).map(|(c, done)| c + &done.iter().map(|d| format!("\t{}", how(d))).collect::<String>());
        for (line, ours) in lines.zip(std::iter::once(&story.begun).chain(&story.then)) {
            if matches!(ours, Err(s) if s.undecided) {
                self.count.undecided += 1;
                return Ok(());
            }
            let theirs = self.program.one(line)?;
            self.count.events += 1;
            match ours {
                Err(s) => return self.stops(s, &theirs, None),
                Ok(after) => self.after(after, &theirs)?,
            }
        }
        Ok(())
    }

    fn after(&mut self, ours: &After, theirs: &str) -> Same<()> {
        let said: Vec<String> = ours.seen.iter().map(|m| moment(self.w, m)).collect();
        let theirs: Vec<&str> = theirs.split_terminator('\t').collect();
        self.count.moments += said.len();
        if let Some(k) = (0..said.len().max(theirs.len())).find(|k| said.get(*k).map(String::as_str) != theirs.get(*k).copied()) {
            let ours = ours.seen.get(k).map_or("nothing more happens".into(), |m| running::shown(self.w, m));
            return differ(format!("thing {} that happens: {ours}, and in the program {:?}", k + 1, theirs.get(k)));
        }
        let kept = self.program.one("see".into())?;
        self.state(&ours.state, &kept)?;
        ours.asked.iter().enumerate().try_for_each(|(k, a)| self.answer(k, a))
    }

    fn answer(&mut self, k: usize, (question, given, ours): &(Id, Vec<Value>, Ran<Value>)) -> Same<()> {
        if matches!(ours, Err(s) if s.undecided) {
            return Ok(());
        }
        self.count.answers += 1;
        let given: String = given.iter().map(|v| format!(" {}", text(v))).collect();
        let theirs = self.program.one(format!("ask {k}{given}"))?;
        let name = &self.w.core.funs[*question].name;
        match ours {
            Err(s) => self.stops(s, &theirs, Some(name)),
            Ok(v) if text(v) == theirs || has_a_rule(&text(v)) => Ok(()),
            Ok(v) => differ(format!("asked {name}{given}: {}, and the program {theirs}", text(v))),
        }
    }

    /// The same is kept, row by row.
    fn state(&self, ours: &State, theirs: &str) -> Same<()> {
        let tables = ours.tables.iter().map(|t| t.iter().map(|(k, v)| (key(k), text(v))).collect::<Vec<_>>());
        let machines = ours.machines.iter().enumerate().map(|(m, all)| all.iter().map(|(k, l)| (key(k), self.left(m, l))).collect::<Vec<_>>());
        let names = self.w.tables.iter().map(|t| &t.name).chain(self.w.machines.iter().map(|m| &m.name));
        for ((ours, theirs), name) in tables.chain(machines).zip(theirs.split('#')).zip(names) {
            let theirs: Vec<(&str, &str)> = theirs.split_terminator('\t').filter_map(|r| r.split_once(" = ")).collect();
            let same = |((k, v), (l, w)): (&(String, String), &(&str, &str))| k == l && (v == w || has_a_rule(v));
            if ours.len() != theirs.len() || !ours.iter().zip(&theirs).all(same) {
                return differ(format!("`{name}` is {ours:?}, and in the program {theirs:?}"));
            }
        }
        Ok(())
    }

    /// What a machine remembers where the whole of its process is left.
    fn left(&self, machine: Id, l: &Left) -> String {
        let role = &self.w.machines[machine].role;
        match l {
            Left::Done => "e".into(),
            Left::Do(p, v) if role.core.procs.iter().any(|d| Rc::ptr_eq(&p.0, &d.body)) => {
                let place = steps::machine(role).places.iter().position(|q| q.of.is_some_and(|i| Rc::ptr_eq(&role.core.procs[i].body, &p.0)));
                format!("({}{})", place.unwrap_or(0), v.iter().map(|(_, v)| format!(" {}", text(v))).collect::<String>())
            }
            _ => "?".into(),
        }
    }

    /// Both stop, at the same place. `asked`: the question, if it is not an event that stops.
    fn stops(&mut self, s: &Stop, theirs: &str, asked: Option<&String>) -> Same<()> {
        self.count.stops += 1;
        let (line, column) = self.source.place(s.at.0);
        let file = self.source.file(s.at.0).1;
        let place = self.count.places.entry(format!("{file}:{line}:{column}: {}", s.what)).or_default();
        match asked {
            Some(q) => {
                place.questions += 1;
                place.asked.insert(q.clone());
            }
            None => place.events += 1,
        }
        // A stop of no place, as the program writes it.
        let ours = if s.at == (0, 0) { ":0:0".into() } else { format!("{}:{line}:{column}", file.rsplit('/').next().unwrap_or(file)) };
        let theirs = if theirs.starts_with('!') { self.program.place(theirs)? } else { theirs.into() };
        if ours == theirs { Ok(()) } else { differ(format!("it stops at {ours} ({}), and in the program: {theirs}", s.what)) }
    }
}

/// A rule has no text, and a row that is a fault names it in its own way.
fn has_a_rule(text: &str) -> bool {
    text.contains('~') || text.contains('!')
}

// Ours as the program writes it.

fn con(k: usize, v: &[Value]) -> String {
    text(&Value::Con(0, k, Rc::new(v.to_vec())))
}
fn key(k: &[Value]) -> String {
    if let [k] = k { text(k) } else { k.iter().map(|v| text(v) + " ").collect() }
}
/// A word of a machine is one event more, after those of the wiring: the keys, and the word.
fn event(w: &Wiring, e: &Event) -> String {
    match e {
        // The program has what only rows say in one variant more, the last.
        Event::Plain(i, v) if w.said_by_rows().contains(i) => format!("({} {})", w.events.len() + w.machines.len(), con(*i, v)),
        Event::Plain(i, v) => con(*i, v),
        Event::Word((m, keys), a, v) => {
            let keys: String = keys.iter().map(|k| format!(" {}", text(k))).collect();
            format!("({}{keys} {})", w.events.len() + m, con(*a, v))
        }
    }
}
fn comes(c: &Comes) -> String {
    match c {
        Comes::Tells(e, v) => format!("tell {}", con(*e, v)),
        Comes::Ends((ask, given), done) => format!("ends {}\t{}", con(*ask, given), how(done)),
    }
}
fn how(d: &Done) -> String {
    match d {
        Done::Answers(v) => format!("answers{}", v.iter().map(|v| format!(" {}", text(v))).collect::<String>()),
        Done::Fails => "fails".into(),
        Done::Later => "later".into(),
    }
}
fn moment(w: &Wiring, m: &Moment) -> String {
    match m {
        Moment::Names(e) => format!("names {}", event(w, e)),
        Moment::PutsOff(e) => format!("puts_off {}", event(w, e)),
        Moment::Runs(e) => format!("runs {}", event(w, e)),
        Moment::Resumes(e) => format!("resumes {}", event(w, e)),
        Moment::Out(o, v) => format!("out {}", con(*o, v)),
        Moment::Asks(a, v) => format!("asks {}", con(*a, v)),
        Moment::Ends(_, _, e) => format!("ends {}", event(w, e)),
        Moment::Speaks(who) => format!("speaks {}", con(who.0, &who.1)),
        Moment::Says(e) => format!("says {}", event(w, e)),
        Moment::Loses(e, why) => format!("loses {} {why:?}", event(w, e)),
        Moment::Passes(e) => format!("passes {}", event(w, e)),
    }
}
