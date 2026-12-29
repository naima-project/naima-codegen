//! A machine asked from outside, line by line, for a trial: `compiler compare` runs it beside the interpreter.
//! States are numbered as they are met; number `e` is a process that ended. A fault is `!row what`.
use crate::machine::{hear, rest, take, words as all_said, Heard};
use crate::{text, Ask, Did, End, Joined, Machines, MayFail, Moment, Open, Ran, Role, Running, Val, Wiring};
use std::collections::{BTreeMap, VecDeque};
use std::io::{BufRead, Write};
use std::rc::Rc;

struct Known<R: Role> {
    /// By what each remembers as text: a value that is not read any more is not in it. A map that is a rule has no text, so
    /// there the state itself is told apart too.
    of: BTreeMap<(String, Option<Rc<R>>), usize>,
    /// The same, by number.
    all: Vec<Rc<R>>,
}

impl<R: Role> Known<R> {
    fn number(&mut self, s: Option<R>) -> String {
        let Some(s) = s else { return "e".into() };
        let text = s.see();
        let s = Rc::new(s);
        let is = Some(s.clone()).filter(|_| text.contains('~'));
        if let Some(k) = self.of.get(&(text.clone(), is.clone())) {
            return k.to_string();
        }
        self.of.insert((text, is), self.all.len());
        self.all.push(s);
        (self.all.len() - 1).to_string()
    }
}

fn told<T>(r: Ran<T>, f: impl FnOnce(T) -> String) -> String {
    match r {
        Ok(v) => f(v),
        Err(e) => format!("!{} {:?}", e.at, e.what),
    }
}

/// A machine. Commands, one a line, and one line back for each:
///   `at K`           the place in the model of row K
///   `begin`          the first state, before it says anything
///   `run`            the first state at rest, and what it said
///   `see N`          the state as text
///   `due N`          the step that it says next by itself: words, `>`, the state after; nothing where there is none
///   `takes N W`      the same for the step that takes the word
///   `ask N K G G..`  the answers to word K, where a value is given or `_`
///   `hear N W`       what it says, and the state at rest after it
pub fn serve<R: Role>() {
    let mut known: Known<R> = Known { of: BTreeMap::new(), all: vec![] };
    lines(&mut |line| one::<R>(line, &mut known));
}

/// Each line of the input answered; a line of a point sends what was answered so far.
fn lines(answer: &mut dyn FnMut(&str) -> Option<String>) {
    let (input, mut out) = (std::io::stdin().lock(), std::io::BufWriter::new(std::io::stdout().lock()));
    for line in input.lines() {
        let Ok(line) = line else { return };
        if line == "." {
            // What was asked so far is wanted now.
            let _ = out.flush();
            continue;
        }
        let answer = answer(&line).unwrap_or_else(|| "?".into());
        if writeln!(out, "{answer}").is_err() {
            return;
        }
    }
}

fn one<R: Role>(line: &str, known: &mut Known<R>) -> Option<String> {
    let (command, mut left) = line.split_once(' ').unwrap_or((line, ""));
    if command == "begin" {
        return Some(told(R::begin(), |s| s.map_or("none".into(), |s| known.number(Some(s)))));
    }
    if command == "run" {
        return Some(told(R::begin().and_then(at_rest), |(s, w)| format!("{}> {}", words(w.iter().map(Some)), known.number(s))));
    }
    let n: u64 = Val::get(&mut left)?;
    if command == "at" {
        return R::AT.get(n as usize).map(|(f, l, c)| format!("{f}:{l}:{c}"));
    }
    let s = known.all.get(n as usize)?.clone();
    // One step done: whether there is one, and where it leads.
    let step = |does: &dyn Fn(&mut Option<R>, &mut Vec<Option<R::Word>>) -> Ran<bool>, known: &mut Known<R>| {
        let (mut next, mut out) = (Some((*s).clone()), vec![]);
        told(does(&mut next, &mut out), |is| if is { format!("{}> {};", words(out.iter().map(|w| w.as_ref())), known.number(next)) } else { String::new() })
    };
    Some(match command {
        "see" => s.see(),
        "due" => step(&speak_once, known),
        "takes" => {
            let w = R::Word::get(&mut left)?;
            step(&|now, out| take(now, w.clone(), out).map(|w| w.is_none()), known)
        }
        "ask" => {
            let k: u64 = Val::get(&mut left)?;
            told(s.facts().and_then(|()| s.asks(k as u32, &mut left)), |v| v.map_or("needs more".into(), |v| words(v.iter().map(Some))))
        }
        "hear" => {
            let w = R::Word::get(&mut left)?;
            let mut next = Some((*s).clone());
            told(hear(&mut next, &w), |h| {
                let h = match h {
                    Heard::Said(v) => words(v.iter().map(Some)),
                    h => format!("{h:?} "),
                };
                format!("{h}> {}", known.number(next))
            })
        }
        _ => return None,
    })
}

fn speak_once<R: Role>(now: &mut Option<R>, out: &mut Vec<Option<R::Word>>) -> Ran<bool> {
    let Some(s) = now else { return Ok(false) };
    s.facts()?;
    let did = s.speaks(out)?;
    if did == Did::Ends {
        *now = None;
    }
    Ok(did != Did::Nothing(()))
}

fn at_rest<R: Role>(mut now: Option<R>) -> Ran<(Option<R>, Vec<R::Word>)> {
    let mut out = vec![];
    rest(&mut now, &mut out)?;
    Ok((now, all_said(out)))
}

/// `(k a b)`: the values that a machine remembers at its place `k`.
pub fn seen(k: usize, values: &[String]) -> String {
    let values: String = values.iter().map(|v| format!(" {v}")).collect();
    format!("({k}{values})")
}

fn words<'a, W: Val>(v: impl Iterator<Item = Option<&'a W>>) -> String {
    v.map(|w| w.map_or("tau".into(), text) + " ").collect()
}

/// A value given with a question, or `_`.
pub fn given<T: Val>(s: &mut &str) -> Option<Option<T>> {
    if crate::eat(s, "_").is_some() { Some(None) } else { T::get(s).map(Some) }
}

/// A wiring. Commands, one a line, and one line back for each. After a tab, one after the other, what the outside makes of
/// each thing that it is asked meanwhile: `answers V`, `answers`, `fails`, `later`.
///   `at K`           the place of row K
///   `begin`          everything anew: what happens before anything comes in
///   `tell E`         what happens when this event comes in
///   `ends A`         the same for the end of this ask, which was kept; the first after the tab is how it ends
///   `see`            the tables and the machines
///   `ask Q V V..`    the answer to question Q
pub fn wiring<W: Wiring>(outside: fn(&mut Script<W::Event>) -> &mut W::Outside) {
    let mut t: Trial<W> = Trial { running: None, script: Script::default(), outside };
    lines(&mut |line| t.asked(line));
}

struct Trial<W: Wiring> {
    running: Option<Running<W>>,
    script: Script<W::Event>,
    /// The script, as what the wiring asks.
    outside: fn(&mut Script<W::Event>) -> &mut W::Outside,
}

impl<W: Wiring> Trial<W> {
    fn asked(&mut self, line: &str) -> Option<String> {
        let mut parts = line.split('\t');
        let (command, mut left) = parts.next().map(|c| c.split_once(' ').unwrap_or((c, "")))?;
        self.script.next = parts.map(String::from).collect();
        let mut seen = String::new();
        let mut see = |m: Moment<W>| seen += &(moment(m) + "\t");
        let done = match command {
            "begin" => {
                self.script.forget();
                Running::begin((self.outside)(&mut self.script), &mut see).map(|r| self.running = Some(r))
            }
            "tell" => self.running.as_mut()?.tell(Val::get(&mut left)?, (self.outside)(&mut self.script), &mut see),
            "ends" => match self.script.end(left) {
                Some(end) => self.running.as_mut()?.ends(end, (self.outside)(&mut self.script), &mut see),
                None => Ok(()),
            },
            _ => return self.looked_at(command, left),
        };
        Some(told(done, |()| seen))
    }

    /// What changes nothing.
    fn looked_at(&self, command: &str, mut left: &str) -> Option<String> {
        if command == "at" {
            return W::AT.get(u64::get(&mut left)? as usize).map(|(f, l, c)| format!("{f}:{l}:{c}"));
        }
        let world = self.running.as_ref()?.world();
        match command {
            "see" => Some(world.see()),
            "ask" => Some(told(world.ask(u64::get(&mut left)? as u32, &mut left)?, |v| v)),
            _ => None,
        }
    }
}

/// How a kept ask ends: nothing for a line that is no end.
type Ending<E> = Box<dyn FnOnce(&str) -> Option<End<E>>>;

/// An outside that does what it is told, for a trial.
pub struct Script<E> {
    next: VecDeque<String>,
    /// What it has kept, in the order asked.
    open: Vec<(String, Ending<E>)>,
}

impl<E> Default for Script<E> {
    fn default() -> Self {
        Script { next: VecDeque::new(), open: vec![] }
    }
}

impl<E> Script<E> {
    pub fn asked<A: Ask<Event = E, Answer: Val> + 'static>(&mut self, ask: Open<A>) -> Option<End<E>> {
        self.does(ask.text(), Box::new(|how| answer(how).map(|v| ask.answer(v))))
    }
    pub fn may_fail<A: MayFail<Event = E, Answer: Val> + 'static>(&mut self, ask: Open<A>) -> Option<End<E>> {
        self.does(ask.text(), Box::new(|how| if how == "fails" { Some(ask.fails()) } else { answer(how).map(|v| ask.answer(v)) }))
    }

    fn does(&mut self, ask: String, end: Ending<E>) -> Option<End<E>> {
        match self.next.pop_front().filter(|how| how != "later") {
            Some(how) => end(&how),
            None => {
                self.open.push((ask, end));
                None
            }
        }
    }
    fn end(&mut self, ask: &str) -> Option<End<E>> {
        let at = self.open.iter().position(|o| o.0 == ask)?;
        let how = self.next.pop_front()?;
        (self.open.remove(at).1)(&how)
    }
    /// Another run begins: what is open will never end.
    fn forget(&mut self) {
        self.open.drain(..).for_each(std::mem::forget);
    }
}
impl<E> Drop for Script<E> {
    fn drop(&mut self) {
        self.forget();
    }
}

fn answer<V: Val>(how: &str) -> Option<V> {
    V::get(&mut how.strip_prefix("answers")?.trim_start())
}

fn moment<W: Wiring>(m: Moment<W>) -> String {
    match m {
        Moment::Names(e) => format!("names {}", text(e)),
        Moment::PutsOff(e) => format!("puts_off {}", text(e)),
        Moment::Runs(e) => format!("runs {}", text(e)),
        Moment::Resumes(e) => format!("resumes {}", text(e)),
        Moment::Out(o) => format!("out {}", text(&o)),
        Moment::Asks(a) => format!("asks {}", a()),
        Moment::Ends(e) => format!("ends {}", text(e)),
        Moment::Speaks(who) => format!("speaks {}", text(who)),
        Moment::Says(e) => format!("says {}", text(e)),
        Moment::Loses(e, why) => format!("loses {} {why:?}", text(e)),
        Moment::Passes(e) => format!("passes {}", text(e)),
    }
}

/// `K = V` and a tab for each row of a table.
pub fn table<K: Val, V: Val>(t: &BTreeMap<K, V>) -> String {
    t.iter().map(|(k, v)| format!("{} = {}\t", text(k), text(v))).collect()
}
/// The same for each machine that is not as it was opened; one in the middle of a sequence is `?`, one that ended is `e`.
pub fn machines<R: Joined, K: Val>(m: &Machines<R, K>) -> String {
    let state = |s: &Option<R>| s.as_ref().map_or("e".into(), |s| if R::at_home(s.place()) { s.see() } else { "?".into() });
    m.all().map(|(k, s)| format!("{} = {}\t", text(k), state(s))).collect()
}
