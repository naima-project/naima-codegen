//! The answers as text, in the order in which the author wants them: what is wrong, what is open, what was decided for him.
use crate::meeting::{place, Fault, Meeting};
use crate::needs::{Check, CHECKS};
use crate::prover::Found;
use crate::questions::Answers;
use core_lang::tree::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use steps::Table;
use text::source::{Source, Span};

/// The answer to a question.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    Proved,
    /// A state was met where it is not so.
    Refuted,
    Undecided,
}
use Verdict::*;

/// What is said of one machine.
pub struct Said<'a> {
    pub table: &'a Table<'a>,
    pub source: &'a Source,
    pub answers: Answers,
    pub met: Vec<Meeting>,
    /// How many states of the small world were looked at, and whether there were more.
    pub states: (usize, bool),
    /// Words heard with a value of a sort with no end, and shapes that only the world tells.
    pub without_end: BTreeSet<(String, String)>,
    pub shapes: &'a [String],
}

struct Report<'a> {
    s: &'a Said<'a>,
    text: String,
    count: BTreeMap<(Check, Verdict), usize>,
    /// Words that nobody takes: seen, and only perhaps.
    lost: usize,
    perhaps: usize,
}

/// The text, and whether something is refuted or open. `all`: what is proved is said too.
pub fn report(s: &Said, all: bool) -> (String, bool) {
    let mut r = Report { s, text: String::new(), count: BTreeMap::new(), lost: 0, perhaps: 0 };
    let used = r.questions(all);
    r.not_asked(&used);
    r.words();
    r.decided();
    r.world();
    r.sum();
    let bad = r.of(Refuted) + r.of(Undecided) > 0;
    (r.text, bad)
}

macro_rules! say {
    ($r:expr, $($t:tt)*) => { let _ = writeln!($r.text, $($t)*); };
}

impl Report<'_> {
    fn at(&self, s: Span) -> String {
        place(self.s.source, s.start)
    }
    fn of(&self, v: Verdict) -> usize {
        self.count.iter().filter(|(k, _)| k.1 == v).map(|x| x.1).sum()
    }

    /// Every question with its answer, the same ones together; which of the meetings answer one.
    fn questions(&mut self, all: bool) -> BTreeSet<usize> {
        let mut used = BTreeSet::new();
        let mut lines: BTreeMap<(Verdict, Check, String), (usize, String)> = BTreeMap::new();
        for f in &self.s.answers.found {
            let hit = self.s.met.iter().position(|m| m.fault.answers(f, self.s.source));
            used.extend(hit);
            let v = if hit.is_some() { Refuted } else if f.told.is_ok() { Proved } else { Undecided };
            *self.count.entry((f.check, v)).or_default() += 1;
            if v != Proved || all {
                let by = f.by.iter().map(|s| format!(" < {}", self.at(*s))).collect::<String>();
                let what = format!("{}{by}: {}", self.at(f.span), f.what);
                lines.entry((v, f.check, what)).or_insert_with(|| (0, why(f, hit.map(|k| &self.s.met[k])))).0 += 1;
            }
        }
        for ((v, c, what), (n, why)) in &lines {
            let n = if *n > 1 { format!(" ({n} times)") } else { String::new() };
            say!(self, "{:<10}{c:?} {what}{n}\n{why}", format!("{v:?}").to_lowercase());
        }
        used
    }

    /// What was met and answers no question.
    fn not_asked(&mut self, used: &BTreeSet<usize>) {
        for m in self.s.met.iter().enumerate().filter(|(k, _)| !used.contains(k)).map(|x| x.1) {
            match &m.fault {
                Fault::Lost(_) => {}
                Fault::Stop(p, what) => {
                    *self.count.entry((Check::Fact, Refuted)).or_default() += 1;
                    say!(self, "refuted   Stop {p}: {what}\n{}", m.way());
                }
                Fault::Two(a, b) => {
                    say!(self, "refuted   Two {b} < {a}: no question asked this\n{}", m.way());
                }
                Fault::Round(v) => {
                    say!(self, "refuted   Round {}: no question asked this\n{}", v.join(" "), m.way());
                }
            }
        }
    }

    /// Words that nobody takes: for the author to say that they are no harm, or to take them.
    fn words(&mut self) {
        for (a, (all, open)) in self.taken() {
            let name = &self.s.table.core.acts[a].name;
            let lost = self.s.met.iter().rfind(|m| matches!(m.fault, Fault::Lost(b) if b == a));
            if let Some(m) = lost {
                self.lost += 1;
                say!(self, "lost      `{name}`: nobody takes it, and no `%! ignored {name}` says that this is no harm\n{}", m.way());
            } else if open > 0 {
                self.perhaps += 1;
                say!(self, "perhaps   `{name}` is not taken: in {open} of {all} places it is not seen that it is");
            }
        }
    }
    /// Of each word heard: in how many places it was asked about, and in how many that is open.
    fn taken(&self) -> BTreeMap<Id, (usize, usize)> {
        let mut out: BTreeMap<Id, (usize, usize)> = BTreeMap::new();
        for (a, told) in &self.s.answers.takes {
            let e = out.entry(*a).or_default();
            e.0 += 1;
            e.1 += told.is_err() as usize;
        }
        out
    }

    /// What the author should know was decided for him.
    fn decided(&mut self) {
        for (n, v) in self.asked() {
            say!(self, "asked     `{n}` at {}: it changes nothing, so it is an answer and is never said alone", v.into_iter().collect::<Vec<_>>().join(", "));
        }
        for (a, b) in &self.s.answers.choices {
            say!(self, "choice    {} goes before {}, when both can be said", self.at(*a), self.at(*b));
        }
        for f in &self.s.answers.facts {
            let is = if f.is { "it holds at the beginning and after every step" } else { "assumed; it is not seen to hold after every step" };
            say!(self, "fact      `{}` at {}: {is}", f.name, self.at(f.span));
        }
    }
    /// The words that are answers, with their places.
    fn asked(&self) -> BTreeMap<String, BTreeSet<String>> {
        let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for s in self.s.table.steps.iter().filter(|s| s.by == By::Asked) {
            let name = s.word.as_ref().map_or("tau", |w| &self.s.table.core.acts[w.0].name);
            out.entry(name.into()).or_default().insert(self.at(s.span));
        }
        out
    }

    /// What is missing in the world of the role.
    fn world(&mut self) {
        for (n, sort) in &self.s.without_end {
            say!(self, "endless   `{n}`: its values have no end in the small world. In world.mcrl2: map some_{n}: List({sort}); eqn some_{n} = [..];");
        }
        for s in self.s.shapes {
            say!(self, "shape     `{s}`: the role names what is inside it, and only its world says what that is; proved for a program where it is the same");
        }
        if self.s.table.start.is_none() {
            say!(self, "unbegun   nobody says what it begins with: nothing was run, and no more is known of its states than the facts");
        }
    }

    fn sum(&mut self) {
        let n = |c, v| self.count.get(&(c, v)).copied().unwrap_or(0);
        let by: Vec<String> = CHECKS.iter().map(|c| format!("{c:?} {}/{}/{}", n(*c, Proved), n(*c, Refuted), n(*c, Undecided))).collect();
        let (states, more) = self.s.states;
        let t = self.s.table;
        say!(
            self,
            "machine   {}: proved {} refuted {} undecided {} | {} | words {} lost {} perhaps {} | asked {} choices {} | states {states}{}\n",
            t.core.procs[t.proc].name,
            self.of(Proved),
            self.of(Refuted),
            self.of(Undecided),
            by.join(" "),
            self.taken().len(),
            self.lost,
            self.perhaps,
            self.asked().len(),
            self.s.answers.choices.len(),
            if more { "+" } else { "" }
        );
    }
}

/// Below the line of a question: how it was refuted, or what is open.
fn why(f: &Found, met: Option<&Meeting>) -> String {
    const MOST: usize = 8;
    match (&f.told, met) {
        (Ok(()), Some(m)) => format!("              PROVED AND REFUTED: the proof is wrong\n{}", m.way()),
        (Err(_), Some(m)) => m.way(),
        (Err(v), None) => {
            let open = v.iter().take(MOST).map(|c| format!("\n                {c}")).collect::<String>();
            format!("              open when, by what is seen: (a condition that excludes it, or a `%! fact`, settles it){open}")
        }
        (Ok(()), None) => String::new(),
    }
}
