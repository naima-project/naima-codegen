//! What is wrong with the whole though each line is right: a word that nobody hears, an answer taken for a word, a question
//! that asks itself. And what may stop a run: a row read where nothing says that it is there.
use crate::link::names_in;
use crate::term::Reads;
use crate::tree::{Does, Holder, Mod, On, Read, Row, Wiring};
use core_lang::tree::*;
use core_lang::walk::{calls, conjuncts, inside, uncast};
use std::collections::BTreeSet;
use std::ops::Range;
use steps::Then;
use text::source::{Message, Span};

/// What is refused, and what is only told. `sorts_alone`: the texts of which a sort that nothing has is no fault.
pub fn all(w: &Wiring, sorts_alone: &[Range<usize>]) -> (Vec<Message>, Vec<Message>) {
    let refused = [unheard_events(w), rest_told_by_a_row(w), unheard_words(w), unasked(w), with_no_beginning(w), mute(w), given_what_reads(w), asked_alone(w), circles(w), typed_for_nothing(w, sorts_alone), crate::opaque::all(w), crate::through::refused(w)];
    let (nowhere, ends) = remembered(w);
    let refused = [refused.concat(), nowhere].concat();
    let rows = [Rows { w, out: vec![] }.all(), ends].concat();
    (refused, rows)
}

/// What is read of a machine by a name that it does not have in every place where it can be: there the run would stop. And what may
/// stop it: a read of one that can end by itself.
fn remembered(w: &Wiring) -> (Vec<Message>, Vec<Message>) {
    let (mut nowhere, mut ends) = (vec![], vec![]);
    let tables: Vec<steps::Table> = w.machines.iter().map(|m| steps::machine(&m.role)).collect();
    for (f, r) in &w.reads {
        if let Read::Is(m, _) | Read::In { machine: m, .. } = r {
            nowhere.extend(not_in(w, *f, r, &tables[*m]));
            if tables[*m].ends() {
                let what = format!("`{}` can end by itself, and then to ask in which situation it is stops the run", w.machines[*m].name);
                ends.push(Message::refused(read_at(w, *f).unwrap_or(w.machines[*m].span), what, "a process that goes on; or a word that says it, and a table"));
            }
            continue;
        }
        let Read::Remembers(m, at) = r else { continue };
        let (machine, t) = (&w.machines[*m], &tables[*m]);
        let i = machine.role.core.procs[machine.role.process].params[*at];
        let (name, sort) = &machine.role.core.vars[i];
        let span = read_at(w, *f).unwrap_or(machine.span);
        let without: Vec<String> = (0..t.places.len()).filter(|k| t.rests_at(*k) && t.carries(*k, i).is_none()).map(|k| format!("`{}`", t.places[k].name)).collect();
        if !without.is_empty() {
            let what = format!("`{}` has no `{name}` to be read when it is at {}", machine.name, without.join(", "));
            nowhere.push(Message::refused(span, what, format!("a parameter `{name}: {}` that each of these places reads (`compiler step` shows them); or a word that says it, and a table", w.core.sort(sort))));
        } else if t.ends() {
            ends.push(Message::refused(span, format!("`{}` can end by itself, and then a read of its `{name}` stops the run", machine.name), "a process that goes on; or a word that says it, and a table"));
        }
    }
    (nowhere, ends)
}

/// A situation that the machine is never in, or one that does not keep what is read there.
fn not_in(w: &Wiring, f: Id, r: &Read, t: &steps::Table) -> Option<Message> {
    let (m, one_of, param) = match r {
        Read::Is(m, p) => (*m, std::slice::from_ref(p), None),
        Read::In { machine, one_of, param } => (*machine, &one_of[..], Some(*param)),
        _ => return None,
    };
    let (machine, span) = (&w.machines[m], read_at(w, f)?);
    let core = &machine.role.core;
    for p in one_of {
        let (name, at) = (&core.procs[*p].name, (0..t.places.len()).filter(|k| t.is_in(*k, *p)).collect::<Vec<_>>());
        if at.is_empty() {
            return Some(Message::refused(span, format!("`{}` is never in the situation `{name}`: that is only a part of another process", machine.name), "a process that a word leads to"));
        }
        if let Some(i) = param.filter(|i| at.iter().any(|k| t.has_in(*k, *p, *i).is_none())) {
            return Some(Message::refused(span, format!("`{name}` never reads `{}` itself, so nothing keeps it", core.vars[i].0), "a word that says it, and a table"));
        }
    }
    None
}

/// In which situation a machine is, is for the program to ask: no row, no promise and no first value hangs on it.
fn asked_alone(w: &Wiring) -> Vec<Message> {
    let mut todo: Vec<&E> = w.rows.iter().flat_map(|r| &r.targets).flat_map(|t| t.mods.iter().map(Mod::term).chain(terms(&t.does))).collect();
    todo.extend(w.asks.iter().filter_map(|a| a.fails.as_ref()).flat_map(|f| &f.with));
    todo.extend(w.tables.iter().filter_map(|t| t.first.as_ref()).chain(w.promises.values().map(|p| &p.holds)));
    let mut out = vec![];
    while let Some(e) = todo.pop() {
        if matches!(&e.kind, Kind::Call(f, _) if w.asks_a_situation(*f)) {
            out.push(Message::refused(e.span, "this asks in which situation a machine is, and only a `question` that no row reads may", "a word that the machine says as it gets there, and its row"));
        }
        todo.extend(inside(e));
    }
    out
}

/// Where this is read, the first in the text.
fn read_at(w: &Wiring, f: Id) -> Option<Span> {
    let of_rows = w.rows.iter().flat_map(|r| &r.targets).flat_map(|t| t.mods.iter().map(Mod::term).chain(terms(&t.does)));
    let of_maps = (0..w.core.funs.len()).flat_map(|g| terms_of(&w.core, &w.reads, g));
    let of_asks = w.asks.iter().filter_map(|a| a.fails.as_ref()).flat_map(|f| &f.with);
    let of_tables = w.tables.iter().filter_map(|t| t.first.as_ref());
    let mut todo: Vec<&E> = of_rows.chain(of_maps).chain(of_asks).chain(of_tables).chain(w.promises.values().map(|p| &p.holds)).collect();
    let mut out: Option<Span> = None;
    while let Some(e) = todo.pop() {
        if matches!(&e.kind, Kind::Call(g, _) if *g == f) && out.is_none_or(|s| e.span.start < s.start) {
            out = Some(e.span);
        }
        todo.extend(inside(e));
    }
    out
}

fn unheard_events(w: &Wiring) -> Vec<Message> {
    let heard: BTreeSet<On> = w.rows.iter().map(|r| r.on).collect();
    let all = w.events.iter().enumerate().filter(|(i, _)| !heard.contains(&On::Event(*i)));
    all.map(|(i, e)| match w.answered(i) {
        Some(_) => Message::refused(e.span, format!("nothing hears the answer of `{}`", e.name), format!("a row for it: `{}(..) = x -> ..`", e.name)),
        None => Message::refused(e.span, format!("nothing hears the event `{}`", e.name), format!("a row for it; `{} ->` alone says that nobody wants it", e.name)),
    }).collect()
}

/// That a wiring has come to rest is not for a row to say.
fn rest_told_by_a_row(w: &Wiring) -> Vec<Message> {
    let named = all_done(w).zip(w.rows.iter().flat_map(|r| &r.targets)).filter_map(|((_, d), t)| if let Does::Name(e, ..) | Does::Later(e, ..) = d { Some((*e, t.span)) } else { None });
    let failing = w.asks.iter().filter_map(|a| Some((a.fails.as_ref()?.event, a.word.span)));
    named.chain(failing).filter(|(e, _)| w.comes_to_rest.contains_key(e)).map(|(e, span)| Message::refused(span, format!("`{}` is heard when that wiring has nothing more under way, and no row tells it", w.events[e].name), "an event of its own")).collect()
}

fn all_done(w: &Wiring) -> impl Iterator<Item = (&Row, &Does)> {
    w.rows.iter().flat_map(|r| r.targets.iter().map(move |t| (r, &t.does)))
}

fn unasked(w: &Wiring) -> Vec<Message> {
    let asked: BTreeSet<Id> = all_done(w).filter_map(|(_, d)| if let Does::Ask(a, _) = d { Some(*a) } else { None }).collect();
    let all = w.asks.iter().enumerate().filter(|(i, _)| !asked.contains(i));
    all.map(|(_, a)| Message::refused(a.word.span, format!("no row asks `{}`", a.word.name), format!("`-> out {}(..)`, or no line for it", a.word.name))).collect()
}

/// Every word that a machine says has a row; and what it only answers when asked has none.
fn unheard_words(w: &Wiring) -> Vec<Message> {
    let mut out = vec![];
    for (m, machine) in w.machines.iter().enumerate() {
        let (said, asked) = said_and_asked(&machine.role);
        let row = |a: &Id| w.rows.iter().find(|r| r.on == On::Says(m, *a));
        for a in said.iter().filter(|a| row(a).is_none()) {
            let name = w.name(On::Says(m, *a));
            out.push(Message::refused(machine.span, format!("nobody hears `{name}`"), format!("a row for it; `{name}(..) ->` alone says that nobody wants it")));
        }
        for (a, r) in asked.difference(&said).filter_map(|a| row(a).map(|r| (a, r))) {
            let what = format!("`{}` is an answer: it leaves the machine as it was, and is never said unasked", w.name(On::Says(m, *a)));
            out.push(Message::refused(r.span, what, "a step that changes what the machine remembers; or `m[k].name` where it is read"));
        }
    }
    out
}

/// The actions that a machine says by itself, and those that it answers with.
fn said_and_asked(role: &Machine) -> (BTreeSet<Id>, BTreeSet<Id>) {
    let table = steps::machine(role);
    let (mut said, mut asked) = (BTreeSet::new(), BTreeSet::new());
    for s in &table.steps {
        let word = s.word.as_ref().map(|w| w.0);
        match s.by {
            By::Said => said.extend(word),
            By::Asked => asked.extend(word),
            By::Heard => {}
        }
        said_after(&s.then, &mut said);
    }
    (said, asked)
}
fn said_after(t: &Then, out: &mut BTreeSet<Id>) {
    match t {
        Then::Say(_, w, t) => {
            out.extend(w.as_ref().map(|w| w.0));
            said_after(t, out);
        }
        Then::If(_, a, b) => [a, b].into_iter().for_each(|t| said_after(t, out)),
        Then::Go(..) | Then::End => {}
    }
}

/// Without that line every word would be one to hear, and the machine would keep in silence what it has to say.
fn mute(w: &Wiring) -> Vec<Message> {
    let process = |m: &crate::tree::Machine| m.role.core.procs[m.role.process].clone();
    let all = w.machines.iter().map(|m| (m.span, process(m))).filter(|(_, p)| p.says.is_none());
    all.map(|(span, p)| Message::refused(span, format!("nobody says which words `{}` says", p.name), format!("a line `{}: ..` with them in the `faces.txt` of its role; with none if it only hears", p.name))).collect()
}

fn with_no_beginning(w: &Wiring) -> Vec<Message> {
    let all = w.machines.iter().filter(|m| !m.made && m.role.start.is_none());
    all.map(|m| Message::refused(m.span, format!("nobody says how `{}` begins", m.name), "an `open` in the faces of its role, or `new` in a row")).collect()
}

/// A role knows only what it has heard: no map that it is given looks at tables or at other machines, or is one that the program asks.
fn given_what_reads(w: &Wiring) -> Vec<Message> {
    const QUESTION: (&str, &str) = ("is a `question` or calls one: only the program asks these", "a `fun`, and a `question` that says the same");
    let mut out = vec![];
    for m in &w.machines {
        for f in called_by(&m.role) {
            let why = match needs(&w.core, &w.reads, [f]) {
                Needs::Gathers if reached(&w.core, &w.reads, [f]).iter().any(|f| w.questions.contains(f)) => QUESTION,
                Needs::Nothing | Needs::Gathers => continue,
                Needs::Question => QUESTION,
                Needs::Kept => ("reads tables or machines", "a value that comes with a word to it"),
            };
            let f = &w.core.funs[f];
            out.push(Message::refused(f.span, format!("`{}` is given `{}`, which {}", m.name, f.name, why.0), why.1));
        }
    }
    out
}
/// The maps that are none of CORE and that a role calls, itself or through another.
pub fn to_roles(w: &Wiring) -> BTreeSet<Id> {
    let called = w.machines.iter().flat_map(|m| called_by(&m.role));
    reached(&w.core, &w.reads, called).into_iter().filter(|f| w.reads.contains_key(f)).collect()
}
/// By its processes, and by how its faces open it.
fn called_by(role: &Machine) -> BTreeSet<Id> {
    let mut out = BTreeSet::new();
    role.start.iter().flatten().for_each(|e| calls(e, &mut out));
    for p in role.core.procs.iter().map(|p| &p.body).chain(&role.core.init) {
        let mut todo = vec![p.clone()];
        while let Some(p) = todo.pop() {
            p.terms().into_iter().for_each(|e| calls(e, &mut out));
            todo.extend(p.parts().into_iter().cloned());
        }
    }
    out
}

/// A type for a sort that nothing has: one that is `Nat` or the like in its role, one that a role makes itself, a name written wrong.
fn typed_for_nothing(w: &Wiring, sorts_alone: &[Range<usize>]) -> Vec<Message> {
    let fields = w.core.sorts.iter().flat_map(|s| s.cons.iter().flatten()).flat_map(|c| c.fields.iter().map(|f| &f.1));
    let words = w.events.iter().chain(&w.outputs).chain(w.asks.iter().map(|a| &a.word)).flat_map(|w| &w.sorts);
    let kept = w.tables.iter().flat_map(|t| t.keys.iter().chain([&t.value])).chain(w.machines.iter().flat_map(|m| m.keys.iter().chain(m.role.core.acts.iter().flat_map(|a| &a.sorts))));
    let maps = w.core.funs.iter().flat_map(|f| f.params.iter().chain([&f.result])).chain(w.core.vars.iter().map(|v| &v.1));
    let had: BTreeSet<Id> = fields.chain(words).chain(kept).chain(maps).chain(w.types.values().flat_map(|t| t.sorts.values())).flat_map(names_in).collect();
    let all = w.types.iter().filter(|(i, t)| !had.contains(i) && !sorts_alone.iter().any(|r| r.contains(&t.span.start)));
    all.map(|(i, t)| Message::refused(t.span, format!("nothing here is a `{}`", w.core.sorts[*i].name), "no line, where it is `Nat` or the like in its role; `folder.N = T: c(x) = ..`, where its role makes it")).collect()
}

/// A question that comes back to itself has no answer.
fn circles(w: &Wiring) -> Vec<Message> {
    let reaches_itself = |f: Id| terms_of(&w.core, &w.reads, f).iter().any(|e| reached(&w.core, &w.reads, called_in(e)).contains(&f));
    let says = w.reads.iter().filter(|(f, r)| matches!(r, Read::Says { .. }) && reaches_itself(**f));
    says.map(|(f, _)| {
        let does = match needs(&w.core, &w.reads, [*f]) {
            Needs::Kept => "reads tables or machines",
            Needs::Gathers => "gathers with `for`",
            Needs::Question | Needs::Nothing => "is a `question` or calls one",
        };
        Message::refused(w.core.funs[*f].span, format!("`{}` {does}, and asks itself", w.core.funs[*f].name), "a `fun` that is given the values")
    }).collect()
}

/// What a map needs of the wiring to be worked out, itself or through another. From the least to the most: one that reads a table
/// is said to read it, whatever else it does.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub enum Needs {
    Nothing,
    Question,
    Gathers,
    Kept,
}
pub fn needs(core: &Core, reads: &Reads, from: impl IntoIterator<Item = Id>) -> Needs {
    let one = |r: &Read| match r {
        Read::Row(_) | Read::Remembers(..) | Read::Is(..) | Read::In { .. } | Read::Has(_) | Read::Keys(_) => Needs::Kept,
        Read::Each { .. } => Needs::Gathers,
        // What it reads is behind it.
        Read::Says { .. } => Needs::Question,
    };
    reached(core, reads, from).iter().filter_map(|f| reads.get(f)).map(one).max().unwrap_or(Needs::Nothing)
}
/// These maps, and all that they call.
pub fn reached(core: &Core, reads: &Reads, from: impl IntoIterator<Item = Id>) -> BTreeSet<Id> {
    let mut todo: Vec<Id> = from.into_iter().collect();
    let mut met = BTreeSet::new();
    while let Some(f) = todo.pop() {
        if met.insert(f) {
            todo.extend(terms_of(core, reads, f).into_iter().flat_map(called_in));
        }
    }
    met
}
pub fn called_in(e: &E) -> BTreeSet<Id> {
    let mut called = BTreeSet::new();
    calls(e, &mut called);
    called
}
pub fn terms_of<'w>(core: &'w Core, reads: &'w Reads, f: Id) -> Vec<&'w E> {
    match reads.get(&f) {
        Some(Read::Says { what, .. }) => vec![what],
        Some(Read::Each { mods, what, .. }) => mods.iter().map(Mod::term).chain([what]).collect(),
        Some(_) => vec![],
        None => core.funs[f].cases.iter().flatten().flat_map(|c| c.when.iter().chain([&c.result])).collect(),
    }
}

/// Rows of tables that are read, of a sort with no plain first value, and machines that a row makes, where no condition there says
/// that the row, or the machine, exists.
struct Rows<'w> {
    w: &'w Wiring,
    out: Vec<Message>,
}

impl Rows<'_> {
    fn all(mut self) -> Vec<Message> {
        for r in &self.w.rows {
            // What a target puts in a table is there for those after it.
            let mut put = self.who_says(r);
            for t in &r.targets {
                let known = self.mods(&t.mods, &put);
                terms(&t.does).into_iter().for_each(|e| self.look(e, &known));
                if let (Does::Put { table, keys, thin: false, .. }, true) = (&t.does, t.mods.is_empty()) {
                    put.push(self.row(Holder::Table(*table), keys));
                }
                if let (Does::New(m, keys, _), true) = (&t.does, t.mods.is_empty()) {
                    put.push(self.row(Holder::Machine(*m), keys));
                }
            }
        }
        for r in self.w.reads.values() {
            match r {
                Read::Says { what, .. } => self.look(what, &[]),
                Read::Each { mods, what, .. } => {
                    let known = self.mods(mods, &[]);
                    self.look(what, &known);
                }
                _ => {}
            }
        }
        self.out
    }
    /// The rows that are there once all these hold.
    fn mods(&mut self, mods: &[Mod], known: &[String]) -> Vec<String> {
        mods.iter().fold(known.to_vec(), |known, m| {
            self.look(m.term(), &known);
            let more = if let Mod::When(e) = m { self.there(e) } else { vec![] };
            [known, more].concat()
        })
    }

    fn look(&mut self, e: &E, known: &[String]) {
        if let Kind::If(c, a, b) = &e.kind {
            self.look(c, known);
            self.look(a, &[known, &self.there(c)].concat());
            // `if !(k in t) .. else ..`
            let not = if let Kind::Op(Op::Not, v) = &uncast(c).kind { self.there(&v[0]) } else { vec![] };
            return self.look(b, &[known, &not].concat());
        }
        if let Kind::Call(f, keys) = &e.kind {
            match self.w.reads.get(f) {
                Some(Read::Row(t)) if !matches!(e.sort, Sort::Bool | Sort::Set(..)) => self.read(*t, keys, e.span, known),
                Some(Read::Remembers(m, _) | Read::Is(m, _) | Read::In { machine: m, .. }) => self.read_of(*m, keys, e.span, known),
                _ => {}
            }
        }
        inside(e).into_iter().for_each(|x| self.look(x, known));
    }
    fn read(&mut self, t: Id, keys: &[E], span: Span, known: &[String]) {
        if self.w.tables[t].first.is_none() && !known.contains(&self.row(Holder::Table(t), keys)) {
            let name = &self.w.tables[t].name;
            self.out.push(Message::refused(span, format!("`{name}` may have no row here, and then the run stops"), format!("`when k in {name}`, or a first value, in its line")));
        }
    }

    fn read_of(&mut self, m: Id, keys: &[E], span: Span, known: &[String]) {
        if self.w.machines[m].made && !known.contains(&self.row(Holder::Machine(m), keys)) {
            let name = &self.w.machines[m].name;
            self.out.push(Message::refused(span, format!("there may be no `{name}` with this key here, and then the run stops"), format!("`when k in {name}`")));
        }
    }
    /// The machine whose word this row hears, where the row has names for its keys.
    fn who_says(&self, r: &Row) -> Vec<String> {
        let On::Says(m, _) = r.on else { return vec![] };
        let name = |p: &Pattern| if let Pattern::Var(i) = p { Some(self.w.core.vars[*i].0.clone()) } else { None };
        let keys: Option<Vec<String>> = r.with[..self.w.machines[m].keys.len()].iter().map(name).collect();
        keys.map(|k| told(Holder::Machine(m), &k)).into_iter().collect()
    }

    /// The rows that are there if this holds.
    fn there(&self, e: &E) -> Vec<String> {
        let one = |c: &E| match &c.kind {
            Kind::Call(f, keys) => match self.w.reads.get(f) {
                Some(Read::Has(h)) => Some(self.row(*h, keys)),
                _ => None,
            },
            _ => None,
        };
        conjuncts(e).iter().filter_map(one).collect()
    }
    /// A row by its table and its keys as text; or a machine.
    fn row(&self, h: Holder, keys: &[E]) -> String {
        told(h, &keys.iter().map(|k| self.w.core.expr(k)).collect::<Vec<_>>())
    }
}

fn told(h: Holder, keys: &[String]) -> String {
    format!("{h:?}[{}]", keys.join(", "))
}

pub fn terms(d: &Does) -> Vec<&E> {
    match d {
        Does::Out(_, v) | Does::Ask(_, v) | Does::Name(_, v, _) | Does::Later(_, v, _) | Does::Drop(_, v) | Does::End(_, v) => v.iter().collect(),
        Does::Tell(_, k, _, v) | Does::New(_, k, v) => k.iter().chain(v).collect(),
        Does::Put { keys, value, .. } => keys.iter().chain([value]).collect(),
    }
}
