//! LOW printed as Rust: the whole module of one machine, or of a wiring with its machines.
mod after;
mod apart;
mod body;
mod boxed;
mod component;
mod form;
mod held;
mod json;
mod key;
mod manifest;
mod map;
mod name;
mod outside;
mod owned;
mod read;
mod role;
#[path = "program/mod.rs"]
mod native;
pub use native::{program, Asks, OPTIMISATIONS};
pub use manifest::{Facts, Flags};
mod row;
mod settled;
mod sign;
mod sort;
mod term;
mod types;
mod wiring;
mod wit;

use core_lang::flow::Flow;
use core_lang::tree::*;
use name::different;
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::rc::Rc;
use steps::Table;
use text::source::{Message, Source, Span};
pub use self::wiring::{functions, joined, with_words};
use ::wiring::tree::Wiring;

/// How a map or a sort that is given from outside is filled in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Given {
    /// By a module `given` beside this one.
    Module,
    /// Made up: the module is a program that can be asked line by line, for a trial.
    Invented,
}

const HEAD: &str = "//! Made by `compiler rust` from the model: do not write here.
#![forbid(unsafe_code)]
#![allow(bindings_with_variant_name, non_camel_case_types, non_snake_case, dead_code, unused_parens, unused_mut, unused_variables, irrefutable_let_patterns, clippy::all)]

";

/// The machine as a Rust module, and what in it cannot be said in Rust.
pub fn module(t: &Table, source: &Source, given: Given) -> (String, Vec<Message>) {
    let m = Module::new(t, given, &Found::new(source, vec![]), BTreeSet::new());
    let main = m.main(&format!("serve::<{}>()", m.me));
    let (role, counted) = m.role();
    let text = [counted.told(), m.types(), m.maps(), m.words_and_state(), role, m.values(), m.own_values(), m.faults(), main].concat();
    (headed(text, given), m.found.messages(None))
}

/// What a module begins with: what it is given stands beside it, in a module `given`.
fn headed(text: String, given: Given) -> String {
    let given = if given == Given::Module && text.contains("given::") { "use super::given;\n\n" } else { "" };
    [HEAD, given, &text].concat()
}

/// What is found while terms are printed.
struct Found<'c> {
    source: &'c Source,
    /// The places in the model that a fault can name.
    at: RefCell<Vec<Span>>,
    /// The number of each, by where it begins.
    numbers: RefCell<BTreeMap<usize, usize>>,
    messages: RefCell<Vec<Message>>,
    /// The sorts of the maps that are a rule for keys without end, each with its place; and the terms asked for
    /// their rows, each with its sort.
    rules: RefCell<Vec<(String, Span)>>,
    asked: RefCell<Vec<(String, E)>>,
    /// The maps that read what the world keeps and give back a reference to it. Told before any term of the world is printed.
    lent: RefCell<BTreeSet<Id>>,
    /// Of these, those that read a set or a list: the table that it is a row of, and whether it is empty where there is no row.
    grows: RefCell<BTreeMap<Id, (Id, bool)>>,
}

impl<'c> Found<'c> {
    fn new(source: &'c Source, messages: Vec<Message>) -> Rc<Found<'c>> {
        Rc::new(Found { source, at: RefCell::default(), numbers: RefCell::default(), messages: RefCell::new(messages), rules: RefCell::default(), asked: RefCell::default(), lent: RefCell::default(), grows: RefCell::default() })
    }

    /// All messages, when all is printed. A rule has no rows: where a search goes through the rows of such a map it would stop.
    /// With the program, only a rule that can arrive there; without, any of the same sort.
    fn messages(&self, core: Option<&Core>) -> Vec<Message> {
        let (rules, asked) = (self.rules.borrow(), self.asked.borrow());
        let sorts: BTreeSet<&String> = rules.iter().map(|r| &r.0).collect();
        let flow = core.filter(|_| !rules.is_empty()).map(Flow::of);
        let asked: Vec<_> = asked.iter().filter(|a| sorts.contains(&a.0)).map(|(s, e)| (s, flow.as_ref().and_then(|f| f.functions(e)))).collect();
        let is_asked = |(s, at): &(String, Span)| asked.iter().any(|a| a.0 == s && a.1.as_ref().is_none_or(|v| v.contains(&(at.start, at.end))));
        let what = "a search goes through the rows of a map of this sort, and this one is a rule: its keys are not told one by one";
        let write = "only `k == ..`, `k in ..` and `m(k)` of the key `k`, with a set or a list that holds all that are meant";
        let rule = |(_, at): &(String, Span)| Message::refused(*at, what, write);
        let rules: Vec<Message> = rules.iter().filter(|r| is_asked(r)).map(rule).collect();
        // A process that several places call is gone through from each: what it lacks is said once.
        let mut told = BTreeSet::new();
        [self.messages.take(), rules].concat().into_iter().filter(|m| told.insert((m.span.start, m.what.clone()))).collect()
    }
}

struct Module<'c> {
    t: &'c Table<'c>,
    core: &'c Core,
    given: Given,
    /// The names in the module: of the machine, and of each sort, map and action.
    me: String,
    sorts: Vec<String>,
    funs: Vec<String>,
    acts: Vec<String>,
    /// The sorts that are types of the program: their names stand for these, and they have no values of their own.
    typed: BTreeSet<Id>,
    /// The wiring that this is, or that this machine is of: it knows the maps that the program gives. In a role alone these are all
    /// that have no equation.
    of: Option<&'c Wiring>,
    /// In a wiring: what its rows and the terms in them speak of.
    joined: Option<Joined>,
    /// By place: its variables that are only another name, each with the one that it stands for.
    held: Vec<BTreeMap<Id, Id>>,
    /// The fields of sorts that are a `Box`; told when first asked.
    boxed: OnceCell<BTreeSet<boxed::Place>>,
    found: Rc<Found<'c>>,
}

impl<'c> Module<'c> {
    /// `types`: names that its sorts must not have.
    fn new(t: &'c Table<'c>, given: Given, found: &Rc<Found<'c>>, mut types: BTreeSet<String>) -> Module<'c> {
        let core = t.core;
        let sorts = different(core.sorts.iter().map(|s| &s.name), &mut types);
        // The machine is a type beside the sorts, so it has none of their names.
        let me = different(core.procs.get(t.proc).map(|p| &p.name).into_iter(), &mut types).pop().unwrap_or_default();
        let funs = different(core.funs.iter().map(|f| &f.name), &mut BTreeSet::new());
        let acts = different(core.acts.iter().map(|a| &a.name), &mut BTreeSet::new());
        Module { t, core, given, me, sorts, funs, acts, typed: BTreeSet::new(), of: None, joined: None, held: held::held(t), boxed: OnceCell::new(), found: found.clone() }
    }

    /// The number of a place in the model.
    fn at(&self, s: Span) -> usize {
        let mut v = self.found.at.borrow_mut();
        *self.found.numbers.borrow_mut().entry(s.start).or_insert_with(|| {
            v.push(s);
            v.len()
        })
    }

    /// Whether the program gives this map, which has no equation.
    fn is_given(&self, f: Id) -> bool {
        self.of.is_none_or(|w| w.prims.contains(&f))
    }
    /// Whether the program's function gets this value itself. A trial has a function that is made up, and lends.
    fn owns(&self, f: Id, place: usize) -> bool {
        self.given == Given::Module && self.of.is_some_and(|w| w.owned.contains(&(f, place)))
    }
    fn has_owned(&self) -> bool {
        self.given == Given::Module && self.of.is_some_and(|w| !w.owned.is_empty())
    }
    /// Whether it has no equation and is printed here all the same: a text, a value seen in another sort, or one that gathers and that a role is given, or one between a word and its bytes.
    fn is_made_here(&self, f: Id) -> bool {
        self.of.is_some_and(|w| w.texts.contains_key(&f) || w.seen.contains_key(&f) || w.to_roles.contains(&f)) || self.is_between(f)
    }
    /// Whether it makes the bytes of a word for another program, or a word of the bytes.
    fn is_between(&self, f: Id) -> bool {
        self.of.is_some_and(|w| w.between().any(|(_, k)| k.reads == f || k.writes == Some(f)))
    }

    fn refuse(&self, span: Span, what: &str) -> String {
        self.refused(span, what, "tell it to who keeps the compiler")
    }
    fn refused(&self, span: Span, what: &str, write: &str) -> String {
        self.found.messages.borrow_mut().push(Message::refused(span, what, write));
        "todo!()".into()
    }

    /// The names that the variables of a place have as fields of the state.
    fn fields(&self, place: usize) -> Vec<String> {
        different(self.t.places[place].vars.iter().map(|i| &self.core.vars[*i].0), &mut BTreeSet::new())
    }
    /// A place, for `at_home`, which writes what follows.
    fn state(&self, place: usize, fields: &[String]) -> String {
        if self.t.places.len() == 1 { self.me.clone() } else { self.place(place, fields) }
    }

    /// The places named by faults: known only when all the rest is printed.
    fn faults(&self) -> String {
        self.locations(false)
    }

    fn locations(&self, relative_paths: bool) -> String {
        // A sort of the model may have the name of this one, in a whole program.
        let text = if self.sorts.iter().any(|s| s == "str") { "::core::primitive::str" } else { "str" };
        let mut o = format!("\n/// The places in the model that a fault names.\npub const AT: &[(&{text}, u32, u32)] = &[(\"\", 0, 0)");
        for s in self.found.at.borrow().iter() {
            let (line, column) = self.found.source.place(s.start);
            let file = self.found.source.file(s.start).1;
            let _ = write!(o, ", ({:?}, {line}, {column})", if relative_paths { file } else { file.rsplit('/').next().unwrap_or(file) });
        }
        o + "];\n"
    }

    /// `serve`: the function of `rt` that answers for this module.
    fn main(&self, serve: &str) -> String {
        if self.given == Given::Module {
            return String::new();
        }
        format!(
            "
fn main() {{
    // Maps of the model call themselves as deep as a list is long.
    let run = std::thread::Builder::new().stack_size(1 << 30).spawn(|| rt::serve::{serve}).and_then(|t| t.join().map_err(|_| std::io::ErrorKind::Other.into()));
    if run.is_err() {{
        std::process::exit(1);
    }}
}}
"
        )
    }
}

/// The names of a wiring in its module.
struct Joined {
    tables: Vec<String>,
    machines: Vec<MachineIn>,
    /// The events, and after them one for each machine, for its words.
    events: Vec<String>,
    /// Those that only rows say.
    inside: Option<Inside>,
    outs: Vec<String>,
    /// What is asked: its type, and the function that does it.
    asks: Vec<String>,
    asked_with: Vec<Vec<String>>,
    /// The asks that are one, by one line of a wiring that is taken in several times.
    one_line: Vec<OneLine>,
    /// Which of these are lent, and the sorts that the wiring has only a name for.
    lent: Vec<Vec<bool>>,
    opaque: BTreeSet<Id>,
    /// The maps that read tables or machines: methods of the world.
    reads: BTreeSet<Id>,
}

/// The events that the code around can neither tell nor make: one variant of `Event` has them all, behind a field that only this module sees.
struct Inside {
    events: BTreeSet<Id>,
    /// The names of that variant, of its type, and of the events in it.
    variant: String,
    ty: String,
    own: String,
}

impl Joined {
    /// An event as Rust writes it, to be made or to be met, with `with` for what it has.
    fn event(&self, event: Id, with: &str) -> String {
        let name = &self.events[event];
        match self.inside.as_ref().filter(|i| i.events.contains(&event)) {
            Some(i) => format!("Event::{}({}({}::{name}{with}))", i.variant, i.ty, i.own),
            None => format!("Event::{name}{with}"),
        }
    }
}

/// One type and one function for the asks of one line, whoever asks.
struct OneLine {
    /// Of who asks: a type with a name for each of them, and the keys that it has there.
    by: String,
    /// The number of each ask, its name in that type, and how many of its values are keys.
    asks: Vec<(usize, String, usize)>,
}

/// A machine as the wiring sees it.
struct MachineIn {
    /// Of its field in the world, and of its module.
    name: String,
    module: String,
    words: Vec<String>,
    /// The type of what it remembers, and which values of the process that has, by which name.
    home: String,
    keeps: Vec<(String, usize)>,
}

fn pad(n: usize) -> String {
    "    ".repeat(n)
}

/// `(a, b)` after a name; nothing where there is nothing to say.
fn list_of(v: &[String]) -> String {
    if v.is_empty() { String::new() } else { format!("({})", v.join(", ")) }
}
