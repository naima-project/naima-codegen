//! A wiring with its names known and its terms in CORE: what the interpreter follows and what is printed as Rust.
//!
//! What a term reads of a table or of a machine is written as a call of a map with no equations; `reads` says what each of
//! them is. So a term of a wiring is a term of CORE like any other.
use core_lang::tree::{self as core, Core, Id, Pattern, Sort, E};
use core_lang::walk::calls;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use syntax::wiring::tree::{Line, LineKind, Param, Ty, TyKind, Word as Declared};
use text::source::Span;

#[derive(Default)]
pub struct Wiring {
    /// The sorts, the maps and the variables of all: of every role and of the wiring itself.
    pub core: Core,
    pub machines: Vec<Machine>,
    pub tables: Vec<Table>,
    /// What the `rust` lines say.
    pub types: BTreeMap<Id, Type>,
    /// What comes in, or is named by a row; and, as the last, the answer of each ask, in their order.
    pub events: Vec<Word>,
    /// What goes out.
    pub outputs: Vec<Word>,
    pub asks: Vec<Ask>,
    /// For an event that comes from outside, or the answer of an ask: when it is told.
    pub promises: BTreeMap<Id, Promise>,
    pub rows: Vec<Row>,
    pub reads: BTreeMap<Id, Read>,
    pub questions: Vec<Id>,
    /// The maps that a line `prim` declares: all that is asked of the program.
    pub prims: BTreeSet<Id>,
    /// Of these, the lists that are given away and not lent, by their places: `own`.
    pub owned: BTreeSet<(Id, usize)>,
    /// The maps that are a text or bytes: `fun f: N = ".."`, `fun f: N = x"00 ff"`.
    pub texts: BTreeMap<Id, Written>,
    /// The maps that give a value of one sort for one of another: the compiler knows how.
    pub seen: BTreeMap<Id, Seen>,
    /// Of `reads`, those that a role is given: they gather, and read no table and no machine.
    pub to_roles: BTreeSet<Id>,
    /// The events that say that a wiring inside has come to rest, where a row hears it, with its name here: `log.disk`. Their values are its keys.
    pub comes_to_rest: BTreeMap<Id, String>,
    /// The wirings that another program runs.
    pub far: Vec<Far>,
    /// The wirings here whose words another program hears and says. `tells` is heard with the bytes of a word of it, `said` told with those of a word for it.
    pub through: Vec<Far>,
    /// What each name of a sort means in its lines.
    pub sorts: BTreeMap<String, Sort>,
    /// The maps that nothing here calls: they are not printed.
    pub left_out: BTreeSet<Id>,
}

/// A value seen in another sort.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seen {
    /// `text(x)`
    Text,
    /// `form_name(x)`: the name of its constructor, as the model writes it.
    Form,
    /// `x as Nat`, of a number of the program.
    Nat,
    /// `n as List(N)`: the number, or nothing where the program's type has no room for it.
    IfItFits,
    /// `x as S`, of two sorts for which the program has one type.
    Same,
    /// `k as Raw`, of a sort `[u8; N]`: all its bytes, in this type.
    AllBytes(Bytes),
    /// `r as List(K)`: the bytes, or nothing where they are not as many as this.
    IfSoLong(usize),
}

/// What stands between the quotes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Written {
    Text(String),
    Bytes(Bytes, Vec<u8>),
}
impl Written {
    /// For a trial: two that are the same have one name, and so one value.
    pub fn name(&self) -> String {
        match self {
            Written::Text(t) => t.clone(),
            Written::Bytes(_, b) => format!("x{}", b.iter().map(|b| format!("{b:02x}")).collect::<String>()),
        }
    }
}

/// The types of the program that are bytes and nothing else, as a `rust` line writes them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bytes {
    Many,
    /// `std::sync::Arc<Vec<u8>>`
    Shared,
    /// `[u8; 32]`
    Just(usize),
}
impl Bytes {
    pub fn of(ty: &str) -> Option<Bytes> {
        match ty {
            "Vec<u8>" => Some(Bytes::Many),
            "std::sync::Arc<Vec<u8>>" => Some(Bytes::Shared),
            _ => ty.strip_prefix("[u8; ")?.strip_suffix(']')?.parse().ok().map(Bytes::Just),
        }
    }
}

/// A wiring that another program runs, and its three events here. Where the two are run as one, these never come.
pub struct Far {
    pub name: String,
    pub span: Span,
    /// The first values of each of its words here.
    pub keys: usize,
    pub text: Range<usize>,
    pub folder: std::path::PathBuf,
    /// Of what is `far`: the words that its own rows say, and those that they hear, by their names here.
    pub says: BTreeSet<String>,
    pub hears: BTreeSet<String>,
    /// Of what goes `through`: the words for it that the other program says, and those of it that the other hears.
    pub crosses: (Vec<Id>, Vec<Id>),
    pub tells: Id,
    pub said: Id,
    /// Once it is apart, a row for this is one for `said`.
    pub unread: Id,
    /// Once it is apart.
    pub words: Option<Words>,
}

/// What crosses. The sorts have a constructor for each word, in the order of its lines.
pub struct Words {
    /// The events that these words were, while it stood here.
    pub to: Vec<Id>,
    pub from: Vec<Id>,
    /// The words for it, where there are some; and those of it, with one more for the bytes that are none.
    pub told: Option<Id>,
    pub said: Id,
    /// The maps from `told` to the bytes, and from the bytes to `said`.
    pub writes: Option<Id>,
    pub reads: Id,
    /// Another where any name, order or sort of a word that crosses is another.
    pub number: u64,
}

/// The type of the program that stands for a sort.
pub struct Type {
    pub span: Span,
    /// Its line, for whoever has to judge it.
    pub line: String,
    pub name: Ty,
    /// The sorts of the model that are in it.
    pub sorts: BTreeMap<String, Sort>,
    pub how: How,
}
impl Wiring {
    /// Whether it is one of the three events that bring bytes, or are brought by them. No run made up has them.
    pub fn is_of_bytes(&self, e: Id) -> bool {
        self.far.iter().chain(&self.through).any(|f| [f.tells, f.said, f.unread].contains(&e))
    }
    /// The words between this program and each other, once they are apart.
    pub fn between(&self) -> impl Iterator<Item = (&Far, &Words)> {
        self.far.iter().chain(&self.through).filter_map(|f| Some((f, f.words.as_ref()?)))
    }
}
impl Type {
    /// The type as Rust writes it, with `of` for the sorts in it.
    pub fn text(&self, of: &dyn Fn(&Sort) -> String) -> String {
        let mut one = |t: &Ty| if let TyKind::Sort(n) = &t.kind { self.sorts.get(n).map(|s| TyKind::Sort(of(s))) } else { None };
        crate::names::within(&self.name, &mut one).to_string()
    }
}

pub enum How {
    /// The wiring gives it on, and may see whether two are the same.
    Plain,
    /// The wiring has only a name for it.
    Opaque,
    /// The sort has values here too, and each is written in the type in one way, by which it is read back.
    Written(Vec<Form>),
}

impl How {
    /// Whether each value is written in the same way, whatever the order of the forms.
    pub fn same(&self, other: &How) -> bool {
        match (self, other) {
            (How::Plain, How::Plain) | (How::Opaque, How::Opaque) => true,
            (How::Written(a), How::Written(b)) => a.len() == b.len() && a.iter().all(|f| b.contains(f)),
            _ => false,
        }
    }
}

/// How the values of one constructor are written.
#[derive(PartialEq)]
pub struct Form {
    pub con: usize,
    pub shape: Shape,
}

#[derive(PartialEq)]
pub enum Shape {
    /// What this constructor has in this place.
    Field(usize),
    /// The list or the set in this place, each of its elements in this shape: there it is `Field(0)`.
    Each(usize, Box<Shape>),
    /// A number or a truth value, always the same.
    Is(String),
    /// A constructor of the program, as Rust writes it, with the names of its fields where they have some.
    Con(String, Vec<(Option<String>, Shape)>),
    Tuple(Vec<Shape>),
}

pub struct Machine {
    pub name: String,
    pub span: Span,
    /// None: there is one, always. Else one for each value of these.
    pub keys: Vec<Sort>,
    /// There only from `new` to `none`. Else there is one for every key at any time, and it begins as it is opened.
    pub made: bool,
    /// It says all it owes before it hears more: so its own wiring says.
    pub prompt: bool,
    /// Its own actions and processes, with the sorts, the maps and the variables of the whole.
    pub role: core::Machine,
}

pub struct Table {
    pub name: String,
    pub span: Span,
    pub keys: Vec<Sort>,
    pub value: Sort,
    /// What a row is that nobody has put; without it only a truth value and a set have a plain one.
    pub first: Option<E>,
}

pub struct Word {
    pub name: String,
    pub span: Span,
    /// The names that its line gives to its values.
    pub names: Vec<String>,
    pub sorts: Vec<Sort>,
}

/// What the outside is asked. Each one has one end: its answer, a failure, or a stop of the program.
pub struct Ask {
    pub word: Word,
    /// The names of what it is asked with.
    pub names: Vec<String>,
    /// Which of these are lent for this act: `mut`.
    pub lent: Vec<bool>,
    /// Its line, for whoever writes what does it.
    pub line: String,
    /// The event that brings what was asked, and then the answer.
    pub answer: Id,
    pub fails: Option<Fails>,
    /// Where the line is of a wiring inside this one.
    pub home: Option<Home>,
}

/// The one line behind the asks of a wiring that is taken in several times: they differ in who asks, and nothing else.
#[derive(Clone, PartialEq, Eq)]
pub struct Home {
    pub folder: std::path::PathBuf,
    /// The name in that line.
    pub name: String,
    /// The name of the wiring here, `log.disk`; and how many of the values are its keys, which stand first.
    pub part: String,
    pub keys: usize,
}

/// The text of a wiring, once for each time that it is taken in.
pub struct Taken {
    pub path: std::path::PathBuf,
    /// `log.`: where it is; nothing for the outermost.
    pub part: String,
    /// Where it begins in the text of all.
    pub from: usize,
    /// How many lines it has, with those that are empty.
    pub lines: usize,
    /// Each `prim`: its name, and the sorts that it is given and gives.
    pub prims: Vec<(String, String)>,
    pub funs: Vec<String>,
}
impl Taken {
    pub fn of(path: &std::path::Path, part: &str, from: usize, text: &str, lines: &[Line]) -> std::io::Result<Taken> {
        // One sort is `words.Raw` in a wiring and `job.Raw` in the next: the name alone is compared.
        let sort = |t: &Option<Ty>| {
            let mut alone = |t: &Ty| match &t.kind {
                TyKind::Path(v) if v.len() > 1 && v.iter().all(|s| s.by != "::") => Some(TyKind::Path(vec![syntax::wiring::tree::Step { by: "", ..v[v.len() - 1].clone() }])),
                _ => None,
            };
            t.as_ref().map_or(String::new(), |t| crate::names::within(t, &mut alone).to_string())
        };
        let given = |p: &Param| if p.own { format!("own {}", sort(&p.ty)) } else { sort(&p.ty) };
        let (mut prims, mut funs) = (vec![], vec![]);
        for l in lines {
            match &l.kind {
                LineKind::Declare(Declared::Prim, n, p, ty, _) => prims.push((n.text.clone(), format!("({}): {}", p.all.iter().map(given).collect::<Vec<_>>().join(", "), sort(ty)))),
                LineKind::Declare(Declared::Fun, n, ..) => funs.push(n.text.clone()),
                _ => {}
            }
        }
        Ok(Taken { path: path.canonicalize()?, part: part.into(), from, lines: text.lines().count(), prims, funs })
    }
}

/// What the outside promises of the values that it brings. The run stops where it is not so.
pub struct Promise {
    pub span: Span,
    /// Its line, for whoever has to judge it.
    pub line: String,
    pub given: Vec<Id>,
    pub holds: E,
}

/// What is told when an ask fails: this event with these values of what was asked.
pub struct Fails {
    pub given: Vec<Id>,
    pub event: Id,
    pub with: Vec<E>,
}

/// What a row is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum On {
    Event(Id),
    /// This machine says this action.
    Says(Id, Id),
}

/// When this happens, with values that these patterns fit, do this. Several rows may be about one thing: all are run.
pub struct Row {
    pub span: Span,
    pub on: On,
    /// The keys of the machine first, and then what the word brings.
    pub with: Vec<Pattern>,
    pub targets: Vec<Target>,
}

pub struct Target {
    pub span: Span,
    pub mods: Vec<Mod>,
    pub does: Does,
}

#[derive(Clone)]
pub enum Mod {
    /// Each element of a set or a list, in order. One that the pattern does not fit is passed over.
    For(Pattern, E),
    When(E),
}

impl Mod {
    pub fn term(&self) -> &E {
        let (Mod::For(_, e) | Mod::When(e)) = self;
        e
    }
}

#[derive(Clone, Debug)]
pub enum Does {
    Out(Id, Vec<E>),
    /// Done at once by the outside; its answer is heard when all rests.
    Ask(Id, Vec<E>),
    Name(Id, Vec<E>, Teller),
    /// Named once all is at rest.
    Later(Id, Vec<E>, Teller),
    /// To the machine with these keys, this action with these values.
    Tell(Id, Vec<E>, Id, Vec<E>),
    /// This row of a table. `thin`: if the value is empty the row goes.
    Put { table: Id, keys: Vec<E>, value: E, thin: bool },
    Drop(Id, Vec<E>),
    /// A machine begins, with these values of its process.
    New(Id, Vec<E>, Vec<E>),
    End(Id, Vec<E>),
}

/// Whose row names an event. One around the wiring that has it is outside for that wiring, and is bound by what the event promises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Teller {
    Itself,
    /// So many wirings out.
    Around(usize),
}
impl Teller {
    pub fn is_around(self) -> bool {
        self != Teller::Itself
    }
}

/// What is looked into: a table, or the machines of one name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Holder {
    Table(Id),
    Machine(Id),
}

pub enum Read {
    /// The row of a table at these keys.
    Row(Id),
    /// What a machine remembers under this name: the place among the values of its process.
    Remembers(Id, usize),
    /// Whether a machine is in this situation, a process of its role.
    Is(Id, Id),
    /// What it has under the name of this parameter, where it is in one of these.
    In { machine: Id, one_of: Vec<Id>, param: Id },
    Has(Holder),
    /// The keys, where they are of one value.
    Keys(Holder),
    /// A set, or a list: this term for each choice of the names.
    Each { given: Vec<Id>, mods: Vec<Mod>, what: E, list: bool },
    /// A `question`; or a `fun` that calls one of these.
    Says { given: Vec<Id>, what: E },
}

impl Wiring {
    /// For a trial: a sort that nobody defines has values made up.
    pub fn make_up_sorts(&mut self) {
        self.core.make_up_sorts();
        self.machines.iter_mut().for_each(|m| m.role.core.make_up_sorts());
    }
    pub fn is_opaque(&self, s: &Sort) -> bool {
        matches!(s, Sort::Name(i) if self.types.get(i).is_some_and(|t| matches!(t.how, How::Opaque)))
    }
    pub fn acts(&self, machine: Id) -> &[core::Act] {
        &self.machines[machine].role.core.acts
    }
    /// The sorts of all the values that a row of this gets.
    pub fn sorts(&self, on: On) -> Vec<Sort> {
        match on {
            On::Event(e) => self.events[e].sorts.clone(),
            On::Says(m, a) => [&self.machines[m].keys[..], &self.acts(m)[a].sorts].concat(),
        }
    }
    /// Whether this looks at every row of a table, or at every machine of a name.
    pub fn goes_through_a_table(&self, e: &E) -> bool {
        let mut called = BTreeSet::new();
        calls(e, &mut called);
        called.iter().filter_map(|f| self.reads.get(f)).any(|r| match r {
            Read::Keys(_) | Read::Each { .. } => true,
            Read::Says { what, .. } => self.goes_through_a_table(what),
            _ => false,
        })
    }
    /// For an event, or a machine, by its name: the wirings that it is something of and whose coming to rest is heard, the innermost first,
    /// each by the event that says so. The first values of what has this name are the keys of all of them. That one has come to rest is
    /// nothing of its own any more, but of what is around it.
    pub fn to_rest(&self, name: &str) -> Vec<Id> {
        let of = self.comes_to_rest.iter().find(|(e, _)| self.events[**e].name == name).map_or(name, |(_, part)| part);
        let is_in = |part: &String| of.strip_prefix(&**part).is_some_and(|rest| rest.starts_with('.'));
        let mut all: Vec<Id> = self.comes_to_rest.iter().filter(|(_, part)| is_in(part)).map(|(e, _)| *e).collect();
        all.sort_by_key(|e| std::cmp::Reverse(self.comes_to_rest[e].len()));
        all
    }
    /// Of these, those that have not come to rest while the event is put off: the ones that whoever told it is in, or is.
    pub fn held_by(&self, event: Id, by: Teller) -> Vec<Id> {
        let name = &self.events[event].name;
        let deep = name.matches('.').count() - if let Teller::Around(n) = by { n } else { 0 };
        self.to_rest(name).into_iter().filter(|e| self.comes_to_rest[e].matches('.').count() < deep).collect()
    }
    /// Whether this map asks in which situation a machine is, itself or through another: `join` has seen that then only the program asks it.
    pub fn asks_a_situation(&self, f: Id) -> bool {
        crate::check::reached(&self.core, &self.reads, [f]).iter().any(|g| matches!(self.reads.get(g), Some(Read::Is(..) | Read::In { .. })))
    }
    /// The ask that has this event as its answer.
    pub fn answered(&self, event: Id) -> Option<Id> {
        event.checked_sub(self.events.len() - self.asks.len())
    }
    /// For people: `view.tells`, `opens`.
    pub fn name(&self, on: On) -> String {
        match on {
            On::Event(e) => self.events[e].name.clone(),
            On::Says(m, a) => format!("{}.{}", self.machines[m].name, self.acts(m)[a].name),
        }
    }
}
