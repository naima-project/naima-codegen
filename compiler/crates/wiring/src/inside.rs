//! A wiring inside another: its lines, as if they had been written there with `name.` before each name, and with the keys that it
//! has there before all others. Then there is one wiring, and nothing more to say of what it means.
//!
//! What has no state and is written in the same way in both, a sort, a `prim`, a `fun` that reads nothing, is one thing.
use crate::names::{within, Head, Renames, Walk};
use crate::tree::Home;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::PathBuf;
use syntax::model::tree::{self as model, SortKind};
use syntax::wiring::tree::*;
use text::cursor::Name;
use text::source::{Message, Span};
use types::names::Places;

/// The lines of a wiring with those of all that are inside it.
#[derive(Default)]
pub struct Whole {
    pub lines: Vec<Line>,
    /// Where its own text is, and the names that it declares.
    pub text: Range<usize>,
    own: BTreeSet<String>,
    /// Those of them that a line `rust` declares.
    closed: BTreeSet<String>,
    /// `log`, `log.disk`: the wirings inside.
    parts: BTreeMap<String, Part>,
    /// `log.x`, and what it is called here: the same, or the name of the one thing that both have.
    pub called: BTreeMap<String, String>,
    /// The sorts that only its roles say what they are.
    pub of_roles: BTreeSet<String>,
    /// The machines of those wirings that say `prompt`.
    pub prompt: BTreeSet<String>,
    /// `log.comes_to_rest`, which no line declares, and `log`.
    pub comes_to_rest: BTreeMap<String, String>,
    /// It is of another program, and only its words are here.
    pub is_words: bool,
    /// The sorts of such words that roles make, each with the name by which its role is said: `desk.Kept`, `desk.keeper.Kept`.
    made: BTreeMap<String, String>,
}

/// What each wiring that is taken in has, beside its own lines: heard when nothing of it is under way any more.
const TO_REST: &str = "comes_to_rest";

/// What one that another program runs has beside them: the bytes of a word for it, those of a word of it, and those that are none. What goes
/// `through` has the same: the bytes of a word of its own, those of a word for it, and those that are none.
pub const OF_FAR: [&str; 3] = ["tells", "said", "unread"];

#[derive(Clone)]
struct Part {
    /// How many keys it has of its own.
    keys: usize,
    folder: PathBuf,
    /// Where its text is, and the names that its own lines declare there.
    text: Range<usize>,
    own: BTreeSet<String>,
    closed: BTreeSet<String>,
    /// What its lines may say by the name alone, its own or of a wiring inside it; and what that is called now.
    alone: BTreeMap<String, String>,
    /// Another program runs it.
    is_words: bool,
}

/// A sort that a role of this wiring makes: its constructors, and how many values each has.
pub struct Made {
    pub folder: String,
    pub name: String,
    pub of: Vec<(String, usize)>,
}

impl Made {
    /// Whether this line declares another sort by the same name.
    fn is_another(&self, l: &LineKind) -> bool {
        let of = match l {
            LineKind::Sort(n, model::Sort { kind: SortKind::Struct(v), .. }) if n.text == self.name => v.iter().map(|c| (c.name.text.clone(), c.fields.len())).collect(),
            LineKind::Sort(n, _) | LineKind::Rust(n, _, Written::Plain | Written::Opaque) if n.text == self.name => vec![],
            _ => return false,
        };
        self.of != of
    }
}

/// What a line declares.
#[derive(Clone, Copy, PartialEq)]
enum Sort {
    /// A table or a machine: `x[k]`.
    Kept,
    /// An event, an output, an ask: `x(..)`, where something is told or heard. Elsewhere a constructor may have this name.
    Told,
    /// A question, or a `fun` that reads what is kept: `x(..)`, a value.
    Read,
    /// It has no state: a sort, a `prim`, a `fun` that reads nothing.
    Shared,
}

/// `of_roles`: the sorts that its own roles define; `inside`: the wirings of its `name = folder` lines, in their order, each with
/// the folder where it is.
pub fn whole(mut lines: Vec<Line>, mut made: Vec<Made>, inside: Vec<(PathBuf, Whole)>, messages: &mut Vec<Message>) -> Whole {
    let at_home = folders(&lines, &inside);
    let (mut out, mut inside) = (Whole { of_roles: made.iter().map(|m| m.name.clone()).collect(), ..Whole::default() }, inside.into_iter());
    if lines.iter().any(|l| l.kind == LineKind::Prompt) {
        out.prompt = lines.iter().filter_map(|l| if let LineKind::Machine { name, .. } = &l.kind { Some(name.text.clone()) } else { None }).collect();
    }
    sorts_in_types(&mut lines, &out.of_roles, messages);
    let own: Vec<Line> = lines.iter().filter(|l| !matches!(l.kind, LineKind::Part { .. })).cloned().collect();
    let through: BTreeSet<String> = own.iter().filter_map(|l| if let LineKind::Through { name, .. } = &l.kind { Some(name.text.clone()) } else { None }).collect();
    // The order of the lines is that in which machines speak: those inside stand where their wiring is named.
    let mut places = vec![];
    let mut alias = aliases(&own);
    out.own = own.iter().filter_map(|l| declared(&l.kind)).map(|n| n.text.clone()).collect();
    // Those that the lines here mean by the name alone: none declares it, and no `alias` gives another.
    made.retain(|m| !out.own.contains(&m.name) && !alias.contains_key(&format!("{}.{}", m.folder, m.name)) && own.iter().any(|l| speaks_of(&l.kind, &|n| n == m.name)));
    out.closed = own.iter().filter(|l| matches!(l.kind, LineKind::Rust(..))).filter_map(|l| declared(&l.kind)).map(|n| n.text.clone()).collect();
    // An `alias` gives a name to a sort of a role where no line has one.
    let of_a_role = |n: &&String| !n.contains('.') && !matches!(&***n, "Bool" | "Pos" | "Nat" | "Int") && !out.own.contains(*n);
    let of_roles: Vec<String> = alias.values().filter(of_a_role).cloned().collect();
    out.of_roles.extend(of_roles);
    // The words of another program come last: nothing that is here is called as something of them.
    let lines: Vec<(Line, Option<(PathBuf, Whole)>)> = lines.into_iter().map(|l| (l.clone(), if let LineKind::Part { .. } = l.kind { inside.next() } else { None })).collect();
    let (lines, last): (Vec<_>, Vec<_>) = lines.into_iter().partition(|(_, part)| part.as_ref().is_none_or(|p| !p.1.is_words));
    for (l, part) in lines.into_iter().chain(last) {
        match &l.kind {
            LineKind::Part { far, name, keys, .. } => {
                let Some((folder, part)) = part else { continue };
                let same = out.same_role(name, &folder, &part, &mut alias);
                let there: Vec<Line> = own.iter().chain(&out.lines).cloned().collect();
                let mut twins = out.twins(name, &folder, &part, &alias);
                twins.apart.retain(|s| !same.contains(s));
                let part = part.named(name, keys, folder, (&there, &made, &at_home), &twins);
                out.parts.extend(part.parts);
                out.called.extend(part.called);
                out.of_roles.extend(part.of_roles);
                out.prompt.extend(part.prompt);
                out.made.extend(part.made);
                out.comes_to_rest.extend(part.comes_to_rest);
                out.lines.extend(part.lines);
                out.can_rest(name, keys);
                if *far || through.contains(&name.text) {
                    out.is_told_in_bytes(name, keys, messages);
                }
            }
            _ => {
                places.push(out.lines.len());
                out.lines.push(l);
            }
        }
    }
    out.own_lines_speak_of_those_inside(&places, messages);
    out.sorts_given_inward(&places);
    out
}

/// The types that Rust knows by a name alone.
const OF_RUST: &[&str] = &[
    "bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32", "f64", "String", "Vec", "Option", "Result", "Box", "Fn", "FnMut", "FnOnce", "Send",
    "Sync", "Sized", "Unpin", "Copy", "Clone", "Drop", "Default", "Eq", "PartialEq", "Ord", "PartialOrd", "Iterator", "IntoIterator", "DoubleEndedIterator", "ExactSizeIterator", "Extend", "From", "Into",
    "FromIterator", "TryFrom", "TryInto", "AsRef", "AsMut", "ToOwned", "ToString",
];

/// A name with no path in the type of a `rust` line is a sort of this wiring, or a type that Rust knows by a name alone; one that is
/// both, or neither, would mean whatever is printed under it.
fn sorts_in_types(lines: &mut [Line], of_roles: &BTreeSet<String>, messages: &mut Vec<Message>) {
    let sort = |l: &Line| if let LineKind::Sort(n, _) | LineKind::Rust(n, _, Written::Plain | Written::Opaque) = &l.kind { Some(n.text.clone()) } else { None };
    let sorts: BTreeSet<String> = lines.iter().filter_map(sort).chain(of_roles.iter().cloned()).chain(aliases(lines).into_values()).filter(|n| !matches!(&**n, "Bool" | "Pos" | "Nat" | "Int")).collect();
    let mut one = |t: &Ty| {
        let TyKind::Path(v) = &t.kind else { return None };
        let bare = if let [s] = &v[..] { s.by.is_empty() } else { false };
        let name = t.name()?;
        let (of_rust, a_sort) = (OF_RUST.contains(&&*name), sorts.contains(&name));
        if bare && of_rust == a_sort {
            let (what, write) = if a_sort { ("is a sort here, and a type of Rust", "another name for the sort") } else { ("is no sort of this wiring, and Rust does not know it by this name alone", "the path of the type, with its crate") };
            messages.push(Message::refused(t.span, format!("`{name}` {what}"), write));
        }
        let no_args = v.iter().all(|s| s.args == Args::None);
        (no_args && (a_sort || v.iter().any(|s| s.by == "."))).then_some(TyKind::Sort(name))
    };
    for l in lines {
        if let LineKind::Rust(_, t, _) = &mut l.kind {
            *t = within(t, &mut one);
        }
    }
}

/// `alias folder.S = T`
pub fn aliases(lines: &[Line]) -> BTreeMap<String, String> {
    lines.iter().filter_map(|l| if let LineKind::Alias(a, b) = &l.kind { Some((a.name()?, b.name()?)) } else { None }).collect()
}

impl Whole {
    /// Of all that another program runs, these lines: `called` says of each name that means something in them what that is. `made`: the sorts
    /// of them that roles make.
    pub fn words(self, lines: Vec<Line>, called: BTreeMap<String, String>, made: BTreeMap<String, String>) -> Whole {
        let own = self.own.into_iter().filter(|n| called.contains_key(n)).collect();
        Whole { lines, called, made, own, text: self.text, closed: self.closed, parts: self.parts, is_words: true, ..Whole::default() }
    }
    /// An event for the wiring `name`, unless a line of its own declares one so called.
    fn can_rest(&mut self, name: &Name, keys: &[Param]) {
        let event = format!("{name}.{TO_REST}");
        if self.called.contains_key(&event) {
            return;
        }
        let params = Params { square: false, all: keys.to_vec() };
        self.lines.push(Line { span: name.span, notes: vec![], kind: LineKind::Declare(Word::Event, Name { span: name.span, text: event.clone() }, params, None, None) });
        self.called.insert(event.clone(), event.clone());
        self.comes_to_rest.insert(event, name.text.clone());
    }
    /// The three words of one that another program runs, each with the bytes of one word; and that `said` itself has no more to do, where
    /// the two are run as one.
    fn is_told_in_bytes(&mut self, name: &Name, keys: &[Param], messages: &mut Vec<Message>) {
        let span = name.span;
        let here = |text: &str| Name { span, text: text.into() };
        let bytes = Param { mutable: false, own: false, name: here("w"), ty: Some(Ty { span, kind: TyKind::Path(vec![Step { by: "", name: "Raw".into(), args: Args::None }]) }), value: None };
        let params = Params { square: false, all: keys.iter().cloned().chain([bytes]).collect() };
        for word in OF_FAR {
            let event = format!("{name}.{word}");
            if self.called.contains_key(&event) {
                messages.push(Message::refused(span, format!("a line of `{name}` declares `{word}`, and each wiring that is `far`, or goes `through`, has a word so called"), "another name in that line"));
                continue;
            }
            self.lines.push(Line { span, notes: vec![], kind: LineKind::Declare(Word::Event, here(&event), params.clone(), None, None) });
            if word == "said" {
                let any = params.all.iter().map(|_| Term { span, kind: TermKind::Name("_".into()) }).collect();
                let word = Term { span, kind: TermKind::Call(Box::new(Term { span, kind: TermKind::Name(event.clone()) }), any) };
                self.lines.push(Line { span, notes: vec![], kind: LineKind::Route { left: vec![Left { word, answer: None }], targets: vec![] } });
            }
            self.called.insert(event.clone(), event);
        }
    }
    /// Of these events only those that a row hears are there.
    pub fn only_the_rests_heard(&mut self) {
        let left = self.lines.iter().filter_map(|l| if let LineKind::Route { left, .. } = &l.kind { Some(left) } else { None }).flatten();
        let heard: BTreeSet<String> = left.filter_map(|l| if let TermKind::Name(n) = &head(&l.word).kind { Some(n.clone()) } else { None }).collect();
        let gone: BTreeSet<String> = self.comes_to_rest.keys().filter(|n| !heard.contains(*n)).cloned().collect();
        self.comes_to_rest.retain(|n, _| !gone.contains(n));
        self.lines.retain(|l| !declared(&l.kind).is_some_and(|n| gone.contains(&n.text)));
    }

    /// For each name that a line of a wiring inside declares: which wiring that is.
    pub fn homes(&self) -> BTreeMap<String, Home> {
        let one = |(part, of): (&String, &Part), n: &String| {
            let home = Home { folder: of.folder.clone(), name: n.clone(), part: part.clone(), keys: of.keys };
            self.called.get(&format!("{part}.{n}")).map(|c| (c.clone(), home))
        };
        self.parts.iter().flat_map(|p| p.1.own.iter().filter_map(move |n| one(p, n))).collect()
    }

    /// How many keys a wiring inside has here, with those of the wirings that it is in.
    pub fn keys_of(&self, part: &str) -> usize {
        self.parts.get(part).map_or(0, |p| p.keys)
    }

    /// Where each name is at home. The sorts are not numbered yet.
    pub fn places(&self) -> Places {
        let mut names: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut closed = BTreeSet::new();
        for (part, of) in &self.parts {
            for (n, called) in of.own.iter().filter_map(|n| Some((n, self.called.get(&format!("{part}.{n}"))?))) {
                names.entry(called.clone()).or_default().push(format!("{part}."));
                if of.closed.contains(n) {
                    closed.insert((called.clone(), format!("{part}.")));
                }
            }
        }
        self.own.iter().for_each(|n| names.entry(n.clone()).or_default().push(String::new()));
        // A role of another program is not here, and what it makes is its own all the same: two roles may use one name for two things.
        for by in self.made.values() {
            if let (Some(called), Some((role, _))) = (self.called.get(by), by.rsplit_once('.')) {
                names.entry(called.clone()).or_default().push(format!("{role}."));
            }
        }
        Places { texts: self.parts.iter().map(|(p, of)| (of.text.clone(), format!("{p}."))).collect(), names, closed, ..Places::default() }
    }
}

/// `words.f`, where `f` is one thing with that of others and is called `f` here: `.f`. A name `f` alone could be of a role too, or of
/// a value that was given; this one is the `f` that a line declares, and nothing else.
pub fn marked(n: &str) -> String {
    if n.contains('.') { n.into() } else { format!(".{n}") }
}
fn unmarked(n: &str) -> &str {
    n.strip_prefix('.').unwrap_or(n)
}

/// What a wiring inside shares with the same wiring taken in before it.
struct Twins {
    /// A name of its lines, and what the same thing is called here.
    called: BTreeMap<String, String>,
    /// Its sorts for which `alias` gives another here, and that other.
    stands: BTreeMap<String, String>,
    /// Those of them for which it gave not the same before.
    apart: BTreeSet<String>,
}

pub fn declared(k: &LineKind) -> Option<&Name> {
    match k {
        LineKind::Declare(_, n, ..) | LineKind::Ask { name: n, .. } | LineKind::Machine { name: n, .. } | LineKind::Sort(n, _) | LineKind::Rust(n, _, Written::Plain | Written::Opaque) => Some(n),
        _ => None,
    }
}
fn declared_mut(k: &mut LineKind) -> Option<&mut Name> {
    match k {
        LineKind::Declare(_, n, ..) | LineKind::Ask { name: n, .. } | LineKind::Machine { name: n, .. } | LineKind::Sort(n, _) | LineKind::Rust(n, _, Written::Plain | Written::Opaque) => Some(n),
        _ => None,
    }
}

/// Each name that is declared, and what it is.
fn names(lines: &[Line]) -> BTreeMap<String, Sort> {
    let of = |k: &LineKind| match k {
        LineKind::Machine { .. } | LineKind::Declare(Word::Table, ..) => Sort::Kept,
        LineKind::Sort(..) | LineKind::Rust(..) | LineKind::Declare(Word::Prim | Word::Fun, ..) => Sort::Shared,
        LineKind::Declare(Word::Question, ..) => Sort::Read,
        _ => Sort::Told,
    };
    let mut all: BTreeMap<String, Sort> = lines.iter().filter_map(|l| declared(&l.kind).map(|n| (n.text.clone(), of(&l.kind)))).collect();
    let funs: Vec<(&Name, &LineKind)> = lines.iter().filter_map(|l| if let LineKind::Declare(Word::Fun, n, ..) = &l.kind { Some((n, &l.kind)) } else { None }).collect();
    while let Some((n, _)) = funs.iter().find(|(n, k)| all[&n.text] == Sort::Shared && speaks_of(k, &|m| all.get(m).is_some_and(|s| matches!(s, Sort::Kept | Sort::Read)))) {
        all.insert(n.text.clone(), Sort::Read);
    }
    all
}

/// Whether a name for which this holds stands somewhere in the line.
fn speaks_of(k: &LineKind, is: &dyn Fn(&str) -> bool) -> bool {
    struct Looks<'a>(&'a dyn Fn(&str) -> bool, std::cell::Cell<bool>);
    impl Renames for Looks<'_> {
        fn head(&self, t: &Term, _: bool) -> Option<Head> {
            if let TermKind::Name(n) = &t.kind {
                self.1.set(self.1.get() || self.0(unmarked(n)));
            }
            None
        }
        fn sort(&self, n: &str) -> Option<String> {
            self.1.set(self.1.get() || self.0(n));
            None
        }
    }
    let looks = Looks(is, false.into());
    Walk::new(&looks).kind(k);
    looks.1.get()
}

// The lines inside, under the name that their wiring has here.

/// What is written for each name of the lines inside.
struct Named {
    names: BTreeMap<String, Sort>,
    /// What each is called here: `log.x`, or `x` where it is the same thing as outside.
    called: BTreeMap<String, String>,
    /// The sorts for which an `alias` outside gives another: that one.
    stands: BTreeMap<String, String>,
    before: String,
    /// Where the text of each wiring inside it is, and `alone` of that one.
    texts: Vec<(Range<usize>, BTreeMap<String, String>)>,
    keys: Vec<Param>,
    folders: BTreeSet<String>,
    of_roles: BTreeSet<String>,
}

impl Renames for Named {
    fn head(&self, t: &Term, told: bool) -> Option<Head> {
        let TermKind::Name(n) = &t.kind else { return None };
        // One that was written `words.f` is of that wiring, in whatever text it stands; also where it has no point any more, being one
        // with that of a wiring taken in before.
        let (n, is_marked) = (unmarked(n), n.starts_with('.'));
        let sort = *self.names.get(n).filter(|s| told || **s != Sort::Told)?;
        // In a line of one inside, a name with no point is of this wiring only where it was that one there.
        let of = self.texts.iter().find(|(r, _)| r.contains(&t.span.start));
        if of.is_some_and(|(_, alone)| !is_marked && !n.contains('.') && alone.get(n).is_none_or(|c| c != n)) {
            return None;
        }
        let keys = if sort == Sort::Shared { vec![] } else { self.keys.iter().map(|k| Term { span: t.span, kind: TermKind::Name(k.name.text.clone()) }).collect() };
        let name = if is_marked || n.contains('.') { marked(&self.called[n]) } else { self.called[n].clone() };
        Some(Head { name, keys, square: sort == Sort::Kept })
    }
    fn sort(&self, n: &str) -> Option<String> {
        if let Some(other) = self.stands.get(n) {
            return Some(other.clone());
        }
        let of_a_role = n.rsplit_once('.').is_some_and(|(folder, _)| self.folders.contains(folder));
        if of_a_role || self.of_roles.contains(n) && !self.names.contains_key(n) { Some(self.before.clone() + n) } else { self.called.get(n).cloned() }
    }
}

/// For each name that a wiring inside has here, `log.size`, `log.disk.size`: the folder of the wiring that it is of.
fn folders(lines: &[Line], inside: &[(PathBuf, Whole)]) -> BTreeMap<String, PathBuf> {
    let names = lines.iter().filter_map(|l| if let LineKind::Part { name, .. } = &l.kind { Some(&name.text) } else { None });
    let of = |(n, (at, part)): (&String, &(PathBuf, Whole))| -> Vec<(String, PathBuf)> {
        let all = part.lines.iter().filter_map(|l| declared(&l.kind)).map(|x| &x.text).chain(part.called.keys());
        all.map(|x| (format!("{n}.{x}"), x.rsplit_once('.').and_then(|(p, _)| part.parts.get(p)).map_or(at, |p| &p.folder).clone())).collect()
    };
    names.zip(inside).flat_map(of).collect()
}

impl Whole {
    /// A name `files.At`, kept since it was taken in, where around it another wiring is called `files` and has an `At`: there it would be that one.
    fn is_of_another(&self, n: &str, at_home: &BTreeMap<String, PathBuf>) -> bool {
        let Some((part, _)) = n.rsplit_once('.') else { return false };
        at_home.get(n).is_some_and(|there| self.parts.get(part).is_none_or(|p| p.folder != *there))
    }
    /// A sort that a role makes, in the words of another program: where the wiring of that role is here too, it is the one that the role
    /// makes here. A line `alias` says so, and is held to it as any other. Given back: those sorts.
    fn same_role(&mut self, name: &Name, folder: &PathBuf, part: &Whole, alias: &mut BTreeMap<String, String>) -> BTreeSet<String> {
        let mut same = BTreeSet::new();
        if !part.is_words {
            return same;
        }
        for (s, by) in &part.made {
            let of = part.parts.iter().filter(|(p, _)| by.strip_prefix(&***p).is_some_and(|r| r.starts_with('.'))).max_by_key(|(p, _)| p.len());
            let (at, sort) = of.map_or((folder, &**by), |(p, of)| (&of.folder, &by[p.len() + 1..]));
            let Some(here) = self.parts.iter().find(|(_, p)| p.folder == *at).map(|(q, _)| format!("{q}.{sort}")) else { continue };
            let there = format!("{name}.{s}");
            if alias.contains_key(&there) {
                continue;
            }
            let here = alias.get(&here).cloned().unwrap_or(here);
            let span = name.span;
            let sort = |name: &String| Ty { span, kind: TyKind::Path(vec![Step { by: "", name: name.clone(), args: Args::None }]) };
            self.lines.push(Line { span: name.span, notes: vec![], kind: LineKind::Alias(sort(&there), sort(&here)) });
            alias.insert(there, here);
            same.insert(s.clone());
        }
        same
    }
    /// `name`: the wiring that is taken in now, from `folder`; those inside it may be here already, too.
    fn twins(&self, name: &Name, folder: &PathBuf, part: &Whole, alias: &BTreeMap<String, String>) -> Twins {
        let mut twins = Twins { called: BTreeMap::new(), stands: BTreeMap::new(), apart: BTreeSet::new() };
        let first = |f: &PathBuf| self.parts.iter().find(|(_, p)| p.folder == *f).map(|(q, _)| q);
        let own = part.lines.iter().filter_map(|l| declared(&l.kind)).map(|n| (n.text.clone(), n.text.clone()));
        let own: Vec<(String, String)> = own.collect();
        let inside = |p: &String| part.called.iter().filter_map(|(n, c)| Some((n.strip_prefix(p)?.strip_prefix('.')?.to_string(), c.clone()))).collect();
        let all = [(String::new(), folder, own)].into_iter().chain(part.parts.iter().map(|(p, of)| (format!("{p}."), &of.folder, inside(p))));
        for (p, folder, names) in all {
            let first = first(folder);
            for (n, c) in names {
                let before = first.map(|q| format!("{q}.{n}"));
                if let Some(other) = alias.get(&format!("{name}.{p}{n}")) {
                    if Some(other) != before.as_ref().and_then(|b| alias.get(b)) {
                        twins.apart.insert(c.clone());
                    }
                    twins.stands.insert(c, other.clone());
                } else if let Some(called) = before.and_then(|b| self.called.get(&b)) {
                    twins.called.entry(c).or_insert_with(|| called.clone());
                }
            }
        }
        twins
    }

    /// `there`: the lines beside it and the sorts of the roles there, with which it shares what is the same; with its `twins`, all that has no state.
    fn named(self, name: &Name, keys: &[Param], folder: PathBuf, (there, made, at_home): (&[Line], &[Made], &BTreeMap<String, PathBuf>), twins: &Twins) -> Whole {
        let before = format!("{name}.");
        let names = names(&self.lines);
        let shared = the_same(&self.lines, &names, (there, made), twins, &|n| self.is_of_another(n, at_home));
        let called = |(n, _): (&String, &Sort)| if shared.contains(n) { twins.called.get(n).unwrap_or(n).clone() } else { before.clone() + n };
        let called: BTreeMap<String, String> = names.iter().map(|x| (x.0.clone(), called(x))).collect();
        // No name that somebody writes has a point in it: a key never stands for another thing.
        let keys: Vec<Param> = keys.iter().map(|k| Param { name: Name { span: k.name.span, text: before.clone() + &k.name.text }, ..k.clone() }).collect();
        let of = |l: &Line| if let LineKind::Machine { folder, .. } = &l.kind { Some(folder.text.clone()) } else { None };
        let folders = self.lines.iter().filter_map(of).collect();
        let own_folders: BTreeSet<String> = self.lines.iter().filter(|l| self.text.contains(&l.span.start)).filter_map(of).collect();
        let with = Named { names, called, stands: twins.stands.clone(), before, texts: self.parts.values().map(|of| (of.text.clone(), of.alone.clone())).collect(), keys, folders, of_roles: self.of_roles.clone() };
        let is_there = |l: &Line| declared(&l.kind).is_some_and(|n| with.names[&n.text] == Sort::Shared && there.iter().any(|o| declared(&o.kind).is_some_and(|o| o.text == with.called[&n.text])));
        let mut lines: Vec<Line> = self.lines.iter().filter(|l| !is_there(l) && !matches!(l.kind, LineKind::Models(_) | LineKind::Prompt | LineKind::Through { .. })).map(|l| with.line(l)).collect();
        lines.extend(with.sorts_of_its_roles(&lines, &self.own, &own_folders, name.span));
        lines.extend(self.sorts_from_inside(&with, &lines, name.span));
        let inside = |n: &String| with.before.clone() + n;
        let now = |c: &String| with.called.get(c).unwrap_or(c).clone();
        let deeper = self.parts.iter().map(|(p, of)| {
            let alone = of.alone.iter().map(|(n, c)| (n.clone(), now(c))).collect();
            (inside(p), Part { keys: of.keys + with.keys.len(), alone, is_words: of.is_words || self.is_words, ..of.clone() })
        });
        let alone = with.called.iter().filter(|(n, _)| !n.contains('.')).map(|(n, c)| (n.clone(), c.clone())).collect();
        let parts = deeper.chain([(name.text.clone(), Part { keys: with.keys.len(), folder, text: self.text.clone(), own: self.own.clone(), closed: self.closed.clone(), alone, is_words: self.is_words })]).collect();
        let deeper = self.called.iter().map(|(n, c)| (inside(n), now(c)));
        let called = with.called.iter().map(|(n, c)| (inside(n), c.clone())).chain(deeper).collect();
        let made = self.made.iter().map(|(n, by)| (inside(n), inside(by))).collect();
        Whole { lines, parts, called, made, of_roles: with.of_roles.iter().map(inside).collect(), prompt: self.prompt.iter().map(inside).collect(), comes_to_rest: self.comes_to_rest.iter().map(|(n, p)| (inside(n), inside(p))).collect(), text: self.text, own: self.own, closed: self.closed, is_words: false }
    }
}

impl Whole {
    /// A role that is given a sort by its name alone may have it from a wiring inside its own. Where that sort gets another name now,
    /// the role is told which: it means the one that it had there.
    fn sorts_from_inside(&self, with: &Named, lines: &[Line], span: Span) -> Vec<Line> {
        let sorts = self.lines.iter().filter(|l| matches!(l.kind, LineKind::Sort(..) | LineKind::Rust(..))).filter_map(|l| declared(&l.kind)).map(|n| &n.text);
        let renamed: BTreeSet<&String> = sorts.filter(|n| !n.contains('.') && with.called[*n] != **n).collect();
        let said = aliases(lines);
        let sort = |name: String| Ty { span, kind: TyKind::Path(vec![Step { by: "", name, args: Args::None }]) };
        let mut out = vec![];
        for (part, text) in self.parts.iter().map(|(p, of)| (format!("{p}."), &of.text)).chain([(String::new(), &self.text)]) {
            // The machines that the lines of this wiring name, and the sorts that it had by the name alone.
            let folders: BTreeSet<&String> = self.lines.iter().filter(|l| text.contains(&l.span.start)).filter_map(|l| if let LineKind::Machine { folder, .. } = &l.kind { Some(&folder.text) } else { None }).collect();
            let had = |n: &&&String| part.is_empty() || self.called.get(&format!("{part}{n}")) == Some(**n);
            for n in renamed.iter().filter(had).filter(|n| !self.of_roles.contains(&format!("{part}{n}"))) {
                let left = folders.iter().map(|f| format!("{}{f}.{n}", with.before)).filter(|a| !said.contains_key(a));
                let to = with.stands.get(*n).unwrap_or(&with.called[*n]);
                out.extend(left.map(|a| Line { span, notes: vec![], kind: LineKind::Alias(sort(a), sort(to.clone())) }));
            }
        }
        out
    }
}

/// The names without a state that no line there has, or that one there has written in the same way; and those of its twins.
fn the_same(lines: &[Line], names: &BTreeMap<String, Sort>, (there, made): (&[Line], &[Made]), twins: &Twins, is_of_another: &dyn Fn(&str) -> bool) -> BTreeSet<String> {
    let given = Given(&twins.stands);
    let differs = |l: &Line, n: &Name| {
        let kind = Walk::new(&given).kind(&l.kind);
        there.iter().filter(|o| declared(&o.kind).is_some_and(|m| m == n)).any(|o| o.kind != kind && o.kind.to_string() != kind.to_string()) || made.iter().any(|m| m.is_another(&l.kind))
    };
    let twin = |n: &Name| twins.called.contains_key(&n.text);
    // One that is another by an `alias` is only named by it.
    let alias = aliases(lines);
    let other = |n: &Name| twins.stands.contains_key(&n.text) || alias.contains_key(&n.text);
    let all: Vec<(&Line, &Name)> = lines.iter().filter_map(|l| declared(&l.kind).filter(|n| names[&n.text] == Sort::Shared).map(|n| (l, n))).collect();
    let mut same: BTreeSet<String> = all.iter().filter(|(l, n)| !other(n) && (twin(n) || !differs(l, n) && !is_of_another(&n.text))).map(|(_, n)| n.text.clone()).collect();
    // What speaks of another thing is another thing.
    let another = |same: &BTreeSet<String>, n: &Name, m: &str| {
        names.get(m) == Some(&Sort::Shared) && !same.contains(m) && (!twins.stands.contains_key(m) || twin(n) && twins.apart.contains(m))
    };
    while let Some((_, n)) = all.iter().find(|(l, n)| same.contains(&n.text) && speaks_of(&l.kind, &|m| another(&same, n, m))) {
        same.remove(&n.text);
    }
    same
}

/// Sorts by the names that stand for them, and nothing else.
struct Given<'a>(&'a BTreeMap<String, String>);

impl Renames for Given<'_> {
    fn head(&self, _: &Term, _: bool) -> Option<Head> {
        None
    }
    fn sort(&self, n: &str) -> Option<String> {
        self.0.get(n).cloned()
    }
}

impl Named {
    fn line(&self, l: &Line) -> Line {
        let mut kind = Walk::new(self).kind(&l.kind);
        let is = declared(&l.kind).map(|n| self.names[&n.text]);
        if let Some(n) = declared_mut(&mut kind) {
            n.text = self.called[&n.text].clone();
        }
        if is.is_some_and(|s| s != Sort::Shared) {
            self.with_keys(&mut kind);
        }
        if let LineKind::Machine { folder, .. } = &mut kind {
            folder.text = self.before.clone() + &folder.text;
        }
        // What is on the left is the sort itself, whatever stands for it.
        if let (LineKind::Alias(a, _), LineKind::Alias(was, _)) = (&mut kind, &l.kind) {
            if let Some(name) = was.name().and_then(|n| self.called.get(&n)) {
                a.kind = TyKind::Path(vec![Step { by: "", name: name.clone(), args: Args::None }]);
            }
        }
        Line { kind, ..l.clone() }
    }
    fn with_keys(&self, k: &mut LineKind) {
        match k {
            LineKind::Declare(_, _, p, ..) | LineKind::Ask { params: p, .. } => p.all.splice(0..0, self.keys.iter().cloned()).for_each(drop),
            LineKind::Machine { keys, .. } => keys.splice(0..0, self.keys.iter().cloned()).for_each(drop),
            _ => {}
        }
    }

    /// A role inside knows its sorts by the names that they have there, but for those that one of these lines, its own, gives another.
    fn sorts_of_its_roles(&self, lines: &[Line], own: &BTreeSet<String>, folders: &BTreeSet<String>, span: Span) -> Vec<Line> {
        let sort = |name: String| Ty { span, kind: TyKind::Path(vec![Step { by: "", name, args: Args::None }]) };
        let own = own.iter().filter(|n| self.names.get(*n) == Some(&Sort::Shared));
        let one = |n: &String, f: &String| LineKind::Alias(sort(format!("{}{f}.{n}", self.before)), sort(self.stands.get(n).unwrap_or(&self.called[n]).clone()));
        let said: BTreeSet<String> = lines.iter().filter_map(|l| if let LineKind::Alias(a, _) = &l.kind { a.name() } else { None }).collect();
        let all = own.flat_map(|n| folders.iter().map(move |f| (n, f)));
        all.filter(|(n, f)| !said.contains(&format!("{}{f}.{n}", self.before))).map(|(n, f)| Line { span, notes: vec![], kind: one(n, f) }).collect()
    }
}

// The lines outside, which speak of those inside as `log.writes(f)`.

struct Outside<'w> {
    names: BTreeMap<String, Sort>,
    called: &'w BTreeMap<String, String>,
    parts: &'w BTreeMap<String, Part>,
    messages: std::cell::RefCell<Vec<Message>>,
}

impl Outside<'_> {
    /// `log`, `log.disk`, `engine[d]`: a wiring inside, with its keys.
    fn part(&self, t: &Term) -> Option<(String, Vec<Term>)> {
        let (name, keys, given) = match &t.kind {
            TermKind::Index(f, k) => self.named(f).map(|(n, keys)| (n, keys, k.clone()))?,
            _ => self.named(t).map(|(n, keys)| (n, keys, vec![]))?,
        };
        let (wanted, keys) = (self.parts.get(&name)?.keys, [keys, given].concat());
        if wanted != keys.len() {
            self.fault(t.span, format!("the wiring `{name}` has {wanted} keys here, and here are {}", keys.len()), "");
        }
        Some((name, keys))
    }
    fn named(&self, t: &Term) -> Option<(String, Vec<Term>)> {
        match &t.kind {
            TermKind::Name(n) => Some((n.clone(), vec![])),
            TermKind::Field(a, false, n) => self.part(a).map(|(p, keys)| (format!("{p}.{n}"), keys)),
            _ => None,
        }
    }
    /// `alias log.S = ..`: that `log` has a sort `S` of its own.
    fn has_the_sort(&self, a: &Ty) {
        let Some(name) = a.name() else { return };
        if let Some((part, n)) = name.rsplit_once('.').filter(|(part, _)| self.parts.contains_key(*part) && !self.called.contains_key(&name)) {
            self.fault(a.span, format!("no line of the wiring `{part}` declares a sort `{n}`"), "a sort that one of its lines declares; for one of a role inside, the folder too: `log.folder.S`");
        }
    }
    fn fault(&self, span: Span, what: String, write: &str) {
        self.messages.borrow_mut().push(Message::fault(span, what, write));
    }
}

impl Renames for Outside<'_> {
    fn head(&self, t: &Term, _: bool) -> Option<Head> {
        let TermKind::Field(a, false, n) = &t.kind else { return None };
        let (part, keys) = self.part(a)?;
        let name = format!("{part}.{n}");
        if self.parts.contains_key(&name) {
            return None;
        }
        let Some(called) = self.called.get(&name).cloned() else {
            if self.parts[&part].is_words {
                self.fault(n.span, format!("another program runs `{part}`, and `{n}` is no word of it"), "a word to it, or a word of it: an `event` or an `output` of its lines");
            } else {
                self.fault(n.span, format!("the wiring `{part}` has no `{n}`"), "a name that one of its lines declares");
            }
            return Some(Head { name, keys, square: false });
        };
        let sort = self.names.get(&called).copied().unwrap_or(Sort::Shared);
        let name = if sort == Sort::Shared { marked(&called) } else { called };
        Some(Head { name, keys: if sort == Sort::Shared { vec![] } else { keys }, square: sort == Sort::Kept })
    }
    fn sort(&self, n: &str) -> Option<String> {
        self.called.get(n).cloned()
    }
}

impl Whole {
    fn own_lines_speak_of_those_inside(&mut self, own: &[usize], messages: &mut Vec<Message>) {
        if self.parts.is_empty() {
            return;
        }
        let heard = self.outputs_heard_by(own);
        self.lines.iter_mut().for_each(|l| hear(&mut l.kind, &heard));
        let with = Outside { names: names(&self.lines), called: &self.called, parts: &self.parts, messages: Default::default() };
        for at in own {
            if let LineKind::Alias(a, _) = &self.lines[*at].kind {
                with.has_the_sort(a);
            }
            self.lines[*at].kind = Walk::new(&with).kind(&self.lines[*at].kind);
            tells_inward(&mut self.lines[*at].kind);
        }
        messages.extend(with.messages.into_inner());
    }

    /// `floor[f: log.Floor] = ../floor`, `alias floor.Id = log.Id`: the lines of one inside may name a sort of another.
    fn sorts_given_inward(&mut self, own: &[usize]) {
        let own: BTreeSet<&usize> = own.iter().collect();
        for (_, l) in self.lines.iter_mut().enumerate().filter(|(at, _)| !own.contains(at)) {
            l.kind = Walk::new(&Given(&self.called)).kind(&l.kind);
        }
    }

    /// What goes out of a wiring inside and is heard here is an event of the whole.
    fn outputs_heard_by(&self, own: &[usize]) -> BTreeSet<String> {
        let with = Outside { names: BTreeMap::new(), called: &self.called, parts: &self.parts, messages: Default::default() };
        let of = |w: Word| -> BTreeSet<&String> { self.lines.iter().filter_map(|l| if let LineKind::Declare(v, n, ..) = &l.kind { Some(&n.text).filter(|_| *v == w) } else { None }).collect() };
        // Where an event has the same name, that is what is heard.
        let (outputs, events) = (of(Word::Output), of(Word::Event));
        let left = own.iter().filter_map(|at| if let LineKind::Route { left, .. } = &self.lines[*at].kind { Some(left) } else { None }).flatten();
        let heard = left.filter_map(|l| with.named(head(&l.word)).map(|w| w.0));
        heard.filter(|n| n.contains('.') && outputs.contains(n) && !events.contains(n)).collect()
    }
}

fn head(word: &Term) -> &Term {
    if let TermKind::Call(f, _) = &word.kind { f } else { word }
}

/// No name of its own has a point in it.
fn tells_inward(k: &mut LineKind) {
    let LineKind::Route { targets, .. } = k else { return };
    for t in targets {
        if let TargetKind::Tell(w) | TargetKind::Then(w) = &t.kind {
            t.inward = if let TermKind::Name(n) = &head(w).kind { n.matches('.').count() } else { 0 };
        }
    }
}

/// These outputs become events: declared so, and named where they went out.
fn hear(k: &mut LineKind, heard: &BTreeSet<String>) {
    let is = |t: &Term| matches!(&head(t).kind, TermKind::Name(n) if heard.contains(n));
    match k {
        LineKind::Declare(w @ Word::Output, n, ..) if heard.contains(&n.text) => *w = Word::Event,
        LineKind::Route { targets, .. } => {
            for t in targets {
                if let TargetKind::Out(Some(w)) = &t.kind {
                    if is(w) {
                        t.kind = TargetKind::Tell(w.clone());
                    }
                }
            }
        }
        _ => {}
    }
}
