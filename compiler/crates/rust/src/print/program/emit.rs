//! The plan of a program as Rust: a pool for each kind of process, a function for each stage of the search, and what a step
//! changes. A search reads the state and changes nothing; a step that is accepted works out all that is new, and only then
//! puts it in its place.
use super::super::{body::{bare, Body}, list_of, name::Scope, Module};
use super::join::{Call, Alt, Asked, Go, Half, Index, Stage, Turn, Who};
use super::never::{never, Never};
use super::soup::{After, Leaf, Offer, Plant, Soup};
use crate::low::{Do, Meet, Waits};
use core_lang::tree::*;
use core_lang::walk::free;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use steps::plan::{Find, How};
use text::source::Span;

const DERIVE: &str = "#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]";
const CX: &str = "&mut Cx<'_>";
/// What the printed functions call their own things.
const OWN: &[&str] = &["cx", "k", "h", "m", "n", "i", "one", "next", "change", "own", "rest", "there", "home", "kind", "input"];

/// A joint action that the whole can show.
pub struct Root {
    pub label: Vec<Id>,
    pub asks: usize,
    /// Which of its words the host says.
    pub input: Option<usize>,
}
/// A question to the whole: the name of its function, and the request.
pub struct Question {
    pub act: Id,
    pub name: String,
    pub asks: usize,
}

/// Above how many offers what they do is not one function.
const MANY: usize = 200;

/// All that is printed. Only what the roots lead to is in it.
pub struct Plan<'s> {
    pub soup: &'s Soup,
    pub homes: Vec<BTreeSet<Id>>,
    pub asked: Vec<Asked>,
    pub stages: Vec<Stage>,
    pub indexes: Vec<Index>,
    pub roots: Vec<Root>,
    pub questions: Vec<Question>,
    /// The requests and the stages that the roots lead to, and the offers in them.
    met: Met,
    /// What can happen to a process of each kind, as far as it is printed.
    fates: RefCell<BTreeSet<(Id, Fate)>>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Fate {
    Born,
    Becomes,
    Gone,
}

#[derive(Default)]
struct Met {
    asked: BTreeSet<usize>,
    stages: BTreeSet<usize>,
    offers: BTreeSet<(Id, usize)>,
    /// Of each kind of process, the indexes in which it is looked for.
    indexes: BTreeMap<Id, BTreeSet<usize>>,
}

impl Met {
    fn ask(&mut self, k: usize, asked: &[Asked], stages: &[Stage]) {
        if self.asked.insert(k) {
            asked[k].begins.iter().for_each(|c| self.stage(c.stage, asked, stages));
        }
    }
    fn stage(&mut self, s: usize, asked: &[Asked], stages: &[Stage]) {
        if !self.stages.insert(s) {
            return;
        }
        for a in &stages[s].alts {
            match &a.who {
                Who::Leaf { leaf, offer, index, .. } => {
                    self.offers.insert((*leaf, *offer));
                    if let Some((k, _)) = index {
                        self.indexes.entry(*leaf).or_default().insert(*k);
                    }
                }
                Who::Scope { asks, .. } => self.ask(*asks, asked, stages),
                Who::Told { .. } | Who::Asker(_) => {}
            }
            if let Go::Stage(c) = &a.then {
                self.stage(c.stage, asked, stages);
            }
        }
        stages[s].also.iter().chain(stages[s].more.iter().map(|c| &c.0)).for_each(|c| self.stage(c.stage, asked, stages));
    }
}

fn terms(b: &mut Body<'_, '_>, values: &[E]) -> String {
    list_of(&values.iter().map(|e| b.own(e)).collect::<Vec<_>>())
}
fn lent(m: &Module<'_>, i: Id) -> String {
    format!("&{}", m.sort(&m.core.sort_of(i)))
}
impl Asked {
    /// The values of the label that whoever asks is told first.
    fn first(&self) -> impl Iterator<Item = Id> + '_ {
        self.label.iter().copied().filter(|i| !self.later.contains(i))
    }
}
/// Whether to work it out can neither fail nor take time.
fn is_plain(e: &E) -> bool {
    matches!(e.kind, Kind::Var(_) | Kind::Num(_) | Kind::Bool(_))
}
/// Whether a search gives one choice of values at most.
fn is_one(f: &Find) -> bool {
    matches!(f, Find::Test(_) | Find::Some(_) | Find::Each { how: How::Equal, .. })
}

impl Offer {
    /// What a step must remember of the search.
    fn keeps(&self) -> Vec<Id> {
        let read: BTreeSet<Id> = match &self.after {
            After::End => BTreeSet::new(),
            After::Go(_, v) => v.iter().flat_map(free).collect(),
            After::Plant(p) => p.reads(),
        };
        self.open.iter().copied().filter(|i| read.contains(i)).collect()
    }
}

impl Body<'_, '_> {
    pub(crate) fn meets(&mut self, m: &Meet, mut deep: usize) {
        // Hiding takes an observation away, never a fault in a value.
        for e in m.hidden.iter().filter(|e| !is_plain(e)) {
            let l = format!("let _ = {};", self.own(e));
            self.line(deep, &l);
        }
        if m.many {
            self.line(deep, "n += 1;");
            self.line(deep, "if cx.enter_value(n - 1) {");
            deep += 1;
        }
        match &m.keeps {
            Some((leaf, offer, kept, at)) => {
                if !m.was_half {
                    let l = format!("cx.push({leaf}, one, {});", self.m.at(*at));
                    self.line(deep, &l);
                }
                if !m.is_half {
                    let kept: String = kept.iter().map(|e| format!(", {}", self.own(e))).collect();
                    self.line(deep, &format!("cx.push_move(Move::M{leaf}(Moves{leaf}::O{offer}(one{kept})));"));
                }
            }
            None if m.is_same => {}
            None => self.line(deep, "cx.push_home(i);"),
        }
        let with: Vec<String> = m.with.iter().map(|e| self.refer(e)).collect();
        let half = m.half.iter().map(|w| match w {
            Waits::Process(p) => format!("p{p}"),
            Waits::Scope(p) => format!("&mut *p{p}"),
            Waits::ThisProcess => "one".into(),
            Waits::ThisScope => "&mut *rest".into(),
        });
        let this = if m.keeps.is_some() { "one" } else { "i" };
        let marks = m.marks.iter().map(|q| q.map_or(this.to_string(), |q| format!("q{q}")));
        let home: Vec<String> = m.home.then(|| "h".to_string()).into_iter().chain(half).chain(marks).collect();
        let call = match m.then {
            Some(s) => format!("self.s{s}({})", [vec!["cx".into()], home, with, vec!["&mut *k".into()]].concat().join(", ")),
            None => format!("k({})", [vec!["cx".into(), "h".into()], with].concat().join(", ")),
        };
        self.line(deep, &format!("if {call}? {{"));
        self.line(deep + 1, "return Ok(true);");
        self.line(deep, "}");
        match m.keeps {
            Some(_) => {
                if !m.is_half {
                    self.line(deep, "cx.pop_move();");
                }
                if !m.was_half {
                    self.line(deep, "cx.pop();");
                }
            }
            None if m.is_same => {}
            None => self.line(deep, "cx.pop_home();"),
        }
        if m.many {
            self.line(deep, "cx.leave();");
            self.line(deep - 1, "}");
        }
    }
}

/// The order that Rust would derive for a sort with these constructors, each with the number of its fields, told in pieces. What
/// Rust derives takes the square of their number to compile.
fn compared(sort: &str, cons: &[(String, usize)]) -> String {
    let (mut place, mut pieces, mut cases) = (String::new(), String::new(), String::new());
    for (k, (name, _)) in cons.iter().enumerate() {
        let _ = writeln!(place, "            {sort}::{name} {{ .. }} => {k},");
    }
    for (n, some) in cons.chunks(MANY).enumerate() {
        let _ = writeln!(cases, "            {n} => self.cmp_{n}(o),");
        let _ = writeln!(pieces, "    fn cmp_{n}(&self, o: &Self) -> ::std::cmp::Ordering {{\n        match (self, o) {{");
        for (name, many) in some.iter().filter(|a| a.1 > 0) {
            let of = |x: &str| (0..*many).map(|k| format!("{x}{k}")).collect::<Vec<_>>();
            let each: String = of("x").iter().zip(of("y")).map(|(x, y)| format!(".then_with(|| {x}.cmp({y}))")).collect();
            let _ = writeln!(pieces, "            ({sort}::{name}{}, {sort}::{name}{}) => ::std::cmp::Ordering::Equal{each},", list_of(&of("x")), list_of(&of("y")));
        }
        pieces += "            _ => ::std::cmp::Ordering::Equal,\n        }\n    }\n";
    }
    format!("impl {sort} {{
    fn place(&self) -> usize {{
        match self {{
{place}        }}
    }}
{pieces}}}
impl ::std::cmp::Ord for {sort} {{
    fn cmp(&self, o: &Self) -> ::std::cmp::Ordering {{
        let (a, b) = (self.place(), o.place());
        if a != b {{
            return a.cmp(&b);
        }}
        match a / {MANY} {{
{cases}            _ => ::std::cmp::Ordering::Equal,
        }}
    }}
}}
impl ::std::cmp::PartialOrd for {sort} {{
    fn partial_cmp(&self, o: &Self) -> Option<::std::cmp::Ordering> {{
        Some(self.cmp(o))
    }}
}}
impl ::std::cmp::PartialEq for {sort} {{
    fn eq(&self, o: &Self) -> bool {{
        self.cmp(o).is_eq()
    }}
}}
impl ::std::cmp::Eq for {sort} {{}}

")
}

impl<'s> Plan<'s> {
    pub fn new(soup: &'s Soup, homes: Vec<BTreeSet<Id>>, asked: Vec<Asked>, stages: Vec<Stage>, indexes: Vec<Index>, roots: Vec<Root>, questions: Vec<Question>) -> Plan<'s> {
        let mut met = Met::default();
        roots.iter().map(|r| r.asks).chain(questions.iter().map(|q| q.asks)).for_each(|k| met.ask(k, &asked, &stages));
        Plan { soup, homes, asked, stages, indexes, roots, questions, met, fates: RefCell::default() }
    }

    /// The communications of the model that no step has.
    pub fn never(&self) -> Vec<Never> {
        let used = self.met.asked.iter().flat_map(|k| self.asked[*k].made.iter().map(|(i, g)| (self.asked[*k].request.scope, *i, *g))).collect();
        never(self.soup, &used, &self.met.offers)
    }

    /// The scopes of which a step may be missing, for there an action is hidden that they may say more often than was looked for.
    pub fn unsaid(&self) -> Vec<(Span, Id)> {
        let all: BTreeSet<(usize, usize, Id)> = self.met.asked.iter().flat_map(|k| &self.asked[*k].unsaid).map(|(n, a)| (self.soup.scopes[*n].span, *a)).map(|(s, a)| (s.start, s.end, a)).collect();
        all.into_iter().map(|(start, end, a)| (Span { start, end }, a)).collect()
    }

    /// Whether a process at this place can ever have a share in something.
    fn is_live(&self, l: Id, place: usize) -> bool {
        self.soup.leaves[l].offers.iter().enumerate().any(|(j, o)| o.at == place && self.met.offers.contains(&(l, j)))
    }
    fn indexes(&self) -> impl Iterator<Item = (usize, &Index)> {
        let used: BTreeSet<usize> = self.met.indexes.values().flatten().copied().collect();
        used.into_iter().map(|k| (k, &self.indexes[k]))
    }
    fn is_twice(&self, asks: usize) -> bool {
        let mut met = Met::default();
        met.ask(asks, &self.asked, &self.stages);
        met.asked.iter().any(|k| self.asked[*k].twice)
    }
    /// An offer that would change its process, among those that answer a question.
    pub fn moves(&self, asks: usize) -> Option<Span> {
        let mut met = Met::default();
        met.ask(asks, &self.asked, &self.stages);
        met.offers.iter().map(|(l, j)| &self.soup.leaves[*l].offers[*j]).find(|o| !o.still).map(|o| o.span)
    }
    fn uses(&self, asks: usize) -> BTreeSet<Id> {
        let mut met = Met::default();
        met.ask(asks, &self.asked, &self.stages);
        met.offers.iter().map(|x| x.0).collect()
    }
    fn stamp(&self, uses: impl IntoIterator<Item = Id>) -> String {
        let uses: BTreeSet<Id> = uses.into_iter().collect();
        uses.iter().map(|l| format!("self.l{l}.stamp()")).reduce(|a, b| format!("{a}.max({b})")).unwrap_or_else(|| "0".into())
    }

    pub fn print(&self, m: &Module<'_>) -> String {
        // First what tells which changes there are.
        let (begins, plans) = (self.begins(m), self.plans(m));
        [self.types(m), begins, self.host(m), plans, self.install(m), self.search(m), self.as_process(m)].concat()
    }

    fn is(&self, l: Id, f: Fate) {
        self.fates.borrow_mut().insert((l, f));
    }
    fn leaves(&self) -> impl Iterator<Item = (Id, &'s Leaf)> {
        self.soup.leaves.iter().enumerate()
    }

    // What there is.

    fn types(&self, m: &Module<'_>) -> String {
        let derived = |is_large: bool| if is_large { "#[derive(Clone, Debug)]" } else { DERIVE };
        let is_large = m.core.acts.len() > MANY;
        let mut o = format!("{}\npub enum Action {{\n", derived(is_large));
        for (act, name) in m.core.acts.iter().zip(&m.acts) {
            let _ = writeln!(o, "    {},", m.with_fields(name, &act.sorts));
        }
        o += "}\n\n";
        if is_large {
            o += &compared("Action", &m.acts.iter().cloned().zip(m.core.acts.iter().map(|a| a.sorts.len())).collect::<Vec<_>>());
        }
        for (l, leaf) in self.leaves() {
            let _ = writeln!(o, "/// `{}`\n{DERIVE}\nenum Place{l} {{", leaf.name);
            for (k, vars) in leaf.places.iter().enumerate() {
                let _ = writeln!(o, "    {},", m.with_fields(&format!("P{k}"), &m.core.sorts_of(vars)));
            }
            let _ = writeln!(o, "}}\nimpl rt::soup::Placed for Place{l} {{\n    const PLACES: usize = {};\n    fn place(&self) -> usize {{\n        match self {{", leaf.places.len());
            for k in 0..leaf.places.len() {
                let _ = writeln!(o, "            Place{l}::P{k} {{ .. }} => {k},");
            }
            o += "        }\n    }\n}\n\n";
        }
        // A sort for each kind of process, for the same reason.
        let kinds: BTreeSet<Id> = self.met.offers.iter().map(|x| x.0).collect();
        for l in &kinds {
            let moves: Vec<(String, Vec<Sort>)> = self.met.offers.range((*l, 0)..(*l + 1, 0)).map(|(_, j)| (format!("O{j}"), m.core.sorts_of(&self.soup.leaves[*l].offers[*j].keeps()))).collect();
            let is_large = moves.len() > MANY;
            let _ = writeln!(o, "{}\nenum Moves{l} {{", derived(is_large));
            for (name, sorts) in &moves {
                let _ = writeln!(o, "    {name}(u32{}),", sorts.iter().map(|s| format!(", {}", m.sort(s))).collect::<String>());
            }
            o += "}\n";
            if is_large {
                o += &compared(&format!("Moves{l}"), &moves.into_iter().map(|(name, sorts)| (name, 1 + sorts.len())).collect::<Vec<_>>());
            }
        }
        let _ = writeln!(o, "\n/// Who takes part in a step, and what it found.\n{DERIVE}\nenum Move {{");
        for l in &kinds {
            let _ = writeln!(o, "    M{l}(Moves{l}),");
        }
        o += "}\n";
        o += "type Cx<'a> = rt::soup::Search<'a, Move, Action>;\n\n/// What a step puts in place: a scope, a process that was there, a process that begins.\n#[derive(Debug)]\nenum New {\n    H(u32, rt::soup::Where),\n";
        for (l, f) in self.fates.borrow().iter() {
            match f {
                Fate::Born => drop(writeln!(o, "    B{l}(rt::soup::Where, Place{l}),")),
                Fate::Becomes => drop(writeln!(o, "    S{l}(u32, Place{l}),")),
                Fate::Gone => {}
            }
        }
        o += "}\n\n#[derive(Clone)]\nstruct Soup {\n";
        for (l, _) in self.leaves() {
            let _ = writeln!(o, "    l{l}: rt::soup::{}<Place{l}>,", if self.soup.leaves[l].most == Some(1) { "Solo" } else { "Pool" });
        }
        for (k, i) in self.indexes() {
            let _ = writeln!(o, "    i{k}: rt::soup::Index<{}>,", self.key(m, i));
        }
        o += "    homes: rt::soup::Homes,\n    /// Those that can do nothing any more, and have not ended.\n    stuck: u64,\n    births: u64,\n    clock: u64,\n}\n\n#[derive(Clone)]\npub struct State {\n    it: Soup,\n    room: rt::soup::Room<Move, Action>,\n    change: rt::soup::Change<New>,\n}\n\n";
        let all: Vec<String> = self.leaves().map(|(l, _)| format!("l{l}")).chain(["homes".into(), "stuck".into()]).collect();
        let eq: Vec<String> = all.iter().map(|f| format!("self.it.{f} == o.it.{f}")).collect();
        let cmp: String = all.iter().map(|f| format!(".then_with(|| self.it.{f}.cmp(&o.it.{f}))")).collect();
        let shown: String = all.iter().map(|f| format!(".field({f:?}, &self.it.{f})")).collect();
        let _ = writeln!(
            o,
            "// The rest of a state follows from these, or has no meaning.\nimpl ::std::cmp::PartialEq for State {{\n    fn eq(&self, o: &Self) -> bool {{\n        {}\n    }}\n}}\nimpl ::std::cmp::Eq for State {{}}\n\
            impl ::std::cmp::PartialOrd for State {{\n    fn partial_cmp(&self, o: &Self) -> Option<::std::cmp::Ordering> {{\n        Some(self.cmp(o))\n    }}\n}}\n\
            impl ::std::cmp::Ord for State {{\n    fn cmp(&self, o: &Self) -> ::std::cmp::Ordering {{\n        ::std::cmp::Ordering::Equal{cmp}\n    }}\n}}\n\
            impl ::std::fmt::Debug for State {{\n    fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {{\n        f.debug_struct(\"State\"){shown}.finish()\n    }}\n}}\n",
            eq.join(" && ")
        );
        o
    }

    // How it begins, and what a step does.

    fn begins(&self, m: &Module<'_>) -> String {
        let mut b = Body::new(m, Scope::without(OWN));
        b.again = true;
        b.line(1, "pub fn initial() -> rt::Ran<Self> {");
        let fields = self.leaves().map(|(l, _)| format!("l{l}")).chain(self.indexes().map(|(k, _)| format!("i{k}")));
        let all: String = fields.chain(["homes".into()]).map(|f| format!("{f}: Default::default(), ")).collect();
        b.line(2, &format!("let mut it = Soup {{ {all}stuck: 0, births: 1, clock: 0 }};"));
        b.line(2, &format!("it.homes.add({}, 0);", self.soup.root));
        b.line(2, "let mut change = rt::soup::Change::default();");
        self.plant(&mut b, &self.soup.begins, "rt::soup::Where::Is(0)", None, 2);
        b.line(2, "it.install(&mut change);");
        b.line(2, "Ok(State { it, room: Default::default(), change })");
        b.line(1, "}");
        "impl State {\n".to_string() + &b.text
    }

    /// `own`: the kind of the process that makes the step, as long as we are in its scope.
    fn plant(&self, b: &mut Body<'_, '_>, p: &Plant, home: &str, own: Option<Id>, deep: usize) {
        match p {
            Plant::Leaf(l, args) => {
                if !self.is_live(*l, 0) {
                    return b.line(deep, "change.stuck += 1;");
                }
                let args: Vec<E> = self.soup.leaves[*l].begins.iter().map(|k| args[*k].clone()).collect();
                let next = format!("let next = Place{l}::P0{};", terms(b, &args));
                b.line(deep, &next);
                self.is(*l, Fate::Born);
                let born = format!("change.new.push(New::B{l}({home}, next))");
                if own == Some(*l) {
                    self.is(*l, Fate::Becomes);
                    b.line(deep, "match own.take() {");
                    b.line(deep + 1, "Some(_) if next == m.it => {}");
                    b.line(deep + 1, &format!("Some(one) => change.new.push(New::S{l}(one, next)),"));
                    b.line(deep + 1, &format!("None => {born},"));
                    b.line(deep, "}");
                } else {
                    b.line(deep, &format!("{born};"));
                }
            }
            Plant::Scope(k, inner) => {
                let w = b.unused("w");
                b.line(deep, &format!("let {w} = change.home();"));
                b.line(deep, &format!("change.new.push(New::H({k}, {home}));"));
                self.plant(b, inner, &w, None, deep);
            }
            Plant::Both(x, y) => {
                self.plant(b, x, home, own, deep);
                self.plant(b, y, home, own, deep);
            }
            Plant::If(c, x, y) => {
                let c = b.own(c);
                b.line(deep, &format!("if {} {{", bare(&c)));
                b.within(|b| self.plant(b, x, home, own, deep + 1));
                b.line(deep, "} else {");
                b.within(|b| self.plant(b, y, home, own, deep + 1));
                b.line(deep, "}");
            }
            Plant::Let(i, e, inner) => {
                b.all(&[Do::Let(*i, e.clone())], deep);
                self.plant(b, inner, home, own, deep);
            }
        }
    }

    fn plans(&self, m: &Module<'_>) -> String {
        let mut o = "
    /// What the step of these makes new, worked out from the state as it is.
    fn plans(&self, moves: &[Move], change: &mut rt::soup::Change<New>) -> rt::Ran<()> {
".to_string();
        let work: Vec<(Id, usize)> = self.met.offers.iter().copied().filter(|(l, j)| !self.soup.leaves[*l].offers[*j].still).collect();
        // One function of many thousands of cases takes the Rust compiler very long: then each kind of process has its own.
        let is_large = work.len() > MANY;
        let mut apart = String::new();
        let kinds: BTreeSet<Id> = self.met.offers.iter().map(|x| x.0).collect();
        let parts: Vec<&[(Id, usize)]> = work.chunk_by(|a, b| a.0 == b.0).collect();
        if !work.is_empty() {
            o += "        for one in moves {\n            match one {\n";
            for part in &parts {
                let l = part[0].0;
                let mut each: String = part.iter().map(|(l, j)| self.after(m, *l, *j)).collect();
                if part.len() < self.met.offers.range((l, 0)..(l + 1, 0)).count() {
                    each += "                _ => {}\n";
                }
                if is_large {
                    let _ = writeln!(o, "                Move::M{l}(one) => self.plans_{l}(one, change)?,");
                    let _ = writeln!(apart, "    fn plans_{l}(&self, one: &Moves{l}, change: &mut rt::soup::Change<New>) -> rt::Ran<()> {{\n        for one in [one] {{\n            match one {{\n{each}            }}\n        }}\n        Ok(())\n    }}");
                } else {
                    let _ = writeln!(o, "                Move::M{l}(one) => match one {{\n{each}                }},");
                }
            }
            if parts.len() < kinds.len() {
                o += "                _ => {}\n";
            }
            o += "            }\n        }\n";
        }
        o + "        Ok(())\n    }\n" + &apart
    }

    fn install(&self, m: &Module<'_>) -> String {
        let is_indexed = |l: Id| self.met.indexes.contains_key(&l);
        let was = |l: Id, one: &str| if is_indexed(l) { format!(" let was = self.keys{l}({one});") } else { String::new() };
        let (mut new, mut outs) = (String::new(), String::new());
        for (l, f) in self.fates.borrow().iter() {
            let (l, was, put) = (*l, was(*l, if *f == Fate::Born { "u32::MAX" } else { "one" }), if is_indexed(*l) { format!(" self.put{l}(one, was);") } else { String::new() });
            let _ = match f {
                Fate::Born => writeln!(new, "                New::B{l}(home, it) => {{{was} let one = self.l{l}.is_born(home.of(&change.made), it, &mut self.homes, &mut self.births, self.clock);{put} }}"),
                Fate::Becomes => writeln!(new, "                New::S{l}(one, it) => {{{was} self.l{l}.becomes(one, it, self.clock);{put} }}"),
                Fate::Gone => writeln!(outs, "                {l} => {{{was} self.l{l}.is_gone(one, &mut self.homes, self.clock);{put} }}"),
            };
        }
        let mut o = format!("
    /// Nothing here can fail.
    fn install(&mut self, change: &mut rt::soup::Change<New>) {{
        self.clock += 1;
        for new in change.new.drain(..) {{
            match new {{
                New::H(kind, home) => change.made.push(self.homes.add(kind, home.of(&change.made))),
{new}            }}
        }}
        for &(kind, one) in &change.outs {{
            match kind {{
{outs}                _ => {{}}
            }}
        }}
        for i in change.made.iter().rev() {{
            self.homes.is_idle(*i);
        }}
        self.stuck += change.stuck;
        change.clear();
    }}
");
        for (l, _) in self.leaves().filter(|(l, _)| is_indexed(*l)) {
            o += &self.put(m, l);
        }
        o
    }

    /// The pattern of a place, with the names of its variables.
    fn place(&self, b: &mut Body<'_, '_>, l: Id, at: usize) -> String {
        let names = b.names(&self.soup.leaves[l].places[at], true);
        format!("Place{l}::P{at}{}", list_of(&names))
    }

    fn after(&self, m: &Module<'_>, l: Id, j: usize) -> String {
        let o = &self.soup.leaves[l].offers[j];
        let mut b = Body::new(m, Scope::without(OWN));
        b.again = true;
        let kept: String = b.names(&o.keeps(), true).iter().map(|n| format!(", {n}")).collect();
        b.line(4, &format!("Moves{l}::O{j}(one{kept}) => {{"));
        b.line(5, "let one = *one;");
        let gone = |b: &mut Body<'_, '_>, deep, is_stuck| {
            self.is(l, Fate::Gone);
            b.line(deep, &format!("change.outs.push(({l}, one));"));
            if is_stuck {
                b.line(deep, "change.stuck += 1;");
            }
        };
        match &o.after {
            After::End => gone(&mut b, 5, false),
            After::Go(k, _) if !self.is_live(l, *k) => gone(&mut b, 5, true),
            after => {
                b.line(5, &format!("let Some(m) = self.l{l}.get(one) else {{ continue }};"));
                let place = self.place(&mut b, l, o.at);
                b.line(5, &format!("let {place} = &m.it else {{ continue }};"));
                match after {
                    After::Go(k, v) => {
                        let next = format!("let next = Place{l}::P{k}{};", terms(&mut b, v));
                        b.line(5, &next);
                        self.is(l, Fate::Becomes);
                        b.line(5, "if next != m.it {");
                        b.line(6, &format!("change.new.push(New::S{l}(one, next));"));
                        b.line(5, "}");
                    }
                    After::Plant(p) => {
                        b.line(5, "let mut own = Some(one);");
                        self.plant(&mut b, p, "rt::soup::Where::Is(m.home)", Some(l), 5);
                        b.line(5, "if let Some(one) = own {");
                        gone(&mut b, 6, false);
                        b.line(5, "}");
                    }
                    After::End => {}
                }
            }
        }
        b.line(4, "}");
        b.text
    }

    /// Under which key each index has a process, and what is to be done when that changes.
    fn put(&self, m: &Module<'_>, l: Id) -> String {
        let (mut o, mut types, mut puts, mut keys) = (String::new(), String::new(), String::new(), String::new());
        for (n, (k, i)) in self.met.indexes[&l].iter().map(|k| (*k, &self.indexes[*k])).enumerate() {
            let offer = &self.soup.leaves[l].offers[i.offer];
            let vars = &self.soup.leaves[l].places[offer.at];
            let mut b = Body::new(m, Scope::without(OWN));
            b.again = true;
            let place = self.place(&mut b, l, offer.at);
            b.line(0, "");
            b.line(1, &format!("fn key{k}(m: &rt::soup::Member<Place{l}>) -> rt::Ran<Option<{}>> {{", self.key(m, i)));
            b.line(2, &format!("let {place} = &m.it else {{ return Ok(None) }};"));
            for g in offer.guards.iter().filter(|g| free(g).iter().all(|i| vars.contains(i))) {
                let l = format!("if !({}) {{ return Ok(None); }}", b.own(g));
                b.line(2, &l);
            }
            let by: Vec<String> = i.by.iter().map(|(n, a)| b.own(&offer.says[*n].1[*a])).collect();
            let key: String = i.home.then(|| "m.home".to_string()).into_iter().chain(by).map(|s| s + ", ").collect();
            b.line(2, &format!("Ok(Some(({key})))"));
            b.line(1, "}");
            o += &b.text;
            types += &format!("rt::Ran<Option<{}>>, ", self.key(m, i));
            keys += &format!("m.map_or(Ok(None), Self::key{k}), ");
            let _ = writeln!(puts, "        self.i{k}.change(one, was.{n}, is.{n});");
        }
        o + &format!("
    fn keys{l}(&self, one: u32) -> ({types}) {{
        let m = self.l{l}.get(one);
        ({keys})
    }}
    fn put{l}(&mut self, one: u32, was: ({types})) {{
        let is = self.keys{l}(one);
{puts}    }}
")
    }
    fn key(&self, m: &Module<'_>, i: &Index) -> String {
        let sorts = i.by.iter().map(|(n, a)| m.sort(&self.soup.leaves[i.leaf].offers[i.offer].says[*n].1[*a].sort));
        let key: String = i.home.then(|| "u32".to_string()).into_iter().chain(sorts).map(|s| s + ", ").collect();
        format!("({key})")
    }

    // The search.

    fn search(&self, m: &Module<'_>) -> String {
        let asked: String = self.met.asked.iter().map(|k| self.request(m, *k)).collect();
        let stages: String = self.met.stages.iter().map(|s| self.stage(m, *s)).collect();
        asked + &stages + "}\n\n"
    }

    /// `(&self, cx, h, who waits, the values known, k)`: true when a step was accepted.
    fn head(&self, b: &mut Body<'_, '_>, name: &str, home: bool, half: &[Half], marks: usize, known: &[Id], k: String) {
        let half: Vec<String> = half.iter().enumerate().map(|(p, h)| match h {
            Half::Leaf(..) => format!("{}: u32, ", b.unused(&format!("p{p}"))),
            Half::Scope(asks, ..) => format!("{}: {}, ", b.unused(&format!("p{p}")), self.rest(b.m, &self.asked[*asks])),
        }).collect();
        let marks: String = (0..marks).map(|q| format!("{}: u32, ", b.unused(&format!("q{q}")))).collect();
        let known: String = known.iter().map(|i| format!("{}: {}, ", b.name(*i, true), lent(b.m, *i))).collect();
        let home = if home { "h: u32, " } else { "" };
        b.line(1, &format!("fn {name}(&self, cx: {CX}, {home}{}{marks}{known}k: {k}) -> rt::Ran<bool> {{", half.concat()));
    }
    /// Whoever asks, as it is told of what is found: all the values of the label.
    fn asker(&self, m: &Module<'_>, a: &Asked) -> String {
        let label: String = a.label.iter().map(|i| format!(", {}", lent(m, *i))).collect();
        format!("&mut dyn FnMut({CX}, u32{label}) -> rt::Ran<bool>")
    }
    /// The same where it has to tell some of them: it is given the others, and a way to go on.
    fn first_asker(&self, m: &Module<'_>, a: &Asked) -> String {
        let label: String = a.first().map(|i| format!(", {}", lent(m, i))).collect();
        format!("&mut dyn FnMut({CX}, u32{label}, {}) -> rt::Ran<bool>", self.rest(m, a))
    }
    fn rest(&self, m: &Module<'_>, a: &Asked) -> String {
        let later: String = a.later.iter().map(|i| format!(", {}", lent(m, *i))).collect();
        format!("&mut dyn FnMut({CX}{later}, {}) -> rt::Ran<bool>", self.asker(m, a))
    }
    fn asker_of(&self, m: &Module<'_>, a: &Asked, is_told: bool) -> String {
        if a.later.is_empty() || is_told { self.asker(m, a) } else { self.first_asker(m, a) }
    }

    fn request(&self, m: &Module<'_>, k: usize) -> String {
        let a = &self.asked[k];
        let mut b = Body::new(m, Scope::without(OWN));
        self.head(&mut b, &format!("r{k}"), a.request.home, &[], 0, &a.known, self.asker_of(m, a, false));
        for (n, s) in a.begins.iter().enumerate() {
            let call = self.call(&mut b, s, &[]);
            self.under(&mut b, a.begins.len() > 1, n, 2, |b, deep| {
                b.line(deep, &format!("if {call}? {{"));
                b.line(deep + 1, "return Ok(true);");
                b.line(deep, "}");
            });
        }
        b.line(2, "Ok(false)");
        b.line(1, "}");
        b.text
    }
    fn call(&self, b: &mut Body<'_, '_>, c: &Call, marks: &[usize]) -> String {
        let (s, stage) = (c.stage, &self.stages[c.stage]);
        let home: String = stage.home.then(|| "h, ".to_string()).into_iter().chain(stage.half.iter().enumerate().map(|(p, h)| match h {
            Half::Leaf(..) => format!("p{p}, "),
            Half::Scope(..) => format!("&mut *p{p}, "),
        })).chain(marks.iter().map(|q| format!("q{q}, "))).collect();
        let known: String = c.args.iter().map(|i| b.refer(&b.m.core.read(*i, Span::default())) + ", ").collect();
        format!("self.s{s}(cx, {home}{known}&mut *k)")
    }
    /// One of several alternatives, under its own key.
    fn under(&self, b: &mut Body<'_, '_>, many: bool, key: usize, deep: usize, work: impl FnOnce(&mut Body<'_, '_>, usize)) {
        if !many {
            return work(b, deep);
        }
        b.line(deep, &format!("if cx.enter({key}) {{"));
        b.within(|b| work(b, deep + 1));
        b.line(deep + 1, "cx.leave();");
        b.line(deep, "}");
    }

    fn stage(&self, m: &Module<'_>, k: usize) -> String {
        let s = &self.stages[k];
        let mut b = Body::new(m, Scope::without(OWN));
        b.again = true;
        self.head(&mut b, &format!("s{k}"), s.home, &s.half, s.marks, &s.known, self.asker_of(m, &self.asked[s.request], s.is_told));
        let many = s.alts.len() + s.also.iter().len() + s.more.len() > 1;
        for (n, a) in s.alts.iter().enumerate() {
            self.under(&mut b, many, n, 2, |b, deep| {
                b.within(|b| match &a.who {
                    Who::Leaf { .. } => self.leaf(b, s, a, deep),
                    Who::Scope { .. } => self.scope(b, s, a, deep),
                    Who::Told { which, asks, given } => {
                        let given: String = given.iter().map(|i| b.refer(&m.core.read(*i, Span::default())) + ", ").collect();
                        let rest = ", _".repeat(self.asked[*asks].label.len());
                        b.line(deep, &format!("if p{which}(cx, {given}&mut |cx, _{rest}| {{"));
                        self.goes_on(b, s, a, deep);
                    }
                    Who::Asker(takes) => {
                        let first: String = self.asked[s.request].first().map(|i| b.refer(&m.core.read(i, Span::default())) + ", ").collect();
                        let mut same = vec![];
                        let names: String = takes.iter().map(|(i, is_known)| {
                            if !is_known {
                                return b.name(*i, true) + ", ";
                            }
                            let x = b.unused("x");
                            same.push(format!("{x} != {}", b.refer(&m.core.read(*i, Span::default()))));
                            x + ", "
                        }).collect();
                        b.line(deep, &format!("if k(cx, h, {first}&mut |cx, {names}k| {{"));
                        if !same.is_empty() {
                            b.line(deep + 1, &format!("if {} {{ return Ok(false); }}", same.join(" || ")));
                        }
                        self.goes_on(b, s, a, deep);
                    }
                })
            });
        }
        let beside = s.also.iter().map(|n| (n, &s.also_marks[..])).chain(s.more.iter().map(|(n, marks)| (n, &marks[..])));
        for (i, (n, marks)) in beside.enumerate() {
            let call = self.call(&mut b, n, marks);
            self.under(&mut b, many, s.alts.len() + i, 2, |b, deep| {
                b.line(deep, &format!("if {call}? {{"));
                b.line(deep + 1, "return Ok(true);");
                b.line(deep, "}");
            });
        }
        b.line(2, "Ok(false)");
        b.line(1, "}");
        b.text
    }

    /// With no other than those who take part already.
    fn goes_on(&self, b: &mut Body<'_, '_>, s: &Stage, a: &Alt, deep: usize) {
        let code = self.found(b.m, s, a, Meet { is_same: true, home: true, ..Meet::default() });
        b.within(|b| b.all(&code, deep + 1));
        b.line(deep + 1, "Ok(false)");
        b.line(deep, "})? {");
        b.line(deep + 1, "return Ok(true);");
        b.line(deep, "}");
    }

    /// What is done when a participant is found.
    fn found(&self, m: &Module<'_>, s: &Stage, a: &Alt, meet: Meet) -> Vec<Do> {
        let mut half: Vec<Waits> = s.half.iter().enumerate().map(|(p, h)| if matches!(h, Half::Leaf(..)) { Waits::Process(p) } else { Waits::Scope(p) }).collect();
        match &a.who {
            Who::Leaf { part: Turn::First, .. } => half.push(Waits::ThisProcess),
            Who::Scope { asks, .. } if !self.asked[*asks].later.is_empty() => half.push(Waits::ThisScope),
            Who::Leaf { part: Turn::Last(n), .. } | Who::Told { which: n, .. } => drop(half.remove(*n)),
            _ => {}
        }
        let meet = Meet { half, marks: a.marks.clone(), ..meet };
        let read = |i: &Id| m.core.read(*i, Span::default());
        match &a.then {
            Go::Stage(c) => vec![Do::Meets(Box::new(Meet { then: Some(c.stage), home: self.stages[c.stage].home, with: c.args.iter().map(read).collect(), ..meet }))],
            Go::Done(all) => {
                let done = Do::Meets(Box::new(Meet { with: self.asked[s.request].label.iter().map(read).collect(), ..meet }));
                all.iter().rev().fold(vec![done], |then, e| vec![Do::If(e.clone(), then, vec![])])
            }
        }
    }

    fn leaf(&self, b: &mut Body<'_, '_>, s: &Stage, a: &Alt, mut deep: usize) {
        let Who::Leaf { leaf: l, offer: j, index, again, part, far, .. } = &a.who else { unreachable!("asked for a leaf") };
        let (leaf, m) = (&self.soup.leaves[*l], b.m);
        let o = &leaf.offers[*j];
        let was_half = if let Turn::Last(n) = part { Some(n) } else { None };
        let keyed = index.as_ref().is_some_and(|(k, _)| self.indexes[*k].home);
        if let Some(n) = was_half {
            b.line(deep, &format!("let one = p{n};"));
            b.line(deep, &format!("if let Some(m) = self.l{l}.get(one) {{"));
        }
        let from = match index {
            Some((k, by)) => {
                let by: Vec<String> = by.iter().map(|i| b.own(&m.core.read(*i, o.span))).collect();
                let key: String = keyed.then(|| "h".to_string()).into_iter().chain(by).map(|s| s + ", ").collect();
                format!("i{k}.look(({key}), ")
            }
            None => format!("l{l}.look("),
        };
        if was_half.is_none() {
            b.line(deep, &format!("for one in self.{from}cx.from()) {{"));
            b.line(deep + 1, &format!("let Some(m) = self.l{l}.get(one) else {{ continue }};"));
        }
        deep += 1;
        let place = self.place(b, *l, o.at);
        if was_half.is_some() {
            return self.at_place(b, s, a, &place, deep);
        }
        b.line(deep, &format!("let {place} = &m.it else {{ continue }};"));
        let elsewhere = if s.home && !keyed && !self.soup.scopes[leaf.scope].one { "m.home != h || " } else { "" };
        if a.needs > 0 {
            let here = if s.home && !keyed { "m.home == h && " } else { "" };
            b.line(deep, &format!("let is_here = |k: &u32| self.l{l}.get(*k).is_some_and(|m| {here}matches!(m.it, Place{l}::P{} {{ .. }}));", o.at));
            b.line(deep, &format!("if self.{from}one as u64 + 1).filter(is_here).nth({}).is_none() {{ break; }}", a.needs - 1));
        }
        let beyond: String = a.beyond.iter().map(|q| format!("one <= q{q} || ")).collect();
        if let Some((is, e)) = far {
            let t = b.many_times(|b| b.before(free(e), |b| b.own(e)));
            b.line(deep, &format!("if {}matches!((|| -> rt::Ran<bool> {{ Ok({t}) }})(), Ok(false)) {{ continue; }}", if *is { "" } else { "!" }));
        }
        b.line(deep, &format!("if {elsewhere}{beyond}!cx.may({l}, one, m.birth, {again}) || !cx.enter(one as u64) {{ continue; }}"));
        if !s.home {
            b.line(deep, "let h = m.home;");
        }
        self.choices(b, s, a, deep);
        b.line(deep, "cx.leave();");
        b.line(deep - 1, "}");
    }
    /// One who takes part already is told the rest.
    fn at_place(&self, b: &mut Body<'_, '_>, s: &Stage, a: &Alt, place: &str, deep: usize) {
        b.line(deep, &format!("if let {place} = &m.it {{"));
        self.choices(b, s, a, deep + 1);
        b.line(deep, "}");
        b.line(deep - 1, "}");
    }
    /// Every choice of values with which this one can take part.
    fn choices(&self, b: &mut Body<'_, '_>, s: &Stage, a: &Alt, deep: usize) {
        let Who::Leaf { leaf: l, offer: j, open, finds, part, .. } = &a.who else { unreachable!("asked for a leaf") };
        let (m, o) = (b.m, &self.soup.leaves[*l].offers[*j]);
        let many = !finds.iter().all(is_one);
        if many {
            b.line(deep, "let mut n = 0;");
        }
        let is_half = *part == Turn::First;
        let keeps = o.keeps().iter().map(|i| m.core.read(*i, o.span)).collect();
        let hidden = if is_half { vec![] } else { o.hidden.clone() };
        let meet = Meet { hidden, keeps: Some((*l, *j, if is_half { vec![] } else { keeps }, o.span)), is_half, was_half: matches!(part, Turn::Last(_)), many, home: true, ..Meet::default() };
        let tells = a.tells.iter().map(|(i, e)| Do::Let(*i, e.clone()));
        let then: Vec<Do> = tells.chain(self.found(m, s, a, meet)).collect();
        let code = b.low.finds(finds, open, &[], then, o.span);
        b.within(|b| b.all(&code, deep));
    }

    fn scope(&self, b: &mut Body<'_, '_>, s: &Stage, a: &Alt, mut deep: usize) {
        let Who::Scope { scope: n, asks, given, tells, again } = &a.who else { unreachable!("asked for a scope") };
        let (m, one, asked) = (b.m, self.soup.scopes[*n].one, &self.asked[*asks]);
        let given: String = given.iter().map(|i| b.refer(&m.core.read(*i, Span::default())) + ", ").collect();
        // A value that it tells twice is compared.
        let (mut names, mut same, mut told): (Vec<String>, Vec<String>, BTreeSet<Id>) = (vec![], vec![], BTreeSet::new());
        let first: Vec<Option<String>> = tells.iter().map(|t| t.filter(|i| told.insert(*i)).map(|i| b.name(i, true))).collect();
        for (t, name) in tells.iter().zip(first) {
            names.push(match (t, name) {
                (_, Some(n)) => n,
                (Some(i), None) => {
                    let again = b.unused("x");
                    same.push(format!("{again} != {}", b.scope.of[i].text));
                    again
                }
                (None, None) => "_".into(),
            });
        }
        if !asked.later.is_empty() {
            names.push("rest".into());
        }
        let names: String = names.iter().map(|n| format!(", {n}")).collect();
        let was = if *again && !one { "cx.has_home(i)" } else { "" };
        let mut no: Vec<String> = same;
        no.extend(a.beyond.iter().map(|q| format!("i <= q{q}")));
        let home = asked.request.home;
        if home {
            let of = if s.home { format!("of({n}, h, cx.from())") } else { format!("all_of({n})") };
            b.line(deep, &format!("for i in self.homes.{of} {{"));
            deep += 1;
            let key = if s.home { "i as u64" } else { "(self.homes.up(i).0 as u64) << 32 | i as u64" };
            let was = if was.is_empty() { String::new() } else { format!("{was} || ") };
            b.line(deep, &format!("if {was}!cx.enter({key}) {{ continue; }}"));
        } else if !was.is_empty() {
            no.push(was.into());
        }
        let at = if home { "i, " } else { "" };
        let inner = if home { "_" } else { "i" };
        b.line(deep, &format!("if self.r{asks}(cx, {at}{given}&mut |cx, {inner}{names}| {{"));
        if !s.home {
            b.line(deep + 1, "let (h, kind) = self.homes.up(i);");
        } else if !home && !one {
            b.line(deep + 1, "let (home, kind) = self.homes.up(i);");
            no.insert(0, "home != h".into());
        }
        if self.homes[*n].len() > 1 && (!s.home || !home && !one) {
            no.insert(0, format!("kind != {}", self.asked[s.request].request.scope));
        }
        if !no.is_empty() {
            b.line(deep + 1, &format!("if {} {{ return Ok(false); }}", no.join(" || ")));
        }
        let meet = Meet { home: true, ..Meet::default() };
        let code = self.found(m, s, a, meet);
        b.within(|b| b.all(&code, deep + 1));
        b.line(deep + 1, "Ok(false)");
        b.line(deep, "})? {");
        b.line(deep + 1, "return Ok(true);");
        b.line(deep, "}");
        if home {
            b.line(deep, "cx.leave();");
            b.line(deep - 1, "}");
        }
    }

    // The whole, for who runs it.

    fn host(&self, m: &Module<'_>) -> String {
        let mut o = "
    /// Every process has ended.
    pub fn terminated(&self) -> bool {
        self.it.homes.holds_none() && self.it.stuck == 0
    }

    /// Visit enabled alternatives until the pure selector accepts one.
    /// Empty labels denote tau. The second slice indexes AT, by the kinds of the participants.
    /// False means no selection. External effects belong after Ok(true).
    pub fn select(&mut self, mut accept: impl FnMut(&[Action], &[usize]) -> bool) -> rt::Ran<bool> {
        self.step(None, None, &mut accept)
    }

    /// Try exactly one host offer. False leaves both state and input with the caller.
    pub fn receive(&mut self, input: &Action, mut accept: impl FnMut(&[Action], &[usize]) -> bool) -> rt::Ran<bool> {
        self.step(Some(input), None, &mut accept)
    }

    fn step(&mut self, input: Option<&Action>, cursor: Option<&mut rt::steps::Cursor>, accept: &mut rt::soup::Accept<'_, Action>) -> rt::Ran<bool> {
        let mut cx = rt::soup::Search::new(&mut self.room, self.it.births, cursor, accept);
        if !self.it.look(&mut cx, input)? {
            return Ok(false);
        }
        self.change.clear();
        self.it.plans(&self.room.moves, &mut self.change)?;
        self.it.install(&mut self.change);
        Ok(true)
    }
".to_string();
        for q in &self.questions {
            let mut b = Body::new(m, Scope::without(OWN));
            let sorts = &m.core.acts[q.act].sorts;
            let last = m.sort(&sorts[sorts.len() - 1]);
            let params: String = sorts[..sorts.len() - 1].iter().enumerate().map(|(k, s)| format!(", x{k}: &{}", m.sort(s))).collect();
            b.line(0, "");
            b.line(1, &format!("/// The last value that `{}` would say after these. It changes nothing.", m.core.acts[q.act].name));
            b.line(1, &format!("pub fn {}(&self{params}) -> rt::Ran<Option<{last}>> {{", q.name));
            b.line(2, &format!("let mut found: Option<{last}> = None;"));
            b.line(2, "let mut room = Default::default();");
            b.line(2, "let mut accept = |_: &[Action], _: &[usize]| false;");
            b.line(2, "let mut cx = rt::soup::Search::new(&mut room, self.it.births, None, &mut accept);");
            let args: String = (0..sorts.len() - 1).map(|k| format!("x{k}, ")).collect();
            let rest = "_, ".repeat(sorts.len() - 1);
            b.line(2, &format!("self.it.r{}(&mut cx, {args}&mut |_, _, {rest}x| {{", q.asks));
            b.line(3, &format!("if found.as_ref().is_some_and(|f| f != x) {{ return rt::stop(rt::What::TwoSteps, {}); }}", m.at(m.core.acts[q.act].span)));
            b.line(3, "found = Some(x.clone());");
            b.line(3, "Ok(false)");
            b.line(2, "})?;");
            b.line(2, "Ok(found)");
            b.line(1, "}");
            o += &b.text;
        }
        o += &format!("}}\n\nimpl Soup {{\n    fn look(&self, cx: {CX}, input: Option<&Action>) -> rt::Ran<bool> {{\n        match input {{\n            None => {{\n");
        let own: Vec<(usize, &Root)> = self.roots.iter().enumerate().filter(|(_, r)| r.input.is_none()).collect();
        let mut apart = String::new();
        for (k, some) in own.chunks(MANY).enumerate() {
            let mut text = String::new();
            for (n, r) in some {
                let _ = writeln!(text, "                let stamp = {};\n                if cx.open({n}, stamp) {{", self.stamp(self.uses(r.asks)));
                text += &self.whole(m, r, "");
                let _ = writeln!(text, "                    cx.close({n}, stamp);\n                }}");
            }
            if own.len() > MANY {
                let _ = writeln!(o, "                if self.look_{k}(cx)? {{\n                    return Ok(true);\n                }}");
                let _ = writeln!(apart, "    fn look_{k}(&self, cx: {CX}) -> rt::Ran<bool> {{\n{text}        Ok(false)\n    }}");
            } else {
                o += &text;
            }
        }
        o += "            }\n";
        for act in self.heard() {
            let names: Vec<String> = (0..m.core.acts[act].sorts.len()).map(|k| format!("x{k}")).collect();
            let args: String = names.iter().map(|n| n.clone() + ", ").collect();
            let _ = writeln!(o, "            Some(Action::{}{}) => {{", m.acts[act], list_of(&names));
            for (n, r) in self.roots.iter().enumerate().filter(|(_, r)| r.input.is_some_and(|k| r.label[k] == act)) {
                let _ = writeln!(o, "                if cx.enter({n}) {{");
                o += &self.whole(m, r, &args);
                o += "                    cx.leave();\n                }\n";
            }
            o += "            }\n";
        }
        o + "            #[allow(unreachable_patterns)]\n            _ => {}\n        }\n        Ok(false)\n    }\n" + &apart
    }
    fn heard(&self) -> BTreeSet<Id> {
        self.roots.iter().filter_map(|r| r.input.map(|k| r.label[k])).collect()
    }
    /// Ask for a joint action of the whole, and offer what is found to who chooses.
    fn whole(&self, m: &Module<'_>, r: &Root, args: &str) -> String {
        let mut b = Body::new(m, Scope::without(OWN));
        b.again = true;
        let names: String = b.names(&self.asked[r.asks].label, true).iter().map(|n| format!(", {n}")).collect();
        b.line(5, &format!("if self.r{}(cx, {args}&mut |cx, _{names}| {{", r.asks));
        b.line(6, "cx.room.label.clear();");
        let mut values = self.asked[r.asks].label.iter();
        for a in &r.label {
            let v: Vec<E> = values.by_ref().take(m.core.acts[*a].sorts.len()).map(|i| m.core.read(*i, Span::default())).collect();
            let l = format!("cx.room.label.push(Action::{}{});", m.acts[*a], terms(&mut b, &v));
            b.line(6, &l);
        }
        b.line(6, &format!("Ok(cx.offer({}))", self.is_twice(r.asks)));
        b.line(5, "})? {");
        b.line(6, "return Ok(true);");
        b.line(5, "}");
        b.text
    }

    fn as_process(&self, m: &Module<'_>) -> String {
        let heard = self.heard();
        let mut o = format!("impl rt::process::Process for State {{
    type Action = Action;
    const OPEN: bool = {};
    fn terminated(&self) -> bool {{
        State::terminated(self)
    }}
    fn choose(&mut self, input: Option<&Action>, accept: &mut rt::process::Selector<'_, Action>) -> rt::Ran<bool> {{
        self.step(input, None, accept)
    }}
}}

impl rt::steps::Steps for State {{
    fn next(&mut self, cursor: &mut rt::steps::Cursor, input: Option<&Action>, label: &mut Vec<Action>, at: &mut Vec<usize>) -> rt::Ran<bool> {{
        self.step(input, Some(cursor), &mut |l, a| {{
            label.clear();
            label.extend_from_slice(l);
            at.clear();
            at.extend_from_slice(a);
            true
        }})
    }}
    fn stamp(&self, input: &Action) -> u64 {{
        match input {{
", !heard.is_empty());
        for act in &heard {
            let uses = self.roots.iter().filter(|r| r.input.is_some_and(|k| r.label[k] == *act)).flat_map(|r| self.uses(r.asks));
            let _ = writeln!(o, "            Action::{} {{ .. }} => {},", m.acts[*act], self.stamp(uses).replace("self.", "self.it."));
        }
        o += "            #[allow(unreachable_patterns)]\n            _ => 0,\n        }\n    }\n    fn listens(&self) -> bool {\n";
        let mut met = Met::default();
        let begins: Vec<usize> = self.roots.iter().filter(|r| r.input.is_some()).map(|r| r.asks).collect();
        begins.iter().for_each(|k| met.ask(*k, &self.asked, &self.stages));
        // In the table the stages have the numbers of their rows.
        let rows: BTreeMap<usize, usize> = met.stages.iter().enumerate().map(|(n, s)| (*s, n)).collect();
        let row = |s: usize| rows[&s];
        let rows = |k: usize| self.asked[k].begins.iter().map(|c| row(c.stage).to_string()).collect::<Vec<_>>().join(", ");
        o += "        static WAYS: &rt::soup::Ways = &[\n";
        for s in &met.stages {
            let s = &self.stages[*s];
            let alts: Vec<String> = s.alts.iter().map(|a| {
                let who = match &a.who {
                    Who::Leaf { part: Turn::Last(_), .. } | Who::Told { .. } | Who::Asker(_) => "rt::soup::Can::Known".into(),
                    Who::Leaf { leaf, offer, .. } => format!("rt::soup::Can::Is({leaf}, {})", self.soup.leaves[*leaf].offers[*offer].at),
                    Who::Scope { asks, .. } => format!("rt::soup::Can::All(&[{}])", rows(*asks)),
                };
                format!("({who}, {})", match &a.then { Go::Stage(c) => row(c.stage).to_string(), Go::Done(_) => "rt::soup::FOUND".into() })
            }).collect();
            let _ = writeln!(o, "            (&[{}], {}),", alts.join(", "), s.also.as_ref().map_or("rt::soup::NONE".into(), |c| row(c.stage).to_string()));
        }
        let begins: Vec<String> = begins.iter().map(|k| rows(*k)).filter(|r| !r.is_empty()).collect();
        let _ = writeln!(o, "        ];\n        rt::soup::could(WAYS, &[{}], &|kind, place| match kind {{", begins.join(", "));
        for (l, _) in self.leaves() {
            let _ = writeln!(o, "            {l} => self.it.l{l}.count(place) > 0,");
        }
        o + "            _ => false,\n        })\n    }\n}\n"
    }
}
