//! A wiring as one module: the sorts and the maps of all, a module inside for each machine, and the world that holds the
//! tables and the machines. The order in which things happen is in `rt`, and not here.
use super::name::{clean, different, unused};
use super::key::key;
use super::role::Counted;
use super::sort::{numbers, value, value_at};
use super::{headed, list_of, pad, Found, Given, Inside, Joined, MachineIn, Module, OneLine};
use ::wiring::tree::{Ask, Home, On, Type, Wiring, Word};
use core_lang::tree::*;
use core_lang::walk::reaches;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use steps::Table;
use text::source::{Message, Source};

pub const DERIVE: &str = "#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]";

/// The wiring as a Rust module, and what in it cannot be said in Rust.
pub fn joined(w: &Wiring, source: &Source, given: Given) -> (String, Vec<Message>) {
    printed(w, source, given, false)
}
/// The same, with a module `words`: what this program and the code around it say to each other, as bytes.
pub fn with_words(w: &Wiring, source: &Source) -> (String, Vec<Message>) {
    let refused = w.border_refused();
    if refused.is_empty() { printed(w, source, Given::Module, true) } else { (String::new(), refused) }
}
fn printed(w: &Wiring, source: &Source, given: Given, border: bool) -> (String, Vec<Message>) {
    let tables: Vec<Table> = w.machines.iter().map(|m| steps::machine(&m.role)).collect();
    let none = Table { core: &w.core, places: vec![], steps: vec![], start: None, proc: 0, messages: vec![] };
    let found = Found::new(source, tables.iter().flat_map(|t| t.messages.clone()).collect());
    let Beside { types, inside, modules, asks, one_line } = beside(w, border);
    let mut machines: Vec<Module> = tables.iter().map(|t| Module::new(t, given, &found, types.clone())).collect();
    let mut all = Module::new(&none, given, &found, types.clone());
    all.joined = Some(Joined { one_line, inside, ..names(w, &machines, modules, asks) });
    let is_typed = |t: &Type| Shell { w, m: &all, j: all.joined.as_ref().expect("just made"), machines: &machines }.is_the_programs(t);
    let typed: BTreeSet<Id> = w.types.iter().filter(|(_, t)| is_typed(t)).map(|(i, _)| *i).collect();
    machines.iter_mut().chain([&mut all]).for_each(|m| (m.typed, m.of) = (typed.clone(), Some(w)));
    let shell = Shell { w, m: &all, j: all.joined.as_ref().expect("just made"), machines: &machines };
    let (modules, counted) = shell.modules();
    let text = [counted.told(), all.types(), shell.types_of_the_program(), all.maps(), shell.given_to_roles(), shell.forms(), modules, shell.world(), if border { shell.border() } else { String::new() }, all.values(), shell.own_values(), all.faults(), all.main("wiring::<World>(|s| s)")].concat();
    (headed(text, given), found.messages(None))
}

/// The names of the types and the modules that stand beside the sorts.
struct Beside {
    types: BTreeSet<String>,
    inside: Option<Inside>,
    modules: Vec<String>,
    asks: Vec<String>,
    one_line: Vec<OneLine>,
}
fn beside(w: &Wiring, border: bool) -> Beside {
    let mut types: BTreeSet<String> = ["World", "Event", "Who", "Out", "Outside"].map(String::from).into();
    if has_things(w) {
        types.insert("Things".into());
    }
    if w.between().next().is_some() {
        types.extend(super::form::numbers_of(w));
    }
    if border {
        types.insert("words".into());
    }
    let inside = inside(w, &mut types);
    let modules = different(w.machines.iter().map(|m| &m.name), &mut types);
    let mut asks = different(w.asks.iter().map(|a| &a.word.name), &mut types);
    let one_line = of_one_line(w, &mut asks, &mut types);
    Beside { types, inside, modules, asks, one_line }
}
/// The functions of `Outside`, each with the asks that it answers: more than one where they are one line of a wiring taken in several times.
pub fn functions(w: &Wiring) -> Vec<(String, Vec<Id>)> {
    let all = beside(w, false).asks;
    let mut out: BTreeMap<String, Vec<Id>> = BTreeMap::new();
    all.into_iter().enumerate().for_each(|(k, n)| out.entry(n).or_default().push(k));
    out.into_iter().collect()
}

/// The method with the rows about the words of a machine.
fn rows_of(m: &MachineIn) -> String {
    format!("rows_of_{}", m.name)
}

fn has_things(w: &Wiring) -> bool {
    w.types.keys().any(|i| w.is_opaque(&Sort::Name(*i)))
}

/// The asks that differ only in who asks. They get one name in `asks`; no other name of the module changes for it.
fn of_one_line(w: &Wiring, asks: &mut [String], types: &mut BTreeSet<String>) -> Vec<OneLine> {
    let answer = |a: &Ask| w.events[a.answer].sorts.get(a.word.sorts.len()).cloned();
    let same = |a: &Ask, b: &Ask| match (&a.home, &b.home) {
        (Some(x), Some(y)) => {
            let of = |a: &Ask, k: usize| (a.word.sorts[k..].to_vec(), a.lent[k..].to_vec(), a.names[k..].to_vec(), answer(a), a.fails.is_some());
            (&x.folder, &x.name) == (&y.folder, &y.name) && of(a, x.keys) == of(b, y.keys) && !a.lent[..x.keys].iter().chain(&b.lent[..y.keys]).any(|l| *l)
        }
        _ => false,
    };
    let mut used: BTreeSet<String> = types.iter().cloned().chain(w.core.sorts.iter().map(|s| clean(&s.name))).collect();
    let (mut out, mut met) = (vec![], BTreeSet::<usize>::new());
    for (k, a) in w.asks.iter().enumerate() {
        let all: Vec<usize> = (k..w.asks.len()).filter(|j| !met.contains(j) && same(a, &w.asks[*j])).collect();
        let Some(home) = a.home.as_ref().filter(|_| all.len() > 1) else { continue };
        let folder = home.folder.file_name().map_or(String::new(), |n| n.to_string_lossy().into_owned());
        let name = unused(clean(&format!("{folder}.{}", home.name)), &mut used);
        let by = unused(format!("{name}_by"), &mut used);
        let parts: Vec<&Home> = all.iter().filter_map(|j| w.asks[*j].home.as_ref()).collect();
        let whose = different(parts.iter().map(|h| &h.part), &mut BTreeSet::new());
        all.iter().for_each(|j| asks[*j] = name.clone());
        types.extend([name, by.clone()]);
        met.extend(&all);
        out.push(OneLine { by, asks: all.into_iter().zip(whose).zip(parts).map(|((j, n), h)| (j, n, h.keys)).collect() });
    }
    out
}

/// The names of what has the events that only rows say, where there are some; no sort, machine or ask has another name for them.
fn inside(w: &Wiring, types: &mut BTreeSet<String>) -> Option<Inside> {
    let events = Some(w.said_by_rows()).filter(|e| !e.is_empty())?;
    let mut used = types.iter().cloned().chain(w.core.sorts.iter().map(|s| &s.name).chain(w.machines.iter().map(|m| &m.name)).chain(w.asks.iter().map(|a| &a.word.name)).map(|n| clean(n))).collect();
    let [ty, own] = ["Inside", "InsideWord"].map(|n| unused(n.into(), &mut used));
    types.extend([ty.clone(), own.clone()]);
    let mut met = w.events.iter().map(|e| &e.name).chain(w.machines.iter().map(|m| &m.name)).map(|n| clean(n)).collect();
    Some(Inside { events, variant: unused("inside".into(), &mut met), ty, own })
}

fn names(w: &Wiring, machines: &[Module], modules: Vec<String>, asks: Vec<String>) -> Joined {
    let mut fields: BTreeSet<String> = has_things(w).then(|| "things".to_string()).into_iter().collect();
    let tables = different(w.tables.iter().map(|t| &t.name), &mut fields);
    let own = different(w.machines.iter().map(|m| &m.name), &mut fields);
    let machine = |((name, module), (m, of)): ((String, String), (&Module, &::wiring::tree::Machine))| {
        let params = &of.role.core.procs[of.role.process].params;
        let keeps = m.fields(0).into_iter().zip(&m.t.places[0].vars).filter_map(|(n, i)| params.iter().position(|p| p == i).map(|k| (n, k))).collect();
        MachineIn { name, module, words: m.acts.clone(), home: m.home(&[]), keeps }
    };
    let machines = own.into_iter().zip(modules).zip(machines.iter().zip(&w.machines)).map(machine).collect();
    let events = different(w.events.iter().map(|e| &e.name).chain(w.machines.iter().map(|m| &m.name)), &mut BTreeSet::new());
    let outs = different(w.outputs.iter().map(|o| &o.name), &mut BTreeSet::new());
    Joined { tables, machines, events, inside: None, outs, asks, one_line: vec![], asked_with: w.asks.iter().map(|a| asked_with(a)).collect(), lent: w.asks.iter().map(|a| a.lent.clone()).collect(), opaque: w.types.keys().copied().filter(|i| w.is_opaque(&Sort::Name(*i))).collect(), reads: all_that_read(w) }
}

/// The names of what it is asked with; those that are not the keys of its wiring are the same wherever that is taken in.
fn asked_with(a: &Ask) -> Vec<String> {
    let keys = a.home.as_ref().map_or(0, |h| h.keys);
    let mut own = different(a.names[keys..].iter(), &mut ["by".to_string()].into());
    let mut all = different(a.names[..keys].iter(), &mut own.iter().cloned().collect());
    all.append(&mut own);
    all
}

/// The maps that read tables or machines, and those of a role with one of them behind what they are given.
fn all_that_read(w: &Wiring) -> BTreeSet<Id> {
    let all: Vec<Id> = w.reads.keys().copied().filter(|f| !w.to_roles.contains(f)).collect();
    let reads = |f: &Id| all.contains(f) || !w.to_roles.contains(f) && all.iter().any(|r| reaches(&w.core, *f, *r));
    (0..w.core.funs.len()).filter(reads).collect()
}

impl Module<'_> {
    /// Whether this map is one that reads tables or machines: a method of the world.
    pub fn reads_state(&self, f: Id) -> bool {
        self.joined.as_ref().is_some_and(|j| j.reads.contains(&f))
    }
}

/// What stands around the machines.
pub struct Shell<'s, 'c> {
    pub w: &'s Wiring,
    pub m: &'s Module<'c>,
    pub j: &'s Joined,
    pub machines: &'s [Module<'c>],
}

impl Shell<'_, '_> {
    fn modules(&self) -> (String, Counted) {
        let mut counted = Counted::default();
        let one = |(m, j): (&Module, &MachineIn)| {
            let (role, by) = m.role();
            counted = counted.and(by);
            let text = [m.words_and_state(), role, m.at_home(), m.own_values()].concat();
            let inside: String = text.lines().map(|l| if l.is_empty() { "\n".into() } else { format!("{}{l}\n", pad(1)) }).collect();
            format!("pub mod {} {{\n    use super::*;\n\n{inside}}}\n\n", j.module)
        };
        let text = self.machines.iter().zip(&self.j.machines).map(one).collect();
        (text, counted)
    }

    fn world(&self) -> String {
        [self.types(), self.things(), self.fields(), self.reads(), self.rows(), self.rows_of_parts(), self.rows_of_machines(), self.outside(), self.wiring()].concat()
    }

    // What comes in, who is there, what goes out.

    fn types(&self) -> String {
        let one = |n: &String, w: &Word| self.m.with_fields(n, &w.sorts);
        let (mut events, own) = self.apart(self.j.events.iter().zip(&self.w.events).map(|(n, w)| one(n, w)));
        events.extend(self.of_machines().map(|(k, m)| {
            let sorts: Vec<String> = self.w.machines[k].keys.iter().map(|s| self.m.sort(s)).chain([format!("{}::Word", m.module)]).collect();
            format!("{}{}", self.event_of(k), list_of(&sorts))
        }));
        let closed = self.j.inside.as_ref().map_or(String::new(), |i| {
            events.push(format!("{}({})", i.variant, i.ty));
            format!("/// What only rows say: the code around cannot make it.\n{DERIVE}\npub struct {}({});\n\n{DERIVE}\nenum {} {{ {} }}\n\n", i.ty, i.own, i.own, own.join(", "))
        });
        let who: Vec<String> = self.of_machines().map(|(k, m)| self.m.with_fields(&m.name, &self.w.machines[k].keys)).collect();
        let outs: Vec<String> = self.j.outs.iter().zip(&self.w.outputs).map(|(n, w)| one(n, w)).collect();
        let declared = |what: &str, name: &str, v: Vec<String>| if v.is_empty() { format!("pub type {name} = rt::Never;\n\n") } else { format!("/// {what}\n{DERIVE}\npub enum {name} {{ {} }}\n\n", v.join(", ")) };
        let what = if closed.is_empty() { "What comes in or is named by a row; and the words of each machine." } else { "What comes in; the words of each machine; and what only rows say." };
        declared(what, "Event", events)
            + &closed
            + &declared("The machines, in the order in which they speak.", "Who", who)
            + &declared("What goes out.", "Out", outs)
    }
    fn of_machines(&self) -> impl Iterator<Item = (usize, &MachineIn)> {
        self.j.machines.iter().enumerate()
    }
    /// Of a list with something for each event: what is told from outside or by an ask, and what only rows say.
    fn apart<T>(&self, all: impl Iterator<Item = T>) -> (Vec<T>, Vec<T>) {
        let is_inside = |e: &usize| self.j.inside.as_ref().is_some_and(|i| i.events.contains(e));
        let (own, open): (Vec<_>, Vec<_>) = all.enumerate().partition(|(e, _)| is_inside(e));
        let alone = |v: Vec<(usize, T)>| v.into_iter().map(|x| x.1).collect();
        (alone(open), alone(own))
    }
    pub fn event_of(&self, machine: Id) -> &String {
        &self.j.events[self.w.events.len() + machine]
    }

    fn own_values(&self) -> String {
        let one = |(n, w): (&String, &Word)| (n.clone(), numbers(w.sorts.len()));
        let machines = |more: usize| self.of_machines().map(move |(k, m)| (if more > 0 { self.event_of(k).clone() } else { m.name.clone() }, numbers(self.w.machines[k].keys.len() + more)));
        let places = |k: usize, (n, f): (String, Vec<String>)| (k, n, f);
        let (mut events, own) = self.apart(self.j.events.iter().zip(&self.w.events).map(one).enumerate().map(|(k, x)| places(k, x)));
        let count = self.j.events.len();
        events.extend(machines(1).zip(self.w.events.len()..).map(|(x, k)| places(k, x)));
        let closed = self.j.inside.as_ref().map_or(String::new(), |i| {
            events.push((count, i.variant.clone(), numbers(1)));
            let ty = &i.ty;
            value_at(&i.own, own) + &format!("impl rt::Val for {ty} {{\n    fn put(&self, o: &mut String) {{\n        self.0.put(o);\n    }}\n    /// It is never read: only rows say it.\n    fn get(_: &mut &str) -> Option<Self> {{\n        None\n    }}\n    fn make(_: &mut u64, _: u32) -> Self {{\n        unreachable!(\"only rows say it\")\n    }}\n}}\n")
        });
        value_at("Event", events) + &closed + &value("Who", machines(0)) + &value("Out", self.j.outs.iter().zip(&self.w.outputs).map(one))
    }

    // What is kept.

    fn fields(&self) -> String {
        let mut o = "/// The tables, and the machines.\npub struct World {\n".to_string();
        for (n, t) in self.j.tables.iter().zip(&self.w.tables) {
            let _ = writeln!(o, "    pub {n}: std::collections::BTreeMap<{}, {}>,", self.m.key(&t.keys), self.m.sort(&t.value));
        }
        for (k, m) in self.of_machines() {
            let _ = writeln!(o, "    pub {}: rt::Machines<{}::{}, {}>,", m.name, m.module, self.machines[k].me, self.m.key(&self.w.machines[k].keys));
        }
        if has_things(self.w) {
            o += "    pub things: Things,\n";
        }
        o + "}\n\n"
    }

    // What `rt` asks of a wiring.

    fn wiring(&self) -> String {
        let mut o = "impl rt::Wiring for World {\n    type Event = Event;\n    type Who = Who;\n    type Out = Out;\n    type Outside = dyn Outside;\n".to_string();
        let _ = writeln!(o, "    const AT: &'static [(&'static str, u32, u32)] = AT;\n");
        let mut function = |head: &str, body: String| o += &format!("    #[allow(unreachable_patterns)]\n    fn {head} {{\n{body}    }}\n\n");
        function("begin() -> rt::Ran<(Self, Vec<Who>)>", self.begin());
        let machine = |from: &str, to: &dyn Fn(&str, &str, &str, &str) -> String| self.each_machine(from, to);
        function("listener(e: &Event) -> Option<Who>", format!("        match e {{\n{}            _ => None,\n        }}\n", machine("Event", &|_, _, who, _| format!("Some({who})"))));
        let prompt: String = self.of_machines().filter(|(k, _)| self.w.machines[*k].prompt).map(|(_, m)| format!("            Who::{} {{ .. }} => true,\n", m.name)).collect();
        function("prompt(who: &Who) -> bool", format!("        match who {{\n{prompt}            _ => false,\n        }}\n"));
        function("promised(&self, e: &Event) -> rt::Ran<()>", self.promised());
        if let Some((comes, forgets)) = self.things_come_and_go() {
            function("comes(&mut self, e: &mut Event) -> rt::Ran<()>", comes);
            function("forgets(&mut self)", forgets);
        }
        if !self.w.comes_to_rest.is_empty() {
            function("to_rest(e: &Event) -> Vec<Event>", self.to_rest());
        }
        let hear = |name: &str, key: &str, _: &str, again: &str| format!("Ok(self.{name}.hear({}{key}, w)?.map(|w| {again}))", if key.starts_with('&') { "" } else { "&" });
        function("hear(&mut self, e: Event) -> rt::Ran<rt::Takes<Event>>", format!("        match e {{\n{}            e => Ok(rt::Takes::Loses(rt::Lost::Gone, e)),\n        }}\n", machine("Event", &hear)));
        let speak = |name: &str, key: &str, _: &str, again: &str| format!("Ok(self.{name}.speak({key})?.into_iter().map(|w| {again}).collect())");
        function("speak(&mut self, who: &Who) -> rt::Ran<Vec<Event>>", format!("        match who {{\n{}            _ => Ok(vec![]),\n        }}\n", machine("Who", &speak)));
        function("rows(&mut self, about: Event, then: &mut rt::Then<Self>) -> rt::Ran<Option<Event>>", self.which_rows());
        function("see(&self) -> String", self.see());
        function("ask(&self, question: u32, given: &mut &str) -> Option<rt::Ran<String>>", self.ask());
        o.trim_end().to_string() + "\n}\n\n"
    }

    fn begin(&self) -> String {
        let mut o = "        let world = World {\n".to_string();
        self.of_machines().for_each(|(k, m)| {
            let of = &self.w.machines[k];
            let made = if of.made { "made()".into() } else { format!("always({}, {})?", !of.keys.is_empty(), self.m.at(of.span)) };
            let _ = writeln!(o, "            {}: rt::Machines::{made},", m.name);
        });
        self.j.tables.iter().for_each(|t| {
            let _ = writeln!(o, "            {t}: std::collections::BTreeMap::new(),");
        });
        if has_things(self.w) {
            o += "            things: Things::default(),\n";
        }
        let alone: Vec<String> = self.of_machines().filter(|(k, _)| self.w.machines[*k].keys.is_empty() && !self.w.machines[*k].made).map(|(_, m)| format!("Who::{}", m.name)).collect();
        format!("{o}        }};\n        Ok((world, vec![{}]))\n", alone.join(", "))
    }

    /// A line for each event, and for the words of each machine, of a wiring inside whose coming to rest is heard. Its keys are their first values.
    fn to_rest(&self) -> String {
        let events = self.w.events.iter().enumerate().map(|(k, e)| (k, &e.name, e.sorts.len()));
        let words = self.of_machines().map(|(k, _)| (self.w.events.len() + k, &self.w.machines[k].name, self.w.machines[k].keys.len() + 1));
        let mut o = "        match e {\n".to_string();
        for (n, name, count) in events.chain(words) {
            let all = self.w.to_rest(name);
            let Some(most) = all.iter().map(|s| self.w.events[*s].sorts.len()).max() else { continue };
            let names: Vec<String> = (1..=count).map(|k| if k <= most { format!("k{k}") } else { "_".into() }).collect();
            let one = |s: &Id| self.j.event(*s, &list_of(&(1..=self.w.events[*s].sorts.len()).map(|k| format!("k{k}.clone()")).collect::<Vec<_>>()));
            let _ = writeln!(o, "            {} => vec![{}],", self.j.event(n, &list_of(&names)), all.iter().map(one).collect::<Vec<_>>().join(", "));
        }
        o + "            _ => vec![],\n        }\n"
    }

    /// A line for each machine, met as one of these types: `to` is given its field, its key, the machine and a word of it.
    fn each_machine(&self, from: &str, to: &dyn Fn(&str, &str, &str, &str) -> String) -> String {
        let one = |(k, m): (usize, &MachineIn)| {
            let names: Vec<String> = (1..=self.w.machines[k].keys.len()).map(|k| format!("k{k}")).collect();
            let copies: Vec<String> = names.iter().map(|n| format!("{n}.clone()")).collect();
            let came = if from == "Event" { [&names[..], &["w".into()]].concat() } else { names.clone() };
            let constructor = if from == "Event" { self.event_of(k) } else { &m.name };
            let again = format!("Event::{}{}", self.event_of(k), list_of(&[&copies[..], &["w".into()]].concat()));
            // One key alone is lent as it came.
            let asked = if copies.len() == 1 { names[0].clone() } else { format!("&{}", key(copies.clone())) };
            let done = to(&m.name, &asked, &format!("Who::{}{}", m.name, list_of(&copies)), &again);
            format!("            {from}::{constructor}{} => {done},\n", list_of(&came))
        };
        self.of_machines().map(one).collect()
    }

    /// All the rows about one thing, one after the other: each says whether it fits. The last gets the values themselves, where
    /// it is known that one fits; else what nobody took is given back. What a wiring inside this one names has its rows in a
    /// method of that wiring.
    fn which_rows(&self) -> String {
        let mut o = "        match about {\n".to_string();
        for (part, name, about) in self.by_part() {
            if part.is_empty() {
                about.iter().for_each(|a| o += &a.1);
            } else {
                let _ = writeln!(o, "            {} => self.{name}(about, then),", about.iter().map(|a| &a.0[..]).collect::<Vec<_>>().join(" | "));
            }
        }
        o + "            _ => Ok(Some(about)),\n        }\n"
    }
    /// The wirings inside this one, each with the name of its method, and with what its rows are about: the pattern that knows
    /// it, and its line. What has no such name before its own is of the wiring itself.
    fn by_part(&self) -> Vec<(&str, String, Vec<(String, String)>)> {
        let on: BTreeSet<On> = self.w.rows.iter().map(|r| r.on).collect();
        let part = |name: &'_ str| name.rfind('.').unwrap_or(0);
        let mut all: BTreeMap<&str, Vec<(String, String)>> = BTreeMap::new();
        for on in &on {
            let On::Event(e) = *on else { continue };
            let name = &self.w.events[e].name;
            all.entry(&name[..part(name)]).or_default().push((self.j.event(e, " { .. }"), self.rows_about(*on)));
        }
        for (k, m) in self.of_machines().filter(|(k, _)| on.iter().any(|on| matches!(on, On::Says(m, _) if m == k))) {
            let names: Vec<String> = (1..=self.w.machines[k].keys.len()).map(|k| format!("k{k}")).chain(["w".into()]).collect();
            let line = format!("            Event::{}{} => self.{}({}, then),\n", self.event_of(k), list_of(&names), rows_of(m), names.join(", "));
            let name = &self.w.machines[k].name;
            all.entry(&name[..part(name)]).or_default().push((format!("Event::{} {{ .. }}", self.event_of(k)), line));
        }
        let parts: Vec<String> = all.keys().map(|p| p.to_string()).collect();
        let names = different(parts.iter(), &mut BTreeSet::new());
        all.into_iter().zip(names).map(|((p, about), n)| (p, format!("rows_in_{n}"), about)).collect()
    }
    /// A method for each wiring inside this one: the rows about what it names, and about the words of its machines.
    fn rows_of_parts(&self) -> String {
        let one = |(part, name, about): (&str, String, Vec<(String, String)>)| {
            let arms: String = about.into_iter().map(|a| a.1).collect();
            format!("    /// The rows about what `{part}` names.\n    #[allow(unreachable_patterns)]\n    fn {name}(&mut self, about: Event, then: &mut rt::Then<Self>) -> rt::Ran<Option<Event>> {{\n        match about {{\n{arms}            _ => Ok(Some(about)),\n        }}\n    }}\n")
        };
        let all: Vec<String> = self.by_part().into_iter().filter(|p| !p.0.is_empty()).map(one).collect();
        if all.is_empty() { String::new() } else { format!("impl World {{\n{}}}\n\n", all.join("\n")) }
    }
    /// A method for each machine: the rows about its words.
    fn rows_of_machines(&self) -> String {
        let one = |(k, m): (usize, &MachineIn)| {
            let on: BTreeSet<On> = self.w.rows.iter().map(|r| r.on).filter(|on| matches!(on, On::Says(m, _) if *m == k)).collect();
            if on.is_empty() {
                return String::new();
            }
            let keys: String = self.w.machines[k].keys.iter().enumerate().map(|(k, s)| format!("k{}: {}, ", k + 1, self.m.sort(s))).collect();
            let arms: String = on.into_iter().map(|on| self.rows_about(on)).collect();
            format!(
                "    /// The rows about the words of `{}`.\n    #[allow(unreachable_patterns)]\n    fn {}(&mut self, {keys}w: {}::Word, then: &mut rt::Then<Self>) -> rt::Ran<Option<Event>> {{\n        match w {{\n{arms}            _ => Ok(Some({})),\n        }}\n    }}\n",
                self.w.machines[k].name, rows_of(m), m.module, self.said_again(k)
            )
        };
        let all: Vec<String> = self.of_machines().map(one).filter(|t| !t.is_empty()).collect();
        if all.is_empty() { String::new() } else { format!("impl World {{\n{}}}\n\n", all.join("\n")) }
    }
    fn said_again(&self, machine: Id) -> String {
        let names: Vec<String> = (1..=self.w.machines[machine].keys.len()).map(|k| format!("k{k}")).chain(["w".into()]).collect();
        format!("Event::{}{}", self.event_of(machine), list_of(&names))
    }
    fn rows_about(&self, on: On) -> String {
        let rows: Vec<usize> = (0..self.w.rows.len()).filter(|k| self.w.rows[*k].on == on).collect();
        let (is_taken, count) = (self.always_fits(on), self.w.sorts(on).len());
        let keys = if let On::Says(m, _) = on { self.w.machines[m].keys.len() } else { 0 };
        let names: Vec<String> = (1..=count).map(|n| if n <= keys { format!("k{n}") } else { format!("w{}", n - keys) }).collect();
        let call = |k: &usize| {
            let lent = |(n, name): (usize, &String)| if self.takes_all(*k) || !is_taken && n >= keys { name.clone() } else { format!("&{name}") };
            format!("self.row_{}({})?", k + 1, names.iter().enumerate().map(lent).chain(["then".into()]).collect::<Vec<_>>().join(", "))
        };
        let came: Vec<String> = names[keys..].iter().map(|n| if is_taken { n.clone() } else { format!("ref {n}") }).collect();
        let came = list_of(&came);
        let (about, again) = match on {
            On::Event(e) => (self.j.event(e, &came), "about".to_string()),
            On::Says(m, a) => (format!("{}::Word::{}{came}", self.j.machines[m].module, self.j.machines[m].words[a]), self.said_again(m)),
        };
        if is_taken {
            let all: String = rows.iter().map(|k| call(k) + "; ").collect();
            return format!("            {about} => {{ {all}Ok(None) }}\n");
        }
        let all: Vec<String> = rows.iter().map(call).collect();
        format!("            {about} => {{ let fits = {}; Ok(if fits {{ None }} else {{ Some({again}) }}) }}\n", all.join(" | "))
    }

    fn see(&self) -> String {
        let tables = self.j.tables.iter().map(|t| format!("rt::serve::table(&self.{t})"));
        let machines = self.j.machines.iter().map(|m| format!("rt::serve::machines(&self.{})", m.name));
        format!("        <[String]>::join(&[{}], \"#\")\n", tables.chain(machines).collect::<Vec<_>>().join(", "))
    }

    fn ask(&self) -> String {
        let mut o = "        match question {\n".to_string();
        for (k, f) in self.w.questions.iter().enumerate() {
            let sorts = &self.w.core.funs[*f].params;
            let one = |s: &Sort| format!("{}<{} as rt::Val>::get(given)?", if super::sort::copied(s) { "" } else { "&" }, self.m.sort(s));
            let _ = writeln!(o, "            {k} => Some(self.{}({}).map(|v| rt::text(&v))),", self.m.funs[*f], sorts.iter().map(one).chain(["0".into()]).collect::<Vec<_>>().join(", "));
        }
        o + "            _ => None,\n        }\n"
    }
}
