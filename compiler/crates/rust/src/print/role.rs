//! The machine itself, as an actor: one type that remembers its values, a method for each word that it hears, and what `rt`
//! asks of it. What it remembers where the whole of its process is left stands in it by name. Where the process has other
//! places, `at` says in which it is, with the values that only that place has.
use super::body::{leaves, Body};
use super::name::{clean, unused, Named, Scope};
use super::settled::Settler;
use super::sort::{numbers, value};
use super::{list_of, pad, Module};
use crate::low::{together, Do};
use core_lang::tree::*;
use core_lang::walk::told_reads;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use steps::Step;

const DERIVE: &str = "#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]";
const NOTHING: &str = "Ok(rt::Did::Nothing(()))";

/// Where a variable of a place is kept, and the name of its field.
pub enum Slot {
    /// Among what is remembered at every place, for the first place has it.
    Mine(String),
    /// With the place.
    There(String),
}

/// Of the words of a role, each at each place where it can be heard, and of the places where it says something by itself: how
/// many do the first step that fits, and in how many all are looked at.
#[derive(Clone, Copy, Default)]
pub struct Counted {
    pub settled: [usize; 2],
    pub looked_at: [usize; 2],
}

impl Module<'_> {
    // What it remembers.

    fn is_alone(&self) -> bool {
        self.t.places.len() == 1
    }
    /// A name for one of its types that no sort has.
    fn own_type(&self, name: &str) -> String {
        let mut used: BTreeSet<String> = self.sorts.iter().cloned().chain([self.me.clone()]).collect();
        unused(name.into(), &mut used)
    }

    pub fn slot(&self, place: usize, i: Id) -> Slot {
        let i = self.held[place].get(&i).copied().unwrap_or(i);
        if let Some(k) = self.t.places[0].vars.iter().position(|j| *j == i) {
            return Slot::Mine(self.fields(0).swap_remove(k));
        }
        Slot::There(self.there(place).into_iter().find(|x| x.0 == i).map(|x| x.1).unwrap_or_default())
    }
    /// The variables whose values a place has and the first one has not, with the names of their fields.
    fn there(&self, place: usize) -> Vec<(Id, String)> {
        let vars: Vec<Id> = self.t.places[place].vars.iter().copied().filter(|i| !self.t.places[0].vars.contains(i) && !self.held[place].contains_key(i)).collect();
        let names = super::name::different(vars.iter().map(|i| &self.core.vars[*i].0), &mut BTreeSet::new());
        vars.into_iter().zip(names).collect()
    }
    /// A field of what is remembered at every place, as it is found in the machine.
    pub fn mine(&self, field: &str) -> String {
        if self.is_alone() { field.into() } else { format!("my.{field}") }
    }
    /// What is remembered at every place, with these fields.
    pub fn home(&self, fields: &[String]) -> String {
        let name = if self.is_alone() { self.me.clone() } else { self.own_type("My") };
        if fields.is_empty() { name } else { format!("{name} {{ {} }}", fields.join(", ")) }
    }
    pub fn place(&self, place: usize, fields: &[String]) -> String {
        let name = format!("{}::{}", self.own_type("Place"), clean(&self.t.places[place].name));
        if fields.is_empty() { name } else { format!("{name} {{ {} }}", fields.join(", ")) }
    }
    /// The place as a pattern, with names for some of its fields.
    pub fn place_with(&self, place: usize, fields: &[(String, String)]) -> String {
        let all = fields.len() == self.there(place).len();
        let rest = (!all).then(|| "..".to_string());
        self.place(place, &fields.iter().map(|(f, n)| if f == n || n.strip_prefix("mut ") == Some(f) { n.clone() } else { format!("{f}: {n}") }).chain(rest).collect::<Vec<_>>())
    }

    pub fn words_and_state(&self) -> String {
        let words: Vec<String> = self.core.acts.iter().zip(&self.acts).map(|(a, n)| self.with_fields(n, &a.sorts)).collect();
        let mut o = format!("/// What this machine hears and says.\n{DERIVE}\npub enum Word {{ {} }}\n\n", words.join(", "));
        let vars = &self.t.places[0].vars;
        let fields: Vec<String> = self.fields(0).iter().zip(vars).map(|(n, i)| format!("    pub {n}: {},\n", self.sort(&self.core.vars[*i].1))).collect();
        let body = if fields.is_empty() { ";".into() } else { format!(" {{\n{}}}", fields.concat()) };
        let name = &self.core.procs[self.t.proc].name;
        if self.is_alone() {
            let _ = writeln!(o, "/// `{name}`, and what it remembers.\n{DERIVE}\npub struct {}{body}\n", self.me);
        } else {
            let (my, place) = (self.own_type("My"), self.own_type("Place"));
            let _ = writeln!(o, "/// `{name}`: what it remembers, and where it is between two steps.\n{DERIVE}\npub struct {} {{\n    pub my: {my},\n    pub at: {place},\n}}\n", self.me);
            let _ = writeln!(o, "/// What it remembers wherever it is. At a place that does not read a value, the value is an old one.\n{DERIVE}\npub struct {my}{body}\n");
            let _ = writeln!(o, "/// Where it is, with the values of this place alone.\n{DERIVE}\npub enum {place} {{");
            for (k, p) in self.t.places.iter().enumerate() {
                let f: Vec<String> = self.there(k).iter().map(|(i, n)| format!("{n}: {}", self.sort(&self.core.vars[*i].1))).collect();
                let f = if f.is_empty() { String::new() } else { format!(" {{ {} }}", f.join(", ")) };
                let _ = writeln!(o, "    {}{f},", clean(&p.name));
            }
            o += "}\n\n";
        }
        o
    }

    /// What its words need, as every sort.
    pub fn own_values(&self) -> String {
        value("Word", self.core.acts.iter().zip(&self.acts).map(|(a, n)| (n.clone(), numbers(a.sorts.len()))))
    }

    /// What stands under the name of this parameter in the machine `it`, a reference: at each place where it can be seen there is
    /// one. `module`: what comes before the names of its types.
    pub fn remembered(&self, i: Id, it: &str, module: &str) -> Option<(String, bool)> {
        let seen: Vec<usize> = (0..self.t.places.len()).filter(|k| self.t.rests_at(*k)).collect();
        let slots: Vec<Slot> = seen.iter().map(|k| self.t.carries(*k, i).map(|j| self.slot(*k, j))).collect::<Option<_>>()?;
        // Places with one way to it stand together.
        let mut ways: Vec<(String, Vec<String>)> = vec![];
        for (k, slot) in seen.iter().zip(slots) {
            let (value, names) = match slot {
                Slot::Mine(f) => (format!("&{it}.{}", self.mine(&f)), vec![]),
                Slot::There(f) => ("value".to_string(), vec![(f, "value".to_string())]),
            };
            let of = module.to_string() + &if names.is_empty() && self.there(*k).is_empty() { self.place(*k, &[]) } else { self.place_with(*k, &names) };
            match ways.iter_mut().find(|w| w.0 == value) {
                Some(w) => w.1.push(of),
                None => ways.push((value, vec![of])),
            }
        }
        if let [(value, _)] = &ways[..] {
            if value != "value" && seen.len() == self.t.places.len() {
                return Some((value.clone(), false));
            }
        }
        let arms: String = ways.iter().map(|(value, of)| format!("            {} => {value},\n", of.join(" | "))).collect();
        let other = if seen.len() < self.t.places.len() { "            _ => return rt::stop(rt::What::InASequence, at),\n" } else { "" };
        Some((format!("match &{it}.at {{\n{arms}{other}        }}"), true))
    }

    /// The type of `rt::Role::Place`.
    pub fn type_of_place(&self) -> String {
        if self.is_alone() { self.me.clone() } else { self.own_type("Place") }
    }

    // What it does.

    /// The actor, and how its words were counted.
    pub fn role(&self) -> (String, Counted) {
        let (me, mut settler, mut counted) = (&self.me, Settler::new(self), Counted::default());
        let heard = self.heard();
        let hears: String = heard.iter().map(|a| self.hears(*a, &mut settler, &mut counted)).collect();
        let (speaks, says) = self.speaks(&mut settler, &mut counted);
        let methods = hears + &says;
        let own = if methods.is_empty() { String::new() } else { format!("/// One method for each word that it hears: the steps in the order of the text, the first that fits is done.\nimpl {me} {{\n{}\n}}\n\n", methods.trim_end()) };
        let words: Vec<String> = self.core.acts.iter().map(|a| format!("\"{}\"", a.name)).collect();
        let mut o = format!("{own}impl rt::Role for {me} {{\n");
        let _ = writeln!(o, "    const NAME: &'static str = \"{}\";\n    const AT: &'static [(&'static str, u32, u32)] = AT;", self.core.procs[self.t.proc].name);
        let _ = writeln!(o, "    const WORDS: &'static [&'static str] = &[{}];", words.join(", "));
        o += "    type Word = Word;\n";
        let _ = writeln!(o, "    type Home = {};\n    type Place = {};\n", self.home(&[]), self.type_of_place());
        o += &function("fn begin() -> rt::Ran<Option<Self>>", self.begin());
        let (made, at) = if self.is_alone() { ("home".into(), "self") } else { (format!("{me} {{ my: home, at: {} }}", self.place(0, &[])), "&self.at") };
        o += &function("fn made(home: Self::Home) -> Self", format!("        {made}\n"));
        o += &function("fn place(&self) -> &Self::Place", format!("        {at}\n"));
        o += &function("fn facts(&self) -> rt::Ran<()>", self.each_place(&[], "Ok(())", |k, b, deep| self.facts(k, b, deep)));
        o += &function("fn hears(&mut self, word: Word, out: &mut Vec<Option<Word>>) -> rt::Ran<rt::Did<Word>>", self.which_word(&heard));
        o += &function("fn speaks(&mut self, out: &mut Vec<Option<Word>>) -> rt::Ran<rt::Did>", speaks);
        o += &function("fn asks(&self, word: u32, given: &mut &str) -> rt::Ran<Option<Vec<Word>>>", format!("        let mut answers = vec![];\n{}        Ok(Some(answers))\n", self.each_place(&[], "{}", |k, b, deep| self.asks(k, b, deep))));
        o += &function("fn ignores(&self, word: &Word) -> rt::Ran<bool>", self.each_place(&[], "Ok(false)", |k, b, deep| self.ignores(k, b, deep)));
        o += &function("fn see(&self) -> String", self.each_place(&[], "", |k, b, deep| self.see(k, b, deep)));
        (o.trim_end().to_string() + "\n}\n\n", counted)
    }

    /// What `put` prints for each place, and whether it prints anything; `other` stands for the places where it does not.
    /// `came`: the values of a word, whose names are taken first.
    fn each_place(&self, came: &[(Id, String)], other: &str, mut put: impl FnMut(usize, &mut Body, usize) -> bool) -> String {
        if self.is_alone() {
            let mut b = Body::new(self, Scope::default());
            self.enter(0, came, &mut b);
            return if put(0, &mut b, 2) { b.text } else if other == "{}" { String::new() } else { format!("{}{other}\n", pad(2)) };
        }
        let (mut arms, mut all) = (String::new(), true);
        for k in 0..self.t.places.len() {
            let mut b = Body::new(self, Scope::default());
            let names = self.enter(k, came, &mut b);
            if put(k, &mut b, 4) {
                let _ = writeln!(arms, "{}{} => {{\n{}{}}}", pad(3), self.place_with(k, &names), b.text, pad(3));
            } else {
                all = false;
            }
        }
        if arms.is_empty() {
            return if other == "{}" { String::new() } else { format!("{}{other}\n", pad(2)) };
        }
        let other = if all { String::new() } else { format!("{}_ => {other},\n", pad(3)) };
        format!("{}match &self.at {{\n{arms}{other}{}}}\n", pad(2), pad(2))
    }

    /// The values of a word, and what the machine remembers at this place, get their names. Gives those of the place alone.
    fn enter(&self, place: usize, came: &[(Id, String)], b: &mut Body) -> Vec<(String, String)> {
        came.iter().for_each(|(i, n)| drop(b.scope.enter(*i, n.clone(), false)));
        let (mut kept, mut names) = (vec![], vec![]);
        for (i, field) in self.there(place) {
            let name = b.scope.enter(i, field.clone(), true);
            b.at_place.insert(i, name.clone());
            kept.push(name.clone());
            names.push((field, name));
        }
        for i in &self.t.places[place].vars {
            if let Slot::Mine(field) = self.slot(place, *i) {
                let text = format!("self.{}", self.mine(&field));
                b.scope.of.insert(*i, Named { text: text.clone(), reference: false, part: false, into: None });
                kept.push(text);
            } else if let Some(name) = self.held[place].get(i).and_then(|j| b.at_place.get(j)).cloned() {
                // Another name for one of these.
                b.scope.of.insert(*i, Named { text: name.clone(), reference: true, part: false, into: None });
                b.at_place.insert(*i, name);
            }
        }
        b.kept = kept.into_iter().collect();
        b.from = Some(place);
        names
    }

    // The words that it hears.

    /// In the order of the text.
    fn heard(&self) -> Vec<Id> {
        let mut out = vec![];
        for a in self.t.steps.iter().filter(|s| s.by == By::Heard).filter_map(|s| s.word.as_ref().map(|w| w.0)) {
            if !out.contains(&a) {
                out.push(a);
            }
        }
        out
    }
    fn steps_of(&self, place: usize, by: By, a: Option<Id>) -> Vec<usize> {
        let is = |s: &Step| s.by == by && (a.is_none() || s.word.as_ref().map(|w| w.0) == a);
        self.t.places[place].steps.clone().filter(|s| is(&self.t.steps[*s])).collect()
    }

    fn which_word(&self, heard: &[Id]) -> String {
        if heard.is_empty() {
            return format!("{}Ok(rt::Did::Nothing(word))\n", pad(2));
        }
        let mut o = format!("{}match word {{\n", pad(2));
        for a in heard {
            let mut names: Vec<String> = (1..=self.core.acts[*a].sorts.len()).map(|k| format!("w{k}")).collect();
            let word = list_of(&names);
            names.push("out".into());
            let _ = writeln!(o, "{}Word::{}{word} => self.{}({}),", pad(3), self.acts[*a], self.acts[*a], names.join(", "));
        }
        if heard.len() < self.acts.len() {
            let _ = writeln!(o, "{}_ => Ok(rt::Did::Nothing(word)),", pad(3));
        }
        o + &format!("{}}}\n", pad(2))
    }

    fn hears(&self, a: Id, settler: &mut Settler, counted: &mut Counted) -> String {
        let sorts = &self.core.acts[a].sorts;
        let came = self.came(a);
        let names = {
            let mut scope = Scope::default();
            came.iter().map(|(i, n)| scope.enter(*i, n.clone(), true)).collect::<Vec<_>>()
        };
        let ids: Vec<Id> = came.iter().map(|x| x.0).collect();
        let back = format!("Word::{}{}", self.acts[a], list_of(&names));
        let nothing = format!("Ok(rt::Did::Nothing({back}))");
        let body = self.each_place(&came, &nothing, |k, b, deep| {
            let steps = self.steps_of(k, By::Heard, Some(a));
            // Its own variables have the numbers that `came` has.
            b.low.came(sorts);
            !steps.is_empty() && self.steps(b, &steps, &ids, deep, settler, counted, Some(&back))
        });
        let given: String = names.iter().zip(sorts).map(|(n, s)| format!("{n}: {}, ", self.sort(s))).collect();
        function(&format!("pub fn {}(&mut self, {given}out: &mut Vec<Option<Word>>) -> rt::Ran<rt::Did<Word>>", self.acts[a]), body)
    }
    /// The values of a word: each has the name that the first step gives it, where that is a variable.
    fn came(&self, a: Id) -> Vec<(Id, String)> {
        let ids = crate::low::Low::new(self.core).came(&self.core.acts[a].sorts);
        let first = self.t.steps.iter().filter(|s| s.by == By::Heard).filter_map(|s| s.word.as_ref()).find(|w| w.0 == a);
        let name = |k: usize| match first.map(|w| &w.1[k].kind) {
            Some(Kind::Var(i)) => clean(&self.core.vars[*i].0),
            _ => format!("w{}", k + 1),
        };
        ids.into_iter().enumerate().map(|(k, i)| (i, name(k))).collect()
    }

    /// What it says by itself: which place does it, and where there are several, a method for each.
    fn speaks(&self, settler: &mut Settler, counted: &mut Counted) -> (String, String) {
        if self.is_alone() {
            let which = self.each_place(&[], NOTHING, |k, b, deep| {
                let steps = self.steps_of(k, By::Said, None);
                !steps.is_empty() && self.steps(b, &steps, &[], deep, settler, counted, None)
            });
            return (which, String::new());
        }
        let (mut used, mut methods) = (self.acts.iter().cloned().collect(), String::new());
        let which = self.each_place(&[], NOTHING, |k, which, deep| {
            let steps = self.steps_of(k, By::Said, None);
            if steps.is_empty() {
                return false;
            }
            let (name, mut b) = (unused(format!("at_{}", clean(&self.t.places[k].name)), &mut used), Body::new(self, Scope::default()));
            let names = self.enter(k, &[], &mut b);
            b.line(2, &format!("let {} = &self.at else {{ return {NOTHING} }};", self.place_with(k, &names)));
            self.steps(&mut b, &steps, &[], 2, settler, counted, None);
            methods += &format!("    /// What it says by itself at `{}`.\n", self.t.places[k].name);
            methods += &function(&format!("pub fn {name}(&mut self, out: &mut Vec<Option<Word>>) -> rt::Ran<rt::Did>"), b.text);
            which.line(deep, &format!("self.{name}(out)"));
            true
        });
        (which, methods)
    }

    /// The steps for one word at one place: the first that fits is done, where that is known to be enough.
    fn steps(&self, b: &mut Body, steps: &[usize], came: &[Id], deep: usize, settler: &mut Settler, counted: &mut Counted, back: Option<&str>) -> bool {
        let is_settled = settler.first_fits(steps);
        let by = (self.t.steps[steps[0]].by == By::Said) as usize;
        (if is_settled { &mut counted.settled } else { &mut counted.looked_at })[by] += 1;
        if !is_settled {
            b.line(deep, "// More than one may fit, or stop the machine, as far as is known: all are looked at.");
            b.line(deep, "let mut steps = rt::Steps::<Self>::new();");
        }
        // Steps that follow each other and begin with the same conditions look at them once.
        let mut all: Vec<Vec<Do>> = vec![];
        for s in steps {
            let step = &self.t.steps[*s];
            let (line, _) = self.found.source.place(step.span.start);
            let done = if is_settled { b.low.does(step) } else { vec![Do::Can(*s)] };
            let todo = b.low.path(step, came, [vec![Do::Line(line)], done].concat());
            match all.last_mut().filter(|_| is_settled).and_then(|l| Some((together(l, &todo)?, l))) {
                Some((both, last)) => *last = both,
                None => all.push(todo),
            }
        }
        for todo in all {
            let before = b.scope.clone();
            // Where several are looked at, each has the values that the others have too.
            // Where it does not fit, the word is there for the next, or is given back.
            if is_settled { b.before(came.to_vec(), |b| b.all(&todo, deep)) } else { b.many_times(|b| b.all(&todo, deep)) }
            b.scope = before;
            if leaves(&todo) {
                return true;
            }
        }
        let nothing = back.map_or(NOTHING.to_string(), |w| format!("Ok(rt::Did::Nothing({w}))"));
        let taken = back.map_or("steps.take(self, out)".to_string(), |w| format!("Ok(steps.take(self, out)?.or({w}))"));
        b.line(deep, if is_settled { &nothing } else { &taken });
        true
    }

    // The rest of what `rt` asks.

    fn begin(&self) -> String {
        let Some(v) = &self.t.start else { return "        Ok(None)\n".into() };
        let mut b = Body::new(self, Scope::default());
        b.all(&[Do::Next(0, v.clone())], 2);
        b.text
    }

    fn facts(&self, place: usize, b: &mut Body, deep: usize) -> bool {
        let told = self.t.places[place].of.iter().flat_map(|i| &self.core.procs[*i].told);
        for t in told {
            if let ToldKind::Fact(_, e) = &t.kind {
                let l = format!("if !{} {{ return rt::stop(rt::What::Fact, {}); }}", b.own(e), self.at(t.span));
                b.line(deep, &l);
            }
        }
        if b.text.is_empty() {
            return false;
        }
        b.line(deep, "Ok(())");
        true
    }

    fn asks(&self, place: usize, b: &mut Body, deep: usize) -> bool {
        for (a, steps) in self.by_action(place, By::Asked) {
            b.line(deep, &format!("if word == {a} {{"));
            for (k, s) in self.core.acts[a].sorts.iter().enumerate() {
                b.line(deep + 1, &format!("let Some(given_{k}) = rt::serve::given::<{}>(given) else {{ return Ok(None) }};", self.sort(s)));
            }
            for s in steps {
                let before = b.scope.clone();
                let came = b.low.came(&self.core.acts[a].sorts);
                self.needed(b, &self.t.steps[s], &came, deep + 1);
                let todo = b.low.path(&self.t.steps[s], &came, vec![Do::Can(s)]);
                b.block("{", &todo, deep + 1);
                b.scope = before;
            }
            b.line(deep, "}");
        }
        !b.text.is_empty()
    }
    /// The values that must come with a question: without them there is no answer.
    fn needed(&self, b: &mut Body, s: &Step, came: &[Id], deep: usize) {
        if s.needs.is_empty() {
            return;
        }
        let missing: Vec<String> = s.needs.iter().map(|k| format!("given_{k}.is_none()")).collect();
        b.line(deep, &format!("if {} {{ return Ok(None); }}", missing.join(" || ")));
        for k in &s.needs {
            let n = b.scope.enter(came[*k], format!("w{}", k + 1), true);
            b.line(deep, &format!("let Some({n}) = &given_{k} else {{ return Ok(None) }};"));
        }
    }

    fn ignores(&self, place: usize, b: &mut Body, deep: usize) -> bool {
        for t in self.core.procs.iter().flat_map(|p| &p.told) {
            let ToldKind::Ignored(a, with, when) = &t.kind else { continue };
            // One that reads other variables speaks of another process.
            if told_reads(std::slice::from_ref(t)).iter().any(|i| !self.t.places[place].vars.contains(i)) {
                continue;
            }
            let before = b.scope.clone();
            let came = b.low.came(&self.core.acts[*a].sorts);
            let names: Vec<String> = came.iter().enumerate().map(|(k, i)| b.scope.enter(*i, format!("w{}", k + 1), true)).collect();
            b.line(deep, &format!("if let Word::{}{} = word {{", self.acts[*a], list_of(&names)));
            let todo = b.low.fits(with.as_deref().unwrap_or(&[]), &came, when.as_ref(), t.span, vec![Do::NoHarm]);
            b.all(&todo, deep + 1);
            b.line(deep, "}");
            b.scope = before;
        }
        if b.text.is_empty() {
            return false;
        }
        b.line(deep, "Ok(false)");
        true
    }

    fn see(&self, place: usize, b: &mut Body, deep: usize) -> bool {
        let one = |i: &Id| b.scope.of.get(i).map_or(String::new(), |n| format!("rt::text({}{})", if n.reference { "" } else { "&" }, n.text));
        let values: Vec<String> = self.t.places[place].vars.iter().map(one).collect();
        b.line(deep, &format!("rt::serve::seen({place}, &[{}])", values.join(", ")));
        true
    }

    /// The steps of a place that a word makes, by its action.
    fn by_action(&self, place: usize, by: By) -> Vec<(Id, Vec<usize>)> {
        let mut out = BTreeMap::<Id, Vec<usize>>::new();
        for s in self.steps_of(place, by, None) {
            if let Some((a, _)) = &self.t.steps[s].word {
                out.entry(*a).or_default().push(s);
            }
        }
        out.into_iter().collect()
    }
}

fn function(head: &str, body: String) -> String {
    format!("    {head} {{\n{body}    }}\n\n")
}

impl Counted {
    pub fn and(self, o: Counted) -> Counted {
        let add = |a: [usize; 2], b: [usize; 2]| [a[0] + b[0], a[1] + b[1]];
        Counted { settled: add(self.settled, o.settled), looked_at: add(self.looked_at, o.looked_at) }
    }
    /// As a comment of the printed text.
    pub fn told(&self) -> String {
        let ([a, b], [c, d]) = (self.settled, self.looked_at);
        format!("// The first step that fits is done: {a} words heard, {b} places that say something. All steps are looked at: {c} and {d}.\n\n")
    }
}
