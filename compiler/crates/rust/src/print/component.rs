//! The component of a program: the Rust that implements the `events` of `program.wit` with `program.rs`. From the same data as
//! the package; what the model does not say (the bytes of a given sort, a given function) is asked of who builds it.
use super::manifest::{Direction, Facts, Flags, Place, SortFact};
use super::name::different;
use super::wit::{self, Names};
use core_lang::tree::{Low, *};
use std::collections::BTreeSet;
use std::fmt::Write;

/// The words that the bindings write with `_` after them.
const RUST: &[&str] = &[
    "abstract", "as", "async", "await", "become", "box", "break", "const", "continue", "crate", "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "if", "impl",
    "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv", "pub", "ref", "return", "self", "static", "struct", "super", "trait", "true", "try", "type",
    "typeof", "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
];

/// An identifier of the package as the bindings write it, for a function, a field or a module.
fn snake(id: &str) -> String {
    let n = id.replace('-', "_");
    if RUST.contains(&n.as_str()) { format!("{n}_") } else { n }
}

/// And for a type or a case of one.
fn camel(id: &str) -> String {
    id.split('-').map(|w| w[..1].to_ascii_uppercase() + &w[1..]).collect()
}

/// Which way values of a sort go: out of the program, or into it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Way {
    Out,
    In,
}

struct Printer<'a> {
    facts: &'a Facts,
    names: Names,
    /// `ns::name` as modules of the bindings.
    package: String,
    /// The constructors, as `program.rs` names them.
    cons: Vec<Vec<String>>,
    /// The sorts with constructors that are turned into the other form, each way.
    out: BTreeSet<Id>,
    into: BTreeSet<Id>,
    /// Those that come as text and have inside what the text does not check: a `Pos` or a map.
    sound: BTreeSet<Id>,
    /// Whether a map with keys that have an end comes as text.
    finite: bool,
    /// What else is met, so that only what is used is written.
    given: bool,
    text: bool,
    integer: bool,
    wide: bool,
}

impl Printer<'_> {
    fn of(&self, i: Id) -> &SortFact {
        &self.facts.sorts[i]
    }

    /// Note what a value of this sort needs, on this way.
    fn need(&mut self, s: &Sort, way: Way) {
        match s {
            Sort::Num(n) if n.low == Low::Int => self.integer = true,
            Sort::Num(n) if n.wide => self.wide = true,
            Sort::List(e) | Sort::Set(e, _) => self.need(e, way),
            Sort::Map(..) => {
                self.text = true;
                if way == Way::In {
                    self.check(s);
                }
            }
            Sort::Name(i) if self.of(*i).cons.is_none() => self.given = true,
            Sort::Name(i) if self.names.circular.contains(i) => {
                self.text = true;
                if way == Way::In {
                    self.check(s);
                }
            }
            Sort::Name(i) => {
                let new = match way {
                    Way::Out => self.out.insert(*i),
                    Way::In => self.into.insert(*i),
                };
                if new {
                    let fields: Vec<Sort> = self.of(*i).cons.iter().flatten().flat_map(|c| &c.2).map(|f| f.1.sort.clone()).collect();
                    fields.iter().for_each(|s| self.need(s, way));
                }
            }
            _ => {}
        }
    }

    /// Note what must be asked of a value that was read as text.
    fn check(&mut self, s: &Sort) {
        match s {
            Sort::List(e) | Sort::Set(e, _) => self.check(e),
            Sort::Map(k, v) => {
                self.finite |= k.iter().all(|k| self.ends(k, &mut BTreeSet::new()));
                k.iter().chain([&**v]).for_each(|s| self.check(s));
            }
            Sort::Name(i) if self.unsure(s, &mut BTreeSet::new()) && self.sound.insert(*i) => {
                let fields: Vec<Sort> = self.of(*i).cons.iter().flatten().flat_map(|c| &c.2).map(|f| f.1.sort.clone()).collect();
                fields.iter().for_each(|s| self.check(s));
            }
            _ => {}
        }
    }

    /// Whether this sort has a `Pos` or a map inside.
    fn unsure(&self, s: &Sort, over: &mut BTreeSet<Id>) -> bool {
        match s {
            Sort::Num(n) => n.low == Low::Pos,
            Sort::Map(..) => true,
            Sort::List(e) | Sort::Set(e, _) => self.unsure(e, over),
            Sort::Name(i) => over.insert(*i) && self.of(*i).cons.iter().flatten().flat_map(|c| &c.2).any(|f| self.unsure(&f.1.sort, over)),
            _ => false,
        }
    }

    /// Whether the sort has finitely many values.
    fn ends(&self, s: &Sort, over: &mut BTreeSet<Id>) -> bool {
        match s {
            Sort::Bool => true,
            Sort::Set(e, _) => self.ends(e, over),
            Sort::Name(i) => {
                let cons = self.of(*i).cons.as_ref();
                let new = over.insert(*i);
                let ends = new && cons.is_some_and(|c| c.iter().flat_map(|c| &c.2).all(|f| self.ends(&f.1.sort, over)));
                over.remove(i);
                ends
            }
            _ => false,
        }
    }

    /// The type of the program for a sort, as `component.rs` names it.
    fn ours(&self, s: &Sort) -> String {
        match s {
            Sort::Bool => "bool".into(),
            Sort::Num(n) if n.low == Low::Int => "rt::Int".into(),
            Sort::Num(n) => if n.wide { "u128" } else { "u64" }.into(),
            Sort::List(e) => format!("Vec<{}>", self.ours(e)),
            Sort::Set(e, _) => format!("rt::Set<{}>", self.ours(e)),
            Sort::Name(i) if self.of(*i).cons.is_none() => self.of(*i).rust.clone(),
            Sort::Name(i) => format!("program::{}", self.of(*i).rust),
            Sort::Map(k, v) => {
                let keys: Vec<String> = k.iter().map(|k| self.ours(k)).collect();
                format!("rt::Map<{}, {}>", super::key::key(keys), self.ours(v))
            }
            Sort::Any => "rt::Never".into(),
        }
    }

    /// The statements that refuse what `x`, a reference to a value read as text, cannot be.
    fn checks(&self, s: &Sort, x: &str) -> String {
        match s {
            Sort::Num(n) if n.low == Low::Pos => format!("if *{x} == 0 {{ return Err(\"0 is not a Pos\".into()); }} "),
            Sort::List(e) | Sort::Set(e, _) => {
                let each = self.checks(e, "x");
                if each.is_empty() { each } else { format!("for x in {x}.iter() {{ {each}}} ") }
            }
            Sort::Name(i) if self.sound.contains(i) => format!("sound_{i}({})?; ", x.trim_start_matches('(').trim_end_matches(')')),
            Sort::Map(k, v) => {
                let keys_of = k.len();
                let keys: String = k.iter().enumerate().map(|(n, s)| self.checks(s, &if k.len() == 1 { "k".into() } else { format!("(&{})", super::key::part("k", n, keys_of)) })).collect();
                format!(
                    "{{ let rest = {x}.elsewhere(0).map_err(|_| \"a map says one value for all other keys\".to_string())?; \
                    for k in {x}.keys(0).map_err(|_| \"a map without rows\".to_string())? {{ \
                    let value = {x}.at(k, 0).map_err(|_| \"a map has no value at a key\".to_string())?; \
                    if value == rest {{ return Err(\"a map has a row that says what holds anyway\".into()); }} {keys}{}}} {}}} ",
                    self.checks(v, "(&value)"),
                    self.checks(v, "(&rest)")
                )
            }
            _ => String::new(),
        }
    }

    fn soundness(&self) -> String {
        let mut o = String::new();
        for &i in &self.sound {
            let _ = writeln!(o, "\nfn sound_{i}(x: &program::{}) -> Result<(), String> {{\n    match x {{", self.of(i).rust);
            for (k, c) in self.of(i).cons.iter().flatten().enumerate() {
                let v: Vec<String> = (0..c.2.len()).map(|j| format!("v{j}")).collect();
                let tuple = if v.is_empty() { String::new() } else { format!("({})", v.join(", ")) };
                let all: String = c.2.iter().zip(&v).map(|(f, v)| self.checks(&f.1.sort, v)).collect();
                let _ = writeln!(o, "        program::{}::{}{tuple} => {{ {all}}}", self.of(i).rust, self.cons[i][k]);
            }
            o += "    }\n    Ok(())\n}\n";
        }
        o
    }

    /// Whether the form of this sort in the bindings holds memory: an import takes such a value by reference.
    fn borrowed(&self, s: &Sort, over: &mut BTreeSet<Id>) -> bool {
        match s {
            Sort::List(_) | Sort::Set(..) | Sort::Map(..) => true,
            Sort::Name(i) => {
                self.of(*i).cons.is_none() || self.names.circular.contains(i) || over.insert(*i) && self.of(*i).cons.iter().flatten().flat_map(|c| &c.2).any(|f| self.borrowed(&f.1.sort, over))
            }
            _ => false,
        }
    }

    /// The type of the bindings for a sort with constructors.
    fn theirs(&self, i: Id) -> String {
        format!("wit::{}::types::{}", self.package, camel(&self.names.sorts[i]))
    }

    /// The expression that gives the value of the package for `x`, a reference to that of the program. It can use `?`.
    fn out(&self, s: &Sort, x: &str) -> String {
        match s {
            Sort::Bool => format!("*{x}"),
            Sort::Num(n) if n.low == Low::Int => format!("integer_out(*{x})"),
            Sort::Num(n) if n.wide => format!("wide_out(*{x})"),
            Sort::Num(_) => format!("*{x}"),
            Sort::List(e) | Sort::Set(e, _) => format!("{x}.iter().map(|x| -> Result<_, String> {{ Ok({}) }}).collect::<Result<Vec<_>, String>>()?", self.out(e, "x")),
            Sort::Name(i) if self.of(*i).cons.is_none() => format!("Encoded::encode({x})"),
            Sort::Name(i) if !self.names.circular.contains(i) => format!("out_{i}({x})?"),
            _ => format!("text_out({x})?"),
        }
    }

    /// The expression that gives the value of the program for `x`, a value of the package. It can use `?`.
    fn into(&self, s: &Sort, x: &str) -> String {
        match s {
            Sort::Num(n) if n.low == Low::Int => format!("integer_in({x})?"),
            Sort::Num(n) => {
                let number = if n.wide { format!("wide_in({x})") } else { x.to_string() };
                if n.low == Low::Pos { format!("positive({number})?") } else { number }
            }
            Sort::List(e) | Sort::Set(e, _) => {
                let each = format!("{x}.into_iter().map(|x| -> Result<_, String> {{ Ok({}) }}).collect::<Result<Vec<_>, String>>()?", self.into(e, "x"));
                if matches!(s, Sort::Set(..)) { format!("set_in({each})?") } else { each }
            }
            Sort::Name(i) if self.of(*i).cons.is_none() => format!("given_in({x})?"),
            Sort::Name(i) if !self.names.circular.contains(i) => format!("in_{i}({x})?"),
            Sort::Map(..) | Sort::Name(_) => {
                let checks = self.checks(s, "(&read)");
                if checks.is_empty() { format!("text_in({x})?") } else { format!("{{ let read: {} = text_in({x})?; {checks}read }}", self.ours(s)) }
            }
            _ => x.to_string(),
        }
    }

    /// The pattern or the expression of one constructor on each side, over `v0`, `v1`, ..: that of the program and that of the
    /// package.
    fn sides(&self, i: Id, k: usize) -> (String, String, Vec<String>, Vec<String>) {
        let cons = self.of(i).cons.as_ref().expect("it has constructors");
        let n = cons[k].2.len();
        let v: Vec<String> = (0..n).map(|j| format!("v{j}")).collect();
        let tuple = if n == 0 { String::new() } else { format!("({})", v.join(", ")) };
        let ours = format!("program::{}::{}{tuple}", self.of(i).rust, self.cons[i][k]);
        let fields: Vec<String> = (0..n).map(|j| snake(&self.names.fields[&(i, k, j)])).collect();
        let named = |ty: &str| format!("{ty} {{ {} }}", fields.iter().zip(&v).map(|(f, v)| format!("{f}: {v}")).collect::<Vec<_>>().join(", "));
        let case = || format!("{}::{}", self.theirs(i), camel(&self.names.cons[&(i, k)]));
        let theirs = if cons.iter().all(|c| c.2.is_empty()) {
            case()
        } else if cons.len() == 1 {
            named(&self.theirs(i))
        } else if let Some(r) = self.names.records.get(&(i, k)) {
            format!("{}({})", case(), named(&format!("wit::{}::types::{}", self.package, camel(r))))
        } else {
            format!("{}{tuple}", case())
        };
        let out = cons[k].2.iter().enumerate().map(|(j, f)| self.out(&f.1.sort, &v[j])).collect();
        let into = cons[k].2.iter().enumerate().map(|(j, f)| self.into(&f.1.sort, &v[j])).collect();
        (ours, theirs, out, into)
    }

    /// A function for each sort with constructors, each way that it goes.
    fn conversions(&self) -> String {
        let mut o = String::new();
        for (way, sorts) in [(Way::Out, &self.out), (Way::In, &self.into)] {
            for &i in sorts {
                let ours = format!("program::{}", self.of(i).rust);
                let (name, from, to) = match way {
                    Way::Out => (format!("out_{i}"), format!("&{ours}"), self.theirs(i)),
                    Way::In => (format!("in_{i}"), self.theirs(i), ours),
                };
                let _ = writeln!(o, "\n/// `{}`\nfn {name}(x: {from}) -> Result<{to}, String> {{\n    Ok(match x {{", self.of(i).name);
                for k in 0..self.cons[i].len() {
                    let (ours, theirs, out, into) = self.sides(i, k);
                    let (pattern, mut built, values) = match way {
                        Way::Out => (ours, theirs, out),
                        Way::In => (theirs, ours, into),
                    };
                    // Each name is put where its value stands, the last first: `v1` is a beginning of `v10`.
                    for (j, value) in values.iter().enumerate().rev() {
                        built = put(&built, j, value);
                    }
                    let _ = writeln!(o, "        {pattern} => {built},");
                }
                o += "    })\n}\n";
            }
        }
        o
    }

    /// The `functions` of the package as those that `given` must have.
    fn functions(&self) -> String {
        if self.facts.funs.is_empty() {
            return String::new();
        }
        let mut o = "\n/// Each function that the model declares and does not define, as the import of the package: `given` takes them with\n\
            /// `pub use super::component::functions::*;`, or writes its own instead. An answer that is no value of its sort stops the\n\
            /// component: a function has no way to say that it failed.\npub mod functions {\n    use super::*;\n    use super::super::program::*;\n"
            .to_string();
        for (g, id) in self.facts.funs.iter().zip(&self.names.funs) {
            let (mut params, mut passed) = (vec![], vec![]);
            for (k, t) in g.params.iter().enumerate() {
                let a = format!("a{}", k + 1);
                let (rust, x) = match &t.sort {
                    Sort::Bool | Sort::Num(_) => (t.rust.clone(), format!("(&{a})")),
                    Sort::List(_) => (format!("&[{}]", t.rust.strip_prefix("Vec<").and_then(|r| r.strip_suffix('>')).unwrap_or(&t.rust)), a.clone()),
                    _ => (format!("&{}", t.rust), a.clone()),
                };
                params.push(format!("{a}: {rust}"));
                let value = format!("sent({:?}, (|| -> Result<_, String> {{ Ok({}) }})())", g.name, self.out(&t.sort, &x));
                passed.push(if self.borrowed(&t.sort, &mut BTreeSet::new()) { format!("&{value}") } else { value });
            }
            let call = format!("wit::{}::functions::{}({})", self.package, snake(id), passed.join(", "));
            let _ = writeln!(
                o,
                "\n    pub fn {}({}) -> {} {{\n        let answer = {call};\n        sent({:?}, (|| -> Result<_, String> {{ Ok({}) }})())\n    }}",
                g.rust,
                params.join(", "),
                g.result.rust,
                g.name,
                self.into(&g.result.sort, "answer")
            );
        }
        o + "}\n"
    }

    /// The values of an action, as a tuple of the package where there are several.
    fn action(&self, a: usize) -> (String, String) {
        let act = &self.facts.acts[a];
        let v: Vec<String> = (0..act.values.len()).map(|j| format!("v{j}")).collect();
        let ours = format!("program::Action::{}{}", act.rust, if v.is_empty() { String::new() } else { format!("({})", v.join(", ")) });
        let theirs = match v.len() {
            0 => String::new(),
            1 => "(v0)".into(),
            _ => format!("(({}))", v.join(", ")),
        };
        (ours, format!("{}{theirs}", camel(&self.names.acts[a])))
    }
}

/// `text` with `value` where `vJ` stands alone.
fn put(text: &str, j: usize, value: &str) -> String {
    let name = format!("v{j}");
    let word = |c: Option<char>| c.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
    let (mut o, mut rest) = (String::new(), text);
    while let Some(at) = rest.find(&name) {
        let (before, after) = (&rest[..at], &rest[at + name.len()..]);
        // A field of the package may be called `v0` too: there a `:` follows.
        let alone = !word(before.chars().next_back()) && !word(after.chars().next()) && !after.starts_with(':');
        o += before;
        o += if alone { value } else { &name };
        rest = after;
    }
    o + rest
}

fn place(p: &Place) -> String {
    format!("{}:{}:{}", p.0, p.1, p.2)
}

impl Facts {
    /// `component.rs`, beside `program.rs`: the package of `f.wit` implemented with it.
    pub fn component(&self, f: &Flags<'_>) -> Result<String, String> {
        let package = f.wit.ok_or("--component: a component implements a package: give `--wit namespace:name`")?;
        let (text, names) = wit::package(self, f, package)?;
        // These are names of the bindings themselves, or of no type of Rust.
        for (s, id) in self.sorts.iter().zip(&names.sorts) {
            if ["Guest", "GuestMachine", "MachineBorrow", "Self"].contains(&camel(id).as_str()) {
                return Err(format!("{}: --component: the sort `{}` has a name that the bindings take", place(&s.at), s.name));
            }
        }
        for (i, s) in self.sorts.iter().enumerate() {
            if (0..s.cons.as_ref().map_or(0, Vec::len)).any(|k| camel(&names.cons[&(i, k)]) == "Self") {
                return Err(format!("{}: --component: a constructor of `{}` has a name that the bindings take", place(&s.at), s.name));
            }
        }
        for (a, id) in self.acts.iter().zip(&names.acts) {
            if camel(id) == "Self" {
                return Err(format!("{}: --component: the action `{}` has a name that the bindings take", place(&a.at), a.name));
            }
        }
        let modules = package.split('@').next().unwrap_or(package).split(':').map(snake).collect::<Vec<_>>().join("::");
        let cons = self.sorts.iter().map(|s| different(s.cons.iter().flatten().map(|c| &c.0), &mut BTreeSet::new())).collect();
        let mut p = Printer { facts: self, names, package: modules, cons, out: BTreeSet::new(), into: BTreeSet::new(), sound: BTreeSet::new(), finite: false, given: false, text: false, integer: false, wide: false };
        let of = |d: Direction| (0..self.acts.len()).filter(|&a| self.direction(&self.acts[a].name, f) == d).collect::<Vec<_>>();
        let (inputs, outputs) = (of(Direction::Input), of(Direction::Output));
        for &a in &outputs {
            self.acts[a].values.iter().for_each(|t| p.need(&t.sort, Way::Out));
        }
        let finite = |at: &Place| format!("{}: --component: a map with finitely many keys cannot come from the host: that it has them all is not checked", place(at));
        for &a in &inputs {
            self.acts[a].values.iter().for_each(|t| p.need(&t.sort, Way::In));
            if p.finite {
                return Err(finite(&self.acts[a].at));
            }
        }
        for g in &self.funs {
            g.params.iter().for_each(|t| p.need(&t.sort, Way::Out));
            p.need(&g.result.sort, Way::In);
            if p.finite {
                return Err(finite(&g.at));
            }
        }
        Ok(print(&p, &text, &inputs, &outputs))
    }
}

fn print(p: &Printer<'_>, package: &str, inputs: &[usize], outputs: &[usize]) -> String {
    let events = format!("wit::exports::{}::events", p.package);
    let mut o = format!(
        "//! Made by `compiler rust` from the model: do not write here.\n\
        //! The component of `program.rs`: a module beside `program` and `given` in a crate of type `cdylib` that has `rt` and\n\
        //! `wit-bindgen`.\n\
        #![allow(dead_code, unused_imports, unused_variables, non_snake_case, non_camel_case_types, unreachable_patterns, clippy::all)]\n\n\
        use super::{{given, program}};\nuse std::cell::RefCell;\n\n\
        mod wit {{\n    wit_bindgen::generate!({{ inline: r##\"{package}\"##, world: \"program\" }});\n    use super::Component;\n    export!(Component with_types_in self);\n}}\n\
        use {events} as events;\n"
    );
    if p.given {
        o += "\n/// The bytes of a given sort: one value in one form. `given` says them for each of its sorts that crosses.\n\
            #[diagnostic::on_unimplemented(message = \"the component needs the bytes of the given sort `{Self}`\", note = \"write `impl component::Encoded for {Self}` in `given`\")]\n\
            pub trait Encoded: Sized {\n    fn encode(&self) -> Vec<u8>;\n    /// `None` where these bytes are no value.\n    fn decode(bytes: &[u8]) -> Option<Self>;\n}\n\n\
            fn given_in<T: Encoded>(bytes: Vec<u8>) -> Result<T, String> {\n    match T::decode(&bytes) {\n        Some(x) if x.encode() == bytes => Ok(x),\n        \
            _ => Err(format!(\"{bytes:?} is not the form of a value of {}\", std::any::type_name::<T>())),\n    }\n}\n";
    }
    if p.text {
        o += "\n/// The text form of `rt::Val`. A map that is a rule has none: what is written of it cannot be read back.\n\
            fn text_out<T: rt::Val>(x: &T) -> Result<String, String> {\n    let text = rt::text(x);\n    text_in::<T>(text.clone()).map_err(|_| \"a map that is a rule has no form in WIT\".to_string())?;\n    Ok(text)\n}\n\n\
            fn text_in<T: rt::Val>(text: String) -> Result<T, String> {\n    let mut rest = text.as_str();\n    match T::get(&mut rest) {\n        Some(x) if rest.is_empty() && rt::text(&x) == text => Ok(x),\n        \
            _ => Err(format!(\"`{text}` is not the text of a value\")),\n    }\n}\n";
    }
    if p.integer {
        let ty = format!("wit::{}::types::Integer", p.package);
        let _ = write!(
            o,
            "\nfn integer_out(x: rt::Int) -> {ty} {{\n    {ty} {{ negative: x.below(), high: (x.size() >> 64) as u64, low: x.size() as u64 }}\n}}\n\n\
            fn integer_in(x: {ty}) -> Result<rt::Int, String> {{\n    let size = u128::from(x.high) << 64 | u128::from(x.low);\n    \
            if x.negative && size == 0 {{ Err(\"there is no negative zero\".into()) }} else {{ Ok(rt::Int::new(x.negative, size)) }}\n}}\n"
        );
    }
    if p.wide {
        let ty = format!("wit::{}::types::Wide", p.package);
        let _ = write!(o, "\nfn wide_out(x: u128) -> {ty} {{\n    {ty} {{ high: (x >> 64) as u64, low: x as u64 }}\n}}\n\nfn wide_in(x: {ty}) -> u128 {{\n    u128::from(x.high) << 64 | u128::from(x.low)\n}}\n");
    }
    o += "\nfn positive<T: Default + PartialEq>(x: T) -> Result<T, String> {\n    if x == T::default() { Err(\"0 is not a Pos\".into()) } else { Ok(x) }\n}\n\n\
        /// A value that is there twice would be lost in a set: it is refused.\n\
        fn set_in<T: Ord>(all: Vec<T>) -> Result<rt::Set<T>, String> {\n    let n = all.len();\n    let set: rt::Set<T> = all.into_iter().collect();\n    \
        if set.len() == n { Ok(set) } else { Err(\"a set has a value twice\".into()) }\n}\n\n\
        /// What goes to or comes from a given function: there is nobody to tell of a failure.\n\
        fn sent<T>(function: &str, x: Result<T, String>) -> T {\n    x.unwrap_or_else(|why| panic!(\"the function {function}: {why}\"))\n}\n";
    o += &p.conversions();
    o += &p.soundness();
    o += &p.functions();
    o += &adapter(p, inputs, outputs);
    o
}

/// The resource `machine`: a `rt::host::Host` over the program.
fn adapter(p: &Printer<'_>, inputs: &[usize], outputs: &[usize]) -> String {
    let at = |a: usize| {
        let at = &p.facts.acts[a].at;
        format!("({:?}, {}, {})", at.0, at.1, at.2)
    };
    let mut o = String::new();
    if !inputs.is_empty() {
        o += "\n/// An input as the program has it, or where and why it is none.\nfn input(event: events::Input) -> Result<program::Action, events::Fault> {\n    match event {\n";
        for &a in inputs {
            let (ours, theirs) = p.action(a);
            let mut built = ours;
            for (j, t) in p.facts.acts[a].values.iter().enumerate().rev() {
                built = put(&built, j, &p.into(&t.sort, &format!("v{j}")));
            }
            let _ = writeln!(o, "        events::Input::{theirs} => (|| -> Result<_, String> {{ Ok({built}) }})().map_err(|why| told({}, format!(\"input: {{why}}\"))),", at(a));
        }
        o += "    }\n}\n";
    }
    if !outputs.is_empty() {
        o += "\n/// The outputs of a label; the input that was heard is not one.\nfn outputs(label: &[program::Action]) -> Result<Vec<events::Output>, events::Fault> {\n    let mut all = vec![];\n    for action in label {\n        match action {\n";
        for &a in outputs {
            let (ours, theirs) = p.action(a);
            let mut built = theirs;
            for (j, t) in p.facts.acts[a].values.iter().enumerate().rev() {
                built = put(&built, j, &p.out(&t.sort, &format!("v{j}")));
            }
            let _ = writeln!(o, "            {ours} => all.push((|| -> Result<_, String> {{ Ok(events::Output::{built}) }})().map_err(|why| told({}, why))?),", at(a));
        }
        for &a in inputs {
            let _ = writeln!(o, "            program::Action::{} {{ .. }} => {{}}", p.facts.acts[a].rust);
        }
        o += "            other => unreachable!(\"{other:?} is in no outer label\"),\n        }\n    }\n    Ok(all)\n}\n";
    }
    let none = if outputs.is_empty() { "" } else { " outputs: vec![]," };
    let step = if outputs.is_empty() {
        "Ok(rt::host::Turn::Step(_)) => turn(events::Status::Step),".to_string()
    } else {
        "Ok(rt::host::Turn::Step(step)) => match outputs(step.label) {\n            Ok(outputs) => events::Turn { status: events::Status::Step, outputs, fault: None },\n            \
        // The step is taken and cannot be told whole: the machine stops here, so that nothing goes on without it.\n            \
        Err(fault) => {\n                machine.stopped = Some(fault.clone());\n                failed(fault)\n            }\n        },"
            .to_string()
    };
    let _ = write!(
        o,
        "\nfn told((file, line, column): (&str, u32, u32), what: String) -> events::Fault {{\n    events::Fault {{ file: file.into(), line, column, what }}\n}}\n\n\
        fn faulted(fault: rt::Fault) -> events::Fault {{\n    told(program::AT[fault.at as usize], format!(\"{{:?}}\", fault.what))\n}}\n\n\
        fn failed(fault: events::Fault) -> events::Turn {{\n    events::Turn {{ status: events::Status::Fault,{none} fault: Some(fault) }}\n}}\n\n\
        fn turn(status: events::Status) -> events::Turn {{\n    events::Turn {{ status,{none} fault: None }}\n}}\n\n\
        struct Running {{\n    host: rt::host::Host<program::State>,\n    stopped: Option<events::Fault>,\n}}\n\n\
        impl Running {{\n    fn turn(&mut self) -> events::Turn {{\n        let machine = self;\n        if let Some(fault) = &machine.stopped {{\n            return failed(fault.clone());\n        }}\n        \
        match machine.host.turn() {{\n        {step}\n        Ok(rt::host::Turn::Waiting) => turn(events::Status::Waiting),\n        Ok(rt::host::Turn::Deadlock) => turn(events::Status::Deadlock),\n        \
        Ok(rt::host::Turn::Terminated) => turn(events::Status::Terminated),\n        Ok(rt::host::Turn::Unheard(_)) => unreachable!(\"there is no answer without a question\"),\n        \
        Err(fault) => failed(faulted(fault)),\n        }}\n    }}\n}}\n\n\
        pub struct ComponentMachine(RefCell<Running>);\n\n\
        impl events::GuestMachine for ComponentMachine {{\n    fn start() -> Result<events::Machine, events::Fault> {{\n        let state = program::State::initial().map_err(faulted)?;\n        \
        Ok(events::Machine::new(ComponentMachine(RefCell::new(Running {{ host: rt::host::Host::new(state), stopped: None }}))))\n    }}\n"
    );
    if !inputs.is_empty() {
        o += "\n    /// The input waits until it is heard, after those offered before it; then one turn is taken.\n    fn offer(&self, event: events::Input) -> events::Turn {\n        let running = &mut *self.0.borrow_mut();\n        \
            match input(event) {\n            Ok(input) => {\n                running.host.offer(input);\n                running.turn()\n            }\n            Err(fault) => failed(fault),\n        }\n    }\n";
    }
    o += "\n    fn advance(&self) -> events::Turn {\n        self.0.borrow_mut().turn()\n    }\n}\n\n\
        pub struct Component;\n\nimpl events::Guest for Component {\n    type Machine = ComponentMachine;\n}\n";
    o
}
