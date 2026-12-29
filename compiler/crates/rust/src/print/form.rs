//! What goes from this program to another and back: the bytes of each word, and of each sort that is in one. `rt::Form` says what they are.
use super::name::{clean, unused};
use super::sort::numbers;
use super::wiring::Shell;
use super::{list_of, Given};
use ::wiring::tree::{Far, How, Type, Wiring, Words};
use core_lang::tree::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syntax::wiring::tree::{Args, Ty, TyKind};

/// The names of the numbers of what crosses: `WORDS`; where several are far, one for each, with its name before.
pub fn numbers_of(w: &Wiring) -> Vec<String> {
    let one = |f: &Far| if w.between().count() == 1 { "WORDS".into() } else { clean(&f.name) + "_WORDS" };
    w.between().map(|(f, _)| one(f)).collect()
}

/// The types of the program that `rt` does not know, by their text, each with the beginning of the names of its two functions.
type Unknown = BTreeMap<String, String>;

impl Shell<'_, '_> {
    pub fn forms(&self) -> String {
        let far: Vec<(&Far, &Words)> = self.w.between().collect();
        if far.is_empty() {
            return String::new();
        }
        let sorts = self.that_cross();
        let words: BTreeSet<Id> = far.iter().flat_map(|(_, k)| k.told.into_iter().chain([k.said])).collect();
        let mut used: BTreeSet<String> = self.m.funs.iter().cloned().collect();
        let mut unknown = Unknown::new();
        let mut o = self.asked_of_given(&sorts, &mut unknown, &mut used);
        let names: Vec<String> = far.iter().flat_map(|(f, _)| [clean(&format!("{}.written", f.name)), clean(&format!("{}.read", f.name))]).map(|n| unused(n, &mut used)).collect();
        o += &self.forms_of(sorts.iter().filter(|i| !words.contains(i)), &unknown);
        for (((f, k), number), names) in far.iter().zip(numbers_of(self.w)).zip(names.chunks(2)) {
            o += &self.words(f, k, &number, names, &unknown);
        }
        o
    }

    /// The sorts with a name in what goes to another program or comes from it.
    fn that_cross(&self) -> BTreeSet<Id> {
        let mut sorts = BTreeSet::new();
        for (_, k) in self.w.between() {
            let of = |i: Id, n: usize| self.m.core.sorts[i].cons.iter().flatten().take(n).flat_map(|c| &c.fields).map(|f| &f.1);
            k.told.into_iter().flat_map(|i| of(i, k.to.len())).chain(of(k.said, k.from.len())).for_each(|s| self.crossing(s, &mut sorts));
        }
        sorts
    }
    /// The types of these sorts that `rt` does not know are added to `unknown`; and the lines that say what `given` has for them.
    fn asked_of_given(&self, sorts: &BTreeSet<Id>, unknown: &mut Unknown, used: &mut BTreeSet<String>) -> String {
        let before = unknown.clone();
        for t in sorts.iter().filter(|i| self.m.typed.contains(i)).filter_map(|i| self.w.types.get(i)).filter(|t| !self.is_known(t)) {
            let text = self.m.type_of(t);
            unknown.entry(text.clone()).or_insert_with(|| {
                let parts: Vec<&str> = text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').filter(|p| !p.is_empty()).collect();
                unused(parts.join("_"), used)
            });
        }
        let mut o = String::new();
        for (ty, n) in unknown.iter().filter(|(ty, _)| !before.contains_key(*ty)) {
            let _ = writeln!(o, "// `{ty}` crosses, and `rt` does not know it: `given` has `fn {n}_put(x: &{ty}, o: &mut Vec<u8>)` and\n// `fn {n}_get(b: &mut &[u8]) -> Option<{ty}>`, which takes its bytes from the front.\n");
        }
        o
    }
    fn forms_of<'i>(&self, sorts: impl Iterator<Item = &'i Id>, unknown: &Unknown) -> String {
        let mut o = String::new();
        for i in sorts.filter(|i| !self.m.typed.contains(i)) {
            let (puts, gets) = self.by_place(*i, usize::MAX, unknown);
            let _ = writeln!(o, "impl rt::Form for {} {{\n    fn put(&self, o: &mut Vec<u8>) {{\n        match self {{\n{puts}        }}\n    }}\n    fn get(b: &mut &[u8]) -> Option<Self> {{\n        Some(match rt::place(b)? {{\n{gets}            _ => return None,\n        }})\n    }}\n}}\n", self.m.sorts[*i]);
        }
        o
    }

    /// A module with what the code around the program says to it, hears from it and asks it, as bytes: the other side of `words.ts`.
    pub fn border(&self) -> String {
        let (border, m) = (self.w.border(), self.m);
        let there = self.that_cross();
        let funs = || self.w.questions.iter().map(|f| &m.core.funs[*f]);
        let words = border.said.iter().map(|e| &self.w.events[*e]).chain(&self.w.outputs).flat_map(|w| &w.sorts);
        let mut sorts = BTreeSet::new();
        words.chain(funs().flat_map(|f| f.params.iter().chain([&f.result]))).for_each(|s| self.crossing(s, &mut sorts));
        let (mut used, mut unknown): (BTreeSet<String>, _) = (m.funs.iter().cloned().collect(), Unknown::new());
        self.asked_of_given(&there, &mut unknown, &mut used);
        let mut o = self.asked_of_given(&sorts, &mut unknown, &mut used);
        o += &self.forms_of(sorts.difference(&there), &unknown);
        let _ = writeln!(o, "/// The number of `words.ts`: another where any name, order or sort of what crosses is another.\npub const WORDS: u64 = {:#018x};\n", border.number);
        let get = |sorts: &[Sort]| list_of(&sorts.iter().map(|s| self.get(s, &unknown)).collect::<Vec<_>>());
        let said: String = border.said.iter().enumerate().map(|(k, e)| format!("        {k} => Event::{}{},\n", self.j.events[*e], get(&self.w.events[*e].sorts))).collect();
        let _ = writeln!(o, "/// The event that has these bytes, and no byte more.\npub fn said(b: &[u8]) -> Option<Event> {{\n    let b = &mut &b[..];\n    let e = match rt::place(b)? {{\n{said}        _ => return None,\n    }};\n    b.is_empty().then_some(e)\n}}\n");
        let mut told = String::new();
        for (k, (n, w)) in self.j.outs.iter().zip(&self.w.outputs).enumerate() {
            let names: Vec<String> = numbers(w.sorts.len()).iter().map(|n| format!("w{n}")).collect();
            let put: String = names.iter().zip(&w.sorts).map(|(n, s)| format!(" {};", self.put(s, n, &unknown))).collect();
            let _ = writeln!(told, "        Out::{n}{} => {{ rt::put_place({k}, o);{put} }}", list_of(&names));
        }
        let told = if told.is_empty() { "    match *w {}\n".to_string() } else { format!("    let mut bytes = vec![];\n    let o = &mut bytes;\n    match w {{\n{told}    }}\n    bytes\n") };
        let _ = writeln!(o, "/// The bytes of what goes out.\npub fn told(w: &Out) -> Vec<u8> {{\n{told}}}\n");
        let mut seen = String::new();
        for (k, f) in self.w.questions.iter().enumerate() {
            let sorts = &m.core.funs[*f].params;
            let _ = writeln!(seen, "        {k} => {{");
            for (k, s) in sorts.iter().enumerate() {
                let _ = writeln!(seen, "            let w{} = {};", k + 1, self.get(s, &unknown));
            }
            let given = sorts.iter().enumerate().map(|(k, s)| format!("{}w{}", if super::sort::copied(s) { "" } else { "&" }, k + 1)).chain(["0".into()]).collect::<Vec<_>>().join(", ");
            let _ = writeln!(seen, "            if !b.is_empty() {{\n                return None;\n            }}\n            world.{}({given}).map(|v| {{\n                let (v, mut bytes) = (&v, vec![]);\n                let o = &mut bytes;\n                {};\n                bytes\n            }})\n        }}", m.funs[*f], self.put(&m.core.funs[*f].result, "v", &unknown));
        }
        let _ = writeln!(o, "/// The bytes of the answer to the question that has these.\npub fn seen(world: &World, b: &[u8]) -> Option<rt::Ran<Vec<u8>>> {{\n    let b = &mut &b[..];\n    Some(match rt::place(b)? {{\n{seen}        _ => return None,\n    }})\n}}");
        let inside: String = o.lines().map(|l| if l.is_empty() { "\n".into() } else { format!("    {l}\n") }).collect();
        format!("/// What the code around this program says to it, hears from it and asks it, as bytes.\npub mod words {{\n    use super::*;\n\n{inside}}}\n\n")
    }

    fn words(&self, f: &Far, k: &Words, number: &str, names: &[String], unknown: &Unknown) -> String {
        let m = self.m;
        // In a trial the bytes are a sort made up, and so are the two functions that the rows call.
        let is_made_up = m.given == Given::Invented;
        // In an `impl` the lines stand one step further in.
        let through = self.w.through.iter().any(|x| x.name == f.name);
        let (written, read_) = if through { ("of", "for") } else { ("for", "of") };
        let out = |lines: &str| lines.replace("            ", "        ");
        let (bytes, said) = (m.sort(&m.core.funs[k.reads].params[0]), &m.sorts[k.said]);
        let mut o = format!("/// Of the words between {} `{}`: another where any name, order or sort of one is another.\npub const {number}: u64 = {:#018x};\n\n", if through { "another program and" } else { "this program and" }, f.name, k.number);
        if let (Some(told), Some(writes)) = (k.told, k.writes) {
            let _ = writeln!(o, "/// The bytes of a word {written} `{}`.\npub fn {}(w: &{}) -> Vec<u8> {{\n    let mut bytes = vec![];\n    let o = &mut bytes;\n    match w {{\n{}    }}\n    bytes\n}}", f.name, names[0], m.sorts[told], out(&self.by_place(told, usize::MAX, unknown).0));
            if !is_made_up {
                let _ = writeln!(o, "pub fn {}(w: &{}, _at: u32) -> rt::Ran<{bytes}> {{\n    Ok(rt::Of({}(w).into()))\n}}\n", m.funs[writes], m.sorts[told], names[0]);
            }
        }
        let gets = out(&self.by_place(k.said, k.from.len(), unknown).1);
        let read = if gets.is_empty() { "    None\n".to_string() } else { format!("    let b = &mut &b[..];\n    let w = match rt::place(b)? {{\n{gets}        _ => return None,\n    }};\n    b.is_empty().then_some(w)\n") };
        let _ = writeln!(o, "/// The word {read_} `{}` that has these bytes, and no byte more.\npub fn {}(b: &[u8]) -> Option<{said}> {{\n{read}}}", f.name, names[1]);
        if is_made_up {
            return o + "\n";
        }
        let _ = writeln!(o, "pub fn {}(w: &{bytes}, _at: u32) -> rt::Ran<{said}> {{\n    Ok({}(&w.0).unwrap_or_else(|| {}(w.clone())))\n}}\n", m.funs[k.reads], names[1], m.constructor(k.said, k.from.len()));
        o
    }

    /// The sorts with a name that are in this one.
    fn crossing(&self, s: &Sort, met: &mut BTreeSet<Id>) {
        match s {
            Sort::List(e) | Sort::Set(e, _) => self.crossing(e, met),
            Sort::Name(i) if met.insert(*i) => {
                self.m.core.sorts[*i].cons.iter().flatten().flat_map(|c| &c.fields).for_each(|f| self.crossing(&f.1, met));
                if let Some(t) = self.w.types.get(i).filter(|t| self.m.typed.contains(i) && self.is_known(t)) {
                    t.sorts.values().for_each(|s| self.crossing(s, met));
                }
            }
            _ => {}
        }
    }

    /// A line for each of the first constructors: how it is written, and how it is read.
    fn by_place(&self, sort: Id, first: usize, unknown: &Unknown) -> (String, String) {
        let (mut puts, mut gets) = (String::new(), String::new());
        for (k, c) in self.m.core.sorts[sort].cons.iter().flatten().enumerate().take(first) {
            let names: Vec<String> = numbers(c.fields.len()).iter().map(|n| format!("w{n}")).collect();
            let here = self.m.constructor(sort, k);
            let put: String = names.iter().zip(&c.fields).map(|(n, f)| format!(" {};", self.put(&f.1, n, unknown))).collect();
            let get: Vec<String> = c.fields.iter().map(|f| self.get(&f.1, unknown)).collect();
            let _ = writeln!(puts, "            {here}{} => {{ rt::put_place({k}, o);{put} }}", list_of(&names));
            let _ = writeln!(gets, "            {k} => {here}{},", list_of(&get));
        }
        (puts, gets)
    }
    /// `x` is lent.
    fn put(&self, s: &Sort, x: &str, unknown: &Unknown) -> String {
        match s {
            Sort::List(e) if !self.has_form(s) => format!("rt::put_each({x}.iter(), o, |x, o| {})", self.put(e, "x", unknown)),
            Sort::Set(e, _) if !self.has_form(s) => format!("rt::put_set({x}.iter(), o, |x, o| {})", self.put(e, "x", unknown)),
            Sort::Name(i) if !self.has_form(s) => format!("given::{}_put(&{x}.0, o)", self.functions(*i, unknown)),
            _ => format!("rt::Form::put({x}, o)"),
        }
    }
    fn get(&self, s: &Sort, unknown: &Unknown) -> String {
        match s {
            Sort::Num(n) if n.low == Low::Pos => "rt::no_zero(rt::Form::get(b)?)?".into(),
            Sort::List(e) if !self.has_form(s) => format!("rt::get_list(b, |b| Some({}))?", self.get(e, unknown)),
            Sort::Set(e, _) if !self.has_form(s) => format!("rt::get_set(b, |b| Some({}))?", self.get(e, unknown)),
            Sort::Name(i) if !self.has_form(s) => format!("rt::Of(given::{}_get(b)?)", self.functions(*i, unknown)),
            _ => "rt::Form::get(b)?".into(),
        }
    }
    fn functions<'u>(&self, i: Id, unknown: &'u Unknown) -> &'u str {
        self.w.types.get(&i).and_then(|t| unknown.get(&self.m.type_of(t))).map_or("", |n| n)
    }

    /// Whether its type has `rt::Form`, which reads what this sort has and nothing else.
    fn has_form(&self, s: &Sort) -> bool {
        match s {
            Sort::Bool => true,
            Sort::Num(n) => n.low != Low::Pos,
            Sort::List(e) | Sort::Set(e, _) => self.has_form(e),
            Sort::Name(i) if self.m.typed.contains(i) => self.w.types.get(i).is_some_and(|t| self.is_known(t)),
            Sort::Name(_) => true,
            Sort::Any | Sort::Map(..) => false,
        }
    }
    fn is_known(&self, t: &Type) -> bool {
        matches!(t.how, How::Plain) && self.knows(t, &t.name)
    }
    fn knows(&self, t: &Type, ty: &Ty) -> bool {
        match &ty.kind {
            TyKind::Sort(n) => t.sorts.get(n).is_some_and(|s| self.has_form(s)),
            TyKind::Array(e, _) => self.knows(t, e),
            TyKind::Path(v) => {
                let name: String = v.iter().map(|s| format!("{}{}", s.by, s.name)).collect();
                let args = v.last().map(|s| &s.args);
                match (&*name, args) {
                    ("String" | "std::string::String" | "bool" | "u8" | "u16" | "u32" | "u64" | "u128" | "i8" | "i16" | "i32" | "i64" | "i128", Some(Args::None)) => true,
                    ("Vec" | "std::vec::Vec" | "std::sync::Arc", Some(Args::Sharp(of))) => matches!(&of[..], [e] if self.knows(t, e)),
                    _ => false,
                }
            }
            _ => false,
        }
    }
}
