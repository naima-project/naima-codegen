//! What a program and the code around it say to each other, in TypeScript: a type for each sort that crosses, and its bytes. The form is that of
//! `rt::Form`; the places and the number are those of `compiler rust --words`. No row and no machine is here.
use core_lang::tree::{Con, Id, Low, Sort};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use syntax::wiring::tree::{Args, Ty, TyKind};
use text::source::{Message, Span};
use wiring::tree::{Type, Wiring};

/// What the printed functions need: only what is named is printed.
const BASE: &str = include_str!("base.ts");

const HEAD: &str = "// Made by `compiler words` from the model: do not write here.\n";

pub fn typescript(w: &Wiring) -> (String, Vec<Message>) {
    let border = w.border();
    let mut used: BTreeSet<String> = OF_JAVASCRIPT.iter().chain(OF_THE_FILE).map(|n| n.to_string()).collect();
    let names = w.core.sorts.iter().map(|s| unused(clean(&s.name), &mut used)).collect();
    let mut p = Printed { w, names, at: Span::default(), types: BTreeMap::new(), puts: BTreeMap::new(), gets: BTreeMap::new(), given: BTreeSet::new(), messages: vec![] };

    let (mut names, mut say) = (BTreeSet::new(), String::new());
    for (k, e) in border.said.iter().map(|e| &w.events[*e]).enumerate() {
        p.at = e.span;
        let (given, put) = p.given(&e.names, &e.sorts);
        let _ = writeln!(say, "    {}({given}): void {{\n      host.say($bytes(($o) => {{\n        $put_place($o, {k});\n{put}      }}));\n    }},", unused(clean(&e.name), &mut names));
    }
    let (mut names, mut out, mut gets) = (BTreeSet::new(), vec![], String::new());
    for (k, o) in w.outputs.iter().enumerate() {
        p.at = o.span;
        let name = unused(clean(&o.name), &mut names);
        let fields = properties(&o.names);
        let types: String = fields.iter().zip(&o.sorts).map(|(n, s)| format!("; readonly {n}: {}", p.sort(s))).collect();
        let values: String = fields.iter().zip(&o.sorts).map(|(n, s)| format!(", {n}: {}", p.get(s))).collect();
        out.push(format!("{{ readonly is: \"{name}\"{types} }}"));
        let _ = writeln!(gets, "    case {k}:\n      return {{ is: \"{name}\"{values} }};");
    }
    let (mut names, mut see, mut once) = (BTreeSet::new(), String::new(), String::new());
    for (k, q) in w.questions.iter().enumerate() {
        let f = &w.core.funs[*q];
        p.at = f.span;
        let name = unused(clean(&f.name), &mut names);
        let (given, put) = p.given(&w.asked_with(*q), &f.params);
        let (result, get) = (p.sort(&f.result), p.get(&f.result));
        let _ = writeln!(once, "  const $see_{k} = $once<{result}>(($b) => {get});");
        let _ = writeln!(see, "    {name}({given}): {result} {{\n      return $see_{k}(host.see($bytes(($o) => {{\n        $put_place($o, {k});\n{put}      }})));\n    }},");
    }

    let mut o = format!("/** The number of the module `words` of the program: another where any name, order or sort of what crosses is another. */\nexport const WORDS = {:#018x}n;\n\n", border.number);
    p.types.values().for_each(|t| o += t);
    let _ = writeln!(o, "/** What goes out of the program. */\nexport type Out ={};\n", if out.is_empty() { " never".into() } else { out.iter().map(|x| format!("\n  | {x}")).collect::<String>() });
    o += "/** What carries the bytes to the program and back. `see` gives the same object again where the bytes are the same as before. */\nexport interface Host {\n  say(word: Uint8Array): void;\n  see(question: Uint8Array): Uint8Array;\n}\n\n";
    let _ = writeln!(o, "/** `say`: a function for each event that comes from outside. `see`: one for each question. */\nexport function words(host: Host) {{\n{once}  const say = {{\n{say}  }};\n  const see = {{\n{see}  }};\n  return {{ say, see }};\n}}\n");
    let _ = writeln!(o, "/** What went out, by its bytes. */\nexport function told(bytes: Uint8Array): Out {{\n  return $whole(bytes, $get_out);\n}}\nfunction $get_out($b: $From): Out {{\n  switch ($place($b)) {{\n{gets}    default:\n      return $none();\n  }}\n}}\n");
    [&p.puts, &p.gets].into_iter().flat_map(|m| m.values()).for_each(|t| o += t);
    let given: Vec<String> = p.given.iter().cloned().collect();
    let import = if given.is_empty() { String::new() } else { format!("// `./given` has for each type T of these: `T`, `T_put(x: T, o: {{ byte(x: number): void; all(v: Uint8Array): void }}): void`, and\n// `T_get(b: {{ byte(): number; all(n: number): Uint8Array }}): T`, which takes its bytes from the front: {}.\nimport * as given from \"./given\";\n\n", given.join(", ")) };
    let text = [HEAD, &import, &o, &needed(&o)].concat();
    (text.trim_end().to_string() + "\n", p.messages)
}

struct Printed<'w> {
    w: &'w Wiring,
    names: Vec<String>,
    /// The word that is being printed.
    at: Span,
    /// Each sort once: its type; how it is written and read.
    types: BTreeMap<Id, String>,
    puts: BTreeMap<Id, String>,
    gets: BTreeMap<Id, String>,
    /// The types of the program that the form does not know.
    given: BTreeSet<String>,
    messages: Vec<Message>,
}

/// What `rt::Form` has in a type of the program.
enum Known<'t> {
    Text,
    Bool,
    /// The least and the most, both far below 2^53: above that a `number` is not exact.
    Number(&'static str, &'static str),
    /// The most; the least is one further from 0.
    Signed(&'static str),
    /// `u64` and `u128`, by the most; `i64`; `i128`.
    Big(&'static str),
    BigSigned,
    Int,
    Bytes,
    SoManyBytes(String),
    List(&'t Ty),
    Row(&'t Ty, String),
    Sort(&'t Sort),
}

impl Printed<'_> {
    /// The parameters of a function with these values, and the lines that write them.
    fn given(&mut self, names: &[String], sorts: &[Sort]) -> (String, String) {
        let names = parameters(names);
        let params: Vec<String> = names.iter().zip(sorts).map(|(n, s)| format!("{n}: {}", self.sort(s))).collect();
        let put = names.iter().zip(sorts).map(|(n, s)| format!("        {};\n", self.put(s, n))).collect();
        (params.join(", "), put)
    }

    // The type of a sort.

    fn sort(&mut self, s: &Sort) -> String {
        match s {
            Sort::Any | Sort::Map(..) => "never".into(),
            Sort::Bool => "boolean".into(),
            // The model bounds none of these.
            Sort::Num(_) => "bigint".into(),
            Sort::List(e) | Sort::Set(e, _) => format!("ReadonlyArray<{}>", self.sort(e)),
            Sort::Name(i) => {
                self.type_of(*i);
                self.names[*i].clone()
            }
        }
    }
    fn type_of(&mut self, i: Id) {
        if self.types.contains_key(&i) {
            return;
        }
        self.types.insert(i, String::new());
        let (w, name) = (self.w, self.names[i].clone());
        let text = match (&w.core.sorts[i].cons, w.types.get(&i)) {
            (Some(cons), _) if plain(cons) => format!("export type {name} = {};\n\n", cons.iter().map(|c| format!("\"{}\"", c.name)).collect::<Vec<_>>().join(" | ")),
            (Some(cons), _) => {
                let one = |c: &Con| {
                    let fields: String = fields(c).iter().zip(&c.fields).map(|(n, f)| format!("; readonly {n}: {}", self.sort(&f.1))).collect();
                    format!("\n  | {{ readonly is: \"{}\"{fields} }}", c.name)
                };
                format!("export type {name} ={};\n\n", cons.iter().map(one).collect::<String>())
            }
            (None, Some(t)) => {
                let of = if self.knows(t, &t.name) { self.ty(t, &t.name) } else { format!("given.{}", self.of_given(t)) };
                format!("/** `{}` */\nexport type {name} = {of};\n\n", t.line)
            }
            (None, None) => {
                self.messages.push(Message::refused(self.at, format!("nothing says what a `{}` is, and it goes between this program and the code around it", w.core.sorts[i].name), "its `sort` or `rust` line"));
                String::new()
            }
        };
        self.types.insert(i, text);
    }
    fn ty(&mut self, t: &Type, ty: &Ty) -> String {
        match known(t, ty) {
            None => "never".into(),
            Some(Known::Text) => "string".into(),
            Some(Known::Bool) => "boolean".into(),
            Some(Known::Number(..) | Known::Signed(_)) => "number".into(),
            Some(Known::Big(_) | Known::BigSigned | Known::Int) => "bigint".into(),
            Some(Known::Bytes | Known::SoManyBytes(_)) => "Uint8Array".into(),
            Some(Known::List(e) | Known::Row(e, _)) => format!("ReadonlyArray<{}>", self.ty(t, e)),
            Some(Known::Sort(s)) => self.sort(s),
        }
    }
    /// Whether the form knows the whole of it: else the whole is of `given`, as in the program.
    fn knows(&self, t: &Type, ty: &Ty) -> bool {
        match known(t, ty) {
            None => false,
            Some(Known::List(e) | Known::Row(e, _)) => self.knows(t, e),
            Some(Known::Sort(s)) => self.has_form(s),
            Some(_) => true,
        }
    }
    fn has_form(&self, s: &Sort) -> bool {
        match s {
            Sort::Bool => true,
            Sort::Num(n) => n.low != Low::Pos,
            Sort::List(e) | Sort::Set(e, _) => self.has_form(e),
            Sort::Name(i) => self.w.core.sorts[*i].cons.is_some() || self.w.types.get(i).is_some_and(|t| self.knows(t, &t.name)),
            Sort::Any | Sort::Map(..) => false,
        }
    }
    fn of_given(&mut self, t: &Type) -> String {
        let text = t.text(&|s| if let Sort::Name(i) = s { self.names[*i].clone() } else { "sort".into() });
        let parts: Vec<&str> = text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').filter(|p| !p.is_empty()).collect();
        let name = parts.join("_");
        self.given.insert(name.clone());
        name
    }

    // Its bytes.

    /// `x` is written after what `$o` has.
    fn put(&mut self, s: &Sort, x: &str) -> String {
        match s {
            Sort::Any | Sort::Map(..) => "$none()".into(),
            Sort::Bool => format!("$put_bool($o, {x})"),
            Sort::Num(n) if n.low == Low::Int => format!("$put_int($o, {x})"),
            Sort::Num(n) => format!("$put_big($o, {x}, {}n, {})", least(n.low), most(n.wide)),
            Sort::List(e) => format!("$put_list($o, {x}, ($o, $x) => {})", self.put(e, "$x")),
            Sort::Set(e, _) => format!("$put_set($o, {x}, ($o, $x) => {})", self.put(e, "$x")),
            Sort::Name(i) => {
                self.put_of(*i);
                format!("$put_{}($o, {x})", self.names[*i])
            }
        }
    }
    fn put_of(&mut self, i: Id) {
        if self.puts.contains_key(&i) {
            return;
        }
        self.puts.insert(i, String::new());
        let (w, name) = (self.w, self.names[i].clone());
        let body = match (&w.core.sorts[i].cons, w.types.get(&i)) {
            (Some(cons), _) if plain(cons) => format!("  $put_place($o, {});\n", in_order(cons)),
            (Some(cons), _) => {
                let mut o = "  switch (x.is) {\n".to_string();
                for (k, c) in cons.iter().enumerate() {
                    let _ = writeln!(o, "    case \"{}\":\n      $put_place($o, {k});", c.name);
                    for (n, f) in fields(c).iter().zip(&c.fields) {
                        let _ = writeln!(o, "      {};", self.put(&f.1, &format!("x.{n}")));
                    }
                    o += "      return;\n";
                }
                o + "  }\n"
            }
            (None, Some(t)) if self.knows(t, &t.name) => format!("  {};\n", self.put_ty(t, &t.name, "x")),
            (None, Some(t)) => format!("  given.{}_put(x, $o);\n", self.of_given(t)),
            (None, None) => String::new(),
        };
        self.puts.insert(i, format!("function $put_{name}($o: $To, x: {}): void {{\n{body}}}\n", self.names[i]));
        self.type_of(i);
    }
    fn put_ty(&mut self, t: &Type, ty: &Ty, x: &str) -> String {
        match known(t, ty) {
            None => "$none()".into(),
            Some(Known::Text) => format!("$put_text($o, {x})"),
            Some(Known::Bool) => format!("$put_bool($o, {x})"),
            Some(Known::Number(low, high)) => format!("$put_number($o, {x}, {low}, {high})"),
            Some(Known::Signed(high)) => format!("$put_signed($o, {x}, {high})"),
            Some(Known::Big(high)) => format!("$put_big($o, {x}, 0n, {high})"),
            Some(Known::BigSigned) => format!("$put_big_signed($o, {x})"),
            Some(Known::Int) => format!("$put_int($o, {x})"),
            Some(Known::Bytes) => format!("$put_bytes($o, {x})"),
            Some(Known::SoManyBytes(n)) => format!("$put_so_many($o, {x}, {n})"),
            Some(Known::List(e)) => format!("$put_list($o, {x}, ($o, $x) => {})", self.put_ty(t, e, "$x")),
            Some(Known::Row(e, n)) => format!("$put_row($o, {x}, {n}, ($o, $x) => {})", self.put_ty(t, e, "$x")),
            Some(Known::Sort(s)) => self.put(s, x),
        }
    }

    /// Taken from the front of `$b`.
    fn get(&mut self, s: &Sort) -> String {
        match s {
            Sort::Any | Sort::Map(..) => "$none()".into(),
            Sort::Bool => "$get_bool($b)".into(),
            Sort::Num(n) if n.low == Low::Int => "$get_int($b)".into(),
            Sort::Num(n) => format!("$get_big($b, {}n, {})", least(n.low), most(n.wide)),
            Sort::List(e) | Sort::Set(e, _) => format!("$get_list($b, ($b) => {})", self.get(e)),
            Sort::Name(i) => {
                self.get_of(*i);
                format!("$get_{}($b)", self.names[*i])
            }
        }
    }
    fn get_of(&mut self, i: Id) {
        if self.gets.contains_key(&i) {
            return;
        }
        self.gets.insert(i, String::new());
        let (w, name) = (self.w, self.names[i].clone());
        let body = match (&w.core.sorts[i].cons, w.types.get(&i)) {
            (Some(cons), _) => {
                let mut o = "  switch ($place($b)) {\n".to_string();
                for (k, c) in cons.iter().enumerate() {
                    let values: String = fields(c).iter().zip(&c.fields).map(|(n, f)| format!(", {n}: {}", self.get(&f.1))).collect();
                    let value = if plain(cons) { format!("\"{}\"", c.name) } else { format!("{{ is: \"{}\"{values} }}", c.name) };
                    let _ = writeln!(o, "    case {k}:\n      return {value};");
                }
                o + "    default:\n      return $none();\n  }\n"
            }
            (None, Some(t)) if self.knows(t, &t.name) => format!("  return {};\n", self.get_ty(t, &t.name)),
            (None, Some(t)) => format!("  return given.{}_get($b);\n", self.of_given(t)),
            (None, None) => "  return $none();\n".into(),
        };
        self.gets.insert(i, format!("function $get_{name}($b: $From): {name} {{\n{body}}}\n"));
        self.type_of(i);
    }
    fn get_ty(&mut self, t: &Type, ty: &Ty) -> String {
        match known(t, ty) {
            None => "$none()".into(),
            Some(Known::Text) => "$get_text($b)".into(),
            Some(Known::Bool) => "$get_bool($b)".into(),
            Some(Known::Number(low, high)) => format!("$get_number($b, {low}, {high})"),
            Some(Known::Signed(high)) => format!("$get_signed($b, {high})"),
            Some(Known::Big(high)) => format!("$get_big($b, 0n, {high})"),
            Some(Known::BigSigned) => "$get_big_signed($b)".into(),
            Some(Known::Int) => "$get_int($b)".into(),
            Some(Known::Bytes) => "$get_bytes($b)".into(),
            Some(Known::SoManyBytes(n)) => format!("$b.all({n})"),
            Some(Known::List(e)) => format!("$get_list($b, ($b) => {})", self.get_ty(t, e)),
            Some(Known::Row(e, n)) => format!("$get_row($b, {n}, ($b) => {})", self.get_ty(t, e)),
            Some(Known::Sort(s)) => self.get(s),
        }
    }
}

fn known<'t>(t: &'t Type, ty: &'t Ty) -> Option<Known<'t>> {
    let is_byte = |e: &Ty| matches!(&e.kind, TyKind::Path(v) if matches!(&v[..], [s] if s.name == "u8"));
    match &ty.kind {
        TyKind::Sort(n) => t.sorts.get(n).map(Known::Sort),
        TyKind::Array(e, n) => Some(if is_byte(e) { Known::SoManyBytes(n.to_string()) } else { Known::Row(e, n.to_string()) }),
        TyKind::Path(v) => {
            let name: String = v.iter().map(|s| format!("{}{}", s.by, s.name)).collect();
            Some(match (&*name, &v.last()?.args) {
                ("String" | "std::string::String", Args::None) => Known::Text,
                ("bool", Args::None) => Known::Bool,
                ("u8", Args::None) => Known::Number("0", "255"),
                ("u16", Args::None) => Known::Number("0", "65535"),
                ("u32", Args::None) => Known::Number("0", "4294967295"),
                ("u64", Args::None) => Known::Big(most(false)),
                ("i8", Args::None) => Known::Signed("127"),
                ("i16", Args::None) => Known::Signed("32767"),
                ("i32", Args::None) => Known::Signed("2147483647"),
                ("i64", Args::None) => Known::BigSigned,
                ("u128", Args::None) => Known::Big(most(true)),
                ("i128", Args::None) => Known::Int,
                ("Vec" | "std::vec::Vec", Args::Sharp(of)) => match &of[..] {
                    [e] if is_byte(e) => Known::Bytes,
                    [e] => Known::List(e),
                    _ => return None,
                },
                ("std::sync::Arc", Args::Sharp(of)) => match &of[..] {
                    [e] => return known(t, e),
                    _ => return None,
                },
                _ => return None,
            })
        }
        _ => None,
    }
}

/// The most that the program keeps a number in: 64 bits, or 128.
fn most(wide: bool) -> &'static str {
    if wide { "$most_128" } else { "$most_64" }
}

fn least(n: Low) -> u8 {
    (n == Low::Pos) as u8
}

/// Constructors with no values: their names alone are the values.
fn plain(cons: &[Con]) -> bool {
    cons.iter().all(|c| c.fields.is_empty())
}
fn in_order(cons: &[Con]) -> String {
    format!("[{}].indexOf(x)", cons.iter().map(|c| format!("\"{}\"", c.name)).collect::<Vec<_>>().join(", "))
}
fn fields(c: &Con) -> Vec<String> {
    let names: Vec<String> = c.fields.iter().enumerate().map(|(k, f)| f.0.clone().unwrap_or_else(|| format!("x{}", k + 1))).collect();
    properties(&names)
}

// Names.

/// What no name of a type or of a value may be.
const OF_JAVASCRIPT: &[&str] = &[
    "any", "arguments", "async", "await", "bigint", "boolean", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do", "else", "enum", "eval", "export", "extends", "false",
    "finally", "for", "function", "if", "implements", "import", "in", "instanceof", "interface", "let", "never", "new", "null", "number", "object", "package", "private", "protected", "public", "return", "static",
    "string", "super", "switch", "symbol", "this", "throw", "true", "try", "type", "typeof", "undefined", "unknown", "var", "void", "while", "with", "yield",
];
const OF_THE_FILE: &[&str] = &["Array", "BigInt", "Host", "Math", "Number", "Out", "RangeError", "ReadonlyArray", "TextDecoder", "TextEncoder", "Uint8Array", "WORDS", "WeakMap", "given", "told", "words"];

fn clean(n: &str) -> String {
    let n: String = n.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
    if n.is_empty() || n.starts_with(|c: char| c.is_ascii_digit()) { format!("_{n}") } else { n }
}
fn unused(n: String, used: &mut BTreeSet<String>) -> String {
    let mut out = n.clone();
    let mut k = 1;
    while !used.insert(out.clone()) {
        k += 1;
        out = format!("{n}_{k}");
    }
    out
}
/// Any word can be the name of a property; `is` is the constructor.
fn properties(names: &[String]) -> Vec<String> {
    let mut used = BTreeSet::from(["is".to_string()]);
    names.iter().map(|n| unused(clean(n), &mut used)).collect()
}
fn parameters(names: &[String]) -> Vec<String> {
    let mut used: BTreeSet<String> = OF_JAVASCRIPT.iter().chain(&["given", "host", "Number"]).map(|n| n.to_string()).collect();
    names.iter().map(|n| unused(clean(n), &mut used)).collect()
}
/// What of `BASE` this text names, itself or through another.
fn needed(text: &str) -> String {
    let mut items: Vec<(String, String)> = vec![];
    let mut note = String::new();
    for l in BASE.lines() {
        let line = format!("{l}\n");
        let name = ["function ", "class ", "const "].iter().find_map(|w| l.strip_prefix(w)).map(|r| r.chars().take_while(|c| c.is_ascii_alphanumeric() || matches!(c, '$' | '_')).collect::<String>());
        match (name, items.last_mut()) {
            (Some(n), _) => items.push((n, std::mem::take(&mut note) + &line)),
            _ if l.starts_with("/**") => note = line,
            (None, Some(last)) => last.1 += &line,
            (None, None) => {}
        }
    }
    let names = |t: &str| -> BTreeSet<String> { t.split(|c: char| !c.is_ascii_alphanumeric() && !matches!(c, '$' | '_')).filter(|n| n.starts_with('$')).map(String::from).collect() };
    let (mut met, mut todo) = (BTreeSet::new(), names(text));
    while let Some(n) = todo.pop_first() {
        if let Some((_, t)) = items.iter().find(|i| i.0 == n) {
            if met.insert(n) {
                todo.extend(names(t).into_iter().filter(|n| !met.contains(n)));
            }
        }
    }
    items.into_iter().filter(|i| met.contains(&i.0)).map(|i| i.1).collect()
}
