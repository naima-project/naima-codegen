//! The same data as a WIT package; the rules are in `WIT.md`.
use super::manifest::{Direction, Facts, Flags, Place, SortFact, Ty};
use core_lang::tree::{Low, *};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const KEYWORDS: &[&str] = &[
    "as", "async", "bool", "borrow", "char", "constructor", "enum", "export", "f32", "f64", "flags", "from", "func", "future", "import", "include", "interface", "list", "map",
    "option", "own", "package", "record", "resource", "result", "s16", "s32", "s64", "s8", "static", "stream", "string", "tuple", "type", "u16", "u32", "u64", "u8", "union", "use",
    "variant", "with", "world",
];

/// The identifiers given, for the manifest.
#[derive(Default)]
pub(super) struct Names {
    pub sorts: Vec<String>,
    pub cons: BTreeMap<(Id, usize), String>,
    pub fields: BTreeMap<(Id, usize, usize), String>,
    pub acts: Vec<String>,
    pub funs: Vec<String>,
    /// The record of each constructor with several fields, where its sort has several constructors.
    pub records: BTreeMap<(Id, usize), String>,
    /// The sorts that are a `string`: they are made of themselves.
    pub circular: BTreeSet<Id>,
}

/// Lower case, every run of other characters one `-`, and `n` before a word that begins with a digit.
fn base(name: &str) -> String {
    let lower = name.to_ascii_lowercase();
    let words = lower.split(|c: char| !c.is_ascii_alphanumeric()).filter(|w| !w.is_empty());
    let words: Vec<String> = words.map(|w| if w.starts_with(|c: char| c.is_ascii_digit()) { format!("n{w}") } else { w.into() }).collect();
    if words.is_empty() { "n".into() } else { words.join("-") }
}

/// Different identifiers for these names, none of those taken. A name that only had `_` for `-` to change goes first; then the
/// others in their order; where the identifier is taken, `-n2`, `-n3`, .. are tried.
fn identifiers(names: &[&str], taken: &mut BTreeSet<String>) -> Vec<String> {
    let mut out = vec![String::new(); names.len()];
    let plain = |n: &str| base(n).replace('-', "_") == n;
    for first in [true, false] {
        for (k, n) in names.iter().enumerate().filter(|(_, n)| plain(n) == first) {
            let b = base(n);
            let mut id = b.clone();
            let mut j = 1;
            while !taken.insert(id.clone()) {
                j += 1;
                id = format!("{b}-n{j}");
            }
            out[k] = id;
        }
    }
    out
}

/// An identifier as it is written: `%` before a keyword.
fn written(id: &str) -> String {
    if KEYWORDS.contains(&id) { format!("%{id}") } else { id.into() }
}

fn check(package: &str) -> Result<(), String> {
    let (name, version) = package.split_once('@').map_or((package, None), |(n, v)| (n, Some(v)));
    let word = |w: &str| w.starts_with(|c: char| c.is_ascii_lowercase()) && w.chars().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit());
    let label = |l: &str| l.split('-').all(word) && !KEYWORDS.contains(&l);
    let number = |v: &str| v.split('.').count() == 3 && v.split('.').all(|p| !p.is_empty() && p.chars().all(|c| c.is_ascii_digit()) && (p == "0" || !p.starts_with('0')));
    let good = name.split_once(':').is_some_and(|(a, b)| label(a) && label(b)) && version.is_none_or(number);
    if good { Ok(()) } else { Err(format!("--wit {package}: a package is `namespace:name` or `namespace:name@1.0.0`, in lower case words")) }
}

struct Writer<'a> {
    facts: &'a Facts,
    names: Names,
    /// The sorts that lead back to themselves.
    circular: BTreeSet<Id>,
}

/// Whether the sort `to` is somewhere in `s`.
fn reaches(sorts: &[SortFact], s: &Sort, to: Id, seen: &mut BTreeSet<Id>) -> bool {
    match s {
        Sort::Name(i) => *i == to || seen.insert(*i) && sorts[*i].cons.iter().flatten().flat_map(|c| &c.2).any(|f| reaches(sorts, &f.1.sort, to, seen)),
        Sort::List(e) | Sort::Set(e, _) => reaches(sorts, e, to, seen),
        Sort::Map(k, v) => k.iter().chain([&**v]).any(|s| reaches(sorts, s, to, seen)),
        _ => false,
    }
}

impl Writer<'_> {
    /// The type of a sort, and the names of the package's types that it says.
    fn ty(&self, s: &Sort, used: &mut BTreeSet<String>) -> Result<String, String> {
        let mut own = |n: &str| {
            used.insert(n.to_string());
            written(n)
        };
        Ok(match s {
            Sort::Any => return Err("--wit: a sort with no values cannot be written".into()),
            Sort::Bool => "bool".into(),
            Sort::Num(n) if n.low == Low::Int => own("integer"),
            Sort::Num(n) if n.wide => own("wide"),
            Sort::Num(_) => "u64".into(),
            Sort::List(e) | Sort::Set(e, _) => format!("list<{}>", self.ty(e, used)?),
            Sort::Name(i) => own(&self.names.sorts[*i]),
            // The text form of `rt::Val`: WIT has no map with any key and a value at the others.
            Sort::Map(..) => "string".into(),
        })
    }

    /// `name`, `name(T)` or `name(tuple<T, U>)`.
    fn case(&self, name: &str, values: &[Ty], used: &mut BTreeSet<String>) -> Result<String, String> {
        let v = values.iter().map(|t| self.ty(&t.sort, used)).collect::<Result<Vec<_>, _>>()?;
        Ok(match &v[..] {
            [] => written(name),
            [t] => format!("{}({t})", written(name)),
            _ => format!("{}(tuple<{}>)", written(name), v.join(", ")),
        })
    }
}

fn placed(at: &Place, why: String) -> String {
    format!("{}:{}:{}: {why}", at.0, at.1, at.2)
}

fn block(o: &mut String, head: &str, lines: &[String]) {
    let _ = writeln!(o, "    {head} {{");
    for l in lines {
        let _ = writeln!(o, "        {l},");
    }
    o.push_str("    }\n");
}

fn uses(used: &BTreeSet<String>) -> String {
    if used.is_empty() {
        return String::new();
    }
    format!("    use types.{{{}}};\n\n", used.iter().map(|n| written(n)).collect::<Vec<_>>().join(", "))
}

pub(super) fn package(facts: &Facts, flags: &Flags<'_>, package: &str) -> Result<(String, Names), String> {
    check(package)?;
    if let Some(a) = facts.acts.iter().find(|a| facts.direction(&a.name, flags) == Direction::Ask) {
        return Err(format!("{}:{}:{}: --wit: the action `{}` asks, which has no form in WIT yet", a.at.0, a.at.1, a.at.2, a.name));
    }
    // One space for the types and the functions, which `use` brings together.
    let mut taken: BTreeSet<String> = ["input", "output", "fault", "status", "turn", "machine", "integer", "wide"].into_iter().map(String::from).collect();
    let mut names = Names { sorts: identifiers(&facts.sorts.iter().map(|s| &*s.name).collect::<Vec<_>>(), &mut taken), ..Names::default() };
    // The records of the constructors that have several fields.
    let mut records = BTreeMap::new();
    for (i, s) in facts.sorts.iter().enumerate() {
        let Some(cons) = &s.cons else { continue };
        let ids = identifiers(&cons.iter().map(|c| &*c.0).collect::<Vec<_>>(), &mut BTreeSet::new());
        for (k, (c, id)) in cons.iter().zip(ids).enumerate() {
            let fields: Vec<String> = c.2.iter().enumerate().map(|(j, f)| f.0.clone().unwrap_or_else(|| format!("f{}", j + 1))).collect();
            let fields = identifiers(&fields.iter().map(|f| &**f).collect::<Vec<_>>(), &mut BTreeSet::new());
            for (j, f) in fields.into_iter().enumerate() {
                names.fields.insert((i, k, j), f);
            }
            if cons.len() > 1 && c.2.len() > 1 {
                records.insert((i, k), identifiers(&[&format!("{}-{id}", names.sorts[i])], &mut taken).remove(0));
            }
            names.cons.insert((i, k), id);
        }
    }
    names.funs = identifiers(&facts.funs.iter().map(|f| &*f.name).collect::<Vec<_>>(), &mut taken);
    names.acts = identifiers(&facts.acts.iter().map(|a| &*a.name).collect::<Vec<_>>(), &mut BTreeSet::new());
    let circular = (0..facts.sorts.len())
        .filter(|&i| facts.sorts[i].cons.iter().flatten().flat_map(|c| &c.2).any(|f| reaches(&facts.sorts, &f.1.sort, i, &mut BTreeSet::new())))
        .collect();
    let w = Writer { facts, names, circular };

    let mut types = String::new();
    let mut used_by_types = BTreeSet::new();
    for (i, s) in w.facts.sorts.iter().enumerate() {
        let name = written(&w.names.sorts[i]);
        let Some(cons) = &s.cons else {
            let _ = writeln!(types, "    /// Given from outside: an encoding chosen there, equal values in equal bytes.\n    type {name} = list<u8>;");
            continue;
        };
        if w.circular.contains(&i) {
            let _ = writeln!(types, "    /// Made of itself, which WIT cannot say: the text form of `rt::Val`.\n    type {name} = string;");
            continue;
        }
        let fields = |k: usize, used: &mut BTreeSet<String>| {
            let one = |(j, f): (usize, &(Option<String>, Ty))| Ok(format!("{}: {}", written(&w.names.fields[&(i, k, j)]), w.ty(&f.1.sort, used)?));
            cons[k].2.iter().enumerate().map(one).collect::<Result<Vec<_>, String>>().map_err(|why| placed(&s.at, why))
        };
        let case = |k: usize| written(&w.names.cons[&(i, k)]);
        if cons.iter().all(|c| c.2.is_empty()) {
            block(&mut types, &format!("enum {name}"), &(0..cons.len()).map(case).collect::<Vec<_>>());
        } else if cons.len() == 1 {
            block(&mut types, &format!("record {name}"), &fields(0, &mut used_by_types)?);
        } else {
            let mut cases = vec![];
            for (k, c) in cons.iter().enumerate() {
                cases.push(match records.get(&(i, k)) {
                    Some(r) => {
                        block(&mut types, &format!("record {}", written(r)), &fields(k, &mut used_by_types)?);
                        format!("{}({})", case(k), written(r))
                    }
                    None => match c.2.first() {
                        Some(f) => format!("{}({})", case(k), w.ty(&f.1.sort, &mut used_by_types).map_err(|why| placed(&s.at, why))?),
                        None => case(k),
                    },
                });
            }
            block(&mut types, &format!("variant {name}"), &cases);
        }
    }

    let mut used_by_functions = BTreeSet::new();
    let mut functions = String::new();
    for (g, id) in w.facts.funs.iter().zip(&w.names.funs) {
        let mut params = vec![];
        for (k, t) in g.params.iter().enumerate() {
            params.push(format!("a{}: {}", k + 1, w.ty(&t.sort, &mut used_by_functions).map_err(|why| placed(&g.at, why))?));
        }
        let result = w.ty(&g.result.sort, &mut used_by_functions).map_err(|why| placed(&g.at, why))?;
        let _ = writeln!(functions, "    {}: func({}) -> {result};", written(id), params.join(", "));
    }

    let mut used_by_events = BTreeSet::new();
    let mut cases = |wanted: Direction| {
        let of = w.facts.acts.iter().zip(&w.names.acts).filter(|(a, _)| w.facts.direction(&a.name, flags) == wanted);
        of.map(|(a, id)| w.case(id, &a.values, &mut used_by_events).map_err(|why| placed(&a.at, why))).collect::<Result<Vec<_>, _>>()
    };
    let (inputs, outputs) = (cases(Direction::Input)?, cases(Direction::Output)?);
    let mut events = String::new();
    if !inputs.is_empty() {
        block(&mut events, "variant input", &inputs);
    }
    if !outputs.is_empty() {
        block(&mut events, "variant output", &outputs);
    }
    let line = |l: &[&str]| l.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    block(&mut events, "record fault", &line(&["file: string", "line: u32", "column: u32", "what: string"]));
    block(&mut events, "enum status", &line(&["step", "waiting", "deadlock", "terminated", "fault"]));
    let mut turn = line(&["status: status"]);
    if !outputs.is_empty() {
        events.push_str("    /// The actions of the step's label other than the input heard; none for `tau`.\n");
        turn.push("outputs: list<output>".into());
    }
    turn.push("fault: option<fault>".into());
    block(&mut events, "record turn", &turn);
    events.push_str("    resource machine {\n        start: static func() -> result<machine, fault>;\n");
    if !inputs.is_empty() {
        events.push_str("        offer: func(event: input) -> turn;\n");
    }
    events.push_str("        advance: func() -> turn;\n    }\n");

    // The two numbers that are not of WIT, where one of them is said.
    let all: BTreeSet<&String> = [&used_by_types, &used_by_functions, &used_by_events].into_iter().flatten().collect();
    if all.iter().any(|n| *n == "integer") {
        types.push_str("    /// An `Int`: its sign and its size in two halves.\n    record integer {\n        negative: bool,\n        high: u64,\n        low: u64,\n    }\n");
    }
    if all.iter().any(|n| *n == "wide") {
        types.push_str("    /// A `Nat` of 128 bits, in two halves.\n    record wide {\n        high: u64,\n        low: u64,\n    }\n");
    }
    let text = format!(
        "// Made by `compiler rust` from the model: do not write here.\npackage {package};\n\n\
         interface types {{\n{types}}}\n\n\
         /// The functions that the model declares and does not define.\ninterface functions {{\n{}{functions}}}\n\n\
         interface events {{\n{}{events}}}\n\n\
         world program {{\n    import functions;\n    export events;\n}}\n",
        uses(&used_by_functions),
        uses(&used_by_events),
    );
    let Writer { mut names, circular, .. } = w;
    (names.records, names.circular) = (records, circular);
    Ok((text, names))
}
