//! The lines of a wiring in the order in which they need each other: sorts, the roles, maps, holders and words, and then all
//! that is made of terms.
use crate::check::{called_in, needs, to_roles, Needs};
use crate::inside::{aliases, marked};
use crate::link::{Linker, Role};
use crate::row::Rows;
use crate::term::{plain, sort, Holders, Known, Reads, Speaker};
use crate::tree::{Ask, Bytes, How, Machine, Promise, Read, Table, Type, Wiring, Word, Written as Value};
use crate::types::{sorts_in, types, Types};
use core_lang::tree::{self as core, Case, Core, Id, Pattern, Sort, NAT, WIDE};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use syntax::model::refuse;
use syntax::model::tree::{self as model, Constructor, SortKind};
use syntax::wiring::tree::{Line, LineKind, Param, Params, TargetKind, Term, TermKind, TyKind, Word as Kind, Written};
use text::cursor::Name;
use text::source::{Message, Span};
use types::names::{Names, Places, What};

pub fn wiring(lines: &[Line], called: BTreeMap<String, String>, places: Places, prompt: &BTreeSet<String>, roles: &[Role]) -> (Wiring, Vec<Message>) {
    let mut names = Names::default();
    names.places = places;
    misplaced(&mut names, lines);
    let alias = aliases(lines);
    said_once(&mut names, lines, &alias);
    let outside = sort_names(&mut names, lines, &alias);
    let made = structs(&names, lines);
    let mut l = Linker::new(names, roles, alias.clone(), called, outside, made.clone());
    made.into_iter().for_each(|(i, v)| l.names.constructors(i, v));
    let maps = maps(&mut l.names, lines);
    maps.iter().filter(|m| !m.question && m.body.is_none_or(|b| matches!(b.kind, TermKind::Text(_)) || crate::term::sees(b))).for_each(|m| l.defined_outside(m.id));
    l.offer_maps();
    l.sorts_that_nobody_defines();
    let of_roles: Vec<core::Machine> = (1..roles.len()).zip(opened(lines, &roles[1..])).map(|(r, opens)| l.machine(r, opens)).collect();

    let not_so = l.not_as_said();
    let (mut names, twice, only_named) = (l.names, l.unclear, l.outside);
    roles_sorts(&mut names, lines, &not_so);
    let machines = machines(&mut names, lines, prompt, of_roles);
    let known = |m: &Machine| Known { name: m.name.clone(), keys: m.keys.clone(), made: m.made, process: m.role.core.procs[m.role.process].clone(), all: m.role.core.procs.clone() };
    let types = types(&mut names, lines, &only_named);
    one_sort(&mut names, lines, &alias, &types);
    let mut holders = Holders { tables: tables(&mut names, lines), machines: machines.iter().map(known).collect(), twice, plain: plain(&types), opaque: types.iter().filter(|(_, t)| matches!(t.how, How::Opaque)).map(|(i, _)| *i).collect(), seen: RefCell::default() };
    let (mut events, outputs) = (words(&mut names, lines, Kind::Event), words(&mut names, lines, Kind::Output));
    let (asks, answers) = asks(&mut names, lines, events.len());
    let mut reads = Reads::new();
    let texts = texts(&mut names, &types, &maps);
    bodies(&mut names, &holders, &mut reads, &maps);
    let rows = Rows { holders: &holders, machines: &machines, events: &events, outputs: &outputs, asks: &asks, answers: &answers };
    let (rows, failing) = (rows.all(&mut names, &mut reads, lines), rows.failing(&mut names, &mut reads, lines));
    for (f, at) in failing.iter().zip(&asks).filter_map(|(f, a)| f.as_ref().map(|f| (f, a.word.span))) {
        match needs(&names.core, &reads, f.with.iter().flat_map(called_in)) {
            Needs::Nothing => {}
            Needs::Kept => names.fault(at, "what is told when it fails reads a table or a machine", "values of what was asked; the row that hears it reads the rest"),
            _ => names.refused(at, "what is told when it fails gathers with `for`, or asks a `question`: that is not printed there", "values of what was asked; the row that hears it does the rest"),
        }
    }
    let asks = asks.into_iter().zip(failing).map(|(a, fails)| Ask { fails, ..a }).collect();
    first_values(&mut names, &mut holders, &mut reads, lines);
    events.extend(answers);
    let promises = promises(&mut names, &holders, &mut reads, &events, lines);

    let sorts = names.meanings();
    let questions = maps.iter().filter(|m| m.question).map(|m| m.id).collect();
    let prims = maps.iter().filter(|m| m.body.is_none()).map(|m| m.id).collect();
    let owned = maps.iter().flat_map(|m| m.params.iter().enumerate().filter(|(_, p)| p.own).map(|(k, _)| (m.id, k))).collect();
    let messages = std::mem::take(&mut names.messages);
    let (seen, unused): (BTreeMap<_, _>, BTreeMap<_, _>) = holders.seen.into_inner().into_iter().partition(|(_, s)| s.1);
    let seen = seen.into_iter().map(|(f, s)| (f, s.0)).collect();
    let w = Wiring { core: names.core, machines, tables: holders.tables, types, events, outputs, asks, promises, rows, reads, questions, prims, owned, texts, seen, to_roles: BTreeSet::new(), comes_to_rest: BTreeMap::new(), far: vec![], through: vec![], sorts, left_out: unused.into_keys().collect() };
    (whole(w), messages)
}

/// Each machine has the sorts, the maps and the variables of all.
fn whole(mut w: Wiring) -> Wiring {
    let shared = w.core.clone();
    for m in &mut w.machines {
        let own = std::mem::take(&mut m.role.core);
        m.role.core = Core { acts: own.acts, procs: own.procs, init: own.init, ..shared.clone() };
    }
    w.to_roles = to_roles(&w);
    w
}

/// `mut` is only for what is asked; and what this compiler does not look at yet.
fn misplaced(names: &mut Names, lines: &[Line]) {
    for l in lines {
        let params = match &l.kind {
            LineKind::Declare(_, _, params, ..) | LineKind::Ask { params, .. } => &params.all[..],
            LineKind::Machine { keys, .. } | LineKind::Part { keys, .. } => keys,
            _ => &[],
        };
        let is_list = |p: &&Param| p.ty.as_ref().is_some_and(|t| matches!(&t.kind, TyKind::Path(v) if v.len() == 1 && v[0].name == "List"));
        let is_prim = matches!(l.kind, LineKind::Declare(Kind::Prim, ..));
        for p in params.iter().filter(|p| p.own && !(is_prim && is_list(p))) {
            names.refused(p.name.span, "`own` is of a list that a `prim` is given: every other value is lent, or copied", "no `own`");
        }
        if let LineKind::Declare(_, _, params, ..) = &l.kind {
            params.all.iter().filter(|p| p.mutable).for_each(|p| names.fault(p.name.span, "only an `ask` is lent something", "no `mut`"));
        }
    }
    for n in lines.iter().flat_map(|l| &l.notes) {
        names.refused(n.span, "a `%!` line in a wiring is not looked at yet", "");
    }
}

// Sorts.

/// Every sort of the wiring gets its name; those that it only names are given back. One of a wiring inside for which `alias` gives
/// another is that other.
fn sort_names(names: &mut Names, lines: &[Line], alias: &BTreeMap<String, String>) -> BTreeSet<Id> {
    let mut outside = BTreeSet::new();
    for l in lines {
        if let LineKind::Sort(_, s) = &l.kind {
            refuse::sort(&mut names.messages, s);
        }
        if let Some((n, other)) = aliased(l, alias) {
            names.sort_name(n, Some(&named(n, other)));
            continue;
        }
        match &l.kind {
            LineKind::Sort(n, s) => drop(names.sort_name(n, if matches!(s.kind, SortKind::Struct(_)) { None } else { Some(s) })),
            LineKind::Rust(n, _, Written::Plain | Written::Opaque) => outside.extend(names.sort_name(n, None)),
            _ => {}
        }
    }
    outside
}

/// The sort that this line declares, where an `alias` says that it is another.
fn aliased<'l>(l: &'l Line, alias: &'l BTreeMap<String, String>) -> Option<(&'l Name, &'l str)> {
    let (LineKind::Sort(n, _) | LineKind::Rust(n, _, Written::Plain | Written::Opaque)) = &l.kind else { return None };
    alias.get(&n.text).filter(|o| **o != n.text).map(|o| (n, &**o))
}
fn named(n: &Name, sort: &str) -> model::Sort {
    model::Sort { span: n.span, kind: SortKind::Name(sort.into()) }
}

/// Two sorts that are one are made in the same way, and one type of the program stands for both.
fn one_sort(names: &mut Names, lines: &[Line], alias: &BTreeMap<String, String>, types: &Types) {
    for l in lines {
        let Some((n, other)) = aliased(l, alias) else { continue };
        let is = names.sort(&named(n, other));
        let of = if let Sort::Name(i) = &is { Some(*i) } else { None };
        let same = match &l.kind {
            LineKind::Sort(_, model::Sort { kind: SortKind::Struct(v), .. }) => {
                let made = names.made_of(v);
                of.is_some_and(|i| names.core.sorts[i].cons.as_ref() == Some(&made))
            }
            LineKind::Sort(_, s) => names.sort(s) == is,
            LineKind::Rust(_, t, how) => {
                let this = Type { span: n.span, line: String::new(), name: t.clone(), sorts: sorts_in(names, t), how: How::Plain };
                let text = |t: &Type| t.text(&|s| format!("{s:?}"));
                match of {
                    Some(i) => types.get(&i).is_some_and(|o| text(o) == text(&this) && matches!(o.how, How::Opaque) == (*how == Written::Opaque)),
                    // What the program has for them.
                    None => *how == Written::Plain && (is == Sort::Bool && text(&this) == "bool" || is == NAT && text(&this) == "u64" || is == WIDE && text(&this) == "u128"),
                }
            }
            _ => true,
        };
        if !same {
            not_one(names, n.span, &n.text, other);
        }
    }
}
fn not_one(names: &mut Names, span: Span, a: &str, b: &str) {
    names.fault(span, format!("an `alias` says that `{a}` is `{b}`, and they are not the same"), "the same `struct`, or the same type after `rust`, in both; or no `alias`, and a `prim` from one to the other");
}
/// Those of roles too: `not_so` are the names on the left that did not become what is on the right.
fn roles_sorts(names: &mut Names, lines: &[Line], not_so: &BTreeSet<String>) {
    // A wiring inside has lines that nobody wrote, for the names that its roles are given: both sides stand in one place.
    for l in lines {
        let LineKind::Alias(a, b) = &l.kind else { continue };
        if a.span == b.span {
            continue;
        }
        if let (Some(n), Some(other)) = (a.name().filter(|n| not_so.contains(n)), b.name()) {
            not_one(names, a.span, &n, &other);
        }
    }
}

/// The sorts that the wiring makes, and of what.
fn structs<'l>(names: &Names, lines: &'l [Line]) -> BTreeMap<Id, &'l [Constructor]> {
    let one = |l: &'l Line| {
        let LineKind::Sort(n, s) = &l.kind else { return None };
        if let SortKind::Struct(v) = &s.kind { Some((names.called(&n.text)?, &v[..])) } else { None }
    };
    lines.iter().filter_map(one).collect()
}

/// One sort is one other: of two that are said, one would be lost.
fn said_once(names: &mut Names, lines: &[Line], alias: &BTreeMap<String, String>) {
    for l in lines {
        let LineKind::Alias(a, b) = &l.kind else { continue };
        if let (Some(a_name), Some(b)) = (a.name(), b.name()) {
            if alias.get(&a_name).is_some_and(|o| *o != b) {
                names.fault(a.span, format!("`{a_name}` is said to be `{b}`, and `{}` too", alias[&a_name]), "one `alias` for each sort");
            }
        }
    }
}

// Maps.

/// A `prim`, a `fun` or a `question`: only the last two have a body.
struct Map<'l> {
    id: Id,
    name: &'l Name,
    params: &'l [Param],
    body: Option<&'l Term>,
    question: bool,
}

fn maps<'l>(names: &mut Names, lines: &'l [Line]) -> Vec<Map<'l>> {
    let mut out = vec![];
    for l in lines {
        let LineKind::Declare(kind @ (Kind::Prim | Kind::Fun | Kind::Question), name, params, ty, body) = &l.kind else { continue };
        let Some(ty) = ty else {
            names.refused(name.span, format!("`{name}` gives no value"), "its sort after `:`");
            continue;
        };
        let (sorts, result, id) = (params_as_sorts(names, params), sort(names, ty), names.core.funs.len());
        names.map(name, sorts, result);
        if names.core.funs.len() == id {
            names.fault(name.span, format!("`{name}` is declared twice"), "a name for each");
            continue;
        }
        // By its mark it is this one alone, whatever else has the name.
        let this = names.funs[&name.text].iter().find(|d| matches!(d.what, What::Map(i) if i == id)).cloned();
        if let Some(this) = this.filter(|_| !name.text.contains('.')) {
            names.also(&marked(&name.text), this);
        }
        let question = *kind == Kind::Question;
        out.push(Map { id, name, params: &params.all, body: if *kind == Kind::Prim { None } else { body.as_ref() }, question });
    }
    out
}

fn params_as_sorts(names: &mut Names, p: &Params) -> Vec<Sort> {
    let mut one = |p: &Param| match &p.ty {
        Some(t) => sort(names, t),
        None => {
            names.fault(p.name.span, format!("nobody says the sort of `{}`", p.name), "`name: Sort`");
            Sort::Any
        }
    };
    p.all.iter().map(&mut one).collect()
}

/// `fun f: N = ".."`, `fun f: N = x"00 ff"`: what stands between the quotes, where the program has a `String`, or bytes, for `N`.
fn texts(names: &mut Names, types: &Types, maps: &[Map]) -> BTreeMap<Id, Value> {
    let plain = plain(types);
    let mut out = BTreeMap::new();
    for m in maps {
        let Some(Term { span, kind: TermKind::Text(quoted) }) = m.body else { continue };
        let of = if let Sort::Name(i) = &names.core.funs[m.id].result { plain.get(i).map(|t| &**t) } else { None };
        if m.question || !m.params.is_empty() {
            names.refused(*span, "a text is the same for whoever asks", "`fun name: N = \"..\"`, with no parameters, and `name` here");
            continue;
        }
        let value = match quoted.strip_prefix('x') {
            Some(hexadecimal) => match of.and_then(Bytes::of) {
                Some(ty) => bytes_between_quotes(hexadecimal, ty).map(|b| Value::Bytes(ty, b)),
                None => Err(("bytes are a value of a sort for which the program has bytes, and of no other".into(), "`rust N = Vec<u8>`, `std::sync::Arc<Vec<u8>>` or `[u8; 4]`, and `N` as the sort of this `fun`")),
            },
            None if of == Some("String") => between_quotes(quoted).map(Value::Text),
            None => Err(("a text is a value of a sort for which the program has a `String`, and of no other".into(), "`rust N = String`, and `N` as the sort of this `fun`; for bytes, `x\"00 ff\"`")),
        };
        match value {
            Ok(value) => drop(out.insert(m.id, value)),
            Err((what, write)) => names.refused(*span, what, write),
        }
    }
    out
}

/// What is wrong, and what is written instead.
type Wrong = (String, &'static str);

/// Two digits for each byte, small or large; blanks between bytes are for who reads.
fn bytes_between_quotes(quoted: &str, ty: Bytes) -> Result<Vec<u8>, Wrong> {
    const WRITE: &str = "two hexadecimal digits for each byte, with blanks between them or not: `x\"00 ff\"`";
    let one = |b: &[u8]| std::str::from_utf8(b).ok().filter(|b| b.chars().all(|c| c.is_ascii_hexdigit())).and_then(|b| u8::from_str_radix(b, 16).ok());
    let words = quoted.trim_matches('"').split(' ').filter(|w| !w.is_empty());
    let all: Option<Vec<u8>> = words.flat_map(|w| w.as_bytes().chunks(2)).map(|b| if b.len() == 2 { one(b) } else { None }).collect();
    match (all, ty) {
        (None, _) => Err(("these are no bytes".into(), WRITE)),
        (Some(b), Bytes::Just(n)) if b.len() != n => Err((format!("here are {} bytes, and the type has {n}", b.len()), WRITE)),
        (Some(b), _) => Ok(b),
    }
}

/// The text that is written so, with its quotes; or what is wrong in it.
fn between_quotes(quoted: &str) -> Result<String, Wrong> {
    const WRITE: &str = "each character as itself, but for `\\n` an end of line, `\\r` a return, `\\t` a tab, `\\\"` a quote and `\\\\` a `\\`";
    let inside = quoted.strip_prefix('"').and_then(|t| t.strip_suffix('"')).ok_or(("a text begins with its quote".to_string(), WRITE))?;
    let (mut out, mut all) = (String::new(), inside.chars());
    while let Some(c) = all.next() {
        out.push(if c != '\\' { c } else {
            match all.next() {
                Some('n') => '\n',
                Some('r') => '\r',
                Some('t') => '\t',
                Some(c @ ('"' | '\\')) => c,
                c => return Err((format!("`\\{}` stands for nothing in a text", c.map_or(String::new(), |c| c.to_string())), WRITE)),
            }
        });
    }
    Ok(out)
}

/// What each `fun` and `question` is. One that reads a table or a machine, or gathers, itself or through another, is no map of CORE.
fn bodies(names: &mut Names, holders: &Holders, reads: &mut Reads, maps: &[Map]) {
    let mut read: Vec<(Id, Vec<Id>, core::E)> = vec![];
    for m in maps {
        // The outside of a trial may say what it is, where it sees a value in another sort.
        let is_said = names.core.funs[m.id].cases.is_some();
        let Some(body) = m.body.filter(|b| !matches!(b.kind, TermKind::Text(_)) && !is_said) else { continue };
        let (sorts, result) = (names.core.funs[m.id].params.clone(), names.core.funs[m.id].result.clone());
        let mut s = Speaker::new(names, holders, reads);
        m.params.iter().zip(sorts).for_each(|(p, s_)| s.t.enter(&p.name.text, s_));
        let given: Vec<Id> = s.t.scope.iter().map(|x| x.1).collect();
        if let Some(what) = s.term(body, &result) {
            read.push((m.id, given, what));
        }
    }
    let mut says: BTreeSet<Id> = maps.iter().filter(|m| m.question).map(|m| m.id).collect();
    loop {
        let more = read.iter().filter(|(i, _, e)| !says.contains(i) && calls_one_of(e, reads, &says)).map(|r| r.0).collect::<Vec<_>>();
        if more.is_empty() {
            break;
        }
        says.extend(more);
    }
    for (i, given, what) in read {
        if says.contains(&i) {
            reads.insert(i, Read::Says { given, what });
        } else {
            let span = maps.iter().find(|m| m.id == i).map_or(Span::default(), |m| m.name.span);
            names.core.funs[i].cases = Some(vec![Case { span, with: given.into_iter().map(Pattern::Var).collect(), when: None, result: what }]);
        }
    }
}
/// Whether it calls a map that is none of CORE: one of `reads`, or of these.
fn calls_one_of(e: &core::E, reads: &Reads, says: &BTreeSet<Id>) -> bool {
    called_in(e).iter().any(|f| reads.contains_key(f) || says.contains(f))
}

// Machines, tables, words.

fn machines(names: &mut Names, lines: &[Line], prompt: &BTreeSet<String>, mut roles: Vec<core::Machine>) -> Vec<Machine> {
    let mut out: Vec<Machine> = vec![];
    for l in lines {
        let LineKind::Machine { name, keys, .. } = &l.kind else { continue };
        let sorts = params_as_sorts(names, &Params { square: true, all: keys.clone() });
        if out.iter().any(|m| m.name == name.text) {
            names.fault(name.span, format!("the machine `{name}` is declared twice"), "a name for each");
        }
        out.push(Machine { name: name.text.clone(), span: name.span, keys: sorts, made: is_made(lines, &name.text), prompt: prompt.contains(&name.text), role: roles.remove(0) });
    }
    out
}
/// For each machine, whether how its faces open it is read: no row makes it, or one leaves some of its first values out.
fn opened(lines: &[Line], roles: &[Role]) -> Vec<bool> {
    let machines = lines.iter().filter_map(|l| if let LineKind::Machine { name, .. } = &l.kind { Some(&name.text) } else { None });
    let values = |r: &Role| r.alone.machine.core.procs.get(r.alone.machine.process).map_or(0, |p| p.params.len());
    let one = |(m, r): (&String, &Role)| {
        let given = made_with(lines, m);
        given.is_empty() || given.iter().any(|n| *n < values(r))
    };
    machines.zip(roles).map(one).collect()
}
/// Whether some row makes it with `new`.
fn is_made(lines: &[Line], machine: &str) -> bool {
    !made_with(lines, machine).is_empty()
}
/// How many values each `new` gives it.
fn made_with(lines: &[Line], machine: &str) -> Vec<usize> {
    let named = |t: &Term| matches!(&t.kind, TermKind::Name(n) if n == machine);
    let is = |t: &Term| named(t) || matches!(&t.kind, TermKind::Index(f, _) if named(f));
    let targets = lines.iter().flat_map(|l| if let LineKind::Route { targets, .. } = &l.kind { &targets[..] } else { &[] });
    targets.filter_map(|t| if let TargetKind::New(p, v) = &t.kind { is(p).then(|| v.as_ref().map_or(0, Vec::len)) } else { None }).collect()
}

fn tables(names: &mut Names, lines: &[Line]) -> Vec<Table> {
    let mut out = vec![];
    for l in lines {
        let LineKind::Declare(Kind::Table, name, params, ty, _) = &l.kind else { continue };
        let Some(ty) = ty else {
            names.fault(name.span, format!("nobody says what `{name}` holds"), "`table name[key: Sort]: Sort`");
            continue;
        };
        out.push(Table { name: name.text.clone(), span: name.span, keys: params_as_sorts(names, params), value: sort(names, ty), first: None });
    }
    out
}

fn names_of(params: &Params) -> Vec<String> {
    params.all.iter().map(|p| p.name.text.clone()).collect()
}

fn words(names: &mut Names, lines: &[Line], kind: Kind) -> Vec<Word> {
    let mut out: Vec<Word> = vec![];
    for l in lines {
        let LineKind::Declare(k, name, params, ..) = &l.kind else { continue };
        if *k != kind {
            continue;
        }
        if out.iter().any(|w| w.name == name.text) {
            names.fault(name.span, format!("`{name}` is declared twice"), "a name for each");
        }
        out.push(Word { name: name.text.clone(), span: name.span, names: names_of(params), sorts: params_as_sorts(names, params) });
    }
    out
}

/// Each ask, and the event of its answer: these stand behind the others, `from` on.
fn asks(names: &mut Names, lines: &[Line], from: usize) -> (Vec<Ask>, Vec<Word>) {
    let (mut asks, mut answers): (Vec<Ask>, Vec<Word>) = (vec![], vec![]);
    for l in lines {
        let LineKind::Ask { name, params, ty, .. } = &l.kind else { continue };
        let other = |l: &&Line| match &l.kind {
            LineKind::Declare(Kind::Event | Kind::Output, n, ..) => n.text == name.text,
            LineKind::Ask { name: n, .. } => n.text == name.text && n.span.start < name.span.start,
            _ => false,
        };
        if lines.iter().any(|l| other(&l)) {
            names.fault(name.span, format!("`{name}` is declared twice"), "a name for each: what is asked is heard by the same name, with its answer");
        }
        let sorts = params_as_sorts(names, params);
        let brought = sorts.iter().cloned().chain(ty.as_ref().map(|t| sort(names, t))).collect();
        answers.push(Word { name: name.text.clone(), span: name.span, names: vec![], sorts: brought });
        asks.push(Ask { word: Word { name: name.text.clone(), span: name.span, names: vec![], sorts }, names: names_of(params), lent: params.all.iter().map(|p| p.mutable).collect(), line: l.kind.to_string(), answer: from + asks.len(), fails: None, home: None });
    }
    (asks, answers)
}

/// What the outside promises of what it tells, and of what it answers.
fn promises(names: &mut Names, holders: &Holders, reads: &mut Reads, events: &[Word], lines: &[Line]) -> BTreeMap<Id, Promise> {
    let mut out = BTreeMap::new();
    for l in lines {
        let (name, params, answer, when) = match &l.kind {
            LineKind::Declare(Kind::Event, n, p, _, Some(when)) => (n, p, None, when),
            LineKind::Ask { name, params, answer, when: Some(when), .. } => (name, params, Some(answer), when),
            _ => continue,
        };
        let Some(event) = events.iter().position(|e| e.name == name.text) else { continue };
        if let Some(n) = answer.and_then(|a| a.as_ref()).filter(|a| params.all.iter().any(|p| p.name.text == a.text)) {
            names.fault(n.span, format!("`{n}` is something asked, and the answer has the same name"), "another name for the answer");
        }
        let called = params.all.iter().map(|p| &p.name).chain(answer.iter().filter_map(|a| a.as_ref()));
        let mut s = Speaker::new(names, holders, reads);
        called.zip(&events[event].sorts).for_each(|(n, of)| s.t.enter(&n.text, of.clone()));
        let given: Vec<Id> = s.t.scope.iter().map(|x| x.1).collect();
        let Some(holds) = s.term(when, &Sort::Bool) else { continue };
        match needs(&names.core, reads, called_in(&holds)) {
            Needs::Kept if answer.is_some() => names.fault(when.span, "what the answer promises reads a table or a machine, and these change before it comes", "only the values of what was asked, and the answer"),
            Needs::Gathers | Needs::Question if answer.is_some() => names.refused(when.span, "what the answer promises gathers with `for`, or asks a `question`: that is not printed there", "the signs of sets and lists, as `s <= r`; or a `prim`"),
            _ => {}
        }
        out.insert(event, Promise { span: when.span, line: l.kind.to_string(), given, holds });
    }
    out
}

/// What the rows of a table are that nobody has put.
fn first_values(names: &mut Names, holders: &mut Holders, reads: &mut Reads, lines: &[Line]) {
    for l in lines {
        let LineKind::Declare(Kind::Table, name, _, _, Some(v)) = &l.kind else { continue };
        let Some(at) = holders.tables.iter().position(|t| t.name == name.text) else { continue };
        let sort = holders.tables[at].value.clone();
        let first = Speaker::new(names, holders, reads).term(v, &sort);
        if first.as_ref().is_some_and(|e| needs(&names.core, reads, called_in(e)) == Needs::Kept) {
            names.fault(v.span, format!("what `{name}` holds from the beginning reads a table or a machine"), "a value; or a row of the wiring that puts it");
        }
        holders.tables[at].first = first;
    }
}
