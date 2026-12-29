//! What a consumer of `program.rs` must know, told as data: from the typed model and the flags, never from the printed text.
//! The form is that of `manifest.schema.json`.
use super::json::Json;
use super::name::clean;
use super::native::Never;
use super::wit::{self, Names};
use super::Module;
use core_lang::tree::{Low, *};
use std::collections::BTreeSet;
use text::source::{Message, Span};

pub(super) type Place = (String, usize, usize);

pub(super) struct SortFact {
    pub name: String,
    pub rust: String,
    pub at: Place,
    /// Each constructor: its name, that in Rust, and its fields. `None`: given from outside.
    pub cons: Option<Vec<(String, String, Vec<(Option<String>, Ty)>)>>,
    /// Of a given sort: whether it must have `rt::Val` too.
    pub val: bool,
}

/// A sort and the type of Rust that it is.
pub(super) struct Ty {
    pub sort: Sort,
    pub rust: String,
}

pub(super) struct ActFact {
    pub name: String,
    pub rust: String,
    pub at: Place,
    pub values: Vec<Ty>,
}

pub(super) struct FunFact {
    pub name: String,
    pub rust: String,
    pub at: Place,
    pub params: Vec<Ty>,
    pub result: Ty,
}

/// A communication that no step ever has.
pub(super) struct Idle {
    pub at: Place,
    /// Each action that would meet, and whether a process there says it.
    pub from: Vec<(String, bool)>,
    pub to: String,
    /// The operators in its way: the name, where, and what does not pass it.
    pub removed: Vec<(&'static str, Place, Vec<String>)>,
}

/// The data of a program that does not depend on who asks for them.
pub struct Facts {
    pub(super) sorts: Vec<SortFact>,
    pub(super) acts: Vec<ActFact>,
    pub(super) funs: Vec<FunFact>,
    /// The names of the actions that can be in an outer label.
    visible: BTreeSet<String>,
    pub(super) idle: Vec<Idle>,
    /// Where steps may be missing, and which hidden action they have.
    pub(super) unsaid: Vec<(Place, String)>,
    /// The same, for a person to read.
    pub warnings: Vec<Message>,
}

/// What the caller knows: how it was called and what it read.
pub struct Flags<'a> {
    pub compiler: &'a str,
    pub entry: &'a str,
    /// Each file read: its path from the source root and the sha256 of its bytes.
    pub sources: &'a [(String, String)],
    pub inputs: &'a [&'a str],
    /// Actions whose last value is an answer. No command has a flag for this yet.
    pub asks: &'a [&'a str],
    /// The WIT package, when a `program.wit` is wanted.
    pub wit: Option<&'a str>,
}

/// The names that can be in a label of the whole, an upper bound. From the initial process: a word has the names of its
/// actions; every other operator of processes has those of its parts; a call has those of the body of the process (the least
/// sets that satisfy this for all processes). `block` and `hide` take their names away; `rename` replaces each; `comm` adds
/// the result of a group when all its names are there, and keeps them; `allow` keeps what is in one of its bags. Numbers of
/// occurrences, data and conditions are not looked at.
pub(super) fn visible(core: &Core) -> BTreeSet<String> {
    let mut table = vec![BTreeSet::new(); core.procs.len()];
    loop {
        let next: Vec<_> = core.procs.iter().map(|p| names(core, &p.body, &table)).collect();
        if next == table {
            break;
        }
        table = next;
    }
    core.init.as_ref().map_or_else(BTreeSet::new, |p| names(core, p, &table))
}

fn names(core: &Core, p: &Proc, table: &[BTreeSet<String>]) -> BTreeSet<String> {
    let of = |p: &Proc| names(core, p, table);
    let both = |a: &Proc, b: &Proc| of(a).into_iter().chain(of(b)).collect();
    match &p.kind {
        ProcKind::Stop => BTreeSet::new(),
        ProcKind::Word(v) => v.iter().map(|(a, _)| core.acts[*a].name.clone()).collect(),
        ProcKind::Call(i, _) => table[*i].clone(),
        ProcKind::Then(a, b) | ProcKind::Both(a, b) | ProcKind::If(_, a, b) => both(a, b),
        ProcKind::Choice(v) => v.iter().flat_map(|p| of(p)).collect(),
        ProcKind::Sum(_, p) => of(p),
        ProcKind::Under(rule, p) => {
            let mut s = of(p);
            match rule {
                Rule::Block(v) | Rule::Hide(v) => s.retain(|n| !v.contains(n)),
                Rule::Rename(v) => s = s.into_iter().map(|n| v.iter().find(|r| r.0 == n).map_or(n, |r| r.1.clone())).collect(),
                Rule::Comm(v) => {
                    let made: Vec<String> = v.iter().filter(|(from, ..)| from.iter().all(|n| s.contains(n))).map(|g| g.1.clone()).collect();
                    s.extend(made);
                }
                Rule::Allow(v) => s.retain(|n| v.iter().any(|bag| bag.contains(n))),
            }
            s
        }
    }
}

/// The given sorts that are somewhere in `s`, not looking into named sorts.
fn given_in(core: &Core, s: &Sort, out: &mut BTreeSet<Id>) {
    match s {
        Sort::Name(i) if core.sorts[*i].cons.is_none() => drop(out.insert(*i)),
        Sort::List(e) | Sort::Set(e, _) => given_in(core, e, out),
        Sort::Map(k, v) => k.iter().chain([&**v]).for_each(|s| given_in(core, s, out)),
        _ => {}
    }
}

/// Those that the printed module puts in a sort with constructors, a map or what equations say: there they are `rt::Val`.
fn needing_val(core: &Core) -> BTreeSet<Id> {
    fn maps(core: &Core, s: &Sort, out: &mut BTreeSet<Id>) {
        match s {
            Sort::Map(..) => given_in(core, s, out),
            Sort::List(e) | Sort::Set(e, _) => maps(core, e, out),
            _ => {}
        }
    }
    let mut out = BTreeSet::new();
    for f in core.sorts.iter().flat_map(|s| s.cons.iter().flatten()).flat_map(|c| &c.fields) {
        given_in(core, &f.1, &mut out);
    }
    for f in core.funs.iter().filter(|f| f.cases.is_some()) {
        given_in(core, &f.result, &mut out);
    }
    let all = core.funs.iter().flat_map(|f| f.params.iter().chain([&f.result]));
    for s in all.chain(core.acts.iter().flat_map(|a| &a.sorts)).chain(core.vars.iter().map(|v| &v.1)) {
        maps(core, s, &mut out);
    }
    out
}

pub(super) fn facts(m: &Module<'_>) -> Facts {
    let core = m.core;
    let at = |s: Span| {
        let (line, column) = m.found.source.place(s.start);
        (m.found.source.file(s.start).1.to_string(), line, column)
    };
    let ty = |s: &Sort| Ty { sort: s.clone(), rust: m.sort(s) };
    let val = needing_val(core);
    let sorts = core.sorts.iter().enumerate().map(|(i, s)| SortFact {
        name: s.name.clone(),
        rust: m.sort(&Sort::Name(i)),
        at: at(s.span),
        cons: s.cons.as_ref().map(|c| c.iter().map(|c| (c.name.clone(), clean(&c.name), c.fields.iter().map(|f| (f.0.clone(), ty(&f.1))).collect())).collect()),
        val: val.contains(&i),
    });
    let acts = core.acts.iter().zip(&m.acts).map(|(a, rust)| ActFact { name: a.name.clone(), rust: rust.clone(), at: at(a.span), values: a.sorts.iter().map(ty).collect() });
    let funs = core.funs.iter().zip(&m.funs).filter(|(f, _)| f.cases.is_none()).map(|(f, rust)| FunFact {
        name: f.name.clone(),
        rust: rust.clone(),
        at: at(f.span),
        params: f.params.iter().map(ty).collect(),
        result: ty(&f.result),
    });
    Facts { sorts: sorts.collect(), acts: acts.collect(), funs: funs.collect(), visible: visible(core), idle: vec![], unsaid: vec![], warnings: vec![] }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Direction {
    Input,
    Ask,
    Output,
    Inner,
}

impl Facts {
    /// The communications that no step has, as data and for a person.
    pub(super) fn tell(&mut self, never: Vec<Never>, m: &Module<'_>) {
        let at = |s: Span| {
            let (line, column) = m.found.source.place(s.start);
            (m.found.source.file(s.start).1.to_string(), line, column)
        };
        for n in never {
            let removed: Vec<_> = n.removed.iter().map(|(rule, span, bag)| (*rule, at(*span), bag.iter().map(|a| m.core.acts[*a].name.clone()).collect::<Vec<_>>())).collect();
            let taken = |n: &String| removed.iter().any(|(rule, _, acts)| *rule != "allow" && acts.contains(n));
            let quoted = |v: BTreeSet<&str>| v.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ");
            let (here, gone): (Vec<_>, Vec<_>) = n.from.iter().partition(|x| x.1);
            let names = |v: Vec<&(String, bool)>| quoted(v.into_iter().map(|x| x.0.as_str()).collect());
            let mut why: Vec<String> = vec![];
            for (rule, (file, line, column), acts) in &removed {
                let what = acts.join("|");
                why.push(match *rule {
                    "allow" => format!("the `allow` at {file}:{line}:{column} does not let `{what}` through"),
                    "rename" => format!("the `rename` at {file}:{line}:{column} gives `{what}` another name"),
                    rule => format!("the `{rule}` at {file}:{line}:{column} takes `{what}` away"),
                });
            }
            let gone: Vec<_> = gone.into_iter().filter(|x| !taken(&x.0)).collect();
            if !gone.is_empty() {
                let there = if here.is_empty() { String::new() } else { format!(", only {}", names(here)) };
                why.push(format!("nobody says {} there{there}", names(gone)));
            } else if why.is_empty() {
                why.push(format!("{} are said there, and never together in a step that all operators let through", names(here)));
            }
            let text = format!("{} -> {}", n.from.iter().map(|x| x.0.as_str()).collect::<Vec<_>>().join("|"), n.to);
            self.warnings.push(Message::warning(n.at, format!("no step ever has the communication `{text}`: {}", why.join("; ")), ""));
            self.idle.push(Idle { at: at(n.at), from: n.from, to: n.to, removed });
        }
    }

    /// The steps that may be missing: a defect of the compiler, told where it can matter.
    pub(super) fn tell_unsaid(&mut self, unsaid: Vec<(Span, usize)>, m: &Module<'_>) {
        for (span, act) in unsaid {
            let name = m.core.acts[act].name.clone();
            let what = format!("the program may lack steps in which `{name}`, hidden outside this, is said here several times at once");
            self.warnings.push(Message::warning(span, what, "an `allow` around it, with the joint actions that are meant"));
            let (line, column) = m.found.source.place(span.start);
            self.unsaid.push(((m.found.source.file(span.start).1.to_string(), line, column), name));
        }
    }

    pub(super) fn direction(&self, act: &str, f: &Flags<'_>) -> Direction {
        if f.inputs.contains(&act) {
            Direction::Input
        } else if f.asks.contains(&act) {
            Direction::Ask
        } else if self.visible.contains(act) {
            Direction::Output
        } else {
            Direction::Inner
        }
    }

    /// The manifest, and the WIT package when one is wanted.
    pub fn write(&self, f: &Flags<'_>) -> Result<(String, Option<String>), String> {
        let (wit, names) = match f.wit {
            Some(package) => {
                let (text, names) = wit::package(self, f, package)?;
                (Some(text), Some(names))
            }
            None => (None, None),
        };
        Ok((self.json(f, names.as_ref()).text(), wit))
    }

    fn json(&self, f: &Flags<'_>, names: Option<&Names>) -> Json {
        use Json::{List, Null, Num};
        let at = |p: &Place| Json::Object(vec![("file", Json::str(&p.0)), ("line", Num(p.1)), ("column", Num(p.2))]);
        // A name in the WIT package is told only when there is one.
        let with = |mut v: Vec<(&'static str, Json)>, wit: Option<&String>| {
            v.extend(wit.map(|w| ("wit", Json::str(w))));
            Json::Object(v)
        };
        let sorts = self.sorts.iter().enumerate().map(|(i, s)| {
            let cons = s.cons.as_ref().map(|c| {
                c.iter().enumerate().map(|(k, (name, rust, fields))| {
                    let fields = fields.iter().enumerate().map(|(j, (name, ty))| {
                        let name = name.as_ref().map_or(Null, Json::str);
                        with(vec![("name", name), ("type", self.ty(&ty.sort, Some(&ty.rust)))], names.and_then(|n| n.fields.get(&(i, k, j))))
                    });
                    with(vec![("name", Json::str(name)), ("rust", Json::str(rust)), ("fields", List(fields.collect()))], names.and_then(|n| n.cons.get(&(i, k))))
                })
            });
            let mut v = vec![("name", Json::str(&s.name)), ("rust", Json::str(&s.rust)), ("given", Json::Bool(s.cons.is_none()))];
            if s.cons.is_none() {
                let needs = ["Clone", "Debug", "Eq", "Ord"].into_iter().chain(s.val.then_some("rt::Val"));
                v.push(("needs", List(needs.map(Json::str).collect())));
            }
            v.push(("constructors", cons.map_or(Null, |c| List(c.collect()))));
            v.push(("at", at(&s.at)));
            with(v, names.and_then(|n| n.sorts.get(i)))
        });
        let acts = self.acts.iter().enumerate().map(|(i, a)| {
            let direction = match self.direction(&a.name, f) {
                Direction::Input => "input",
                Direction::Ask => "ask",
                Direction::Output => "output",
                Direction::Inner => "inner",
            };
            let values = a.values.iter().map(|t| self.ty(&t.sort, Some(&t.rust)));
            let v = vec![("name", Json::str(&a.name)), ("rust", Json::str(&a.rust)), ("direction", Json::str(direction)), ("values", List(values.collect())), ("at", at(&a.at))];
            with(v, names.and_then(|n| n.acts.get(i)))
        });
        let funs = self.funs.iter().enumerate().map(|(i, g)| {
            let params = g.params.iter().map(|t| {
                let (pass, rust) = passed(&t.sort, &t.rust);
                Json::Object(vec![("type", self.ty(&t.sort, Some(&t.rust))), ("pass", Json::str(pass)), ("rust", Json::str(rust))])
            });
            let v = vec![("name", Json::str(&g.name)), ("rust", Json::str(&g.rust)), ("params", List(params.collect())), ("result", self.ty(&g.result.sort, Some(&g.result.rust))), ("at", at(&g.at))];
            with(v, names.and_then(|n| n.funs.get(i)))
        });
        let mut inputs: Vec<&str> = f.inputs.to_vec();
        inputs.sort_unstable();
        inputs.dedup();
        let sources = f.sources.iter().map(|(p, h)| Json::Object(vec![("path", Json::str(p)), ("sha256", Json::str(h))]));
        let package = f.wit.map_or(Null, |p| Json::Object(vec![("package", Json::str(p)), ("file", Json::str("program.wit"))]));
        let idle = self.idle.iter().map(|i| {
            let from = i.from.iter().map(|(n, is)| Json::Object(vec![("action", Json::str(n)), ("present", Json::Bool(*is))]));
            let removed = i.removed.iter().map(|(rule, p, names)| Json::Object(vec![("operator", Json::str(*rule)), ("at", at(p)), ("actions", List(names.iter().map(Json::str).collect()))]));
            Json::Object(vec![("kind", Json::str("communication-never-happens")), ("at", at(&i.at)), ("participants", List(from.collect())), ("result", Json::str(&i.to)), ("removed_by", List(removed.collect()))])
        });
        let mut all = vec![
            ("manifest", Num(1)),
            ("abi", Num(1)),
            ("compiler", Json::str(f.compiler)),
            ("entry", Json::str(f.entry)),
            ("inputs", List(inputs.into_iter().map(Json::str).collect())),
            ("wit", package),
            ("sources", List(sources.collect())),
            ("sorts", List(sorts.collect())),
            ("actions", List(acts.collect())),
            ("functions", List(funs.collect())),
        ];
        let unsaid = self.unsaid.iter().map(|(p, act)| Json::Object(vec![("kind", Json::str("hidden-steps-may-be-missing")), ("at", at(p)), ("action", Json::str(act))]));
        if !self.idle.is_empty() || !self.unsaid.is_empty() {
            all.push(("warnings", List(idle.chain(unsaid).collect())));
        }
        Json::Object(all)
    }

    /// A sort as data; `rust` is told at the outside only.
    fn ty(&self, s: &Sort, rust: Option<&str>) -> Json {
        let (kind, more) = match s {
            Sort::Any => ("never", vec![]),
            Sort::Bool => ("bool", vec![]),
            Sort::Num(n) => {
                let kind = match n.low {
                    Low::Int => "int",
                    Low::Nat => "nat",
                    Low::Pos => "pos",
                };
                (kind, vec![("wide", Json::Bool(n.wide))])
            }
            Sort::List(e) => ("list", vec![("of", self.ty(e, None))]),
            Sort::Set(e, _) => ("set", vec![("of", self.ty(e, None))]),
            Sort::Name(i) => ("sort", vec![("sort", Json::str(&self.sorts[*i].name))]),
            Sort::Map(k, v) => ("map", vec![("keys", Json::List(k.iter().map(|s| self.ty(s, None)).collect())), ("value", self.ty(v, None))]),
        };
        let mut o = vec![("kind", Json::str(kind))];
        o.extend(more);
        o.extend(rust.map(|r| ("rust", Json::str(r))));
        Json::Object(o)
    }
}

/// How the printed calls give a value to a function without equations, and the type of the parameter.
fn passed(s: &Sort, rust: &str) -> (&'static str, String) {
    match s {
        Sort::Bool | Sort::Num(_) => ("value", rust.to_string()),
        // A part of a list may be given.
        Sort::List(_) => ("slice", format!("&[{}]", rust.strip_prefix("Vec<").and_then(|r| r.strip_suffix('>')).unwrap_or(rust))),
        _ => ("ref", format!("&{rust}")),
    }
}
