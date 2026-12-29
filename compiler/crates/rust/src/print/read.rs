//! What a term of a wiring reads: a method of the world for each, which changes nothing.
use super::body::Body;
use super::name::Scope;
use super::key::{key, part};
use super::role::Slot;
use super::row::OWN;
use super::sort::copied;
use super::wiring::Shell;
use super::Module;
use crate::low::Do;
use ::wiring::tree::{Holder, Read};
use core_lang::tree::*;
use core_lang::walk::uncast;
use std::fmt::Write;

impl Shell<'_, '_> {
    pub fn reads(&self) -> String {
        self.m.found.grows.borrow_mut().extend(self.w.reads.iter().filter_map(|(f, r)| Some((*f, self.grows(r)?))));
        self.m.found.lent.borrow_mut().extend(self.w.reads.iter().filter(|(f, r)| self.is_lent(**f, r)).map(|(f, _)| *f));
        let own = self.w.reads.iter().filter(|(f, _)| !self.w.to_roles.contains(f)).map(|(f, r)| self.read(*f, r));
        let all: Vec<String> = own.chain(self.j.reads.iter().filter_map(|f| self.m.method(*f))).collect();
        if all.is_empty() {
            return String::new();
        }
        format!("/// What is read of the tables and of the machines.\nimpl World {{\n{}}}\n\n", all.join("\n"))
    }

    /// What gathers and is given to a role: a function beside the maps of the model, for a machine has no world to ask.
    pub fn given_to_roles(&self) -> String {
        let one = |f: &Id| self.read(*f, &self.w.reads[f]).lines().map(|l| format!("{}\n", l.strip_prefix("    ").unwrap_or(l))).collect::<String>() + "\n";
        self.w.to_roles.iter().map(one).collect()
    }

    /// Whether a reference to what is kept can be given back: a number is copied, and the row that stands for none must be a constant.
    fn is_lent(&self, f: Id, r: &Read) -> bool {
        !copied(&self.w.core.funs[f].result) && match r {
            Read::Row(t) => self.w.tables[*t].first.as_ref().is_none_or(constant),
            Read::Remembers(..) => true,
            _ => false,
        }
    }

    /// The table, where its rows are sets or lists; and whether no row is as an empty one, or else a fault.
    fn grows(&self, r: &Read) -> Option<(Id, bool)> {
        let Read::Row(k) = r else { return None };
        let t = &self.w.tables[*k];
        let is_empty = |e: &E| matches!(&uncast(e).kind, Kind::List(v) | Kind::Set(v) if v.is_empty());
        match (&t.value, &t.first) {
            (Sort::Set(..), None) => Some((*k, true)),
            (Sort::List(_), None) => Some((*k, false)),
            (Sort::Set(..) | Sort::List(_), Some(e)) if is_empty(e) => Some((*k, true)),
            _ => None,
        }
    }

    fn read(&self, f: Id, r: &Read) -> String {
        let fun = &self.w.core.funs[f];
        let mut b = Body::new(self.m, Scope::without(OWN));
        b.only_reads = true;
        let (args, mut params) = self.m.arguments(f, &mut b);
        if self.m.reads_state(f) {
            params.insert(0, "&self".into());
        }
        params.push("at: u32".into());
        let key = self.key(&args, &fun.params, &b);
        let named = |given: &[Id], b: &mut Body| given.iter().zip(&args).for_each(|(i, a)| drop(b.scope.of.insert(*i, b.scope.of[a].clone())));
        let body = match r {
            Read::Row(t) => self.row_of(*t, &key, self.m.lends(f)),
            Read::Remembers(m, at) => self.remembers(*m, *at, &key, self.m.lends(f)),
            Read::Is(m, p) => self.is_in(*m, *p, &key),
            Read::In { machine, one_of, param } => self.has_in(*machine, one_of, *param, &key),
            Read::Has(Holder::Table(t)) => format!("Ok(self.{}.contains_key({key}))", self.j.tables[*t]),
            Read::Has(Holder::Machine(m)) => format!("Ok(self.{}.has({key}))", self.j.machines[*m].name),
            Read::Keys(h) => {
                let (of, keys) = match h {
                    Holder::Table(t) => (&self.j.tables[*t], self.w.tables[*t].keys.len()),
                    Holder::Machine(m) => (&self.j.machines[*m].name, self.w.machines[*m].keys.len()),
                };
                let last = part("k", args.len(), keys);
                match (h, args.len(), keys) {
                    (_, 0, _) => format!("Ok(self.{of}.keys().cloned().collect())"),
                    // They stand together in the order of the table.
                    (_, first, 2..=4) => {
                        let with: Vec<String> = args.iter().zip(&fun.params).map(|(i, s)| format!("{}{}", if copied(s) { "&" } else { "" }, b.scope.of[i].text)).collect();
                        let rows = if let Holder::Table(_) = h { format!("&self.{of}") } else { format!("self.{of}.by_key()") };
                        format!("Ok(rt::keys_from_{first}_of_{keys}({rows}, {}).map(|k| {last}.clone()).collect())", with.join(", "))
                    }
                    _ => format!("Ok(self.{of}.keys().filter(|k| {}).map(|k| {last}.clone()).collect())", self.begin_with(&args, &fun.params, keys, &b)),
                }
            }
            Read::Says { given, what } => {
                named(given, &mut b);
                format!("Ok({})", b.own(what))
            }
            Read::Each { given, mods, what, list } => {
                named(given, &mut b);
                let todo = b.low.mods(mods, vec![Do::Adds(what.clone(), *list)]);
                b.all(&todo, 2);
                format!("let mut out: {} = Default::default();\n{}        Ok(out)", self.m.sort(&fun.result), b.text)
            }
        };
        let mut o = String::new();
        let _ = writeln!(o, "    pub fn {}({}) -> rt::Ran<{}{}> {{\n        {body}\n    }}", self.m.funs[f], params.join(", "), if self.m.lends(f) { "&" } else { "" }, self.m.sort(&fun.result));
        o
    }

    /// The arguments as a reference to one key.
    fn key(&self, args: &[Id], sorts: &[Sort], b: &Body) -> String {
        let name = |i: &Id| b.scope.of[i].text.clone();
        match (args, sorts) {
            ([a], [s]) => if copied(s) { format!("&{}", name(a)) } else { name(a) },
            _ => format!("&{}", key(args.iter().map(|a| name(a) + ".clone()").collect())),
        }
    }

    /// Whether the key `k` begins with these.
    fn begin_with(&self, first: &[Id], sorts: &[Sort], keys: usize, b: &Body) -> String {
        let same = |(k, (i, s)): (usize, (&Id, &Sort))| format!("{} == {}{}", part("k", k, keys), if copied(s) { "" } else { "*" }, b.scope.of[i].text);
        first.iter().zip(sorts).enumerate().map(same).collect::<Vec<_>>().join(" && ")
    }

    /// Without a row it is as its line says; or else only a truth value and a set have a plain value.
    fn row_of(&self, table: Id, key: &str, lent: bool) -> String {
        let t = &self.w.tables[table];
        let plain = match (&t.first, &t.value) {
            (Some(e), _) => Some(Body::new(self.m, Scope::without(OWN)).own(e)),
            (None, Sort::Bool) => Some("false".into()),
            (None, Sort::Set(..)) => Some(format!("{}::new()", self.m.sort(&t.value).replacen('<', "::<", 1))),
            (None, _) => None,
        };
        let none = match plain {
            Some(e) if lent => format!("Ok(const {{ &{e} }})"),
            Some(e) => format!("Ok({e})"),
            None => "rt::stop(rt::What::NoRow, at)".into(),
        };
        let row = if lent { "Ok" } else if copied(&t.value) { "|v| Ok(*v)" } else { "|v| Ok(v.clone())" };
        format!("self.{}.get({key}).map_or_else(|| {none}, {row})", self.j.tables[table])
    }

    /// Whether it is in this situation.
    fn is_in(&self, machine: Id, process: Id, key: &str) -> String {
        let (j, of) = (&self.j.machines[machine], &self.machines[machine]);
        let at: Vec<usize> = (0..of.t.places.len()).filter(|k| of.t.is_in(*k, process)).collect();
        let it = format!("self.{}.read({key}, at)?", j.name);
        if of.t.places.len() == 1 {
            return format!("{it};\n        Ok({})", !at.is_empty());
        }
        let at: Vec<String> = at.into_iter().map(|k| format!("{}::{}", j.module, of.place_with(k, &[]))).collect();
        format!("let it = {it};\n        Ok(matches!(&it.at, {}))", at.join(" | "))
    }
    /// What it has under the name of this parameter, in one of these situations: the `question` has looked that it is.
    fn has_in(&self, machine: Id, one_of: &[Id], param: Id, key: &str) -> String {
        let (j, of) = (&self.j.machines[machine], &self.machines[machine]);
        let is_copied = copied(&self.w.core.vars[param].1);
        let read = |it: &str, by_ref: bool| if !is_copied { format!("{it}.clone()") } else if by_ref { format!("*{it}") } else { it.to_string() };
        // The places with one way to it stand together.
        let mut ways: Vec<(String, Vec<String>)> = vec![];
        for k in 0..of.t.places.len() {
            // `join` has refused a situation that does not keep it.
            let Some(e) = one_of.iter().find(|p| of.t.is_in(k, **p)).and_then(|p| of.t.has_in(k, *p, param)) else { continue };
            let (value, names) = match &e.kind {
                Kind::Var(i) => match of.slot(k, *i) {
                    Slot::Mine(f) => (read(&format!("it.{}", of.mine(&f)), false), vec![]),
                    Slot::There(f) => (read("value", true), vec![(f, "value".to_string())]),
                },
                _ => (Body::new(self.m, Scope::without(OWN)).own(&e), vec![]),
            };
            let at = format!("{}::{}", j.module, of.place_with(k, &names));
            match ways.iter_mut().find(|w| w.0 == value) {
                Some(w) => w.1.push(at),
                None => ways.push((value, vec![at])),
            }
        }
        let it = format!("let it = self.{}.read({key}, at)?;", j.name);
        if let ([(value, _)], 1) = (&ways[..], of.t.places.len()) {
            return format!("{it}\n        Ok({value})");
        }
        let arms: String = ways.iter().map(|(value, at)| format!("            {} => Ok({value}),\n", at.join(" | "))).collect();
        format!("{it}\n        match &it.at {{\n{arms}            _ => rt::stop(rt::What::Field, at),\n        }}")
    }

    /// What it has under this name, wherever it is.
    fn remembers(&self, machine: Id, at: usize, key: &str, lent: bool) -> String {
        let (j, role) = (&self.j.machines[machine], &self.w.machines[machine].role);
        let param = role.core.procs[role.process].params[at];
        // `join` has refused a wiring where a place has none.
        let Some((value, is_match)) = self.machines[machine].remembered(param, "it", &format!("{}::", j.module)) else { return "rt::stop(rt::What::Field, at)".into() };
        let it = format!("let it = self.{}.read({key}, at)?;", j.name);
        match (is_match, lent) {
            (false, true) => format!("{it}\n        Ok({value})"),
            (false, false) => format!("{it}\n        Ok({})", value.trim_start_matches('&')),
            (true, _) => format!("{it}\n        let value = {value};\n        Ok({}value)", if lent { "" } else { "*" }),
        }
    }
}

/// Whether the text of this term is one that Rust works out beforehand.
fn constant(e: &E) -> bool {
    match &e.kind {
        Kind::Bool(_) => true,
        Kind::Num(_) => e.sort != INT,
        Kind::List(v) | Kind::Set(v) => v.is_empty(),
        Kind::Con(_, _, v) => v.iter().all(constant),
        _ => false,
    }
}

impl Module<'_> {
    /// Whether this map gives back a reference to what the world keeps.
    pub fn lends(&self, f: Id) -> bool {
        self.found.lent.borrow().contains(&f)
    }

    /// Where the whole of a process of the machine is left.
    pub fn at_home(&self) -> String {
        let home: Vec<String> = (0..self.t.places.len()).filter(|k| self.t.places[*k].of.is_some()).map(|k| self.state(k, &[]) + " { .. }").collect();
        format!("impl rt::Joined for {} {{\n    fn at_home(at: &{}) -> bool {{\n        matches!(at, {})\n    }}\n}}\n\n", self.me, self.type_of_place(), home.join(" | "))
    }
}
