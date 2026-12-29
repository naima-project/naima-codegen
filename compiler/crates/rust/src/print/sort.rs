//! Sorts as types of Rust, and the types that a machine declares for its own.
use super::key::key;
use super::name::{clean, different};
use super::{list_of, pad, Module};
use core_lang::tree::{Low as Range, *};
use core_lang::walk::finite;
use std::collections::BTreeSet;
use std::fmt::Write;

/// Whether the value is copied where it is used.
pub fn copied(s: &Sort) -> bool {
    matches!(s, Sort::Bool | Sort::Num(_))
}

impl Module<'_> {
    pub fn sort(&self, s: &Sort) -> String {
        match s {
            Sort::Any => "rt::Never".into(),
            Sort::Bool => "bool".into(),
            Sort::Num(n) if n.low == Range::Int => "rt::Int".into(),
            Sort::Num(n) => if n.wide { "u128" } else { "u64" }.into(),
            Sort::List(e) => format!("Vec<{}>", self.sort(e)),
            Sort::Set(e, _) => format!("rt::Set<{}>", self.sort(e)),
            Sort::Name(i) if self.typed.contains(i) => self.sorts[*i].clone(),
            Sort::Name(i) if self.core.sorts[*i].cons.is_none() => format!("given::{}", self.sorts[*i]),
            Sort::Name(i) => self.sorts[*i].clone(),
            Sort::Map(k, v) => format!("rt::Map<{}, {}>", self.key(k), self.sort(v)),
        }
    }
    pub fn key(&self, k: &[Sort]) -> String {
        key(k.iter().map(|s| self.sort(s)).collect())
    }
    pub fn sort_list(&self, v: &[Sort]) -> String {
        v.iter().map(|s| self.sort(s)).collect::<Vec<_>>().join(", ")
    }
    pub fn constructor(&self, s: Id, k: usize) -> String {
        format!("{}::{}", self.sorts[s], self.constructor_names(s).swap_remove(k))
    }
    /// All different, also where two names of the model are one in Rust.
    fn constructor_names(&self, s: Id) -> Vec<String> {
        different(self.core.sorts[s].cons.iter().flatten().map(|c| &c.name), &mut BTreeSet::new())
    }

    // What a sort has inside.

    pub fn has_map(&self, s: &Sort) -> bool {
        self.inside(s, &|s| matches!(s, Sort::Map(..)), &mut vec![])
    }
    pub fn has_set(&self, s: &Sort) -> bool {
        self.inside(s, &|s| matches!(s, Sort::Map(..) | Sort::Set(..)), &mut vec![])
    }
    pub fn has_any(&self, s: &Sort) -> bool {
        self.inside(s, &|s| *s == Sort::Any, &mut vec![])
    }
    /// Whether some value inside has this shape.
    fn inside(&self, s: &Sort, is: &dyn Fn(&Sort) -> bool, over: &mut Vec<Id>) -> bool {
        is(s) || match s {
            Sort::List(e) | Sort::Set(e, _) => self.inside(e, is, over),
            Sort::Name(i) => {
                if over.contains(i) {
                    return false;
                }
                over.push(*i);
                self.core.sorts[*i].cons.iter().flatten().flat_map(|c| &c.fields).any(|f| self.inside(&f.1, is, over))
            }
            Sort::Map(k, v) => k.iter().any(|s| self.inside(s, is, over)) || self.inside(v, is, over),
            _ => false,
        }
    }

    // The types declared.

    fn own_sorts(&self) -> impl Iterator<Item = (Id, &SortDef)> {
        self.core.sorts.iter().enumerate().filter(|(i, _)| !self.typed.contains(i))
    }

    /// A type for each sort that has constructors, and a function for each field.
    pub fn types(&self) -> String {
        let mut o = String::new();
        for (i, s) in self.own_sorts() {
            let Some(cons) = &s.cons else { continue };
            let names = self.constructor_names(i);
            let one = |(k, c): (usize, &Con)| {
                let field = |(j, f): (usize, &(Option<String>, Sort))| if self.is_boxed(i, k, j) { format!("Box<{}>", self.sort(&f.1)) } else { self.sort(&f.1) };
                names[k].clone() + &list_of(&c.fields.iter().enumerate().map(field).collect::<Vec<_>>())
            };
            let _ = writeln!(o, "#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]\npub enum {} {{ {} }}", self.sorts[i], cons.iter().enumerate().map(one).collect::<Vec<_>>().join(", "));
            o += &self.fields_of(i, cons);
            o.push('\n');
        }
        o
    }

    pub fn with_fields(&self, name: &str, fields: &[Sort]) -> String {
        if fields.is_empty() { name.into() } else { format!("{name}({})", self.sort_list(fields)) }
    }

    fn fields_of(&self, i: Id, cons: &[Con]) -> String {
        let fields = self.fields_apart(cons);
        if fields.is_empty() {
            return String::new();
        }
        let mut o = format!("impl {} {{\n", self.sorts[i]);
        for (called, (n, s)) in names_apart(&fields).into_iter().zip(fields) {
            let _ = writeln!(o, "    pub fn {called}(&self, at: u32) -> rt::Ran<{}{}> {{\n        match self {{", if copied(s) { "" } else { "&" }, self.sort(s));
            for (k, c) in cons.iter().enumerate() {
                if let Some(j) = c.fields.iter().position(|f| f.0.as_ref() == Some(n) && self.sort(&f.1) == self.sort(s)) {
                    let _ = writeln!(o, "            {} {{ {j}: x, .. }} => Ok({}x),", self.constructor(i, k), if copied(s) { "*" } else { "" });
                }
            }
            o += "            #[allow(unreachable_patterns)]\n            _ => rt::stop(rt::What::Field, at),\n        }\n    }\n";
        }
        o + "}\n"
    }

    /// The fields of a sort, each once: of two with one name and other types in Rust, each is one.
    fn fields_apart<'s>(&self, cons: &'s [Con]) -> Vec<(&'s String, &'s Sort)> {
        let mut fields: Vec<(&String, &Sort)> = vec![];
        for (n, s) in cons.iter().flat_map(|c| &c.fields).filter_map(|f| f.0.as_ref().map(|n| (n, &f.1))) {
            if !fields.iter().any(|x| x.0 == n && self.sort(x.1) == self.sort(s)) {
                fields.push((n, s));
            }
        }
        fields
    }
    /// The function that reads this field, by one of the places where it is.
    pub fn field_of(&self, of: &Sort, at: &[(usize, usize)], name: &str) -> String {
        let (Sort::Name(i), [(k, j), ..]) = (of, at) else { return clean(name) };
        let cons = self.core.sorts[*i].cons.as_deref().unwrap_or(&[]);
        let (n, s) = &cons[*k].fields[*j];
        let fields = self.fields_apart(cons);
        let which = fields.iter().position(|x| Some(x.0) == n.as_ref() && self.sort(x.1) == self.sort(s));
        which.map_or_else(|| clean(name), |k| names_apart(&fields).swap_remove(k))
    }

    /// What every sort needs beside its declaration.
    pub fn values(&self) -> String {
        let mut o = "// What every sort needs: its constructors by number, and two names for each field.\n".to_string();
        for (i, s) in self.own_sorts() {
            let Some(cons) = &s.cons else { continue };
            o += &value(&self.sorts[i], self.constructor_names(i).into_iter().zip(cons).map(|(n, c)| (n, numbers(c.fields.len()))));
            if finite(self.core, &Sort::Name(i)) {
                o += &self.every_value(i, cons);
            }
        }
        o
    }

    fn every_value(&self, i: Id, cons: &[Con]) -> String {
        let mut o = format!("impl rt::All for {} {{\n    fn all() -> Vec<Self> {{\n        let mut all = vec![];\n", self.sorts[i]);
        for (k, c) in cons.iter().enumerate() {
            let names: Vec<String> = (0..c.fields.len()).map(|k| format!("x{k}")).collect();
            let values: Vec<String> = names.iter().map(|x| format!("{x}.clone()")).collect();
            let push = format!("all.push({}{});", self.constructor(i, k), list_of(&values));
            let line = names.iter().zip(&c.fields).rev().fold(push, |inside, (x, f)| format!("for {x} in <{} as rt::All>::all() {{ {inside} }}", self.sort(&f.1)));
            let _ = writeln!(o, "{}{line}", pad(2));
        }
        o + "        all\n    }\n}\n"
    }
}

/// The names of fields that have none.
pub fn numbers(n: usize) -> Vec<String> {
    (0..n).map(|k| k.to_string()).collect()
}

/// `val!` for one type: each constructor with its number, each field with two names.
pub fn value(name: &str, cons: impl Iterator<Item = (String, Vec<String>)>) -> String {
    value_at(name, cons.enumerate().map(|(k, (n, f))| (k, n, f)))
}
/// The same, with the number of each.
pub fn value_at(name: &str, cons: impl IntoIterator<Item = (usize, String, Vec<String>)>) -> String {
    let field = |(j, f): (usize, &String)| format!("{f} a{j} b{j}");
    let one = |(k, n, f): (usize, String, Vec<String>)| format!("{n} {k} ({})", f.iter().enumerate().map(field).collect::<Vec<_>>().join(", "));
    let v: Vec<String> = cons.into_iter().map(one).collect();
    if v.is_empty() { String::new() } else { format!("rt::val!({name} {} {{ {} }});\n", v.len(), v.join(", ")) }
}

/// `s`, and `s_2` for the second field `s`, which has another type.
fn names_apart(fields: &[(&String, &Sort)]) -> Vec<String> {
    different(fields.iter().map(|f| f.0), &mut BTreeSet::new())
}
