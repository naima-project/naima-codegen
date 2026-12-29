//! The rows of a wiring: a method for each, and a line for each thing that it does.
use super::body::Body;
use super::key::{key, part};
use super::name::Scope;
use super::sign::one_in;
use super::wiring::Shell;
use super::{list_of, Module};
use crate::low::Do;
use core_lang::walk::free;
use ::wiring::tree::{Does, On, Row};
use core_lang::tree::*;
use core_lang::walk::uncast;
use std::fmt::Write;

/// The names that the text of a method uses itself.
pub const OWN: &[&str] = &["self", "then", "key", "value", "made"];

impl Shell<'_, '_> {
    pub fn rows(&self) -> String {
        let all: Vec<String> = self.w.rows.iter().enumerate().map(|(k, r)| self.row(k, r)).collect();
        format!("/// The rows: each says whether what it is given fits it.\n#[allow(unreachable_code)]\nimpl World {{\n{}}}\n\n", all.join("\n"))
    }

    fn row(&self, k: usize, r: &Row) -> String {
        let mut b = Body::new(self.m, Scope::without(OWN));
        let sorts = self.w.sorts(r.on);
        let came = b.low.came(&sorts);
        let lent = !self.takes_all(k);
        let mut params: Vec<String> = came.iter().zip(&sorts).enumerate().map(|(k, (i, s))| format!("{}: {}{}", b.scope.enter(*i, format!("w{}", k + 1), lent), if lent { "&" } else { "" }, self.m.sort(s))).collect();
        params.push("then: &mut rt::Then<Self>".into());
        let todo = b.low.row(r, &came);
        b.all(&todo, 2);
        let (line, _) = self.m.found.source.place(r.span.start);
        let mut o = format!("    /// Line {line}: {}.\n", self.w.name(r.on));
        let _ = write!(o, "    fn row_{}(&mut self, {}) -> rt::Ran<bool> {{\n{}        Ok(false)\n    }}\n", k + 1, params.join(", "), b.text);
        o
    }
}

impl Shell<'_, '_> {
    /// Whether the row is the last about its event, and one of them fits whatever the values: it gets the values themselves.
    pub fn takes_all(&self, k: usize) -> bool {
        let on = self.w.rows[k].on;
        self.w.rows[k + 1..].iter().all(|r| r.on != on) && self.always_fits(on)
    }
    pub fn always_fits(&self, on: On) -> bool {
        self.w.rows.iter().any(|r| r.on == on && r.with.iter().all(|p| matches!(p, Pattern::Var(_))))
    }
}

impl Module<'_> {
    /// Whether some of this changes the world, or hands on a thing that it keeps.
    pub fn changes(&self, v: &[Do]) -> bool {
        let Some(j) = &self.joined else { return false };
        let is_opaque = |e: &E| matches!(&e.sort, Sort::Name(i) if j.opaque.contains(i));
        v.iter().any(|d| match d {
            Do::Does(Does::Put { .. } | Does::Drop(..) | Does::New(..) | Does::End(..)) => true,
            Do::Does(Does::Out(_, v) | Does::Ask(_, v)) => v.iter().any(is_opaque),
            Do::If(_, a, b) => self.changes(a) || self.changes(b),
            Do::Each(_, _, v) | Do::Count(_, _, _, v) | Do::All(_, v) | Do::Open(_, _, _, _, v) | Do::First(_, _, _, v) => self.changes(v),
            Do::Fits(_, _, v) | Do::Asked(_, _, v) | Do::Near(_, _, _, v) | Do::Sorted(_, _, v) => self.changes(v),
            _ => false,
        })
    }
}

impl Body<'_, '_> {
    pub fn does(&mut self, d: &Does, deep: usize) {
        let m = self.m;
        let Some(j) = &m.joined else { unreachable!("only a wiring has rows") };
        let line = match d {
            Does::Out(o, v) => format!("then.out(Out::{}{});", j.outs[*o], list_of(&self.given_out(v))),
            Does::Ask(a, v) => self.asks(*a, v),
            Does::Name(e, v, by) => format!("then.names({}, {});", j.event(*e, &self.with(v)), by.is_around()),
            Does::Later(e, v, by) => match m.of.map_or(0, |w| w.held_by(*e, *by).len()) {
                held if held > 0 && by.is_around() => format!("then.puts_off_within({}, {held});", j.event(*e, &self.with(v))),
                _ => format!("then.puts_off({}, {});", j.event(*e, &self.with(v)), by.is_around()),
            },
            Does::Tell(to, keys, a, v) => {
                let at = &j.machines[*to];
                let mut all = self.each(keys.iter().chain(v));
                let said = all.split_off(keys.len());
                all.push(format!("{}::Word::{}{}", at.module, at.words[*a], list_of(&said)));
                format!("then.names(Event::{}{}, false);", j.events[j.events.len() - j.machines.len() + to], list_of(&all))
            }
            Does::Put { table, keys, value, thin } => self.in_place(*table, keys, value, *thin).unwrap_or_else(|| {
                let (table, key, value) = (&j.tables[*table], key(self.before(free(value), |b| b.each(keys))), self.own(value));
                let put = format!("self.{table}.insert(key, value);");
                let put = if *thin { format!("if value.is_empty() {{ self.{table}.remove(&key); }} else {{ {put} }}") } else { put };
                format!("let (key, value) = ({key}, {value}); {put}")
            }),
            Does::Drop(t, keys) if matches!(&keys[..], [k] if matches!(k.kind, Kind::Var(_))) => format!("self.{}.remove({});", j.tables[*t], self.lend_key(keys)),
            Does::Drop(t, keys) => format!("let key = {}; self.{}.remove(&key);", key(self.values(keys)), j.tables[*t]),
            Does::New(to, keys, v) => {
                let at = &j.machines[*to];
                let keeps: Vec<String> = at.keeps.iter().map(|(n, k)| format!("{n}: made.{k}")).collect();
                let state = format!("{}::{}{}", at.module, at.home, if keeps.is_empty() { String::new() } else { format!(" {{ {} }}", keeps.join(", ")) });
                let mut keys = self.each(keys.iter().chain(v));
                let made: String = keys.split_off(keys.len() - v.len()).into_iter().map(|v| v + ", ").collect();
                let who = who(&at.name, keys.len());
                format!("let (key, made) = ({}, ({made})); then.begins({who}); self.{}.make(key, {state});", key(keys), at.name)
            }
            Does::End(to, keys) => {
                let at = &j.machines[*to];
                format!("let key = {}; self.{}.end(&key); then.ends(&{});", key(self.values(keys)), at.name, who(&at.name, keys.len()).replace(".clone()", ""))
            }
        };
        self.line(deep, &line);
    }

    /// `t[k] = t[k] + x` and the like: the row is changed where it stands. What goes in is worked out before.
    fn in_place(&mut self, table: Id, keys: &[E], value: &E, thin: bool) -> Option<String> {
        let Kind::Op(op, v) = &uncast(value).kind else { return None };
        let [a, b] = &v[..] else { return None };
        let (row, more) = if *op == Op::First { (b, a) } else { (a, b) };
        let Kind::Call(f, at) = &uncast(row).kind else { return None };
        let (_, or_empty) = self.m.found.grows.borrow().get(f).copied().filter(|t| t.0 == table)?;
        let one = one_in(more);
        let change = match (op, one) {
            (Op::Union, Some(_)) => "insert(value)",
            (Op::Minus, Some(_)) => "remove(&value)",
            (Op::Minus, None) => "retain(|x| !value.contains(x))",
            (Op::Union | Op::Join, _) => "extend(value)",
            (Op::Last, _) => "push(value)",
            (Op::First, _) => "insert(0, value)",
            _ => return None,
        };
        if self.many_times(|b| b.values(keys) != b.values(at)) {
            return None;
        }
        let keys = self.before(free(value), |b| b.each(keys));
        let t = &self.m.joined.as_ref()?.tables[table];
        // Where there must be a row, its fault comes before one of the value.
        let there = if or_empty { None } else { Some(self.lend(uncast(row))) };
        let value = self.own(one.unwrap_or(more));
        let value = there.map_or(value.clone(), |row| format!("{{ {row}; {value} }}"));
        let change = if thin {
            format!("if let Some(row) = self.{t}.get_mut(&key) {{ row.{change}; if row.is_empty() {{ self.{t}.remove(&key); }} }}")
        } else {
            format!("self.{t}.entry(key).or_default().{change};")
        };
        Some(format!("let (key, value) = ({}, {value}); {change}", key(keys)))
    }

    fn asks(&mut self, ask: Id, v: &[E]) -> String {
        let Some(j) = &self.m.joined else { unreachable!("only a wiring has rows") };
        let (name, values) = (&j.asks[ask], self.values(v));
        let whose = j.one_line.iter().find_map(|o| o.asks.iter().find(|x| x.0 == ask).map(|x| (&o.by, &x.1, x.2)));
        let keys = whose.map_or(0, |x| x.2);
        let by = whose.map(|(by, who, _)| format!("by: {by}::{who}{}", list_of(&values[..keys])));
        let fields = j.asked_with[ask].iter().zip(&values).skip(keys).map(|(f, v)| format!("{f}: {v}"));
        let asked = format!("{name} {{ {} }}", by.into_iter().chain(fields).collect::<Vec<_>>().join(", "));
        let handed: Vec<usize> = (0..v.len()).filter(|k| self.is_opaque(&v[*k].sort)).collect();
        if handed.is_empty() {
            return format!("then.asks({asked}, |o, ask| o.{name}(ask))?;");
        }
        // What is given goes first, as nothing can be lent and given in one act.
        let (lent, given): (Vec<usize>, Vec<usize>) = handed.iter().partition(|k| j.lent[ask][**k]);
        let hand = |how: &str, k: &usize| format!("let a{k} = self.things.{}.{how}(&asked.{}, {})?; ", self.m.thing(&v[*k].sort), j.asked_with[ask][*k], self.m.at(v[*k].span));
        let hands: String = given.iter().map(|k| hand("gives", k)).chain(lent.iter().map(|k| hand("lends", k))).collect();
        let names: String = handed.iter().map(|k| format!("a{k}, ")).collect();
        format!("let asked = {asked}; {hands}then.asks(asked, |o, ask| o.{name}({names}ask))?;")
    }
    /// The values of an output: an opaque one goes with the thing itself.
    fn given_out(&mut self, v: &[E]) -> Vec<String> {
        let own = self.each(v);
        let one = |(e, given): (&E, String)| {
            if !self.is_opaque(&e.sort) {
                return given;
            }
            format!("{{ let given = {given}; self.things.{}.gives_out(&given, {})? }}", self.m.thing(&e.sort), self.m.at(e.span))
        };
        v.iter().zip(own).map(one).collect()
    }
    fn is_opaque(&self, s: &Sort) -> bool {
        matches!((s, &self.m.joined), (Sort::Name(i), Some(j)) if j.opaque.contains(i))
    }
    fn with(&mut self, v: &[E]) -> String {
        list_of(&self.values(v))
    }
    fn values(&mut self, v: &[E]) -> Vec<String> {
        self.each(v)
    }
}

/// The machine with the keys that `key` has.
fn who(name: &str, keys: usize) -> String {
    let parts: Vec<String> = (0..keys).map(|k| part("key", k, keys) + ".clone()").collect();
    format!("Who::{name}{}", list_of(&parts))
}
