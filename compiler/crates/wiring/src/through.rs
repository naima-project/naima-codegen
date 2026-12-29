//! The other side of `far`: `through desk = ../lamp`. The desk runs here, and the program of `../lamp` has it `far`. That text says which of its
//! words cross, and in which order: so both prints have the same places, and one number.
use crate::far::{bytes, crossing, number, told, words};
use crate::files;
use crate::tree::*;
use crate::{known, Joined};
use core_lang::tree::{self as core, Con, Id, Kind, Pattern, Sort, E};
use std::io::Result;
use text::source::{Message, Span};

/// Finds the words; and what only the other program hears is heard here by a row that does nothing.
pub fn joined(j: &mut Joined, all: Vec<files::Through>) -> Result<()> {
    for t in all {
        match one(&mut j.wiring, t)? {
            Ok(f) => j.wiring.through.push(f),
            Err(m) => j.messages.extend(m),
        }
    }
    Ok(())
}

fn one(w: &mut Wiring, t: files::Through) -> Result<std::result::Result<Far, Vec<Message>>> {
    let (line, folder, name) = (t.line, t.here.folder.canonicalize()?, t.here.name.clone());
    let fault = |what: String, write: &str| Ok(Err(vec![Message::fault(line, what, write)]));
    // What goes `through` there is of no matter here, and is not looked for.
    let (other, _) = known(&t.other, None, true)?;
    if !other.messages.is_empty() {
        return fault(format!("`{}` is not understood", t.other.display()), "what `compiler join` says of it");
    }
    let other = &other.wiring;
    let Some(far) = other.far.iter().find(|f| f.folder.canonicalize().is_ok_and(|p| p == folder)) else {
        return fault(format!("`{}` has no wiring that is `far` and is `{name}`", t.other.display()), "`far name = folder` there, with the folder that this wiring has here");
    };
    let Some(mut here) = crate::far::all(w, vec![t.here]).pop() else {
        return fault(format!("`{name}` has no words of its own here"), "tell it to who keeps the compiler");
    };
    let mut wrong = vec![];
    let mut same = |all: Vec<Id>| -> Vec<Id> {
        let one = |e: Id| {
            let word = &other.events[e].name[far.name.len() + 1..];
            let called = format!("{name}.{word}");
            let Some(at) = w.events.iter().position(|e| e.name == called).or_else(|| heard(w, &called)) else {
                wrong.push(Message::fault(line, format!("`{}` has a word `{word}` of `{name}`, and here there is none", t.other.display()), "the same folder in both"));
                return None;
            };
            let con = |w: &Wiring, e: Id, keys: usize| [Con { name: word.into(), fields: w.events[e].sorts[keys..].iter().map(|s| (None, s.clone())).collect() }];
            if number(other, &[&con(other, e, far.keys)]) != number(w, &[&con(w, at, here.keys)]) {
                let what = format!("`{word}` of `{name}` does not have the same values in `{}`: a constructor, its order or a type of the program is another", t.other.display());
                wrong.push(Message::refused(line, what, "the same `sort` and `rust` lines behind the `alias` of both"));
            }
            Some(at)
        };
        all.into_iter().filter_map(one).collect()
    };
    let (to, from) = crossing(other, far);
    here.crosses = (same(to), same(from));
    if !wrong.is_empty() {
        return Ok(Err(wrong));
    }
    for e in &here.crosses.1 {
        if !w.rows.iter().any(|r| r.on == On::Event(*e)) {
            let with = values(w, *e, "_").into_iter().map(Pattern::Var).collect();
            w.rows.push(Row { span: here.span, on: On::Event(*e), with, targets: vec![] });
        }
    }
    Ok(Ok(here))
}

/// An output that no line here hears goes out of the program: this one is heard from here on, as the lines hear one.
fn heard(w: &mut Wiring, output: &str) -> Option<Id> {
    let k = w.outputs.iter().position(|o| o.name == output)?;
    // The answers of the asks stay the last: only a row, a promise and the ask itself speak of one.
    let e = w.events.len() - w.asks.len();
    w.events.insert(e, w.outputs.remove(k));
    w.asks.iter_mut().for_each(|a| a.answer += 1);
    w.promises = std::mem::take(&mut w.promises).into_iter().map(|(i, p)| (i + usize::from(i >= e), p)).collect();
    for r in &mut w.rows {
        if let On::Event(i) = &mut r.on {
            *i += usize::from(*i >= e);
        }
    }
    for t in w.rows.iter_mut().flat_map(|r| &mut r.targets) {
        match &mut t.does {
            Does::Out(o, v) if *o == k => t.does = Does::Name(e, std::mem::take(v), Teller::Itself),
            Does::Out(o, _) if *o > k => *o -= 1,
            _ => {}
        }
    }
    Some(e)
}

/// A new variable for each value of an event.
fn values(w: &mut Wiring, e: Id, name: &str) -> Vec<Id> {
    let new = |s: &Sort| {
        w.core.vars.push((name.into(), s.clone()));
        w.core.vars.len() - 1
    };
    w.events[e].sorts.iter().map(new).collect()
}

/// A row that hears `said`, or tells `tells` or `unread`; and bytes that are no `Raw`.
pub fn refused(w: &Wiring) -> Vec<Message> {
    let mut out = vec![];
    for f in &w.through {
        out.extend(bytes(w, f));
        for r in w.rows.iter().filter(|r| r.span.start != f.span.start) {
            if r.on == On::Event(f.said) {
                out.push(Message::refused(r.span, format!("`{}.said` is told, and what it brings is a word for `{}`", f.name, f.name), "a row of that wiring hears it"));
            }
            for t in &r.targets {
                if told(&t.does).is_some_and(|x| x.0 == f.tells || x.0 == f.unread) {
                    out.push(Message::refused(t.span, format!("this is only heard: a word that `{}` says, or bytes that are none, bring it", f.name), "`said`, with the bytes that came"));
                }
            }
        }
    }
    out
}

/// Each word that the other hears is told in bytes too, and the bytes that come are told as the word that they are.
pub fn apart(w: &mut Wiring) {
    for mut f in std::mem::take(&mut w.through) {
        let (to, from) = std::mem::take(&mut f.crosses);
        let by = words(w, &f, from, to, true);
        // The rows that nobody wrote have the place of its line.
        w.rows.retain(|r| r.span.start != f.span.start);
        let mut rows = std::mem::take(&mut w.rows);
        for r in &mut rows {
            if r.on == On::Event(f.unread) {
                r.on = On::Event(f.said);
                let none = r.with.split_off(f.keys);
                r.with.push(Pattern::Con(by.said, by.from.len(), none));
            }
            for t in &mut r.targets {
                if let Does::Name(e, v, _) | Does::Later(e, v, _) = &mut t.does {
                    if *e == f.said {
                        let bytes = v.split_off(f.keys);
                        v.push(core::expr(bytes[0].span, Sort::Name(by.said), Kind::Call(by.reads, bytes)));
                    }
                }
            }
        }
        for (k, e) in by.to.iter().enumerate() {
            let (Some(told), Some(writes)) = (by.told, by.writes) else { continue };
            let all = values(w, *e, "w");
            let mut does: Vec<E> = all.iter().map(|i| w.core.read(*i, f.span)).collect();
            let word = core::expr(f.span, Sort::Name(told), Kind::Con(told, k, does.split_off(f.keys)));
            does.push(core::expr(f.span, w.core.funs[writes].result.clone(), Kind::Call(writes, vec![word])));
            rows.push(row(w, f.span, *e, all.into_iter().map(Pattern::Var).collect(), f.tells, does));
        }
        for (k, e) in by.from.iter().enumerate() {
            let all = values(w, *e, "w");
            let does = all.iter().map(|i| w.core.read(*i, f.span)).collect();
            let mut with: Vec<Pattern> = all.into_iter().map(Pattern::Var).collect();
            let inside = with.split_off(f.keys);
            with.push(Pattern::Con(by.said, k, inside));
            rows.push(row(w, f.span, f.said, with, *e, does));
        }
        w.rows = rows;
        f.words = Some(by);
        w.through.push(f);
    }
}
/// The root is around the wiring that has the word, as many times as that is deep.
fn row(w: &Wiring, span: Span, on: Id, with: Vec<Pattern>, tells: Id, values: Vec<E>) -> Row {
    let by = Teller::Around(w.events[tells].name.matches('.').count());
    Row { span, on: On::Event(on), with, targets: vec![Target { span, mods: vec![], does: Does::Name(tells, values, by) }] }
}
