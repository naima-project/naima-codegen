//! What is given from outside, made up for a trial, and values as the text that a compiled machine reads and writes.
//! `rt/src/val.rs` has the same text and makes up the same values: the two are compared by every trial.
use crate::run::Run;
use crate::step::Left;
use crate::value::*;
use core_lang::tree::*;
use std::collections::BTreeMap;
use std::rc::Rc;

pub fn roll(seed: &mut u64) -> u64 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *seed >> 33
}

/// What a map given from outside says: anything, but always the same for the same values.
pub fn invent(core: &Core, f: &Fun, with: &[Value]) -> Value {
    if let [a, b] = with {
        if f.params[0] == f.params[1] && f.result == Sort::Bool {
            return Value::Bool(a < b);
        }
    }
    let mut seed = 0xcbf29ce484222325u64;
    let mut eat = |b: u8| seed = (seed ^ b as u64).wrapping_mul(0x100000001b3);
    f.name.bytes().for_each(&mut eat);
    for w in with {
        eat(b' ');
        text(w).bytes().for_each(&mut eat);
    }
    make(core, &f.result, &mut seed, 0)
}

/// Some value of a sort; the same for the same seed.
pub fn make(core: &Core, s: &Sort, seed: &mut u64, deep: u32) -> Value {
    let num = |below, n: u64| Value::Num(Int::new(below, n as u128));
    let mut many = |e: &Sort| {
        let n = if deep > 3 || *e == Sort::Any { 0 } else { roll(seed) % 3 };
        (0..n).map(|_| make(core, e, seed, deep + 1)).collect::<Vec<_>>()
    };
    match s {
        Sort::Any | Sort::Bool => Value::Bool(roll(seed) % 2 == 1),
        Sort::Num(n) if n.low == Low::Int => {
            let n = roll(seed) % 6;
            num(n > 3, if n > 3 { n - 3 } else { n })
        }
        Sort::Num(_) => num(false, roll(seed) % 4),
        Sort::List(e) => Value::List(many(e)),
        Sort::Set(e, _) => Value::Set(many(e).into_iter().collect()),
        Sort::Name(i) => {
            let cons = core.sorts[*i].cons.as_deref().unwrap_or(&[]);
            let k = (roll(seed) % cons.len().max(1) as u64) as usize;
            Value::Con(*i, k, Rc::new(cons.get(k).iter().flat_map(|c| &c.fields).map(|f| make(core, &f.1, seed, deep + 1)).collect()))
        }
        Sort::Map(_, r) => Value::Map(Rc::new(MapValue { rows: BTreeMap::new(), rest: Rest::Same(Ok(make(core, r, seed, deep + 1))) })),
    }
}

pub fn text(v: &Value) -> String {
    let many = |v: &mut dyn Iterator<Item = &Value>| v.map(|v| text(v) + " ").collect::<String>();
    let one = |v: &Ran<Value>| v.as_ref().map_or("!".into(), text);
    match v {
        Value::Bool(b) => b.to_string(),
        Value::Num(n) => format!("{}{}", if n.below { "-" } else { "" }, n.size),
        Value::List(v) => format!("[{}]", many(&mut v.iter())),
        Value::Set(v) => format!("{{{}}}", many(&mut v.iter())),
        Value::Con(_, k, v) => format!("({k}{})", v.iter().map(|v| format!(" {}", text(v))).collect::<String>()),
        Value::Map(m) => {
            let rows: String = m.rows.iter().map(|(k, v)| format!("{} {};", keys(k), one(v))).collect();
            let rest = match &m.rest {
                Rest::None => String::new(),
                Rest::Same(v) => one(v),
                Rest::Rule(..) => "~".into(),
            };
            format!("<{rows}|{rest}>")
        }
    }
}
fn keys(k: &[Value]) -> String {
    if k.len() == 1 { text(&k[0]) } else { k.iter().map(|v| text(v) + " ").collect() }
}

/// Now and then a value that the machine has met; else any.
pub fn value(run: &Run, s: &Sort, pool: &[Value], seed: &mut u64) -> Value {
    let met: Vec<&Value> = pool.iter().filter(|v| fits(v, s)).collect();
    if !met.is_empty() && !roll(seed).is_multiple_of(3) {
        return met[roll(seed) as usize % met.len()].clone();
    }
    let v = match s {
        Sort::Name(i) => {
            let cons = run.core.sorts[*i].cons.as_deref().unwrap_or(&[]);
            let k = roll(seed) as usize % cons.len().max(1);
            Value::Con(*i, k, Rc::new(cons.get(k).iter().flat_map(|c| &c.fields).map(|f| value(run, &f.1, pool, seed)).collect()))
        }
        Sort::Map(k, _) if k.iter().all(|s| core_lang::walk::finite(run.core, s)) => match run.all(s) {
            Some(v) if !v.is_empty() => v[roll(seed) as usize % v.len()].clone(),
            _ => make(run.core, s, seed, 0),
        },
        _ => make(run.core, s, seed, 0),
    };
    // 0 is no `Pos`.
    above(v, s, run.core)
}

fn above(v: Value, s: &Sort, core: &Core) -> Value {
    match (v, s) {
        (Value::Num(n), Sort::Num(k)) if k.low == Low::Pos && n.size == 0 => Value::Num(Int::new(false, 1)),
        (Value::List(v), Sort::List(e)) => Value::List(v.into_iter().map(|v| above(v, e, core)).collect()),
        (Value::Set(v), Sort::Set(e, _)) => Value::Set(v.into_iter().map(|v| above(v, e, core)).collect()),
        (Value::Con(i, k, v), _) => {
            let f = core.sorts[i].cons.iter().flat_map(|c| &c[k].fields);
            Value::Con(i, k, Rc::new(v.iter().zip(f).map(|(v, f)| above(v.clone(), &f.1, core)).collect()))
        }
        (v, _) => v,
    }
}

fn fits(v: &Value, s: &Sort) -> bool {
    match (v, s) {
        (Value::Con(i, ..), Sort::Name(j)) => i == j,
        (Value::Num(n), Sort::Num(k)) => n.is(*k),
        (Value::List(v), Sort::List(e)) => v.iter().all(|v| fits(v, e)),
        (Value::Set(v), Sort::Set(e, _)) => v.iter().all(|v| fits(v, e)),
        _ => false,
    }
}

/// Every value in a state, and every part of it.
pub fn pool(l: &Left) -> Vec<Value> {
    let mut out = vec![];
    values(l, &mut out);
    out
}

/// The value and every part of it that is not among these yet.
pub fn part(v: &Value, out: &mut Vec<Value>) {
    if out.len() > 400 || out.contains(v) {
        return;
    }
    out.push(v.clone());
    match v {
        Value::List(v) => v.iter().for_each(|v| part(v, out)),
        Value::Set(v) => v.iter().for_each(|v| part(v, out)),
        Value::Con(_, _, v) => v.iter().for_each(|v| part(v, out)),
        Value::Map(m) => m.rows.iter().for_each(|(k, v)| {
            k.iter().for_each(|k| part(k, out));
            v.iter().for_each(|v| part(v, out));
        }),
        _ => {}
    }
}

pub fn values(l: &Left, out: &mut Vec<Value>) {
    match l {
        Left::Do(_, v) => v.iter().for_each(|(_, v)| part(v, out)),
        Left::Then(a, b) | Left::Both(a, b) => [a, b].into_iter().for_each(|l| values(l, out)),
        _ => {}
    }
}
