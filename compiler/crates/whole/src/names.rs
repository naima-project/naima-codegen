//! Names for one model of all: every constructor, map and word of the wiring gets one that nothing else has, neither here nor in the queue.
use core_lang::tree::{Core, Id, Sort, SortDef};
use std::collections::{BTreeMap, BTreeSet};
use wiring::tree::Wiring;

const KEYWORDS: &str = "sort cons map var eqn act proc init struct delta tau sum block allow hide rename comm forall exists lambda whr end if true false in div mod
    Bool Pos Nat Int Real List Set FSet Bag FBag head tail rhead rtail pick min max abs succ pred exp floor ceil round sqrt count dist
    Pos2Nat Pos2Int Pos2Real Nat2Pos Nat2Int Nat2Real Int2Pos Int2Nat Int2Real Real2Pos Real2Nat Real2Int Set2Bag Bag2Set nil val mu nu yaled";

/// The variables of the equations that are written here.
const VARIABLES: &str = "k n o p s v w";

/// Those that are taken.
pub struct Taken(BTreeSet<String>);

impl Taken {
    pub fn new() -> Taken {
        Taken([KEYWORDS, VARIABLES, crate::QUEUE].iter().flat_map(|t| t.split(|c| !is_part(c))).map(String::from).collect())
    }
    /// This name, or with a number after `'''` where it is taken.
    pub fn name(&mut self, n: &str) -> String {
        let n = plain(n);
        let numbered = (2..).map(|k| format!("{n}'''{k}"));
        let new = std::iter::once(n.clone()).chain(numbered).find(|n| !self.0.contains(n)).unwrap_or_default();
        self.0.insert(new.clone());
        new
    }
    /// Those of the wiring, which has them already.
    pub fn of(w: &Wiring) -> Taken {
        let mut t = Taken::new();
        let words = w.events.iter().chain(&w.outputs).chain(w.asks.iter().map(|a| &a.word)).map(|x| &x.name);
        let acts = w.machines.iter().flat_map(|m| m.role.core.acts.iter().map(|a| &a.name).chain([&m.name]));
        let cons = w.core.sorts.iter().flat_map(|s| s.cons.iter().flatten().flat_map(|c| c.fields.iter().filter_map(|f| f.0.as_ref()).chain([&c.name])).chain([&s.name]));
        t.0.extend(words.chain(acts).chain(cons).cloned());
        t.0.extend(w.core.funs.iter().map(|f| f.name.trim_end_matches("(w)").to_string()));
        t
    }
}

fn is_part(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\''
}
/// `log.wrote` is `log'wrote`.
fn plain(n: &str) -> String {
    n.replace(|c| !is_part(c), "'")
}

/// The wiring with names that can stand in one model; what it means is the same, and so the interpreter speaks in these names too.
pub fn rename(w: &mut Wiring) {
    let mut t = Taken::new();
    let mut core = std::mem::take(&mut w.core);
    rename_core(&mut core, &mut t, &|f| w.reads.contains_key(&f) && !w.to_roles.contains(&f));
    w.events.iter_mut().chain(&mut w.outputs).chain(w.asks.iter_mut().map(|a| &mut a.word)).for_each(|x| x.name = t.name(&x.name));
    for m in &mut w.machines {
        m.name = t.name(&m.name);
        m.role.core.sorts.clone_from(&core.sorts);
        m.role.core.funs.clone_from(&core.funs);
        rename_words(&mut m.role.core, &mut t);
    }
    w.core = core;
}

fn rename_core(core: &mut Core, t: &mut Taken, reads: &dyn Fn(Id) -> bool) {
    core.sorts.iter_mut().for_each(|s| s.name = t.name(&s.name));
    core.sorts.iter_mut().for_each(|s| rename_values(s, t));
    core.vars.iter_mut().for_each(|v| v.0 = plain(&v.0));
    for (i, f) in core.funs.iter_mut().enumerate() {
        f.name = t.name(&f.name);
        // One that reads the tables and the machines is given the world first.
        if reads(i) {
            f.name += "(w)";
        }
    }
}

/// The constructors, and the fields: each has a name, by which it is read where a pattern has it. Two of one name and
/// one sort are one field.
fn rename_values(s: &mut SortDef, t: &mut Taken) {
    let mut fields: BTreeMap<Sort, Given> = BTreeMap::new();
    for c in s.cons.iter_mut().flatten() {
        c.name = t.name(&c.name);
        for (k, f) in c.fields.iter_mut().enumerate() {
            f.0 = Some(match &f.0 {
                Some(n) => fields.entry(f.1.clone()).or_default().name(n, t),
                None => t.name(&format!("{}'{}", c.name, k + 1)),
            });
        }
    }
}

/// New names for old ones, where what had the same name has it still.
#[derive(Default)]
struct Given(BTreeMap<String, String>);

impl Given {
    fn name(&mut self, n: &str, t: &mut Taken) -> String {
        self.0.entry(n.into()).or_insert_with(|| t.name(n)).clone()
    }
}

/// The words of a machine: two of one name have other sorts, and keep it.
fn rename_words(core: &mut Core, t: &mut Taken) {
    let mut given = Given::default();
    core.vars.iter_mut().for_each(|v| v.0 = plain(&v.0));
    core.acts.iter_mut().for_each(|a| a.name = given.name(&a.name, t));
    core.procs.iter_mut().flat_map(|p| p.says.iter_mut().flatten()).for_each(|n| *n = given.name(n, t));
}
