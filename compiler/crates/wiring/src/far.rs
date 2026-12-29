//! A wiring that another program runs, `far desk = ../desk`. `beside` reads it, and here are only its words, as events: `desk.lit(n)` is
//! `desk.tells` with the bytes of that word, and a row that hears `desk.presses` hears `desk.said` with bytes that are so read.
use crate::check::to_roles;
use crate::files::Beyond;
use crate::inside::OF_FAR;
use crate::tree::*;
use core_lang::tree::{self as core, Con, Core, Fun, Id, Kind, Pattern, Sort, SortDef, E};
use std::collections::BTreeSet;
use text::source::{Message, Span};

/// These wirings, with their three words here.
pub fn all(w: &Wiring, far: Vec<Beyond>) -> Vec<Far> {
    let one = |f: Beyond| {
        let word = |k: usize| w.events.iter().position(|e| e.name == format!("{}.{}", f.name, OF_FAR[k]));
        Some(Far { tells: word(0)?, said: word(1)?, unread: word(2)?, name: f.name, span: f.span, keys: f.keys, text: f.text, folder: f.folder, says: f.says, hears: f.hears, crosses: (vec![], vec![]), words: None })
    };
    far.into_iter().filter_map(one).collect()
}

/// What another program runs: its machines, its tables, its words.
fn is_of(f: &Far, name: &str) -> bool {
    name.strip_prefix(&*f.name).is_some_and(|rest| rest.starts_with('.'))
}
fn of<'w>(w: &'w Wiring, name: &str) -> Option<&'w Far> {
    w.far.iter().find(|f| is_of(f, name))
}
/// Of its text, or of the lines that nobody wrote. Two places are told apart by where they begin.
fn written_there(w: &Wiring, s: Span) -> bool {
    w.far.iter().any(|f| f.text.contains(&s.start) || f.span.start == s.start)
}
fn rows_here(w: &Wiring) -> impl Iterator<Item = &Row> {
    w.rows.iter().filter(|r| !written_there(w, r.span))
}
pub fn told(d: &Does) -> Option<(Id, &Vec<E>)> {
    if let Does::Name(e, v, _) | Does::Later(e, v, _) = d { Some((*e, v)) } else { None }
}

// What is refused.

pub fn refused(w: &Wiring) -> Vec<Message> {
    let mut out = vec![];
    for r in rows_here(w) {
        out.extend(if let On::Event(e) = r.on { heard(w, e, r.span) } else { None });
        out.extend(r.targets.iter().filter_map(|t| may_be_told(w, told(&t.does)?.0, t.span)));
    }
    out.extend(w.asks.iter().filter_map(|a| may_be_told(w, a.fails.as_ref()?.event, a.word.span)));
    w.far.iter().for_each(|f| out.extend([bytes(w, f), without_form(w, f)].concat()));
    out
}

fn heard(w: &Wiring, e: Id, span: Span) -> Option<Message> {
    let name = &w.events[e].name;
    let f = of(w, name)?;
    if e == f.tells || e == f.unread {
        return None;
    }
    if e == f.said {
        return Some(Message::refused(span, format!("`{name}` is told, and what it brings is heard as the word that it is"), format!("a row for each word of `{}`; `{}.unread(..)` for what is none", f.name, f.name)));
    }
    (!f.says.contains(name)).then(|| Message::refused(span, format!("`{}` never says `{name}`", f.name), "a word that one of its rows says"))
}
fn may_be_told(w: &Wiring, e: Id, span: Span) -> Option<Message> {
    let name = &w.events[e].name;
    let f = of(w, name)?;
    if e == f.said || w.comes_to_rest.contains_key(&e) {
        return None;
    }
    if e == f.tells || e == f.unread {
        return Some(Message::refused(span, format!("`{name}` is only heard: a word told to `{}`, or bytes that are none, bring it", f.name), format!("a word of `{}`", f.name)));
    }
    (!f.hears.contains(name)).then(|| Message::refused(span, format!("`{}` never hears `{name}`", f.name), "an event that one of its rows hears"))
}

/// The sort of the bytes, which the lines here say.
pub fn bytes(w: &Wiring, f: &Far) -> Vec<Message> {
    let is_bytes = |t: &Type| matches!(t.how, How::Plain) && matches!(&*t.name.to_string(), "Vec<u8>" | "std::sync::Arc<Vec<u8>>");
    let sort = w.events[f.tells].sorts.last();
    let is = matches!(sort, Some(Sort::Name(i)) if w.types.get(i).is_some_and(is_bytes));
    let write = "`rust Raw = Vec<u8>`, or `rust Raw = std::sync::Arc<Vec<u8>>`, beside this line";
    if is { vec![] } else { vec![Message::refused(f.span, format!("the bytes of a word of `{}` are a `Raw`, and here that is something else", f.name), write)] }
}

/// The words whose values have no form.
fn without_form(w: &Wiring, f: &Far) -> Vec<Message> {
    let (to, from) = crossing(w, f);
    let one = |e: &Id| {
        let word = &w.events[*e];
        let what = word.sorts[f.keys..].iter().find_map(|s| no_form(w, s, &mut BTreeSet::new()))?;
        Some(Message::refused(word.span, format!("`{}` goes from one program to another, and {what}", word.name), "a list of its rows, in place of a map; the bytes, or a name, in place of what is opaque"))
    };
    to.iter().chain(&from).filter_map(one).collect()
}

/// Why a value of this sort is not written.
pub fn no_form(w: &Wiring, s: &Sort, met: &mut BTreeSet<Id>) -> Option<&'static str> {
    match s {
        Sort::Map(..) => Some("there is a map in it"),
        Sort::List(e) | Sort::Set(e, _) => no_form(w, e, met),
        s if w.is_opaque(s) => Some("there is something opaque in it"),
        Sort::Name(i) if met.insert(*i) => {
            let fields = w.core.sorts[*i].cons.iter().flatten().flat_map(|c| &c.fields).map(|f| &f.1);
            let typed = w.types.get(i).into_iter().flat_map(|t| t.sorts.values());
            fields.chain(typed).find_map(|s| no_form(w, s, met))
        }
        _ => None,
    }
}

/// The words that the rows here say to it, and those that they hear from it, both in the order of its lines.
pub fn crossing(w: &Wiring, f: &Far) -> (Vec<Id>, Vec<Id>) {
    let word = |e: &Id| is_of(f, &w.events[*e].name) && ![f.tells, f.said, f.unread].contains(e);
    let fails = w.asks.iter().filter_map(|a| Some(a.fails.as_ref()?.event));
    let to: BTreeSet<Id> = rows_here(w).flat_map(|r| &r.targets).filter_map(|t| told(&t.does).map(|x| x.0)).chain(fails).filter(word).collect();
    let from: BTreeSet<Id> = rows_here(w).filter_map(|r| if let On::Event(e) = r.on { Some(e) } else { None }).filter(word).collect();
    (to.into_iter().collect(), from.into_iter().collect())
}

// What is left for the program.

/// Only what this program runs, and the words.
pub fn apart(w: &mut Wiring) {
    if !w.far.is_empty() {
        without_the_far(w);
    }
    if !w.through.is_empty() {
        crate::through::apart(w);
    }
    if w.between().next().is_some() {
        share(w);
    }
}
fn without_the_far(w: &mut Wiring) {
    let crossing: Vec<_> = w.far.iter().map(|f| crossing(w, f)).collect();
    let mut far = std::mem::take(&mut w.far);
    for (f, (to, from)) in far.iter_mut().zip(crossing) {
        f.words = Some(words(w, f, to, from, false));
    }
    w.far = far;
    let rows: Vec<Row> = std::mem::take(&mut w.rows).into_iter().filter(|r| !written_there(w, r.span)).collect();
    w.rows = rows.into_iter().map(|r| row(w, r)).collect();
    for k in 0..w.asks.len() {
        if let Some(Fails { given, event, with }) = w.asks[k].fails.take() {
            let (event, with) = said_to(w, event, with);
            w.asks[k].fails = Some(Fails { given, event, with });
        }
    }
    without_the_words(w);
}

/// Two sorts, with a constructor for each word: those for it, and those of it with the bytes that are none; and the two functions between
/// these and the bytes.
/// `other`: it is the other program that has this one `far`.
pub fn words(w: &mut Wiring, f: &Far, to: Vec<Id>, from: Vec<Id>, other: bool) -> Words {
    let (name, span, bytes) = (f.name.clone(), f.span, w.events[f.tells].sorts[f.keys].clone());
    let con = |e: &Id| Con { name: w.events[*e].name[name.len() + 1..].into(), fields: w.events[*e].sorts[f.keys..].iter().map(|s| (None, s.clone())).collect() };
    let (mut hears, mut says): (Vec<Con>, Vec<Con>) = (to.iter().map(con).collect(), from.iter().map(con).collect());
    let number = if other { number(w, &[&says, &hears]) } else { number(w, &[&hears, &says]) };
    // `a.b` and `a_b` would be one name of Rust.
    [&mut hears, &mut says].into_iter().for_each(told_apart);
    let said = [says, vec![Con { name: OF_FAR[2].into(), fields: vec![(None, bytes.clone())] }]].concat();
    let mut sort = |n: &str, cons| {
        w.core.sorts.push(SortDef { name: format!("{name}.{n}"), span, cons: Some(cons) });
        w.core.sorts.len() - 1
    };
    let (told, said) = (if to.is_empty() { None } else { Some(sort("Told", hears)) }, sort("Said", said));
    let mut fun = |n: &str, from: Sort, to: Sort| {
        w.core.funs.push(Fun { name: format!("{name}.{n}"), span, params: vec![from], result: to, cases: None, told: vec![] });
        w.core.funs.len() - 1
    };
    let writes = told.map(|t| fun("tells", Sort::Name(t), bytes.clone()));
    let reads = fun("hears", bytes, Sort::Name(said));
    w.events[f.said].sorts[f.keys] = Sort::Name(said);
    Words { to, from, told, said, writes, reads, number }
}

fn told_apart(words: &mut Vec<Con>) {
    let mut met = BTreeSet::from([OF_FAR[2].to_string()]);
    for c in words {
        c.name = c.name.replace('.', "_");
        while !met.insert(c.name.clone()) {
            c.name.push('_');
        }
    }
}

/// A row here, with the words of a far one by `tells` and `said`.
fn row(w: &Wiring, r: Row) -> Row {
    let (on, with) = match r.on {
        On::Event(e) => heard_from(w, e, r.with),
        on => (on, r.with),
    };
    let target = |t: Target| {
        let does = match t.does {
            Does::Name(e, v, by) => {
                let (to, v) = said_to(w, e, v);
                Does::Name(to, v, nearer(w, by, e, to))
            }
            Does::Later(e, v, by) => {
                let (to, v) = said_to(w, e, v);
                Does::Later(to, v, nearer(w, by, e, to))
            }
            does => does,
        };
        Target { does, ..t }
    };
    Row { on, with, targets: r.targets.into_iter().map(target).collect(), ..r }
}
fn heard_from(w: &Wiring, e: Id, mut with: Vec<Pattern>) -> (On, Vec<Pattern>) {
    for f in &w.far {
        let Some(words) = &f.words else { continue };
        if let Some(k) = words.from.iter().chain([&f.unread]).position(|x| *x == e) {
            let values = with.split_off(f.keys);
            with.push(Pattern::Con(words.said, k, values));
            return (On::Event(f.said), with);
        }
    }
    (On::Event(e), with)
}
/// What is told in the place of a word for a far one: its bytes; and in the place of bytes that came, what they are.
fn said_to(w: &Wiring, e: Id, mut v: Vec<E>) -> (Id, Vec<E>) {
    for f in &w.far {
        let Some(words) = &f.words else { continue };
        if e == f.said {
            let bytes = v.split_off(f.keys);
            v.push(core::expr(bytes[0].span, Sort::Name(words.said), Kind::Call(words.reads, bytes)));
            return (e, v);
        }
        if let (Some(k), Some(told), Some(writes)) = (words.to.iter().position(|x| *x == e), words.told, words.writes) {
            let values = v.split_off(f.keys);
            let span = values.first().map_or(f.span, |e| e.span);
            let word = core::expr(span, Sort::Name(told), Kind::Con(told, k, values));
            v.push(core::expr(span, w.core.funs[writes].result.clone(), Kind::Call(writes, vec![word])));
            return (f.tells, v);
        }
    }
    (e, v)
}
/// The same row is around both; that of the second may be further out.
fn nearer(w: &Wiring, by: Teller, e: Id, to: Id) -> Teller {
    let deep = |e: Id| w.events[e].name.matches('.').count();
    if let Teller::Around(n) = by { Teller::Around(n + deep(to) - deep(e)) } else { by }
}

/// The number of all that crosses: the names of the words, those for it first, in the order of its lines; and of each value its sort, as it
/// is made and not as it is called, for the two programs may call it otherwise. FNV-1a, of 64 bits.
pub fn number(w: &Wiring, all: &[&[Con]]) -> u64 {
    let mut n = Number { w, open: vec![], is: 0xcbf2_9ce4_8422_2325 };
    n.text("form 1");
    for words in all {
        n.text(" words");
        n.each_con(words);
    }
    n.is
}
struct Number<'w> {
    w: &'w Wiring,
    /// The sorts that this one is in: one that has itself inside is told by how far out it stands.
    open: Vec<Id>,
    is: u64,
}
impl Number<'_> {
    fn text(&mut self, t: &str) {
        t.bytes().for_each(|b| self.is = (self.is ^ b as u64).wrapping_mul(0x0100_0000_01b3));
    }
    fn each_con(&mut self, cons: &[Con]) {
        for c in cons {
            self.text(&format!(" | {}(", c.name));
            for (_, s) in &c.fields {
                self.sort(s);
                self.text(", ");
            }
            self.text(")");
        }
    }
    fn sort(&mut self, s: &Sort) {
        match s {
            Sort::Any | Sort::Map(..) => self.text("none"),
            Sort::Bool => self.text("bool"),
            Sort::Num(n) => self.text(match (n.low, n.wide) {
                (core::Low::Int, _) => "int",
                (core::Low::Nat, false) => "u64",
                (core::Low::Nat, true) => "u128",
                (core::Low::Pos, false) => "above 0, u64",
                (core::Low::Pos, true) => "above 0, u128",
            }),
            Sort::List(e) | Sort::Set(e, _) => {
                self.text(if matches!(s, Sort::List(_)) { "list(" } else { "set by bytes(" });
                self.sort(e);
                self.text(")");
            }
            Sort::Name(i) => {
                if let Some(k) = self.open.iter().rev().position(|o| o == i) {
                    return self.text(&format!("again {k}"));
                }
                self.open.push(*i);
                let w = self.w;
                match (&w.core.sorts[*i].cons, w.types.get(i)) {
                    (Some(cons), _) => {
                        self.text("one of");
                        self.each_con(cons);
                        self.text(" .");
                    }
                    (None, Some(t)) => {
                        let mut met = vec![];
                        let sorts = std::cell::RefCell::new(&mut met);
                        let text = t.text(&|s| {
                            sorts.borrow_mut().push(s.clone());
                            "_".into()
                        });
                        self.text(&text);
                        met.iter().for_each(|s| self.sort(s));
                    }
                    (None, None) => self.text(&w.core.sorts[*i].name),
                }
                self.open.pop();
            }
        }
    }
}

/// The words themselves go, for their bytes are told in their place; and what stays gets its number anew.
fn without_the_words(w: &mut Wiring) {
    let three: BTreeSet<Id> = w.far.iter().flat_map(|f| [f.tells, f.said]).collect();
    let mut next = 0;
    let events: Vec<Option<Id>> = (0..w.events.len()).map(|e| (three.contains(&e) || of(w, &w.events[e].name).is_none()).then(|| (next, next += 1).0)).collect();
    let mut stays = events.iter();
    w.events.retain(|_| stays.next().is_some_and(|e| e.is_some()));
    let is = |i: &mut Id| *i = events[*i].expect("no row speaks of it any more");
    for a in &mut w.asks {
        is(&mut a.answer);
        a.fails.iter_mut().for_each(|f| is(&mut f.event));
    }
    for r in &mut w.rows {
        if let On::Event(e) = &mut r.on {
            is(e);
        }
        for t in &mut r.targets {
            if let Does::Name(e, ..) | Does::Later(e, ..) = &mut t.does {
                is(e);
            }
        }
    }
    w.promises = std::mem::take(&mut w.promises).into_iter().filter_map(|(e, p)| Some((events[e]?, p))).collect();
    w.comes_to_rest = std::mem::take(&mut w.comes_to_rest).into_iter().filter_map(|(e, p)| Some((events[e]?, p))).collect();
    for f in &mut w.far {
        is(&mut f.tells);
        is(&mut f.said);
    }
    for f in &mut w.through {
        let three = [&mut f.tells, &mut f.said, &mut f.unread];
        three.into_iter().chain(&mut f.crosses.0).chain(&mut f.crosses.1).for_each(&is);
    }
}

/// Each machine has the sorts and the functions of all.
fn share(w: &mut Wiring) {
    let shared = Core { acts: vec![], procs: vec![], init: None, ..w.core.clone() };
    for m in &mut w.machines {
        let own = std::mem::take(&mut m.role.core);
        m.role.core = Core { acts: own.acts, procs: own.procs, init: own.init, ..shared.clone() };
    }
    w.to_roles = to_roles(w);
}
