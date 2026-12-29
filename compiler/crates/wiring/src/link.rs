//! From roles typed one by one to one CORE: a sort or a map that one is given is the one that another, or the wiring, defines.
//!
//! Each role numbers its things from 0; here every number becomes one of the whole. Two sorts of one name are one if they are
//! written in the same way and what they hold is the same here; where they are not, `alias` in the wiring says which is meant.
use core_lang::tree::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use syntax::model::tree::{Constructor, PartKind, SortKind};
use text::source::{Message, Span};
use types::names::{made_and_taken_apart, Decl, Names, What};
use types::world::Alone;

/// A role as it was typed alone, and where its text begins in the text of all.
pub struct Role {
    /// `log.` for one of a wiring that is inside this one; else nothing.
    pub part: String,
    /// With what it is in.
    pub folder: String,
    pub alone: Alone,
    pub base: usize,
}

pub struct Linker<'r> {
    pub names: Names,
    /// The first is what the outside gives, where that is written.
    roles: &'r [Role],
    /// `folder.Sort` and the sort of the whole that it is.
    alias: BTreeMap<String, String>,
    /// `log.x`, for a wiring inside, and what it is called in the whole.
    called: BTreeMap<String, String>,
    /// The sorts and maps that the wiring declares and the outside defines.
    pub outside: BTreeSet<Id>,
    /// How the wiring itself makes a sort: `sort N = struct ..`.
    made: BTreeMap<Id, &'r [Constructor]>,
    /// Which role defines each sort of the whole.
    defined: HashMap<Id, (usize, Id)>,
    /// The sorts that roles make, by their name and how they are written.
    alike: HashMap<(String, String), Vec<(usize, Id)>>,
    /// Written as another of that name, and what they hold is not the same.
    apart: BTreeSet<(usize, Id, String)>,
    /// By which name each sort of a role was found.
    by: HashMap<(usize, Id), String>,
    sorts: HashMap<(usize, Id), Id>,
    /// Those that a role is only given, and for which the wiring has another sort: `sort N = S`, `alias folder.N = Nat`.
    stands: HashMap<(usize, Id), String>,
    funs: HashMap<(usize, Id), Decl>,
    vars: HashMap<(usize, Id), Id>,
    /// By folder, place and name: two machines of one role have the same maps.
    placed: HashMap<(String, usize, String), Id>,
    /// Sorts that two roles have, and not the same.
    twice: BTreeSet<String>,
    /// Functions that two roles of one wiring have for different things: `log.`, and the name.
    pub unclear: BTreeSet<(String, String)>,
    said: BTreeSet<String>,
}

impl<'r> Linker<'r> {
    /// `names` has the sorts of the wiring by their names, with nothing in them; `outside` are those that it only names.
    pub fn new(names: Names, roles: &'r [Role], alias: BTreeMap<String, String>, called: BTreeMap<String, String>, outside: BTreeSet<Id>, made: BTreeMap<Id, &'r [Constructor]>) -> Linker<'r> {
        let mut l = Linker {
            names, roles, alias, called, outside, made, defined: HashMap::new(), sorts: HashMap::new(), stands: HashMap::new(), funs: HashMap::new(), vars: HashMap::new(), placed: HashMap::new(),
            alike: HashMap::new(), apart: BTreeSet::new(), by: HashMap::new(), twice: BTreeSet::new(), unclear: BTreeSet::new(), said: BTreeSet::new(),
        };
        for (r, role) in roles.iter().enumerate().skip(1) {
            for (i, s) in role.alone.machine.core.sorts.iter().enumerate().filter(|(_, s)| s.cons.is_some()) {
                l.alike.entry((s.name.clone(), l.written((r, i)))).or_default().push((r, i));
            }
        }
        let of_lines = l.names.clone();
        l.number_sorts(&of_lines);
        l.place_sorts();
        l.define_sorts();
        l
    }

    // Sorts.

    /// Whether two are the same hangs on what those are that they hold: from all the same, until no two are found that are not.
    fn number_sorts(&mut self, of_lines: &Names) {
        let before = self.names.clone();
        loop {
            self.number_each_sort();
            self.name_sorts(of_lines);
            let (new, already) = (self.not_the_same(), self.apart.len());
            self.apart.extend(new);
            if self.apart.len() == already {
                return;
            }
            self.names = before.clone();
            (self.defined, self.sorts, self.twice, self.by) = Default::default();
        }
    }
    fn not_the_same(&mut self) -> Vec<(usize, Id, String)> {
        let all: Vec<_> = self.sorts.iter().filter_map(|(at, to)| self.defined.get(to).map(|d| (*at, *d))).collect();
        let unlike = |l: &mut Self, at, d| {
            let (is, made) = (l.holds(at), l.made.get(&l.sorts[&at]).copied());
            is != l.holds(d) || made.and_then(|v| l.names.quietly(|n| n.made_of(v))).is_some_and(|made| made != is)
        };
        let new: Vec<_> = all.into_iter().filter(|(at, d)| self.roles[at.0].alone.machine.core.sorts[at.1].cons.is_some() && unlike(self, *at, *d)).collect();
        // One that is another by an `alias` goes where that goes.
        let follows = |by: &String| self.makes(by).is_some_and(|to| new.iter().any(|(at, _)| *at == to));
        new.iter().filter_map(|(at, _)| Some((at.0, at.1, self.by.get(at).filter(|by| self.makes(by) == Some(*at) || !follows(by))?.clone()))).collect()
    }
    fn holds(&mut self, (r, i): (usize, Id)) -> Vec<Con> {
        let role = &self.roles[r].alone;
        role.machine.core.sorts[i].cons.iter().flatten().map(|c| self.con(r, c)).collect()
    }

    fn number_each_sort(&mut self) {
        // First those that a role makes, then those that an `alias` says are one of them; one that is only given is the one of its wiring.
        let turn = |l: &Self, r: usize, s: &SortDef| {
            let other = l.alias.get(&format!("{}.{}", l.roles[r].folder, s.name));
            if s.cons.is_none() { 2 } else { other.is_some_and(|n| l.makes(n).is_some()) as usize }
        };
        for now in 0..3 {
            for (r, role) in self.roles.iter().enumerate() {
                for (i, s) in role.alone.machine.core.sorts.iter().enumerate() {
                    if turn(self, r, s) == now {
                        let to = self.sort_of_all(r, i, s);
                        self.sorts.insert((r, i), to);
                    }
                }
            }
        }
    }
    /// `folder.Sort`, where that role makes it; `Sort`, `log.Sort`, where a role of that wiring does and none of its lines.
    fn makes(&self, name: &str) -> Option<(usize, Id)> {
        let (at, sort) = name.rfind('.').map_or(("", name), |p| (&name[..=p], &name[p + 1..]));
        let made = |here: &dyn Fn(&Role) -> bool| {
            let roles = self.roles.iter().enumerate().skip(1).filter(|(_, o)| here(o));
            roles.flat_map(|(r, o)| o.alone.machine.core.sorts.iter().enumerate().map(move |(i, s)| (r, i, s))).find(|(_, _, s)| s.name == sort && s.cons.is_some()).map(|(r, i, _)| (r, i))
        };
        let declared = self.names.places.names.contains_key(name);
        made(&|o| at.strip_suffix('.') == Some(&*o.folder)).or_else(|| if declared { None } else { made(&|o| o.part == at) })
    }

    fn sort_of_all(&mut self, r: usize, i: Id, s: &SortDef) -> Id {
        let own = format!("{}.{}", self.roles[r].folder, s.name);
        let name = self.alias.get(&own).unwrap_or(&s.name).clone();
        if s.cons.is_none() && self.names.stands_for(&name).is_some() {
            self.names.core.sorts.push(SortDef { name: s.name.clone(), span: self.moved(r, s.span), cons: None });
            self.stands.insert((r, i), name);
            return self.names.core.sorts.len() - 1;
        }
        let stands = self.names.stands_for(&name);
        let to = if let Some(Sort::Name(to)) = stands { Some(to) } else { self.makes(&name).and_then(|at| self.sorts.get(&at).copied()).or_else(|| self.names.called(&name)) };
        // It looks inside, and a line has this name for a number or the like, or for a sort of a role not met yet: another sort.
        let taken = to.is_none() && self.names.declares(&name);
        let name = if taken { own.clone() } else { name };
        if s.cons.is_none() {
            // What a line declares goes before it.
            let said = self.names.places.names.get(&name).is_some_and(|v| v.contains(&self.roles[r].part));
            let beside = if said || self.alias.contains_key(&own) { None } else { self.made_beside(r, &s.name) };
            return beside.or(to).unwrap_or_else(|| self.new_sort(r, i, s, &name));
        }
        // Where another wiring has another sort of this name, the roles of this one still have one together.
        let part = &self.roles[r].part;
        let there = part.clone() + &s.name;
        let home = if part.is_empty() || self.alias.contains_key(&own) { None } else { Some(self.called.get(&there).cloned().unwrap_or(there)) };
        let home = home.map(|n| (n.clone(), self.names.called(&n))).filter(|(n, to)| to.is_some() || !self.names.declares(n));
        let first = if taken && home.is_some() { None } else { Some((name.clone(), to)) };
        // Where nothing has the name alone, what the lines of its wiring had by it goes first: it may be called otherwise out here.
        let both = if to.is_none() && home.as_ref().is_some_and(|h| h.1.is_some()) { [home, first] } else { [first, home] };
        for (name, to) in both.into_iter().flatten() {
            let Some(to) = to else { return self.met(r, i, s).unwrap_or_else(|| self.new_sort(r, i, s, &name)) };
            if self.apart.contains(&(r, i, name.clone())) || !self.may_be(to, s) {
                continue;
            }
            self.by.insert((r, i), name);
            match self.defined.get(&to).copied() {
                // What the wiring only names, only the outside may define.
                None if self.names.core.sorts[to].cons.is_none() && (r == 0 || !self.outside.contains(&to)) => {
                    self.defined.insert(to, (r, i));
                    return to;
                }
                // Two that an `alias` makes one may name what they hold otherwise: `not_the_same` looks at what it is.
                Some(d) if self.written(d) == self.written((r, i)) || self.alias.contains_key(&own) && self.shaped(d) == self.shaped((r, i)) => return to,
                _ => {}
            }
        }
        if let Some(to) = self.names.called(&own).or_else(|| self.met(r, i, s)) {
            return to;
        }
        if !self.alias.contains_key(&own) {
            self.twice.insert(name);
        }
        self.new_sort(r, i, s, &own)
    }
    /// The sort of this name that another role makes in the same way, one of the same wiring before all others: it is this one, by whatever
    /// name it goes here. Which names are free hangs on what is around.
    fn met(&mut self, r: usize, i: Id, s: &SortDef) -> Option<Id> {
        let own = |(q, _): (usize, Id)| format!("{}.{}", self.roles[q].folder, s.name);
        if r == 0 || self.alias.contains_key(&own((r, i))) {
            return None;
        }
        let there = self.alike.get(&(s.name.clone(), self.written((r, i)))).into_iter().flatten().filter(|at| at.0 != r && !self.alias.contains_key(&own(**at)));
        let one = |at: &(usize, Id)| self.sorts.get(at).and_then(|to| Some((self.roles[at.0].part != self.roles[r].part, *at, *to, own(*self.defined.get(to)?))));
        let (_, _, to, by) = there.filter_map(one).filter(|(.., by)| !self.apart.contains(&(r, i, by.clone()))).min()?;
        self.by.insert((r, i), by);
        Some(to)
    }
    /// The sorts that roles make and that an `alias` says are another, which they are not.
    pub fn not_as_said(&mut self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for (r, role) in self.roles.iter().enumerate() {
            for (i, s) in role.alone.machine.core.sorts.iter().enumerate().filter(|(_, s)| s.cons.is_some()) {
                let own = format!("{}.{}", role.folder, s.name);
                let Some(other) = self.alias.get(&own).cloned() else { continue };
                let is = self.names.stands_for(&other).or_else(|| self.names.called(&other).map(Sort::Name));
                if is.is_some_and(|is| is != Sort::Name(self.sorts[&(r, i)])) {
                    out.insert(own);
                }
            }
        }
        out
    }
    /// Whether a line makes this sort with the constructors of the role, if any does.
    fn may_be(&self, to: Id, s: &SortDef) -> bool {
        let like = |v: &&[Constructor]| s.cons.as_ref().is_some_and(|w| v.len() == w.len() && v.iter().zip(w).all(|(a, b)| a.name.text == b.name && a.fields.len() == b.fields.len()));
        self.made.get(&to).is_none_or(like)
    }
    /// The sort of this name that a role of the same wiring makes.
    fn made_beside(&self, r: usize, name: &str) -> Option<Id> {
        let beside = self.roles.iter().enumerate().filter(|(q, o)| *q > 0 && o.part == self.roles[r].part);
        beside.flat_map(|(q, o)| o.alone.machine.core.sorts.iter().enumerate().map(move |(i, s)| (q, i, s)))
            .find(|(_, _, s)| s.name == name && s.cons.is_some()).and_then(|(q, i, _)| self.sorts.get(&(q, i)).copied())
    }

    fn new_sort(&mut self, r: usize, i: Id, s: &SortDef, name: &str) -> Id {
        self.names.core.sorts.push(SortDef { name: name.into(), span: self.moved(r, s.span), cons: None });
        let to = self.names.core.sorts.len() - 1;
        self.names.known_as(name, to);
        if s.cons.is_some() {
            self.defined.insert(to, (r, i));
        }
        to
    }

    /// For the lines: `folder.Kept` is that of this role; and those of a wiring inside have `log.Kept` for the `Kept` of its roles,
    /// whatever this is in another wiring.
    fn name_sorts(&mut self, of_lines: &Names) {
        let mut twice = self.twice.clone();
        for (r, role) in self.roles.iter().enumerate().skip(1) {
            for (i, s) in role.alone.machine.core.sorts.iter().enumerate().filter(|(_, s)| s.cons.is_some()) {
                let (name, to) = (format!("{}{}", role.part, s.name), self.sorts[&(r, i)]);
                self.names.known_as(&format!("{}.{}", role.folder, s.name), to);
                if role.part.is_empty() || of_lines.declares(&name) {
                    continue;
                }
                if self.names.called(&name).is_some_and(|o| o != to) {
                    twice.insert(name);
                } else {
                    self.names.known_as(&name, to);
                }
            }
        }
        // What a line declares goes before what a role has.
        twice.iter().filter(|n| !of_lines.declares(n)).for_each(|n| self.names.known_twice(n));
    }

    fn shaped(&self, (r, i): (usize, Id)) -> Vec<(&str, usize)> {
        self.roles[r].alone.machine.core.sorts[i].cons.iter().flatten().map(|c| (&*c.name, c.fields.len())).collect()
    }
    /// The constructors as text, to compare two sorts of one name.
    fn written(&self, (r, i): (usize, Id)) -> String {
        let core = &self.roles[r].alone.machine.core;
        let field = |(n, s): &(Option<String>, Sort)| format!("{}: {}", n.as_deref().unwrap_or("_"), core.sort(s));
        core.sorts[i].cons.iter().flatten().map(|c| format!("{}({})", c.name, c.fields.iter().map(field).collect::<Vec<_>>().join(", "))).collect::<Vec<_>>().join(" | ")
    }

    /// Whose each sort is, and with it its constructors.
    fn place_sorts(&mut self) {
        let mut all: BTreeMap<Id, BTreeSet<String>> = BTreeMap::new();
        for (n, parts) in self.names.places.names.clone() {
            let sort = self.names.called(&n).map(Sort::Name).or_else(|| self.names.stands_for(&n));
            if let Some(Sort::Name(i)) = sort {
                let parts = parts.into_iter().filter(|p| !self.names.places.closed.contains(&(n.clone(), p.clone())));
                all.entry(i).or_default().extend(parts);
            }
        }
        let lists = |m: &BTreeMap<Id, BTreeSet<String>>| m.iter().map(|(i, v)| (*i, v.iter().cloned().collect())).collect();
        self.names.places.lines = lists(&all);
        for ((r, i), to) in &self.sorts {
            if self.roles[*r].alone.machine.core.sorts[*i].cons.is_some() {
                all.entry(*to).or_default().insert(self.roles[*r].part.clone());
            }
        }
        self.names.places.sorts = lists(&all);
    }

    fn define_sorts(&mut self) {
        let mut all: Vec<(Id, (usize, Id))> = self.defined.iter().map(|(a, b)| (*a, *b)).collect();
        all.sort();
        for (to, (r, i)) in all {
            let role = &self.roles[r].alone;
            let cons = self.holds((r, i));
            self.names.core.sorts[to].cons = Some(cons.clone());
            let Some(v) = constructors(role, &role.machine.core.sorts[i].name) else { continue };
            for (n, d) in made_and_taken_apart(to, &cons, v) {
                if let (true, Ok(d)) = (r > 0, d) {
                    let of = self.names.places.sorts.get(&to).cloned().unwrap_or_default();
                    self.offer(&n.text, Decl { of, ..d });
                }
            }
        }
    }
    fn con(&mut self, r: usize, c: &Con) -> Con {
        Con { name: c.name.clone(), fields: c.fields.iter().map(|(n, s)| (n.clone(), self.sort(r, s))).collect() }
    }

    /// For the terms of the wiring, by its name, unless another role has another thing of this name.
    fn offer(&mut self, name: &str, d: Decl) {
        let of = d.of.clone();
        if !self.names.also(name, d) {
            let own = |p: &String| self.names.funs[name].iter().any(|o| o.own.contains(p));
            let unclear: Vec<_> = of.into_iter().filter(|p| !own(p)).map(|p| (p, name.to_string())).collect();
            self.unclear.extend(unclear);
        }
    }

    pub fn sort(&mut self, r: usize, s: &Sort) -> Sort {
        match s {
            Sort::Name(i) => {
                let other = self.stands.get(&(r, *i)).cloned().and_then(|n| self.names.stands_for(&n));
                other.unwrap_or_else(|| Sort::Name(self.sorts[&(r, *i)]))
            }
            Sort::List(e) => Sort::List(Box::new(self.sort(r, e))),
            Sort::Set(e, f) => Sort::Set(Box::new(self.sort(r, e)), *f),
            Sort::Map(a, b) => Sort::Map(self.each_sort(r, a), Box::new(self.sort(r, b))),
            s => s.clone(),
        }
    }
    fn each_sort(&mut self, r: usize, v: &[Sort]) -> Vec<Sort> {
        v.iter().map(|s| self.sort(r, s)).collect()
    }

    // Maps.

    /// The maps that the roles define, for the terms of the wiring too.
    pub fn offer_maps(&mut self) {
        for r in 1..self.roles.len() {
            for (i, f) in self.roles[r].alone.machine.core.funs.iter().enumerate().filter(|(_, f)| f.cases.is_some()) {
                let d = self.fun(r, i);
                let again = self.names.funs.get(&f.name).is_some_and(|v| v.iter().any(|o| matches!((&o.what, &d.what), (What::Map(a), What::Map(b)) if a == b)));
                if !again {
                    self.offer(&f.name, Decl { of: vec![self.roles[r].part.clone()], ..d });
                }
            }
        }
    }

    /// What the outside says of a map that the wiring only names.
    pub fn defined_outside(&mut self, map: Id) {
        let (name, params, result) = {
            let f = &self.names.core.funs[map];
            (f.name.clone(), f.params.clone(), f.result.clone())
        };
        let Some(role) = self.roles.first() else { return };
        for (i, f) in role.alone.machine.core.funs.iter().enumerate().filter(|(_, f)| f.name == name) {
            if self.each_sort(0, &f.params) == params && self.sort(0, &f.result) == result {
                self.funs.insert((0, i), Decl { own: vec![], of: vec![], what: What::Map(map), params, result });
                self.names.core.funs[map].cases = self.cases(0, f);
                return;
            }
            let span = self.moved(0, f.span);
            self.names.messages.push(Message::fault(span, format!("`{name}` has other sorts in the wiring: this would not be used"), "the same; `sort N = struct n(..)` for a sort that the wiring only names, not `sort N = Nat`"));
        }
    }

    fn fun(&mut self, r: usize, i: Id) -> Decl {
        if let Some(d) = self.funs.get(&(r, i)) {
            return d.clone();
        }
        let role = &self.roles[r];
        let f = &role.alone.machine.core.funs[i];
        let (params, result) = (self.each_sort(r, &f.params), self.sort(r, &f.result));
        if let (None, Some(d)) = (&f.cases, self.given(r, &f.name, &params, &result)) {
            self.funs.insert((r, i), d.clone());
            return d;
        }
        let place = (role.folder.clone(), f.span.start, f.name.clone());
        let before = self.placed.get(&place).copied();
        let to = before.unwrap_or(self.names.core.funs.len());
        let d = Decl { own: vec![], of: vec![], what: What::Map(to), params: params.clone(), result: result.clone() };
        self.funs.insert((r, i), d.clone());
        if before.is_none() {
            self.placed.insert(place, to);
            self.names.core.funs.push(Fun { name: f.name.clone(), span: self.moved(r, f.span), params, result, cases: None, told: vec![] });
            let cases = self.cases(r, f);
            if cases.is_none() {
                self.nobody("map", &f.name, self.moved(r, f.span), format!("`prim {}(..): ..` in the wiring, with the same sorts", f.name));
            }
            self.names.core.funs[to].cases = cases;
        }
        d
    }

    /// What the wiring has under this name and with these sorts, for a role that is only given it.
    fn given(&self, r: usize, name: &str, params: &[Sort], result: &Sort) -> Option<Decl> {
        let part = &self.roles[r].part;
        let called = self.called.get(&(part.clone() + name)).map_or(name, |n| n);
        let fits = |d: &&Decl| d.params == params && d.result == *result;
        // A constructor or a field of a sort of its wiring keeps its name.
        let made = || self.names.funs.get(name)?.iter().filter(fits).find(|d| d.of.contains(part));
        self.names.funs.get(called).and_then(|v| v.iter().find(fits)).or_else(made).cloned()
    }

    fn cases(&mut self, r: usize, f: &Fun) -> Option<Vec<Case>> {
        let one = |l: &mut Self, c: &Case| Case { span: l.moved(r, c.span), with: l.patterns(r, &c.with), when: c.when.as_ref().map(|e| l.expr(r, e)), result: l.expr(r, &c.result) };
        f.cases.as_ref().map(|v| v.iter().map(|c| one(self, c)).collect())
    }

    /// A sort that a role is given and that nobody defines, nor the wiring names.
    pub fn sorts_that_nobody_defines(&mut self) {
        for (r, role) in self.roles.iter().enumerate().skip(1) {
            let core = &role.alone.machine.core;
            let used: BTreeSet<Id> = core.acts.iter().flat_map(|a| &a.sorts).chain(core.procs.iter().flat_map(|p| &p.params).map(|i| &core.vars[*i].1)).flat_map(names_in).collect();
            for i in used {
                let to = self.sorts[&(r, i)];
                if self.names.core.sorts[to].cons.is_none() && !self.stands.contains_key(&(r, i)) && !self.outside.contains(&to) {
                    let name = core.sorts[i].name.clone();
                    self.nobody("sort", &name, self.moved(r, core.sorts[i].span), format!("`rust {name} = ..`, or `sort {name} = ..`, in the wiring"));
                }
            }
        }
    }

    fn nobody(&mut self, kind: &str, name: &str, span: Span, write: String) {
        if self.said.insert(format!("{kind} {name}")) {
            self.names.messages.push(Message::fault(span, format!("nobody says what the {kind} `{name}` is, which this role is given"), write));
        }
    }

    // The machine: its actions and processes keep their numbers. `opens`: how its faces open it is asked for.

    pub fn machine(&mut self, r: usize, opens: bool) -> Machine {
        let m = &self.roles[r].alone.machine;
        let opened = m.start.as_ref().filter(|_| opens);
        let acts = m.core.acts.iter().map(|a| Act { name: a.name.clone(), span: self.moved(r, a.span), sorts: self.each_sort(r, &a.sorts) }).collect();
        let mut procs: Vec<ProcDef> = m.core.procs.iter().map(|p| self.definition(r, p)).collect();
        // Two names of one process have one body here too.
        for (k, p) in m.core.procs.iter().enumerate() {
            if let Some(j) = m.core.procs[..k].iter().position(|q| Rc::ptr_eq(&p.body, &q.body)) {
                procs[k].body = procs[j].body.clone();
            }
        }
        // What the model begins with may be another of its processes.
        let init = opened.and(m.core.init.as_ref()).map(|p| self.proc(r, p));
        let start = opened.map(|v| self.each(r, v));
        Machine { core: Core { acts, procs, init, ..Core::default() }, process: m.process, start }
    }

    fn definition(&mut self, r: usize, p: &ProcDef) -> ProcDef {
        let params = self.each_var(r, &p.params);
        let told = p.told.iter().filter_map(|t| self.told(r, t)).collect();
        ProcDef { name: p.name.clone(), span: self.moved(r, p.span), params, body: self.proc(r, &p.body), says: p.says.clone(), told }
    }
    /// What the author says of the process while it runs. What it says of the maps was looked at in the role alone.
    fn told(&mut self, r: usize, t: &Told) -> Option<Told> {
        let kind = match &t.kind {
            ToldKind::Fact(n, e) => ToldKind::Fact(n.clone(), self.expr(r, e)),
            ToldKind::Ignored(a, v, w) => ToldKind::Ignored(*a, v.as_ref().map(|v| self.patterns(r, v)), w.as_ref().map(|e| self.expr(r, e))),
            ToldKind::Carried(..) | ToldKind::Pure(_) | ToldKind::Order(_) => return None,
        };
        Some(Told { span: self.moved(r, t.span), reason: t.reason.clone(), kind })
    }

    fn proc(&mut self, r: usize, p: &Rc<Proc>) -> Rc<Proc> {
        let kind = match &p.kind {
            ProcKind::Stop => ProcKind::Stop,
            ProcKind::Word(w) => ProcKind::Word(w.iter().map(|(a, v)| (*a, self.each(r, v))).collect()),
            ProcKind::Call(i, v) => ProcKind::Call(*i, self.each(r, v)),
            ProcKind::Then(a, b) => ProcKind::Then(self.proc(r, a), self.proc(r, b)),
            ProcKind::Choice(v) => ProcKind::Choice(v.iter().map(|p| self.proc(r, p)).collect()),
            ProcKind::Sum(v, a) => ProcKind::Sum(self.each_var(r, v), self.proc(r, a)),
            ProcKind::If(c, a, b) => ProcKind::If(self.expr(r, c), self.proc(r, a), self.proc(r, b)),
            ProcKind::Both(a, b) => ProcKind::Both(self.proc(r, a), self.proc(r, b)),
            ProcKind::Under(rule, a) => ProcKind::Under(rule.clone(), self.proc(r, a)),
        };
        proc(self.moved(r, p.span), kind)
    }

    // Terms.

    fn expr(&mut self, r: usize, e: &E) -> E {
        let kind = match &e.kind {
            Kind::Var(i) => Kind::Var(self.var(r, *i)),
            Kind::Bool(b) => Kind::Bool(*b),
            Kind::Num(n) => Kind::Num(*n),
            Kind::List(v) => Kind::List(self.each(r, v)),
            Kind::Set(v) => Kind::Set(self.each(r, v)),
            Kind::Con(s, k, v) => Kind::Con(self.sorts[&(r, *s)], *k, self.each(r, v)),
            Kind::Field(at, a, n) => Kind::Field(at.clone(), self.expr(r, a), n.clone()),
            Kind::Made(at, a, n) => Kind::Made(at.clone(), self.expr(r, a), n.clone()),
            Kind::Call(f, v) => {
                let (d, v) = (self.fun(r, *f), self.each(r, v));
                return d.call(self.moved(r, e.span), v, &self.roles[r].alone.machine.core.funs[*f].name);
            }
            Kind::Op(op, v) => Kind::Op(*op, self.each(r, v)),
            Kind::Cast(a) => Kind::Cast(self.expr(r, a)),
            Kind::If(c, a, b) => Kind::If(self.expr(r, c), self.expr(r, a), self.expr(r, b)),
            Kind::Let(i, a, b) => Kind::Let(self.var(r, *i), self.expr(r, a), self.expr(r, b)),
            Kind::Some(v, b) => Kind::Some(self.each_var(r, v), self.expr(r, b)),
            Kind::Such(i, b) => Kind::Such(self.var(r, *i), self.expr(r, b)),
            Kind::Map(v, b) => Kind::Map(self.each_var(r, v), self.expr(r, b)),
            Kind::At(f, k) => Kind::At(self.expr(r, f), self.each(r, k)),
            Kind::Put(f, k, v) => Kind::Put(self.expr(r, f), self.each(r, k), self.expr(r, v)),
        };
        let sort = self.sort(r, &e.sort);
        expr(self.moved(r, e.span), sort, kind)
    }
    fn each(&mut self, r: usize, v: &[E]) -> Vec<E> {
        v.iter().map(|e| self.expr(r, e)).collect()
    }
    fn patterns(&mut self, r: usize, v: &[Pattern]) -> Vec<Pattern> {
        v.iter().map(|p| self.pattern(r, p)).collect()
    }
    fn pattern(&mut self, r: usize, p: &Pattern) -> Pattern {
        match p {
            Pattern::Var(i) => Pattern::Var(self.var(r, *i)),
            Pattern::Is(e) => Pattern::Is(self.expr(r, e)),
            Pattern::Con(s, k, v) => Pattern::Con(self.sorts[&(r, *s)], *k, self.patterns(r, v)),
            Pattern::First(a, b) => Pattern::First(Box::new(self.pattern(r, a)), Box::new(self.pattern(r, b))),
        }
    }

    fn var(&mut self, r: usize, i: Id) -> Id {
        if let Some(to) = self.vars.get(&(r, i)) {
            return *to;
        }
        let (name, sort) = self.roles[r].alone.machine.core.vars[i].clone();
        let sort = self.sort(r, &sort);
        let to = self.names.var(&name, sort);
        self.vars.insert((r, i), to);
        to
    }
    fn each_var(&mut self, r: usize, v: &[Id]) -> Vec<Id> {
        v.iter().map(|i| self.var(r, *i)).collect()
    }

    fn moved(&self, r: usize, s: Span) -> Span {
        Span { start: s.start + self.roles[r].base, end: s.end + self.roles[r].base }
    }
}

/// How the role writes this sort.
pub fn constructors<'a>(role: &'a Alone, sort: &str) -> Option<&'a Vec<Constructor>> {
    role.file.parts.iter().find_map(|p| match &p.kind {
        PartKind::Sort(n, s) if n.text == sort => if let SortKind::Struct(v) = &s.kind { Some(v) } else { None },
        _ => None,
    })
}

pub fn names_in(s: &Sort) -> Vec<Id> {
    match s {
        Sort::Name(i) => vec![*i],
        Sort::List(e) | Sort::Set(e, _) => names_in(e),
        Sort::Map(a, b) => a.iter().chain([&**b]).flat_map(names_in).collect(),
        _ => vec![],
    }
}
