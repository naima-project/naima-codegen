//! The names a model declares, and what each of them is.
use core_lang::tree::*;
use text::cursor::Name;
use syntax::model::tree as t;
use text::source::{Message, Span};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

/// What a name is as a function: a constant is a function of nothing.
#[derive(Clone, Debug)]
pub struct Decl {
    /// The wirings whose lines declare it: there it goes before one of a role that fits as well.
    pub own: Vec<String>,
    /// The wirings that declare it, or whose roles have it: `log.`, and nothing for the outermost. None at all in a model.
    pub of: Vec<String>,
    pub what: What,
    pub params: Vec<Sort>,
    pub result: Sort,
}

impl Decl {
    pub fn as_value(&self) -> Sort {
        if self.params.is_empty() { self.result.clone() } else { self.as_map() }
    }
    pub fn as_map(&self) -> Sort {
        Sort::Map(self.params.clone(), Box::new(self.result.clone()))
    }
    /// The function, called `name` by the author, on these arguments.
    pub fn call(&self, span: Span, mut args: Vec<E>, name: &str) -> E {
        let kind = match &self.what {
            What::Map(i) => Kind::Call(*i, args),
            What::Con(s, k) => Kind::Con(*s, *k, args),
            What::Field(at) => Kind::Field(at.clone(), args.remove(0), name.into()),
            What::Made(at) => Kind::Made(at.clone(), args.remove(0), name.into()),
        };
        expr(span, self.result.clone(), kind)
    }
}

#[derive(Clone, Debug)]
pub enum What {
    Map(Id),
    Con(Id, usize),
    Field(Vec<(usize, usize)>),
    Made(Vec<usize>),
}

/// The functions of mCRL2 itself: nobody may declare them again.
pub const OWN: [&str; 31] = [
    "if", "head", "tail", "rhead", "rtail", "pick", "succ", "pred", "max", "min", "abs", "exp", "sqrt", "floor", "ceil", "round", "count", "Pos2Nat",
    "Nat2Pos", "Int2Nat", "Nat2Int", "Int2Pos", "Pos2Int", "Pos2Real", "Nat2Real", "Int2Real", "Real2Pos", "Real2Nat", "Real2Int", "Set2Bag", "Bag2Set",
];

pub fn is_own(n: &str) -> bool {
    OWN.contains(&n)
}

/// Its sorts with a name alone: a line that gives one of these another meaning would not be used.
pub fn is_sort_of_mcrl2(n: &str) -> bool {
    matches!(n, "Bool" | "Pos" | "Nat" | "Int" | "Real")
}

#[derive(Clone)]
enum Def {
    Alias(t::Sort),
    Own(Id),
    /// Two that are not the same have this name.
    Twice,
}

/// A sort made of constructors: which it is, and how it is written.
type Struct<'f> = (Id, &'f Name, &'f Vec<t::Constructor>);

#[derive(Clone, Default)]
pub struct Names {
    pub core: Core,
    sorts: BTreeMap<String, Def>,
    pub funs: BTreeMap<String, Vec<Decl>>,
    pub acts: BTreeMap<String, Vec<Id>>,
    pub procs: BTreeMap<String, Vec<Id>>,
    pub messages: Vec<Message>,
    pub places: Places,
    /// In a whole program no name of the model has a meaning of its own.
    pub plain: bool,
    /// Said once: a name declared nowhere.
    unknown: BTreeSet<String>,
}

/// A wiring that is inside another has the same names as where it is alone: its own, and those of what is inside it.
#[derive(Clone, Default)]
pub struct Places {
    /// Where the text of each wiring inside is, and `log.` for it.
    pub texts: Vec<(Range<usize>, String)>,
    /// The wirings that declare a name, by what it is called in the whole.
    pub names: BTreeMap<String, Vec<String>>,
    /// Those that only say `rust` of a sort, by its name in the whole: they know nothing of what it is made of.
    pub closed: BTreeSet<(String, String)>,
    /// Those that declare a sort; and with those whose roles look inside it.
    pub lines: BTreeMap<Id, Vec<String>>,
    pub sorts: BTreeMap<Id, Vec<String>>,
}

impl Places {
    /// The wiring that this place is in.
    pub fn at(&self, span: Span) -> &str {
        self.texts.iter().find(|(r, _)| r.contains(&span.start)).map_or("", |(_, part)| part)
    }
}
/// Whether two functions are of one wiring.
fn together(a: &[String], b: &[String]) -> bool {
    a.is_empty() && b.is_empty() || a.iter().any(|p| b.contains(p))
}

impl Names {
    pub fn fault(&mut self, span: Span, what: impl Into<String>, write: impl Into<String>) {
        self.messages.push(Message::fault(span, what, write));
    }
    pub fn refused(&mut self, span: Span, what: impl Into<String>, write: impl Into<String>) {
        self.messages.push(Message::refused(span, what, write));
    }
    pub fn unknown(&mut self, kind: &str, name: &str, span: Span, write: impl Into<String>) {
        if self.unknown.insert(format!("{kind} {name}")) {
            self.fault(span, format!("no {kind} is called `{name}`"), write);
        }
    }
    pub fn var(&mut self, name: &str, sort: Sort) -> Id {
        self.core.vars.push((name.into(), sort));
        self.core.vars.len() - 1
    }

    /// A variable for each of these sorts, with no name of its own, and each of them read.
    pub fn fresh(&mut self, sorts: &[Sort], span: Span) -> (Vec<Id>, Vec<E>) {
        let vars: Vec<Id> = sorts.iter().map(|s| self.var("_", s.clone())).collect();
        let read = self.core.read_all(&vars, span);
        (vars, read)
    }

    /// The sorts, their constructors and the maps. Actions and processes are declared by `process`.
    pub fn declare(&mut self, f: &t::File) {
        let structs = self.sort_names(f);
        self.no_circles();
        for (i, _, v) in &structs {
            self.constructors(*i, v);
        }
        for (i, n, _) in &structs {
            if !self.begins(*i, &mut vec![]) {
                self.fault(n.span, format!("no value of `{}` can be made: each constructor needs one first", n.text), "a constructor without itself among its fields");
            }
        }
        for p in &f.parts {
            if let t::PartKind::Map(v) = &p.kind {
                self.maps(v);
            }
        }
    }

    /// Every sort gets its name; what is made of constructors is given back, to be looked into when all the names are there.
    fn sort_names<'f>(&mut self, f: &'f t::File) -> Vec<Struct<'f>> {
        let mut structs: Vec<Struct> = vec![];
        for p in &f.parts {
            match &p.kind {
                t::PartKind::Sorts(v) => v.iter().for_each(|n| {
                    if !self.is_given(n) {
                        self.sort_name(n, None);
                    }
                }),
                t::PartKind::Sort(n, s) => match &s.kind {
                    // The same definition twice is one, as in mCRL2.
                    t::SortKind::Struct(v) if structs.iter().any(|(_, m, w)| m.text == n.text && *w == v) => {}
                    t::SortKind::Struct(v) => structs.extend(self.sort_name(n, None).map(|i| (i, n, v))),
                    _ if matches!(self.sorts.get(&n.text), Some(Def::Alias(o)) if o == s) => {}
                    _ => {
                        self.sort_name(n, Some(s));
                    }
                },
                _ => {}
            }
        }
        structs
    }
    fn is_given(&self, n: &Name) -> bool {
        matches!(self.sorts.get(&n.text), Some(Def::Own(i)) if self.core.sorts[*i].cons.is_none())
    }

    fn no_circles(&mut self) {
        let names: Vec<String> = self.sorts.keys().cloned().collect();
        for n in names {
            if let Some(span) = self.circle(&n, &mut vec![]) {
                self.sorts.remove(&n);
                self.unknown.insert(format!("sort {n}"));
                self.fault(span, format!("the sort `{n}` is made of itself"), "a `struct`, where a constructor stands between the two");
            }
        }
    }

    fn maps(&mut self, v: &t::Vars) {
        let (params, result) = match self.sort(&v.sort) {
            Sort::Map(a, b) => (a, *b),
            s => (vec![], s),
        };
        for n in &v.names {
            self.map(n, params.clone(), result.clone());
        }
    }

    pub fn sort_name(&mut self, n: &Name, alias: Option<&t::Sort>) -> Option<Id> {
        if is_sort_of_mcrl2(&n.text) {
            self.fault(n.span, format!("`{n}` is a sort of mCRL2 itself"), "another name for this one");
            return None;
        }
        if self.sorts.contains_key(&n.text) {
            self.fault(n.span, format!("the sort `{}` is declared twice", n.text), "one name for each sort");
            return None;
        }
        let def = match alias {
            Some(s) => Def::Alias(s.clone()),
            None => {
                self.core.sorts.push(SortDef { name: n.text.clone(), span: n.span, cons: None });
                Def::Own(self.core.sorts.len() - 1)
            }
        };
        self.sorts.insert(n.text.clone(), def);
        Some(self.core.sorts.len().wrapping_sub(1))
    }

    /// Where a sort leads back to itself through names, lists and the like, with no `struct` between.
    fn circle<'a>(&'a self, n: &'a str, over: &mut Vec<&'a str>) -> Option<Span> {
        fn sort<'a>(m: &'a Names, s: &'a t::Sort, over: &mut Vec<&'a str>) -> Option<Span> {
            match &s.kind {
                t::SortKind::Name(n) if over.first() == Some(&n.as_str()) => Some(s.span),
                t::SortKind::Name(n) if over.contains(&n.as_str()) => None,
                t::SortKind::Name(n) => m.circle(n, over),
                t::SortKind::Of(_, e) => sort(m, e, over),
                t::SortKind::Arrow(a, b) => a.iter().chain([&**b]).find_map(|s| sort(m, s, over)),
                t::SortKind::Struct(_) => None,
            }
        }
        let Some(Def::Alias(s)) = self.sorts.get(n) else { return None };
        over.push(n);
        let r = sort(self, s, over);
        over.pop();
        r
    }

    /// Whether a value of this sort can be made at all.
    fn begins(&self, i: Id, over: &mut Vec<Id>) -> bool {
        if over.contains(&i) {
            return false;
        }
        over.push(i);
        let r = self.core.sorts[i].cons.as_ref().is_none_or(|v| {
            v.iter().any(|c| c.fields.iter().all(|(_, s)| if let Sort::Name(j) = s { self.begins(*j, over) } else { true }))
        });
        over.pop();
        r
    }

    pub fn sort(&mut self, s: &t::Sort) -> Sort {
        match &s.kind {
            t::SortKind::Name(n) => match n.as_str() {
                "Bool" => Sort::Bool,
                "Pos" => POS,
                "Nat" => NAT,
                "Int" => INT,
                "Real" => Sort::Any, // refused by `syntax::model::refuse`
                _ => match self.sorts.get(n) {
                    Some(Def::Own(i)) => Sort::Name(*i),
                    // `sort Wide = Nat`: for mCRL2 the same sort, for the program 128 bits, unless the names are plain.
                    Some(Def::Alias(a)) if !self.plain && n == "Wide" && matches!(&a.kind, t::SortKind::Name(n) if n == "Nat") => WIDE,
                    Some(Def::Alias(a)) => {
                        let a = a.clone();
                        self.sort(&a)
                    }
                    Some(Def::Twice) => {
                        self.refused(s.span, format!("two roles have a sort `{n}`, and they are not the same"), "`folder.Sort`, with the folder of the role that is meant");
                        Sort::Any
                    }
                    None => {
                        self.unknown("sort", n, s.span, format!("its declaration; if it is given from outside, `sort {n};` says so"));
                        Sort::Any
                    }
                },
            },
            t::SortKind::Of(w, e) => {
                let e = self.sort(e);
                match *w {
                    "List" => Sort::List(Box::new(e)),
                    "FSet" => Sort::Set(Box::new(e), true),
                    "Set" => Sort::Set(Box::new(e), false),
                    _ => Sort::Any, // a bag, refused there too
                }
            }
            t::SortKind::Struct(_) => {
                self.refused(s.span, "a `struct` with no name of its own", "`sort N = struct ..`, and `N` here");
                Sort::Any
            }
            t::SortKind::Arrow(a, b) => Sort::Map(a.iter().map(|s| self.sort(s)).collect(), Box::new(self.sort(b))),
        }
    }

    pub fn made_of(&mut self, v: &[t::Constructor]) -> Vec<Con> {
        let mut one = |c: &t::Constructor| Con { name: c.name.text.clone(), fields: c.fields.iter().map(|(n, s)| (n.as_ref().map(|n| n.text.clone()), self.sort(s))).collect() };
        v.iter().map(&mut one).collect()
    }
    pub fn constructors(&mut self, i: Id, v: &[t::Constructor]) {
        let cons = self.made_of(v);
        // A wiring may say again what a sort of its roles is: the same.
        if self.core.sorts[i].cons.as_ref() == Some(&cons) {
            let at = |m: &BTreeMap<Id, Vec<String>>| m.get(&i).cloned().unwrap_or_default();
            let (own, of) = (at(&self.places.lines), at(&self.places.sorts));
            for (n, d) in made_and_taken_apart(i, &cons, v) {
                let Ok(d) = d else { continue };
                let same = |o: &&mut Decl| o.params == d.params && o.result == d.result;
                let mut met: Vec<_> = self.funs.entry(n.text.clone()).or_default().iter_mut().filter(same).collect();
                met.iter_mut().for_each(|o| o.own = own.clone());
                // What the outside makes has no names here but those that a line gives.
                if met.is_empty() {
                    self.function(n, (own.clone(), of.clone()), d.what, d.params, d.result);
                }
            }
            return;
        }
        if let (Some(_), Some(first)) = (&self.core.sorts[i].cons, v.first()) {
            let what = format!("`{}` is not made so in a role that looks inside it", self.core.sorts[i].name);
            self.fault(first.name.span, what, "the constructors and the fields that the world of the role has; or another name for one of the two sorts");
            return;
        }
        self.core.sorts[i].cons = Some(cons.clone());
        let at = |m: &BTreeMap<Id, Vec<String>>| m.get(&i).cloned().unwrap_or_default();
        let (own, of) = (at(&self.places.lines), at(&self.places.sorts));
        for (n, d) in made_and_taken_apart(i, &cons, v) {
            match d {
                Ok(d) => drop(self.function(n, (own.clone(), of.clone()), d.what, d.params, d.result)),
                Err(()) => self.refused(n.span, format!("two fields `{}` in one constructor", n.text), "a name for each"),
            }
        }
    }

    pub fn map(&mut self, n: &Name, params: Vec<Sort>, result: Sort) {
        // The same line twice is one, as in mCRL2: a world may repeat what a role is given.
        let again = |d: &Decl| matches!(d.what, What::Map(_)) && d.params == params && d.result == result;
        if self.funs.get(&n.text).is_some_and(|v| v.iter().any(again)) {
            return;
        }
        let i = self.core.funs.len();
        let of = self.places.names.get(&n.text).cloned().unwrap_or_default();
        if self.function(n, (of.clone(), of), What::Map(i), params.clone(), result.clone()) {
            self.core.funs.push(Fun { name: n.text.clone(), span: n.span, params, result, cases: None, told: vec![] });
        }
    }

    /// The functions that a name can be in this place: those of its wiring and of what is inside it, if there is any.
    pub fn seen(&self, n: &str, span: Span) -> Vec<Decl> {
        let part = self.places.at(span);
        let here = |d: &&Decl| d.of.iter().any(|p| p.starts_with(part));
        let all = self.funs.get(n).into_iter().flatten();
        if part.is_empty() {
            return all.cloned().collect();
        }
        // `log.after` is what a line of `log` or of one inside it declares; where the author says `after` alone, a constructor there may be meant too,
        // but no other line.
        let said_alone = |n: &str| span.end - span.start == n.len();
        let no_line = |d: &&Decl| d.own.is_empty() || !matches!(d.what, What::Map(_));
        let bare = n.rsplit_once('.').filter(|(_, n)| said_alone(n)).and_then(|(_, n)| self.funs.get(n)).into_iter().flatten().filter(no_line);
        let own: Vec<Decl> = all.clone().chain(bare).filter(here).cloned().collect();
        if own.is_empty() { all.cloned().collect() } else { own }
    }
    /// Which goes first, of those that fit in this place: what the lines of the wiring declare, what its roles have, then what is
    /// inside it.
    pub fn rank(&self, d: &Decl, span: Span) -> usize {
        let part = self.places.at(span);
        let near = d.of.is_empty() || d.of.iter().any(|p| p == part);
        (!near) as usize * 2 + (!d.own.iter().any(|p| p == part)) as usize
    }

    /// A function that a role has, by this name too. False where another could never be told from it.
    pub fn also(&mut self, name: &str, d: Decl) -> bool {
        let v = self.funs.entry(name.into()).or_default();
        let free = !v.iter().any(|o| o.params == d.params && o.result == d.result && together(&o.of, &d.of));
        if free {
            v.push(d);
        }
        free
    }
    /// What a name stands for where it is no sort of its own: `Nat`, or `sort N = S`.
    pub fn stands_for(&mut self, name: &str) -> Option<Sort> {
        if !matches!(name, "Bool" | "Pos" | "Nat" | "Int") && !matches!(self.sorts.get(name), Some(Def::Alias(_))) {
            return None;
        }
        self.quietly(|m| m.sort(&t::Sort { span: Span::default(), kind: t::SortKind::Name(name.into()) }))
    }
    /// What this gives, or nothing where it has something to say against it, which is then not said.
    pub fn quietly<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let (before, unknown) = (self.messages.len(), self.unknown.clone());
        let r = f(self);
        let understood = self.messages.len() == before && self.unknown == unknown;
        self.messages.truncate(before);
        self.unknown = unknown;
        understood.then_some(r)
    }
    /// A sort that was declared elsewhere, by this name.
    pub fn known_as(&mut self, name: &str, i: Id) {
        self.sorts.insert(name.into(), Def::Own(i));
    }
    pub fn known_twice(&mut self, sort: &str) {
        self.sorts.insert(sort.into(), Def::Twice);
    }
    /// Every name of a sort, and what it is; those that two have, for what is not the same, are left out.
    pub fn meanings(&mut self) -> BTreeMap<String, Sort> {
        let names: Vec<String> = self.sorts.keys().cloned().collect();
        names.into_iter().filter_map(|n| Some((n.clone(), self.called(&n).map(Sort::Name).or_else(|| self.stands_for(&n))?))).collect()
    }
    /// Whether a line declares it, of itself or as another.
    pub fn declares(&self, sort: &str) -> bool {
        self.sorts.contains_key(sort)
    }
    pub fn called(&self, sort: &str) -> Option<Id> {
        if let Some(Def::Own(i)) = self.sorts.get(sort) { Some(*i) } else { None }
    }

    /// One name may be several functions, as long as what they are given tells them apart.
    fn function(&mut self, n: &Name, (own, of): (Vec<String>, Vec<String>), what: What, params: Vec<Sort>, result: Sort) -> bool {
        if is_own(&n.text) {
            self.fault(n.span, format!("`{}` is a function of mCRL2 itself", n.text), format!("another name, as `{}_`", n.text));
            return false;
        }
        let v = self.funs.entry(n.text.clone()).or_default();
        let clash = v.iter().any(|d| {
            let both = |f: fn(&What) -> bool| f(&d.what) && f(&what);
            together(&d.own, &own) && d.params == params && (params.is_empty() || both(|w| matches!(w, What::Con(..))) || d.result == result && !both(|w| matches!(w, What::Map(_))))
        });
        if clash {
            self.fault(n.span, format!("`{}` is declared twice for the same sorts", n.text), "a name for each");
            return false;
        }
        v.push(Decl { own, of, what, params, result });
        true
    }
}

/// The functions that a sort brings with it: its constructors, then its fields, then what asks which constructor made a
/// value. A field that one constructor has twice is no function.
pub fn made_and_taken_apart<'f>(i: Id, cons: &[Con], v: &'f [t::Constructor]) -> Vec<(&'f Name, Result<Decl, ()>)> {
    let me = Sort::Name(i);
    type At = Vec<(usize, usize)>;
    let (mut out, mut fields): (Vec<_>, Vec<(&Name, Sort, At)>) = (vec![], vec![]);
    for (k, c) in v.iter().enumerate() {
        let params = cons[k].fields.iter().map(|f| f.1.clone()).collect();
        out.push((&c.name, Ok(Decl { own: vec![], of: vec![], what: What::Con(i, k), params, result: me.clone() })));
        for (j, (n, _)) in c.fields.iter().enumerate() {
            let (Some(n), s) = (n, &cons[k].fields[j].1) else { continue };
            match fields.iter_mut().find(|f| f.0.text == n.text && f.1 == *s) {
                Some(f) if f.2.iter().any(|x| x.0 == k) => out.push((n, Err(()))),
                Some(f) => f.2.push((k, j)),
                None => fields.push((n, s.clone(), vec![(k, j)])),
            }
        }
    }
    out.extend(fields.into_iter().map(|(n, s, at)| (n, Ok(Decl { own: vec![], of: vec![], what: What::Field(at), params: vec![me.clone()], result: s }))));
    let asks = v.iter().enumerate().filter_map(|(k, c)| c.ask.as_ref().map(|n| (n, k)));
    out.extend(asks.map(|(n, k)| (n, Ok(Decl { own: vec![], of: vec![], what: What::Made(vec![k]), params: vec![me.clone()], result: Sort::Bool }))));
    out
}
