//! The names in the lines of a wiring, met one by one in their places: each can be written otherwise. What a row, a `for` or a
//! function names itself is left as it is.
use syntax::model::tree::{Sort, SortKind};
use syntax::wiring::tree::*;
use text::cursor::Name;

/// What is written in the place of a name.
pub trait Renames {
    /// For the head of a word, a table, a machine or a function, with its keys; `None` where it is something else. `told`: a word
    /// stands here, and not a value.
    fn head(&self, t: &Term, told: bool) -> Option<Head>;
    /// For a sort: `N`, `folder.N`.
    fn sort(&self, name: &str) -> Option<String>;
}

/// `name`, and the keys that come before all the values that it is given.
pub struct Head {
    pub name: String,
    pub keys: Vec<Term>,
    /// A table or a machine: its keys stand in `[..]`, and those of all the others in `(..)`.
    pub square: bool,
}

pub struct Walk<'r> {
    pub with: &'r dyn Renames,
    /// The names of the row or of the function that is being read.
    own: Vec<String>,
    /// In a word that is heard, whose values are patterns: they stay as they are.
    heard: bool,
    /// What comes next is a word: told, heard or sent out.
    told: bool,
}

impl<'r> Walk<'r> {
    pub fn new(with: &'r dyn Renames) -> Walk<'r> {
        Walk { with, own: vec![], heard: false, told: false }
    }

    // Lines.

    pub fn kind(&mut self, k: &LineKind) -> LineKind {
        self.own.clear();
        match k {
            LineKind::Sort(n, s) => LineKind::Sort(n.clone(), self.model_sort(s)),
            LineKind::Alias(a, b) => LineKind::Alias(self.ty(a), self.ty(b)),
            LineKind::Declare(w, n, p, ty, v) => LineKind::Declare(*w, n.clone(), self.params(p), ty.as_ref().map(|t| self.ty(t)), v.as_ref().map(|t| self.term(t))),
            LineKind::Ask { name, params, answer, ty, when, fails } => {
                let (params, ty, fails) = (self.params(params), ty.as_ref().map(|t| self.ty(t)), fails.as_ref().map(|t| self.word(t)));
                self.own.extend(answer.iter().map(|n| n.text.clone()));
                LineKind::Ask { name: name.clone(), params, answer: answer.clone(), ty, when: when.as_ref().map(|t| self.term(t)), fails }
            }
            LineKind::Machine { name, keys, folder, process } => {
                LineKind::Machine { name: name.clone(), keys: self.each_param(keys), folder: folder.clone(), process: process.clone() }
            }
            LineKind::Part { far, name, keys, folder } => LineKind::Part { far: *far, name: name.clone(), keys: self.each_param(keys), folder: folder.clone() },
            LineKind::Route { left, targets } => self.route(left, targets),
            // How a sort is written: the sort has its own line.
            LineKind::Rust(n, t, w @ Written::As(_)) => LineKind::Rust(Name { text: self.with.sort(&n.text).unwrap_or_else(|| n.text.clone()), ..n.clone() }, self.program(t), w.clone()),
            LineKind::Rust(n, t, w) => LineKind::Rust(n.clone(), self.program(t), w.clone()),
            LineKind::Models(_) | LineKind::Prompt | LineKind::Through { .. } => k.clone(),
        }
    }

    fn params(&mut self, p: &Params) -> Params {
        Params { square: p.square, all: self.each_param(&p.all) }
    }
    /// They are names from here on.
    fn each_param(&mut self, v: &[Param]) -> Vec<Param> {
        self.own.extend(v.iter().map(|p| p.name.text.clone()));
        v.iter().map(|p| Param { ty: p.ty.as_ref().map(|t| self.ty(t)), ..p.clone() }).collect()
    }

    fn route(&mut self, left: &[Left], targets: &[Target]) -> LineKind {
        for l in left {
            self.names_heard(&l.word);
            l.answer.iter().for_each(|p| self.names_of(p));
        }
        let left = left.iter().map(|l| Left { word: self.word_heard(&l.word), answer: l.answer.clone() }).collect();
        LineKind::Route { left, targets: targets.iter().map(|t| self.target(t)).collect() }
    }
    fn word_heard(&mut self, t: &Term) -> Term {
        let own = std::mem::take(&mut self.own);
        self.heard = true;
        let t = self.word(t);
        (self.own, self.heard) = (own, false);
        t
    }
    fn names_heard(&mut self, word: &Term) {
        match &word.kind {
            TermKind::Call(f, v) | TermKind::Index(f, v) => {
                v.iter().for_each(|p| self.names_of(p));
                self.names_heard(f);
            }
            TermKind::Field(f, _, _) => self.names_heard(f),
            _ => {}
        }
    }

    fn target(&mut self, t: &Target) -> Target {
        let from = self.own.len();
        let mods = self.mods(&t.mods);
        let kind = match &t.kind {
            TargetKind::Out(w) => TargetKind::Out(w.as_ref().map(|w| self.word(w))),
            TargetKind::Then(w) => TargetKind::Then(self.word(w)),
            TargetKind::Tell(w) => TargetKind::Tell(self.word(w)),
            TargetKind::Set(p, sign, v) => TargetKind::Set(self.term(p), sign, self.term(v)),
            TargetKind::Gone(p) => TargetKind::Gone(self.term(p)),
            TargetKind::New(p, v) => TargetKind::New(self.term(p), v.as_ref().map(|v| self.all(v))),
        };
        self.own.truncate(from);
        Target { span: t.span, inward: t.inward, kind, mods }
    }
    /// The names of `for` stay: who calls takes them away.
    fn mods(&mut self, v: &[Mod]) -> Vec<Mod> {
        let mut one = |m: &Mod| match m {
            Mod::When(c) => Mod::When(self.term(c)),
            Mod::For(p, s) => {
                let s = self.term(s);
                self.names_of(p);
                Mod::For(p.clone(), s)
            }
        };
        v.iter().map(&mut one).collect()
    }

    /// The names in a pattern, and with them its constructors: nothing that is renamed is one.
    fn names_of(&mut self, p: &Term) {
        match &p.kind {
            TermKind::Name(n) => self.own.push(n.clone()),
            TermKind::Call(_, v) | TermKind::Tuple(v) => v.iter().for_each(|p| self.names_of(p)),
            _ => {}
        }
    }

    // Terms.

    fn all(&mut self, v: &[Term]) -> Vec<Term> {
        if self.heard { v.to_vec() } else { v.iter().map(|t| self.term(t)).collect() }
    }
    fn one(&mut self, t: &Term) -> Box<Term> {
        Box::new(self.term(t))
    }

    /// Its head is a word; what it is given are values.
    fn word(&mut self, t: &Term) -> Term {
        self.told = true;
        self.term(t)
    }
    pub fn term(&mut self, t: &Term) -> Term {
        let told = std::mem::take(&mut self.told);
        let (head, given) = match &t.kind {
            TermKind::Call(f, v) => (&**f, Some((false, v))),
            TermKind::Index(f, v) => (&**f, Some((true, v))),
            _ => (t, None),
        };
        if let Some(h) = self.head(head, told) {
            return self.placed(t, head, h, given);
        }
        Term { span: t.span, kind: self.inside(&t.kind) }
    }
    fn head(&mut self, t: &Term, told: bool) -> Option<Head> {
        if first_name(t).is_some_and(|n| self.own.iter().any(|o| o == n)) {
            return None;
        }
        let mut h = self.with.head(t, told)?;
        h.keys = self.all(&h.keys);
        Some(h)
    }
    /// The name, with its own keys and what it is given in one bracket where it is the same one.
    fn placed(&mut self, t: &Term, head: &Term, h: Head, given: Option<(bool, &Vec<Term>)>) -> Term {
        let name = Term { span: head.span, kind: TermKind::Name(h.name) };
        let own = |square, name, keys| if square { TermKind::Index(Box::new(name), keys) } else { TermKind::Call(Box::new(name), keys) };
        let kind = match given {
            Some((square, v)) if square == h.square => own(square, name, h.keys.into_iter().chain(self.all(v)).collect()),
            Some((square, v)) => {
                let name = if h.keys.is_empty() { name } else { Term { span: head.span, kind: own(h.square, name, h.keys) } };
                own(square, name, self.all(v))
            }
            None if h.keys.is_empty() => name.kind,
            None => own(h.square, name, h.keys),
        };
        Term { span: t.span, kind }
    }

    fn inside(&mut self, k: &TermKind) -> TermKind {
        match k {
            TermKind::Tuple(v) => TermKind::Tuple(self.all(v)),
            TermKind::List(v) => TermKind::List(self.all(v)),
            TermKind::Set(v) => TermKind::Set(self.all(v)),
            TermKind::All(list, what, mods) => {
                let from = self.own.len();
                let mods = self.mods(mods);
                let what = self.one(what);
                self.own.truncate(from);
                TermKind::All(*list, what, mods)
            }
            TermKind::Call(f, v) => TermKind::Call(self.one(f), self.all(v)),
            TermKind::Index(f, v) => TermKind::Index(self.one(f), self.all(v)),
            TermKind::Field(a, may, n) => TermKind::Field(self.one(a), *may, n.clone()),
            TermKind::Is(a, n) => TermKind::Is(self.one(a), n.clone()),
            TermKind::Prefix(sign, a) => TermKind::Prefix(sign, self.one(a)),
            TermKind::Chain(a, v) => TermKind::Chain(self.one(a), v.iter().map(|(s, t)| (*s, self.term(t))).collect()),
            TermKind::Cast(a, to) => TermKind::Cast(self.one(a), self.ty(to)),
            TermKind::If(c, a, b) => TermKind::If(self.one(c), self.one(a), self.one(b)),
            TermKind::Let(p, a, b) => {
                let a = self.one(a);
                let from = self.own.len();
                self.names_of(p);
                let b = self.one(b);
                self.own.truncate(from);
                TermKind::Let(p.clone(), a, b)
            }
            // The others say nothing of a wiring, and are refused where they stand.
            k => k.clone(),
        }
    }

    // Sorts.

    fn ty(&self, t: &Ty) -> Ty {
        let kind = match &t.kind {
            TyKind::Path(v) if v.iter().all(|s| s.args == Args::None && s.by != "::") => {
                let name: String = v.iter().map(|s| format!("{}{}", s.by, s.name)).collect();
                self.with.sort(&name).map_or_else(|| t.kind.clone(), |name| TyKind::Path(vec![Step { by: "", name, args: Args::None }]))
            }
            TyKind::Path(v) => {
                let args = |a: &Args| if let Args::Round(v) = a { Args::Round(v.iter().map(|t| self.ty(t)).collect()) } else { a.clone() };
                TyKind::Path(v.iter().map(|s| Step { args: args(&s.args), ..s.clone() }).collect())
            }
            TyKind::Arrow(a, b) => TyKind::Arrow(a.iter().map(|t| self.ty(t)).collect(), Box::new(self.ty(b))),
            k => k.clone(),
        };
        Ty { span: t.span, kind }
    }
    /// A type of the program: only the sorts of the model in it have other names.
    fn program(&self, t: &Ty) -> Ty {
        within(t, &mut |t| if let TyKind::Sort(n) = &t.kind { Some(TyKind::Sort(self.with.sort(n).unwrap_or_else(|| n.clone()))) } else { None })
    }
    fn model_sort(&self, s: &Sort) -> Sort {
        let kind = match &s.kind {
            SortKind::Name(n) => SortKind::Name(self.with.sort(n).unwrap_or_else(|| n.clone())),
            SortKind::Of(n, s) => SortKind::Of(n, Box::new(self.model_sort(s))),
            SortKind::Arrow(a, b) => SortKind::Arrow(a.iter().map(|s| self.model_sort(s)).collect(), Box::new(self.model_sort(b))),
            SortKind::Struct(v) => {
                let mut v = v.clone();
                v.iter_mut().flat_map(|c| &mut c.fields).for_each(|f| f.1 = self.model_sort(&f.1));
                SortKind::Struct(v)
            }
        };
        Sort { span: s.span, kind }
    }
}

/// The type with what `one` gives in the place of each type in it; where it gives nothing, what is inside is gone through.
pub fn within(t: &Ty, one: &mut dyn FnMut(&Ty) -> Option<TyKind>) -> Ty {
    if let Some(kind) = one(t) {
        return Ty { span: t.span, kind };
    }
    let mut all = |v: &[Ty]| -> Vec<Ty> { v.iter().map(|t| within(t, one)).collect() };
    let kind = match &t.kind {
        TyKind::Path(v) => {
            let mut args = |a: &Args| match a {
                Args::None => Args::None,
                Args::Sharp(v) => Args::Sharp(all(v)),
                Args::Round(v) => Args::Round(all(v)),
            };
            TyKind::Path(v.iter().map(|s| Step { args: args(&s.args), ..s.clone() }).collect())
        }
        TyKind::Tuple(v) => TyKind::Tuple(all(v)),
        TyKind::Bounds(w, v) => TyKind::Bounds(w, all(v)),
        TyKind::Either(v) => TyKind::Either(all(v)),
        TyKind::Arrow(a, b) => TyKind::Arrow(all(a), Box::new(within(b, one))),
        TyKind::Ref(l, mutable, t) => TyKind::Ref(l.clone(), *mutable, Box::new(within(t, one))),
        TyKind::Slice(t) => TyKind::Slice(Box::new(within(t, one))),
        TyKind::Array(t, n) => TyKind::Array(Box::new(within(t, one)), n.clone()),
        TyKind::Bounded(n, t) => TyKind::Bounded(n.clone(), Box::new(within(t, one))),
        TyKind::Equal(n, t) => TyKind::Equal(n.clone(), Box::new(within(t, one))),
        TyKind::Many(t) => TyKind::Many(Box::new(within(t, one))),
        TyKind::Record(v) => TyKind::Record(v.iter().map(|(read, n, t)| (*read, n.clone(), within(t, one))).collect()),
        TyKind::Sort(_) | TyKind::Life(_) => t.kind.clone(),
    };
    Ty { span: t.span, kind }
}

/// `a` of `a[k].b`.
fn first_name(t: &Term) -> Option<&str> {
    match &t.kind {
        TermKind::Name(n) => Some(n),
        TermKind::Index(f, _) | TermKind::Field(f, _, _) => first_name(f),
        _ => None,
    }
}
