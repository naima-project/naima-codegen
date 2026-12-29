//! The `rust` lines: which type of the program stands for a sort, and how each value of a sort is written in one, so that it can
//! be read back.
use crate::names::within;
use crate::tree::{Form, How, Shape, Type};
use core_lang::tree::*;
use std::collections::{BTreeMap, BTreeSet};
use syntax::model::tree as model;
use syntax::wiring::tree::{Line, LineKind, Mod, Term, TermKind, Ty, TyKind, Written};
use text::cursor::Name;
use text::source::Span;
use types::names::{is_sort_of_mcrl2, Names};

pub type Types = BTreeMap<Id, Type>;

/// The sorts are known, with their constructors; `made` are those that a line `rust` has made, and no role.
pub fn types(names: &mut Names, lines: &[Line], made: &BTreeSet<Id>) -> Types {
    let mut out = Types::new();
    for l in lines {
        if let LineKind::Rust(n, ty, how @ (Written::Plain | Written::Opaque)) = &l.kind {
            let how = if *how == Written::Opaque { How::Opaque } else { How::Plain };
            let Some(i) = names.called(&n.text) else { continue };
            // The name is that of a sort that a role makes, and what it is there is printed.
            if !made.contains(&i) {
                names.fault(n.span, format!("a role says what the values of `{n}` are, and nobody how they are written"), format!("`rust {n} = {ty}: c(x) = ..`, with each constructor of the role"));
                continue;
            }
            out.insert(i, Type { span: n.span, line: l.kind.to_string(), name: ty.clone(), sorts: sorts_in(names, ty), how });
        }
    }
    for l in lines {
        if let LineKind::Rust(n, ty, Written::As(forms)) = &l.kind {
            written(names, &mut out, n, ty, forms, l.kind.to_string());
        }
    }
    crossing(names, &out);
    out
}

/// The sorts of the model in a type of the program.
pub fn sorts_in(names: &mut Names, ty: &Ty) -> BTreeMap<String, Sort> {
    let mut out = BTreeMap::new();
    within(ty, &mut |t| {
        if let TyKind::Sort(n) = &t.kind {
            out.insert(n.clone(), names.sort(&model::Sort { span: t.span, kind: model::SortKind::Name(n.clone()) }));
        }
        None
    });
    out
}

fn written(names: &mut Names, out: &mut Types, n: &Name, ty: &Ty, forms: &[(Term, Term)], line: String) {
    let sort = match names.sort(&model::Sort { span: n.span, kind: model::SortKind::Name(n.text.clone()) }) {
        Sort::Name(i) => i,
        // Nobody knows it: said already.
        Sort::Any => return,
        of => return no_constructor(names, n, ty, &of),
    };
    // A wiring inside may say the same of a sort that is one with that of outside.
    if out.get(&sort).is_some_and(|t| t.line == line) {
        return;
    }
    let Some(cons) = names.core.sorts[sort].cons.clone() else {
        return names.fault(n.span, format!("nobody says what the values of `{n}` are"), format!("`sort {n} = struct ..`; or `rust {n} = {ty}` alone, for what is not looked into"));
    };
    if !sorts_in(names, ty).is_empty() {
        return names.refused(ty.span, "a sort of the model in a type whose values are written one by one", "a type of the program with no sort in it");
    }
    let mut one = Forms { names, cons: &cons, ty: ty.to_string(), all: vec![] };
    forms.iter().for_each(|(p, t)| one.form(p, t));
    // One that is wrong has said so.
    let understood = one.all.len() == forms.len();
    if understood {
        one.whole(n.span);
    }
    let how = How::Written(one.all);
    if let Some(first) = out.get(&sort) {
        // The names of the values are of the line alone.
        if understood && !(first.name.to_string() == ty.to_string() && first.how.same(&how)) {
            names.fault(n.span, format!("the type of `{n}` is said twice"), "one `rust` line for each sort");
        }
        return;
    }
    out.insert(sort, Type { span: n.span, line, name: ty.clone(), sorts: BTreeMap::new(), how });
}

/// `sort N = Nat` is `Nat` itself, and all that is a `Nat` would change with it.
fn no_constructor(names: &mut Names, n: &Name, ty: &Ty, of: &Sort) {
    let of = names.core.sort(of);
    let own = n.text.rsplit('.').next().filter(|n| !is_sort_of_mcrl2(n)).unwrap_or("N");
    let made = format!("{}_of", own.to_lowercase());
    names.fault(n.span, format!("`{n}` is {of} itself, which has no constructor to write"), format!("`sort {own} = struct {made}(x: {of})`, and `rust {own} = {ty}: {made}(x) = ..`"));
}

struct Forms<'a> {
    names: &'a mut Names,
    cons: &'a [Con],
    /// The type of the program, as written.
    ty: String,
    all: Vec<Form>,
}

impl Forms<'_> {
    fn form(&mut self, pattern: &Term, written: &Term) {
        let Some((con, given)) = self.constructor(pattern) else { return };
        let Some(shape) = self.shape(written, &given) else { return };
        for (k, n) in given.iter().enumerate() {
            let times = shape.fields().iter().filter(|f| **f == k).count();
            if times != 1 {
                let how = if times == 0 { "is not written" } else { "is written twice" };
                self.names.fault(pattern.span, format!("`{n}` {how}: the value could not be read back"), "each name once on the right");
            }
        }
        if shape.gone_through().iter().any(|k| !matches!(self.cons[con].fields[*k].1, Sort::List(_) | Sort::Set(..))) {
            self.names.fault(written.span, "`for` goes through a list or a set", "");
        }
        if let Some(o) = self.all.iter().find(|o| o.shape.meets(&shape)) {
            let what = format!("this may be read back as `{}` too", self.cons[o.con].name);
            self.names.fault(written.span, what, "another constructor of the program's type, or another constant in it");
        }
        self.all.push(Form { con, shape });
    }

    /// `c(x, y)`: the constructor, and a name for each of its values.
    fn constructor(&mut self, p: &Term) -> Option<(usize, Vec<String>)> {
        let (head, values) = if let TermKind::Call(f, v) = &p.kind { (&**f, &v[..]) } else { (p, &[][..]) };
        let given: Vec<String> = values.iter().filter_map(|v| if let TermKind::Name(n) = &v.kind { Some(n.clone()) } else { None }).collect();
        let TermKind::Name(name) = &head.kind else { return self.no_pattern(p.span) };
        let twice = given.iter().enumerate().any(|(k, n)| n == "_" || given[..k].contains(n));
        if given.len() != values.len() || twice {
            return self.no_pattern(p.span);
        }
        let Some(con) = self.cons.iter().position(|c| c.name == *name && c.fields.len() == given.len()) else {
            self.names.fault(p.span, format!("the sort has no constructor `{name}` with {} values", given.len()), "one of its constructors");
            return None;
        };
        if self.all.iter().any(|o| o.con == con) {
            self.names.fault(p.span, format!("how `{name}` is written is said twice"), "one form for each constructor");
        }
        Some((con, given))
    }
    fn no_pattern<T>(&mut self, span: Span) -> Option<T> {
        self.names.fault(span, "here goes a constructor of the sort with a name of its own for each value", "`c(x, y) = ..`");
        None
    }

    fn shape(&mut self, t: &Term, given: &[String]) -> Option<Shape> {
        match &t.kind {
            TermKind::Name(n) if given.contains(n) => given.iter().position(|g| g == n).map(Shape::Field),
            TermKind::Name(n) if n == "true" || n == "false" => Some(Shape::Is(n.clone())),
            TermKind::Number(n) => Some(Shape::Is(n.clone())),
            TermKind::All(true, what, mods) => self.each(t.span, what, mods, given),
            TermKind::Name(_) | TermKind::Path(_) => Some(Shape::Con(self.constructor_there(t)?, vec![])),
            TermKind::Tuple(v) => self.shapes(v, given).map(Shape::Tuple),
            TermKind::Call(f, v) => Some(Shape::Con(self.constructor_there(f)?, self.shapes(v, given)?.into_iter().map(|s| (None, s)).collect())),
            TermKind::Make(f, v) => {
                let (name, terms): (Vec<&Name>, Vec<Term>) = v.iter().map(|(n, t)| (n, t.clone())).unzip();
                let shapes = self.shapes(&terms, given)?;
                Some(Shape::Con(self.constructor_there(f)?, name.into_iter().map(|n| Some(n.text.clone())).zip(shapes).collect()))
            }
            _ => self.no_shape(t.span),
        }
    }
    /// `[SHAPE for x in s]`
    fn each(&mut self, span: Span, what: &Term, mods: &[Mod], given: &[String]) -> Option<Shape> {
        let name = |t: &Term| if let TermKind::Name(n) = &t.kind { Some(n.clone()) } else { None };
        let [Mod::For(x, s)] = mods else { return self.no_shape(span) };
        let (Some(x), Some(k)) = (name(x), name(s).and_then(|s| given.iter().position(|g| *g == s))) else { return self.no_shape(span) };
        let one = self.shape(what, &[x])?;
        if one.fields().len() != 1 {
            self.names.fault(what.span, "each element is written once: else it could not be read back", "the name of the element, once");
        }
        Some(Shape::Each(k, Box::new(one)))
    }
    fn shapes(&mut self, v: &[Term], given: &[String]) -> Option<Vec<Shape>> {
        let all: Vec<Option<Shape>> = v.iter().map(|t| self.shape(t, given)).collect();
        all.into_iter().collect()
    }
    /// `Self` is the type itself, a name alone one of its constructors, and a path is as it is written.
    fn constructor_there(&mut self, t: &Term) -> Option<String> {
        match &t.kind {
            TermKind::Path(p) => Some(p.to_string()),
            TermKind::Name(n) if n == "Self" => Some(self.ty.clone()),
            TermKind::Name(n) if n.starts_with(char::is_uppercase) => Some(format!("{}::{n}", self.ty)),
            _ => self.no_shape(t.span),
        }
    }
    fn no_shape<T>(&mut self, span: Span) -> Option<T> {
        self.names.fault(span, "this cannot be read in both directions", "the names of the left, constructors of the program's type (`Self`, `C`, `a::B`), numbers, `true`, `false`, `(a, b)`, `[C(x) for x in s]`");
        None
    }

    fn whole(&mut self, span: Span) {
        for (k, c) in self.cons.iter().enumerate() {
            if !self.all.iter().any(|f| f.con == k) {
                self.names.fault(span, format!("nobody says how `{}` is written", c.name), format!("`| {}(..) = ..`", c.name));
            }
        }
    }
}

impl Shape {
    fn fields(&self) -> Vec<usize> {
        match self {
            Shape::Field(k) | Shape::Each(k, _) => vec![*k],
            Shape::Is(_) => vec![],
            Shape::Con(_, v) => v.iter().flat_map(|(_, s)| s.fields()).collect(),
            Shape::Tuple(v) => v.iter().flat_map(Shape::fields).collect(),
        }
    }
    /// The fields of which each element is written by itself.
    fn gone_through(&self) -> Vec<usize> {
        match self {
            Shape::Each(k, _) => vec![*k],
            Shape::Con(_, v) => v.iter().flat_map(|(_, s)| s.gone_through()).collect(),
            Shape::Tuple(v) => v.iter().flat_map(Shape::gone_through).collect(),
            _ => vec![],
        }
    }
    /// Whether one value of the program may have both shapes.
    fn meets(&self, o: &Shape) -> bool {
        match (self, o) {
            // An empty list is one in any shape.
            (Shape::Field(_) | Shape::Each(..), _) | (_, Shape::Field(_) | Shape::Each(..)) => true,
            (Shape::Is(a), Shape::Is(b)) => a == b,
            (Shape::Con(a, v), Shape::Con(b, w)) => a == b && v.iter().enumerate().all(|(k, (n, s))| there(w, k, n).is_none_or(|t| s.meets(t))),
            (Shape::Tuple(v), Shape::Tuple(w)) => v.iter().zip(w).all(|(s, t)| s.meets(t)),
            _ => false,
        }
    }
}
/// The field with this name, or in this place where it has none.
fn there<'s>(v: &'s [(Option<String>, Shape)], place: usize, name: &Option<String>) -> Option<&'s Shape> {
    if name.is_some() { v.iter().find(|x| x.0 == *name) } else { v.get(place) }.map(|x| &x.1)
}

/// What is inside a value that is written must have a type of the program too.
fn crossing(names: &mut Names, types: &Types) {
    for (i, t) in types.iter().filter(|(_, t)| matches!(t.how, How::Written(_))) {
        for f in names.core.sorts[*i].cons.clone().iter().flatten().flat_map(|c| &c.fields) {
            if let Some(what) = stays(names, types, &f.1) {
                names.fault(t.span, format!("`{what}` is inside, and has no type of the program"), format!("`rust {what} = ..`"));
            }
        }
    }
}
fn stays(names: &Names, types: &Types, s: &Sort) -> Option<String> {
    match s {
        Sort::List(e) | Sort::Set(e, _) => stays(names, types, e),
        Sort::Name(i) if !types.contains_key(i) => Some(names.core.sorts[*i].name.clone()),
        Sort::Map(..) => Some("a map".into()),
        _ => None,
    }
}
