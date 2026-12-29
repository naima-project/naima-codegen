//! The sorts and the maps of the roles and of the wiring; lists of sets; and the values of a sort that has an end.
use crate::print::{call, Print, Scope};
use core_lang::tree::*;
use core_lang::walk::{finite, named};
use text::source::Span;

/// The test for this constructor.
pub fn made_by(c: &Con) -> String {
    format!("is''{}", c.name)
}

impl Print<'_> {
    pub fn sorts(&mut self) {
        for s in &self.w.core.sorts {
            match &s.cons {
                Some(cons) if !cons.is_empty() => {
                    let field = |f: &(Option<String>, Sort)| format!("{}: {}", f.0.as_deref().unwrap_or("_"), self.sort(&f.1));
                    let one = |c: &Con| format!("{}?{}", call(&c.name, &c.fields.iter().map(field).collect::<Vec<_>>()), made_by(c));
                    let cons: Vec<String> = cons.iter().map(one).collect();
                    self.declare(&s.name, &cons);
                }
                _ => drop(self.refused(s.span, format!("nobody says what the values of `{}` are", s.name), "`sort .. = struct ..` for it in the model that `--outside` gives")),
            }
        }
    }

    /// Those with equations; and those that read the tables and the machines.
    pub fn maps(&mut self) {
        for (i, f) in self.w.core.funs.iter().enumerate().filter(|(i, _)| !self.w.asks_a_situation(*i)) {
            if let Some(r) = self.w.reads.get(&i) {
                self.read(f, r, self.w.to_roles.contains(&i));
                continue;
            }
            self.map(&f.name, &self.sorts_of(&f.params), &self.sort(&f.result));
            f.cases.iter().flatten().for_each(|c| self.case(f, c));
        }
    }
    fn case(&mut self, f: &Fun, c: &Case) {
        let core = &self.w.core;
        let s = Scope::new(core).with(&c.with.iter().flat_map(named).collect::<Vec<_>>());
        let with: Vec<String> = c.with.iter().map(|p| pattern(&s, p)).collect();
        let when = c.when.as_ref().map_or(String::new(), |e| self.term(&s, e) + " -> ");
        let is = self.term(&s, &c.result);
        self.equations(&s.params, &[(when + &call(&f.name, &with), is)]);
    }

    /// The elements of a set as a list, from the least.
    pub fn list_of(&mut self, sort: &str, set: &str) -> String {
        if let Some(name) = self.lists.get(sort) {
            return format!("{name}({set})");
        }
        let name = self.taken.name("listed");
        self.lists.insert(sort.into(), name.clone());
        self.map(&name, &[format!("FSet({sort})")], &format!("List({sort})"));
        self.equations(&[("s".into(), format!("FSet({sort})"))], &[(format!("{name}({{}})"), "[]".into()), (format!("s != {{}} -> {name}(s)"), format!("pick(s) |> {name}(s - {{pick(s)}})"))]);
        format!("{name}({set})")
    }
    /// The elements of a list, or of a set.
    pub fn elements(&mut self, s: &Scope, e: &E) -> (String, String) {
        let text = self.term(s, e);
        match &e.sort {
            Sort::List(of) => (self.sort(of), text),
            Sort::Set(of, true) => {
                let sort = self.sort(of);
                let list = self.list_of(&sort, &text);
                (sort, list)
            }
            _ => ("Bool".into(), self.refused(e.span, "the elements of a set that the tools take for one without end", "an `FSet`: `s * {x: S | ..}` with a set `s` that has one")),
        }
    }

    /// `[0, .., n - 1]`
    pub fn below(&mut self, n: &str) -> String {
        let name = self.below.clone().unwrap_or_else(|| {
            let name = self.taken.name("below");
            self.map(&name, &["Nat".into()], "List(Nat)");
            self.equations(&[("n".into(), "Nat".into())], &[(format!("{name}(0)"), "[]".into()), (format!("n > 0 -> {name}(n)"), format!("{name}(Int2Nat(n - 1)) <| Int2Nat(n - 1)"))]);
            self.below = Some(name.clone());
            name
        });
        format!("{name}({n})")
    }

    /// Every value of this sort, written out.
    pub fn values(&mut self, s: &Sort, span: Span) -> Vec<String> {
        if !finite(&self.w.core, s) || matches!(s, Sort::Map(..)) {
            let sort = self.sort(s);
            self.refused(span, format!("the values of `{sort}` have no end, or cannot be listed: a small world needs all of them"), "a small sort for it in the model that `--outside` gives; `--runs N` needs none");
            return vec![];
        }
        self.listed(s)
    }
    fn listed(&self, s: &Sort) -> Vec<String> {
        match s {
            Sort::Bool => vec!["false".into(), "true".into()],
            Sort::Set(e, _) => {
                let some = self.listed(e).into_iter().fold(vec![vec![]], |some: Vec<Vec<String>>, x| {
                    let more: Vec<Vec<String>> = some.iter().map(|s| [&s[..], std::slice::from_ref(&x)].concat()).collect();
                    [some, more].concat()
                });
                some.into_iter().map(|v| format!("{{{}}}", v.join(", "))).collect()
            }
            Sort::Name(i) => self.w.core.sorts[*i].cons.iter().flatten().flat_map(|c| {
                let fields: Vec<Vec<String>> = c.fields.iter().map(|f| self.listed(&f.1)).collect();
                product(&fields).into_iter().map(|v| call(&c.name, &v)).collect::<Vec<_>>()
            }).collect(),
            _ => vec![],
        }
    }
}

/// One of each, in every way; the last changes first.
pub fn product(v: &[Vec<String>]) -> Vec<Vec<String>> {
    v.iter().fold(vec![vec![]], |some, of| some.iter().flat_map(|s| of.iter().map(|x| [&s[..], std::slice::from_ref(x)].concat())).collect())
}

fn pattern(s: &Scope, p: &Pattern) -> String {
    match p {
        Pattern::Var(i) => s.names[i].clone(),
        Pattern::Is(e) => s.core.mcrl2(e, &s.names),
        Pattern::Con(i, k, v) => {
            let name = s.core.sorts[*i].cons.as_ref().map_or("", |c| &c[*k].name);
            call(name, &v.iter().map(|p| pattern(s, p)).collect::<Vec<_>>())
        }
        Pattern::First(a, b) => format!("({} |> {})", pattern(s, a), pattern(s, b)),
    }
}
