//! From CORE to text, for people and for comparing two runs: every sort that decides something is written.
use super::tree::*;
use std::fmt::Write;

impl Core {
    pub fn text(&self) -> String {
        let mut o = String::new();
        for s in &self.sorts {
            let _ = match &s.cons {
                None => writeln!(o, "sort {}: given", s.name),
                Some(v) => {
                    let con = |c: &Con| {
                        let f: Vec<String> = c.fields.iter().map(|(n, s)| format!("{}{}", n.as_ref().map_or(String::new(), |n| format!("{n}: ")), self.sort(s))).collect();
                        format!("{}({})", c.name, f.join(", "))
                    };
                    writeln!(o, "sort {} = {}", s.name, v.iter().map(con).collect::<Vec<_>>().join(" | "))
                }
            };
        }
        for f in &self.funs {
            let of: Vec<String> = f.params.iter().map(|s| self.sort(s)).collect();
            let _ = writeln!(o, "map {}({}): {}{}", f.name, of.join(", "), self.sort(&f.result), if f.cases.is_none() { ": given" } else { "" });
            f.told.iter().for_each(|t| self.told(t, &mut o));
            for c in f.cases.iter().flatten() {
                let with: Vec<String> = c.with.iter().map(|p| self.pattern(p)).collect();
                let when = c.when.as_ref().map_or(String::new(), |w| format!(" when {}", self.expr(w)));
                let _ = writeln!(o, "  ({}){when} = {}", with.join(", "), self.expr(&c.result));
            }
        }
        for a in &self.acts {
            let _ = writeln!(o, "act {}({})", a.name, a.sorts.iter().map(|s| self.sort(s)).collect::<Vec<_>>().join(", "));
        }
        for p in &self.procs {
            let _ = writeln!(o, "proc {}({}){}", p.name, self.bound(&p.params), p.says.as_ref().map_or(String::new(), |v| format!(" says {}", v.join(" "))));
            p.told.iter().for_each(|t| self.told(t, &mut o));
            self.process(&p.body, 1, &mut o);
        }
        if let Some(p) = &self.init {
            o.push_str("init\n");
            self.process(p, 1, &mut o);
        }
        o
    }

    pub fn sort(&self, s: &Sort) -> String {
        match s {
            Sort::Any => "?".into(),
            Sort::Bool => "Bool".into(),
            Sort::Num(n) => match (n.low, n.wide) {
                (Low::Int, _) => "Int",
                (Low::Nat, false) => "Nat",
                (Low::Nat, true) => "Wide",
                (Low::Pos, false) => "Pos",
                (Low::Pos, true) => "WidePos",
            }
            .into(),
            Sort::List(e) => format!("List({})", self.sort(e)),
            Sort::Set(e, f) => format!("{}({})", if *f { "FSet" } else { "Set" }, self.sort(e)),
            Sort::Name(i) => self.sorts[*i].name.clone(),
            Sort::Map(a, r) => {
                let a: Vec<String> = a.iter().map(|s| self.sort(s)).collect();
                format!("({} -> {})", a.join(" # "), self.sort(r))
            }
        }
    }

    fn var(&self, i: Id) -> String {
        format!("{}~{i}", self.vars[i].0)
    }
    fn bound(&self, v: &[Id]) -> String {
        v.iter().map(|i| format!("{}: {}", self.var(*i), self.sort(&self.vars[*i].1))).collect::<Vec<_>>().join(", ")
    }

    pub fn expr(&self, e: &Expr) -> String {
        let all = |v: &[E]| v.iter().map(|e| self.expr(e)).collect::<Vec<_>>().join(", ");
        match &e.kind {
            Kind::Var(i) => self.var(*i),
            Kind::Bool(b) => b.to_string(),
            Kind::Num(n) => n.to_string(),
            Kind::List(v) => format!("[{}]", all(v)),
            Kind::Set(v) => format!("{{{}}}", all(v)),
            Kind::Con(s, k, v) => {
                let n = self.sorts[*s].cons.as_ref().map_or("?", |c| &c[*k].name);
                if v.is_empty() { n.into() } else { format!("{n}({})", all(v)) }
            }
            Kind::Field(_, e, n) => format!("{}.{n}", self.expr(e)),
            Kind::Made(_, e, n) => format!("{}?{n}", self.expr(e)),
            Kind::Call(f, v) => format!("{}({})", self.funs[*f].name, all(v)),
            Kind::Op(op, v) => match e.sort {
                Sort::Num(_) => format!("{op:?}:{}({})", self.sort(&e.sort), all(v)),
                _ => format!("{op:?}({})", all(v)),
            },
            Kind::Cast(a) => format!("({} as {})", self.expr(a), self.sort(&e.sort)),
            Kind::If(c, a, b) => format!("if({}, {}, {})", self.expr(c), self.expr(a), self.expr(b)),
            Kind::Let(v, a, b) => format!("let {} = {} in {}", self.var(*v), self.expr(a), self.expr(b)),
            Kind::Some(v, b) => format!("exists({} . {})", self.bound(v), self.expr(b)),
            Kind::Such(v, b) => format!("{{{} | {}}}", self.bound(&[*v]), self.expr(b)),
            Kind::Map(v, b) => format!("map({} . {})", self.bound(v), self.expr(b)),
            Kind::At(f, v) => format!("{}[{}]", self.expr(f), all(v)),
            Kind::Put(f, k, v) => format!("{}[{} := {}]", self.expr(f), all(k), self.expr(v)),
        }
    }

    pub fn pattern(&self, p: &Pattern) -> String {
        match p {
            Pattern::Var(i) => self.var(*i),
            Pattern::Is(e) => self.expr(e),
            Pattern::Con(s, k, v) => {
                let n = self.sorts[*s].cons.as_ref().map_or("?", |c| &c[*k].name);
                let v: Vec<String> = v.iter().map(|p| self.pattern(p)).collect();
                if v.is_empty() { n.into() } else { format!("{n}({})", v.join(", ")) }
            }
            Pattern::First(a, b) => format!("({} |> {})", self.pattern(a), self.pattern(b)),
        }
    }

    fn process(&self, p: &Proc, deep: usize, o: &mut String) {
        let pad = "  ".repeat(deep);
        let mut line = |t: String| {
            let _ = writeln!(o, "{pad}{t}");
        };
        let words = |v: &[(Id, Vec<E>)]| {
            let one = |(a, v): &(Id, Vec<E>)| format!("{}({})", self.acts[*a].name, v.iter().map(|e| self.expr(e)).collect::<Vec<_>>().join(", "));
            if v.is_empty() { "tau".to_string() } else { v.iter().map(one).collect::<Vec<_>>().join(" | ") }
        };
        match &p.kind {
            ProcKind::Stop => line("stop".into()),
            ProcKind::Word(v) => line(words(v)),
            ProcKind::Call(i, v) => line(format!("{}({})", self.procs[*i].name, v.iter().map(|e| self.expr(e)).collect::<Vec<_>>().join(", "))),
            ProcKind::Then(a, b) => {
                line("then".into());
                self.process(a, deep + 1, o);
                self.process(b, deep + 1, o);
            }
            ProcKind::Choice(v) => {
                line("choice".into());
                v.iter().for_each(|p| self.process(p, deep + 1, o));
            }
            ProcKind::Sum(v, p) => {
                line(format!("sum {}", self.bound(v)));
                self.process(p, deep + 1, o);
            }
            ProcKind::If(c, a, b) => {
                line(format!("if {}", self.expr(c)));
                self.process(a, deep + 1, o);
                self.process(b, deep + 1, o);
            }
            ProcKind::Both(a, b) => {
                line("both".into());
                self.process(a, deep + 1, o);
                self.process(b, deep + 1, o);
            }
            ProcKind::Under(r, p) => {
                line(format!("under {r:?}"));
                self.process(p, deep + 1, o);
            }
        }
    }

    fn told(&self, t: &Told, o: &mut String) {
        let what = match &t.kind {
            ToldKind::Fact(n, e) => format!("fact {n}: {}", self.expr(e)),
            ToldKind::Carried(n, e) => format!("carried {n}: {}", self.expr(e)),
            ToldKind::Ignored(a, with, when) => format!(
                "ignored {}{}{}",
                self.acts[*a].name,
                with.as_ref().map_or(String::new(), |v| format!("({})", v.iter().map(|p| self.pattern(p)).collect::<Vec<_>>().join(", "))),
                when.as_ref().map_or(String::new(), |e| format!(" when {}", self.expr(e)))
            ),
            ToldKind::Pure(_) => "pure".into(),
            ToldKind::Order(_) => "order".into(),
        };
        let _ = writeln!(o, "  {what} -- {}", t.reason);
    }

    /// What this model takes from outside, in the order it says so: the sorts with no definition and the maps with no
    /// equation. This list is the whole of it: a name that is declared nowhere is a fault.
    pub fn given(&self) -> Vec<String> {
        let sorts = self.sorts.iter().filter(|s| s.cons.is_none()).map(|s| format!("sort {}", s.name));
        let funs = self.funs.iter().filter(|f| f.cases.is_none()).map(|f| {
            let of: Vec<String> = f.params.iter().map(|s| self.sort(s)).collect();
            let arrow = if of.is_empty() { "" } else { " -> " };
            format!("map {}: {}{arrow}{}", f.name, of.join(" # "), self.sort(&f.result))
        });
        sorts.chain(funs).collect()
    }
}
