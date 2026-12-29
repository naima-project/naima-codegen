//! From CORE back to mCRL2: sorts and terms as its tools read them, every bracket written.
use crate::tree::*;
use crate::walk::conjuncts;
use std::collections::HashMap;

/// What stands for each variable: its name there, or the term that it is.
pub type Names = HashMap<Id, String>;

impl Core {
    /// `Wide` is the same sort for mCRL2 as the one it is made of.
    pub fn mcrl2_sort(&self, s: &Sort) -> String {
        match s {
            Sort::Num(Num { low, .. }) => format!("{low:?}"),
            Sort::List(e) => format!("List({})", self.mcrl2_sort(e)),
            Sort::Set(e, finite) => format!("{}({})", if *finite { "FSet" } else { "Set" }, self.mcrl2_sort(e)),
            Sort::Map(a, r) => format!("({} -> {})", a.iter().map(|s| self.mcrl2_sort(s)).collect::<Vec<_>>().join(" # "), self.mcrl2_sort(r)),
            Sort::Any | Sort::Bool | Sort::Name(_) => self.sort(s),
        }
    }

    /// `x'7: S, y'8: T`, and the names that these variables have from now on.
    pub fn mcrl2_bound(&self, v: &[Id], names: &Names) -> (String, Names) {
        let mut names = names.clone();
        let mut bound = vec![];
        for i in v {
            let (name, sort) = &self.vars[*i];
            let name = format!("{name}'{i}");
            bound.push(format!("{name}: {}", self.mcrl2_sort(sort)));
            names.insert(*i, name);
        }
        (bound.join(", "), names)
    }

    pub fn mcrl2_all(&self, v: &[E], names: &Names) -> String {
        v.iter().map(|e| self.mcrl2(e, names)).collect::<Vec<_>>().join(", ")
    }

    /// The name that a field has now: the term has that of its text.
    fn field(&self, s: &Sort, at: &[(usize, usize)]) -> Option<&String> {
        let (Sort::Name(i), [(k, f), ..]) = (s, at) else { return None };
        self.sorts[*i].cons.as_ref()?[*k].fields[*f].0.as_ref()
    }

    pub fn mcrl2(&self, e: &E, names: &Names) -> String {
        let of = |e: &E| self.mcrl2(e, names);
        let call = |name: &str, v: &[E]| if v.is_empty() { name.to_string() } else { format!("{name}({})", self.mcrl2_all(v, names)) };
        let under = |v: &[Id], open: &str, b: &E| {
            let (bound, names) = self.mcrl2_bound(v, names);
            format!("({open} {bound} . {})", self.mcrl2(b, &names))
        };
        match &e.kind {
            Kind::Var(i) => names.get(i).cloned().unwrap_or_else(|| self.vars[*i].0.clone()),
            Kind::Bool(b) => b.to_string(),
            Kind::Num(n) => n.to_string(),
            Kind::List(v) => format!("[{}]", self.mcrl2_all(v, names)),
            Kind::Set(v) => format!("{{{}}}", self.mcrl2_all(v, names)),
            Kind::Con(s, k, v) => call(self.sorts[*s].cons.as_ref().map_or("", |c| &c[*k].name), v),
            Kind::Field(at, e, n) => format!("{}({})", self.field(&e.sort, at).unwrap_or(n), of(e)),
            Kind::Made(_, e, n) => format!("{n}({})", of(e)),
            Kind::Call(f, v) => call(&self.funs[*f].name, v),
            Kind::Op(op, v) => self.mcrl2_sign(*op, v, &e.sort, names),
            Kind::Cast(a) => cast(of(a), &a.sort, &e.sort),
            Kind::If(c, a, b) => format!("if({}, {}, {})", of(c), of(a), of(b)),
            Kind::Let(v, a, b) => {
                let (_, inner) = self.mcrl2_bound(&[*v], names);
                format!("({} whr {} = {} end)", self.mcrl2(b, &inner), inner[v], of(a))
            }
            Kind::Some(v, b) => under(v, "exists", b),
            Kind::Map(v, b) => under(v, "lambda", b),
            Kind::Such(v, b) => {
                let (bound, inner) = self.mcrl2_bound(&[*v], names);
                let all = format!("{{ {bound} | {} }}", self.mcrl2(b, &inner));
                // Written so, a set has no end for the tools; met with one that has, it has one.
                match (&e.sort, conjuncts(b).first().map(|c| &c.kind)) {
                    (Sort::Set(_, true), Some(Kind::Op(Op::In, w))) => format!("({} * {all})", of(&w[1])),
                    _ => all,
                }
            }
            Kind::At(f, v) => format!("({})({})", of(f), self.mcrl2_all(v, names)),
            Kind::Put(f, k, v) => format!("({})[{} -> {}]", of(f), self.mcrl2_all(k, names), of(v)),
        }
    }

    fn mcrl2_sign(&self, op: Op, v: &[E], sort: &Sort, names: &Names) -> String {
        let said: Vec<String> = v.iter().map(|e| self.mcrl2(e, names)).collect();
        let text = match (sign(op), &said[..]) {
            (Sign::Before(s), _) => format!("{s}({})", said.join(", ")),
            (Sign::Between(s), [a, b]) => format!("({a} {s} {b})"),
            (Sign::Between(s), _) => said.join(s),
        };
        // The tools have a difference in `Int`, whatever it is made of.
        if op == Op::Take { cast(text, &INT, sort) } else { text }
    }
}

enum Sign {
    Before(&'static str),
    Between(&'static str),
}

fn sign(op: Op) -> Sign {
    use Sign::*;
    match op {
        Op::Equal => Between("=="),
        Op::Less => Between("<"),
        Op::AtMost => Between("<="),
        Op::Not => Before("!"),
        Op::And => Between("&&"),
        Op::Or => Between("||"),
        Op::Add | Op::Union => Between("+"),
        Op::Take | Op::Minus => Between("-"),
        Op::Times | Op::Meet => Between("*"),
        Op::Div => Between("div"),
        Op::Mod => Between("mod"),
        Op::Max => Before("max"),
        Op::Min => Before("min"),
        Op::Size => Before("#"),
        Op::In => Between("in"),
        Op::First => Between("|>"),
        Op::Last => Between("<|"),
        Op::Join => Between("++"),
        Op::Nth => Between("."),
        Op::Head => Before("head"),
        Op::Tail => Before("tail"),
        Op::End => Before("rhead"),
        Op::Front => Before("rtail"),
        Op::Pick => Before("pick"),
    }
}

/// A number in another sort by the function that has the name of both; the other casts are done by the tools alone.
pub fn cast(text: String, from: &Sort, to: &Sort) -> String {
    match (from, to) {
        (Sort::Num(a), Sort::Num(b)) if a.low != b.low => format!("{:?}2{:?}({text})", a.low, b.low),
        _ => text,
    }
}
