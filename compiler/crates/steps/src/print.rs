//! From the table to text, for people and for comparing two runs.
use crate::plan::{Find, How};
use core_lang::elsewhere::Near;
use crate::table::*;
use core_lang::tree::*;
use std::fmt::Write;
use text::source::Span;

/// Writing into a string cannot fail.
macro_rules! line {
    ($o:expr, $($arg:tt)*) => { let _ = writeln!($o, $($arg)*); };
}

impl Table<'_> {
    /// `at` tells the line of a place in the text.
    pub fn text(&self, at: impl Fn(Span) -> String) -> String {
        let mut o = String::new();
        line!(o, "machine {}", self.core.procs[self.proc].name);
        if let Some(v) = &self.start {
            let v = self.set(&self.places[0].vars, v);
            line!(o, "begins with {}", if v.is_empty() { "nothing to remember".into() } else { v.join(", ") });
        }
        for p in &self.places {
            let v: Vec<String> = p.vars.iter().map(|i| format!("{}: {}", self.name(*i), self.core.sort(&self.core.vars[*i].1))).collect();
            line!(o, "\nplace {}({})", p.name, v.join(", "));
            self.steps[p.steps.clone()].iter().for_each(|s| self.step(s, at(s.span), &mut o));
        }
        o
    }

    fn step(&self, s: &Step, at: String, o: &mut String) {
        let needs: Vec<String> = s.needs.iter().map(|k| (k + 1).to_string()).collect();
        let needs = if needs.is_empty() { String::new() } else { format!(", asked with value {}", needs.join(" and ")) };
        line!(o, "  {} {}{needs}    {at}", format!("{:?}", s.by).to_lowercase(), self.word(&s.word));
        for i in &s.path {
            match i {
                Item::Choose { finds, .. } => finds.iter().for_each(|f| {
                    line!(o, "    {}", self.find(f));
                }),
                Item::When(c, is) => {
                    line!(o, "    if {}{}", if *is { "" } else { "not " }, self.core.expr(c));
                }
                Item::Let(v, e) => {
                    line!(o, "    {} is {}", self.names(v), self.terms(e));
                }
            }
        }
        self.then(&s.then, 2, o);
    }

    pub fn find(&self, f: &Find) -> String {
        let e = |e: &E| self.core.expr(e);
        let sort = |i: &Id| self.core.sort(&self.core.vars[*i].1);
        match f {
            Find::Test(c) => format!("if {}", e(c)),
            Find::Came(k, a) => format!("{} is value {} of the word", e(a), k + 1),
            Find::Asked(k, a) => format!("{} is value {} of the question, if given", e(a), k + 1),
            Find::Each { how: How::In, of, from } => format!("{} in {}", e(of), e(from)),
            Find::Each { how: How::Equal, of, from } => format!("{} is {}", e(of), e(from)),
            Find::Each { how: How::Less, of, from } => format!("{} from 0 to before {}", e(of), e(from)),
            Find::Each { how: How::AtMost, of, from } => format!("{} from 0 to {}", e(of), e(from)),
            Find::Some(v) => format!("with some {}", self.names(v)),
            Find::All(i) => format!("{} is any {}", self.name(*i), sort(i)),
            Find::Near(i, near, far) => {
                let key = |n: &Near| match n {
                    Near::Is(a) => e(a),
                    Near::In(a) => format!("one in {}", e(a)),
                    Near::Rows(a, _) => format!("a row of {}", e(a)),
                };
                format!("{} is {}, where for any other not {}", self.name(*i), near.iter().map(key).collect::<Vec<_>>().join(" or "), e(far))
            }
            Find::Either(v) => {
                let side = |v: &Vec<Find>| format!("({})", v.iter().map(|f| self.find(f)).collect::<Vec<_>>().join("; "));
                v.iter().map(side).collect::<Vec<_>>().join(" or ")
            }
            Find::Endless(i) => format!("{} IS ANY {}, WITHOUT END", self.name(*i), sort(i)),
        }
    }

    fn then(&self, t: &Then, deep: usize, o: &mut String) {
        let pad = "  ".repeat(deep);
        match t {
            Then::Say(_, w, t) => {
                line!(o, "{pad}says {}", self.word(w));
                self.then(t, deep, o);
            }
            Then::If(c, a, b) => {
                line!(o, "{pad}if {}", self.core.expr(c));
                self.then(a, deep + 1, o);
                line!(o, "{pad}else");
                self.then(b, deep + 1, o);
            }
            Then::Go(k, v) => {
                let p = &self.places[*k];
                let (vars, new): (Vec<Id>, Vec<E>) = p.vars.iter().zip(v).filter(|(i, e)| !matches!(e.kind, Kind::Var(j) if j == **i)).map(|(i, e)| (*i, e.clone())).unzip();
                line!(o, "{pad}goes to {}{}", p.name, if new.is_empty() { String::new() } else { format!(" with {}", self.set(&vars, &new).join(", ")) });
            }
            Then::End => {
                line!(o, "{pad}ends");
            }
        }
    }

    fn word(&self, w: &Word) -> String {
        w.as_ref().map_or("tau".into(), |(a, v)| format!("{}({})", self.core.acts[*a].name, self.terms(v)))
    }
    fn terms(&self, v: &[E]) -> String {
        v.iter().map(|e| self.core.expr(e)).collect::<Vec<_>>().join(", ")
    }
    fn name(&self, i: Id) -> String {
        format!("{}~{i}", self.core.vars[i].0)
    }
    fn names(&self, v: &[Id]) -> String {
        v.iter().map(|i| self.name(*i)).collect::<Vec<_>>().join(", ")
    }
    fn set(&self, vars: &[Id], v: &[E]) -> Vec<String> {
        vars.iter().zip(v).map(|(i, e)| format!("{} = {}", self.name(*i), self.core.expr(e))).collect()
    }
}
