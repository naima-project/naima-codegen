//! Terms for people: each as short as it can be said.
use super::*;

impl Terms<'_> {
    pub fn show(&self, t: Term) -> String {
        match &self.node[t] {
            Node::Free(_, n) => n.clone(),
            Node::Bool(b) => b.to_string(),
            Node::Num(n) => format!("{}{}", if n.below { "-" } else { "" }, n.size),
            Node::Bind(by, vars, b, _) => self.show_body(*by, vars, &b.0),
            Node::App(f, v) => self.show_form(f, v),
        }
    }
    fn show_all(&self, v: &[Term]) -> String {
        v.iter().map(|t| self.show(*t)).collect::<Vec<_>>().join(", ")
    }

    fn show_body(&self, by: Binder, vars: &[Id], b: &E) -> String {
        let vars = vars.iter().map(|i| self.var_of(*i).0.as_str()).collect::<Vec<_>>().join(", ");
        let b = without_numbers(&self.core.expr(b));
        match by {
            Binder::Some => format!("exists {vars} . {b}"),
            Binder::Such => format!("{{{vars} | {b}}}"),
            Binder::Map => format!("lambda {vars} . {b}"),
        }
    }

    fn show_form(&self, f: &Form, v: &[Term]) -> String {
        match (f, v) {
            (Form::Con(s, k), v) => named(&self.con_name(*s, *k), &self.show_all(v)),
            (Form::Field(at), [e]) => format!("{}({})", self.field_name(at[0], *e), self.show(*e)),
            (Form::Made(by), [e]) => format!("{} is made by {}", self.show(*e), self.made_name(by, *e)),
            (Form::Fun(i), v) => named(&self.core.funs[*i].name, &self.show_all(v)),
            (Form::If, v) => format!("if({})", self.show_all(v)),
            (Form::Cast, [a]) => self.show(*a),
            (Form::At, [m, k @ ..]) => format!("{}({})", self.show(*m), self.show_all(k)),
            (Form::Put, [m, k @ .., x]) => format!("{}[{} -> {}]", self.show(*m), self.show_all(k), self.show(*x)),
            (Form::Set, v) => format!("{{{}}}", self.show_all(v)),
            (Form::Nil, _) => "[]".into(),
            (Form::Rows, [m]) => format!("the rows of {}", self.show(*m)),
            (Form::Some(k, _), _) => if *k == 0 { "some".into() } else { format!("some{}", k + 1) },
            (Form::Op(op), [a, b]) => show_sign(*op, &self.show(*a), &self.show(*b)),
            (Form::Op(Op::Not), [a]) => format!("!({})", self.show(*a)),
            (Form::Op(Op::Size), [a]) => format!("#{}", self.show(*a)),
            (Form::Op(op), [a]) => format!("{}({})", format!("{op:?}").to_lowercase(), self.show(*a)),
            (f, v) => format!("{f:?}({})", self.show_all(v)).to_lowercase(),
        }
    }

    fn con_name(&self, s: Id, k: usize) -> String {
        self.core.sorts[s].cons.as_ref().map_or("?".into(), |c| c[k].name.clone())
    }
    fn field_name(&self, (k, j): (usize, usize), e: Term) -> String {
        let name = if let Sort::Name(s) = &self.sort[e] { self.core.sorts[*s].cons.as_ref().and_then(|c| c[k].fields[j].0.clone()) } else { None };
        name.unwrap_or(format!("field{}", j + 1))
    }
    fn made_name(&self, by: &[usize], e: Term) -> String {
        let Sort::Name(s) = &self.sort[e] else { return String::new() };
        if self.core.sorts[*s].cons.is_none() { String::new() } else { by.iter().map(|k| self.con_name(*s, *k)).collect::<Vec<_>>().join(" or ") }
    }
}

fn named(name: &str, with: &str) -> String {
    if with.is_empty() { name.into() } else { format!("{name}({with})") }
}

/// `x~12` as `x`: the numbers tell variables apart, and here nobody asks.
fn without_numbers(s: &str) -> String {
    let mut parts = s.split('~');
    let first = parts.next().unwrap_or("").to_string();
    parts.fold(first, |o, s| o + s.trim_start_matches(|c: char| c.is_ascii_digit()))
}

fn show_sign(op: Op, a: &str, b: &str) -> String {
    let sign = match op {
        Op::Equal => "==",
        Op::Less => "<",
        Op::AtMost => "<=",
        Op::And | Op::Or => return format!("({a} {} {b})", if op == Op::And { "&&" } else { "||" }),
        Op::Add | Op::Union => "+",
        Op::Take | Op::Minus => "-",
        Op::Times | Op::Meet => "*",
        Op::In => "in",
        Op::First => "|>",
        Op::Last => "<|",
        Op::Join => "++",
        _ => return format!("{}({a}, {b})", format!("{op:?}").to_lowercase()),
    };
    format!("{a} {sign} {b}")
}
