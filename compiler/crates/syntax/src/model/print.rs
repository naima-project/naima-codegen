//! From the tree of a model back to mCRL2, with every bracket: how the tree groups is then in plain sight, for a reader and
//! for the tools.
use super::tree::*;
use crate::show::{after, join, list, some, Show};
use std::fmt::{self, Display, Formatter};
use text::lex::Note;

pub fn file(f: &File) -> String {
    f.parts.iter().map(|p| format!("{}{}", notes(&p.notes), p.kind)).collect()
}

pub fn notes(v: &[Note]) -> impl Display + '_ {
    join(v, "", |n, f| {
        let blank = if n.rest.is_empty() || n.rest.starts_with(':') { "" } else { " " };
        writeln!(f, "%! {}{blank}{}", n.word, n.rest)
    })
}

impl Display for PartKind {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            PartKind::Sorts(n) => writeln!(f, "sort {};", list(n, ", ")),
            PartKind::Sort(n, s) => writeln!(f, "sort {n} = {s};"),
            PartKind::Cons(v) => writeln!(f, "cons {v};"),
            PartKind::Map(v) => writeln!(f, "map {v};"),
            PartKind::Glob(v) => writeln!(f, "glob {};", list(v, ", ")),
            PartKind::Act(n, s) => writeln!(f, "act {}{};", list(n, ", "), some(s, ": ", factors(s), "")),
            PartKind::Proc(n, v, p) => writeln!(f, "proc {n}{} ={};", some(v, "(", list(v, ", "), ")"), body(p)),
            PartKind::Init(p) => writeln!(f, "init{};", body(p)),
            PartKind::Eqns(v, es) => {
                write!(f, "{}eqn\n{}", some(v, "var ", list(v, ", "), ";\n"), list(es, ""))
            }
        }
    }
}

impl Display for Equation {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}  ", notes(&self.notes))?;
        if let Some(w) = &self.when {
            write!(f, "{w} -> ")?;
        }
        writeln!(f, "{} = {};", self.left, self.right)
    }
}

impl Display for Vars {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}: {}", list(&self.names, ", "), self.sort)
    }
}

impl Display for Sort {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match &self.kind {
            SortKind::Name(n) => f.write_str(n),
            SortKind::Of(w, s) => write!(f, "{w}({s})"),
            SortKind::Struct(v) => write!(f, "struct {}", list(v, " | ")),
            SortKind::Arrow(a, b) => write!(f, "{} -> {b}", factors(a)),
        }
    }
}

impl Display for Constructor {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let field = |(n, s): &(_, _), f: &mut Formatter| match n {
            Some(n) => write!(f, "{n}: {s}"),
            None => write!(f, "{s}"),
        };
        write!(f, "{}{}{}", self.name, some(&self.fields, "(", join(&self.fields, ", ", field), ")"), after("?", &self.ask))
    }
}

/// `A # B`, with what is not one word in brackets.
fn factors(v: &[Sort]) -> impl Display + '_ {
    join(v, " # ", |s, f| match s.kind {
        SortKind::Arrow(..) | SortKind::Struct(_) => write!(f, "({s})"),
        _ => write!(f, "{s}"),
    })
}

impl Display for Expr {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match &self.kind {
            ExprKind::Name(n) | ExprKind::Number(n) => f.write_str(n),
            ExprKind::List(v) => write!(f, "[{}]", list(v, ", ")),
            ExprKind::Set(v) => write!(f, "{{{}}}", list(v, ", ")),
            ExprKind::Bag(v) if v.is_empty() => f.write_str("{:}"),
            ExprKind::Bag(v) => write!(f, "{{{}}}", join(v, ", ", |(e, n), f| write!(f, "{e}: {n}"))),
            ExprKind::Such(n, s, e) => write!(f, "{{{n}: {s} | {e}}}"),
            ExprKind::Prefix(op, e) => write!(f, "{op}{}", part(e)),
            ExprKind::Chain(a, v) => write!(f, "{}{}", part(a), join(v, "", |(op, b), f| write!(f, " {op} {}", part(b)))),
            ExprKind::Bind(b, v, e) => write!(f, "{} {} . {}", b.text(), list(v, ", "), part(e)),
            ExprKind::Where(e, v) => write!(f, "{} whr {} end", part(e), join(v, ", ", |(n, e), f| write!(f, "{n} = {e}"))),
            ExprKind::Apply(g, v) => write!(f, "{}({})", part(g), list(v, ", ")),
            ExprKind::Update(g, k, v) => write!(f, "{}[{k} -> {v}]", part(g)),
        }
    }
}

/// In brackets, unless nothing could take a piece of it.
fn part(e: &Expr) -> impl Display + '_ {
    Show(move |f: &mut Formatter| match e.kind {
        ExprKind::Prefix(..) | ExprKind::Chain(..) | ExprKind::Bind(..) | ExprKind::Where(..) => write!(f, "({e})"),
        _ => write!(f, "{e}"),
    })
}

/// The process of a declaration: one alternative on each line.
fn body(p: &Proc) -> impl Display + '_ {
    Show(move |f: &mut Formatter| match &p.kind {
        ProcKind::Chain("+", v) if p.notes.is_empty() => alternatives(v, f),
        _ => write!(f, "\n{}    {}", notes(&p.notes), p.kind),
    })
}

fn alternatives(v: &[Proc], f: &mut Formatter) -> fmt::Result {
    for (i, p) in v.iter().enumerate() {
        write!(f, "\n{}{}{}", notes(&p.notes), if i > 0 { "  + " } else { "    " }, closed(p))?;
    }
    Ok(())
}

impl Display for ProcKind {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            ProcKind::Delta => f.write_str("delta"),
            ProcKind::Tau => f.write_str("tau"),
            ProcKind::Named(n, v) => write!(f, "{n}{}", some(v, "(", list(v, ", "), ")")),
            ProcKind::Call(n, v) => write!(f, "{n}({})", join(v, ", ", |(n, e), f| write!(f, "{n} = {e}"))),
            ProcKind::Chain(op, v) => write!(f, "{}", join(v, &format!(" {op} "), |p, f| write!(f, "{}", inner(p)))),
            ProcKind::Sum(v, p) => write!(f, "sum {} . {}", list(v, ", "), inner(p)),
            ProcKind::Dist(v, e, p) => write!(f, "dist {}[{e}] . {}", list(v, ", "), inner(p)),
            ProcKind::If(c, p, None) => write!(f, "({c}) -> {}", inner(p)),
            ProcKind::If(c, p, Some(q)) => write!(f, "({c}) -> {} <> {}", inner(p), inner(q)),
            ProcKind::At(p, t) => write!(f, "{} @ ({t})", inner(p)),
            ProcKind::Block(v, p) => write!(f, "block({{{}}}, {})", list(v, ", "), whole(p)),
            ProcKind::Hide(v, p) => write!(f, "hide({{{}}}, {})", list(v, ", "), whole(p)),
            ProcKind::Allow(v, p) => write!(f, "allow({{{}}}, {})", join(v, ", ", |m, f| write!(f, "{}", list(m, " | "))), whole(p)),
            ProcKind::Rename(v, p) => write!(f, "rename({{{}}}, {})", join(v, ", ", |(a, b), f| write!(f, "{a} -> {b}")), whole(p)),
            ProcKind::Comm(v, p) => write!(f, "comm({{{}}}, {})", join(v, ", ", |(m, b), f| write!(f, "{} -> {b}", list(m, " | "))), whole(p)),
        }
    }
}

/// Where a whole process may stand: with its notes, each on a line of its own.
fn whole(p: &Proc) -> impl Display + '_ {
    Show(move |f: &mut Formatter| if p.notes.is_empty() { unnoted(p, f) } else { writeln!(f, "{}", body(p)) })
}

/// A process whose own notes are said, or are none; those of its alternatives are not said yet.
fn unnoted(p: &Proc, f: &mut Formatter) -> fmt::Result {
    match &p.kind {
        ProcKind::Chain("+", v) if v.iter().any(|p| !p.notes.is_empty()) => {
            alternatives(v, f)?;
            f.write_str("\n")
        }
        k => write!(f, "{k}"),
    }
}

/// Where a piece of a process stands.
fn inner(p: &Proc) -> impl Display + '_ {
    Show(move |f: &mut Formatter| if p.notes.is_empty() { write!(f, "{}", closed(p)) } else { write!(f, "({})", whole(p)) })
}

fn closed(p: &Proc) -> impl Display + '_ {
    Show(move |f: &mut Formatter| match p.kind {
        ProcKind::Chain(..) | ProcKind::Sum(..) | ProcKind::Dist(..) | ProcKind::If(..) | ProcKind::At(..) => {
            f.write_str("(")?;
            unnoted(p, f)?;
            f.write_str(")")
        }
        _ => write!(f, "{}", p.kind),
    })
}
