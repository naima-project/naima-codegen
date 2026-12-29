//! From the tree of a wiring back to its text, a line for each line, with every bracket.
use super::tree::*;
use crate::model::print::notes;
use crate::show::{after, join, list, some, Show};
use std::fmt::{self, Display, Formatter};

pub fn file(f: &File) -> String {
    f.lines.iter().map(|l| format!("{}{}\n", notes(&l.notes), l.kind)).collect()
}

impl Display for LineKind {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            LineKind::Models(p) => write!(f, "models {p}"),
            LineKind::Prompt => f.write_str("prompt"),
            LineKind::Sort(n, s) => write!(f, "sort {n} = {s}"),
            LineKind::Rust(n, t, w) => write!(f, "rust {n} = {t}{w}"),
            LineKind::Alias(a, b) => write!(f, "alias {a} = {b}"),
            LineKind::Declare(Word::Event, n, p, t, v) => write!(f, "event {n}{p}{}{}", after(": ", t), after(" when ", v)),
            LineKind::Declare(word, n, p, t, v) => write!(f, "{} {n}{p}{}{}", word.text(), after(": ", t), after(" = ", v)),
            LineKind::Ask { name, params, answer, ty, when, fails } => {
                write!(f, "ask {name}{params}{}{}{}{}", after(": ", answer), after(": ", ty), after(" when ", when), after(" else ", fails))
            }
            LineKind::Machine { name, keys, folder, process } => write!(f, "{name}{} = {folder}.{process}", some(keys, "[", list(keys, ", "), "]")),
            LineKind::Part { far, name, keys, folder } => write!(f, "{}{name}{} = {folder}", if *far { "far " } else { "" }, some(keys, "[", list(keys, ", "), "]")),
            LineKind::Through { name, folder } => write!(f, "through {name} = {folder}"),
            LineKind::Route { left, targets: v } => write!(f, "{} ->{}", list(left, ", "), some(v, " ", targets(v), "")),
        }
    }
}

impl Display for Written {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Written::Plain => Ok(()),
            Written::Opaque => f.write_str(" opaque"),
            Written::As(v) => write!(f, ": {}", join(v, " | ", |(a, b), f| write!(f, "{} = {b}", part(a)))),
        }
    }
}

impl Display for Param {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}{}{}{}{}", if self.own { "own " } else { "" }, if self.mutable { "mut " } else { "" }, self.name, after(": ", &self.ty), after(" = ", &self.value))
    }
}

impl Display for Params {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        if self.square {
            return write!(f, "[{}]", list(&self.all, ", "));
        }
        write!(f, "{}", some(&self.all, "(", list(&self.all, ", "), ")"))
    }
}

impl Display for Use {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let by = if self.path.is_empty() { "" } else { "::" };
        write!(f, "{}", list(&self.path, "::"))?;
        match &self.end {
            UseEnd::Here => Ok(()),
            UseEnd::As(n) => write!(f, " as {n}"),
            UseEnd::All => write!(f, "{by}*"),
            UseEnd::Some(v) => write!(f, "{by}{{{}}}", list(v, ", ")),
        }
    }
}

impl Display for Left {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match &self.answer {
            Some(a) => write!(f, "{} = {}", self.word, part(a)),
            None => write!(f, "{}", self.word),
        }
    }
}

fn targets(v: &[Target]) -> impl Display + '_ {
    join(v, "; ", |t, f| write!(f, "{}{}", t.kind, list(&t.mods, "")))
}

impl Display for TargetKind {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            TargetKind::Out(t) => write!(f, "out{}", after(" ", t)),
            TargetKind::Then(t) => write!(f, "then {t}"),
            TargetKind::Tell(t) => write!(f, "{t}"),
            TargetKind::Set(a, sign, b) => write!(f, "{a} {sign} {}", part(b)),
            TargetKind::Gone(a) => write!(f, "{a} = none"),
            TargetKind::New(a, None) => write!(f, "{a} = new"),
            TargetKind::New(a, Some(v)) => write!(f, "{a} = new({})", list(v, ", ")),
        }
    }
}

impl Display for Mod {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Mod::For(p, t) => write!(f, " for {} in {}", part(p), part(t)),
            Mod::When(t) => write!(f, " when {}", part(t)),
        }
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match &self.kind {
            // A point before a name is a mark of the compiler: `.f` was written `words.f`.
            TermKind::Name(n) => f.write_str(n.strip_prefix('.').unwrap_or(n)),
            TermKind::Number(n) | TermKind::Text(n) => f.write_str(n),
            TermKind::Path(t) => path(t, "::<", f),
            TermKind::Tuple(v) => write!(f, "({})", list(v, ", ")),
            TermKind::List(v) => write!(f, "[{}]", list(v, ", ")),
            TermKind::Set(v) => write!(f, "{{{}}}", list(v, ", ")),
            TermKind::All(true, t, m) => write!(f, "[{}{}]", part(t), list(m, "")),
            TermKind::All(false, t, m) => write!(f, "{{{}{}}}", part(t), list(m, "")),
            TermKind::Call(g, v) => write!(f, "{}({})", part(g), list(v, ", ")),
            TermKind::Index(g, v) => write!(f, "{}[{}]", part(g), list(v, ", ")),
            TermKind::Field(t, maybe, n) => write!(f, "{}{}{n}", part(t), if *maybe { "?." } else { "." }),
            TermKind::Is(t, n) => write!(f, "{} is {n}", part(t)),
            TermKind::Make(g, v) => write!(f, "{g}{{{}}}", join(v, ", ", |(n, t), f| write!(f, "{n}: {t}"))),
            TermKind::Prefix(p, t) => write!(f, "{p}{}{}", if p.ends_with(|c: char| c.is_alphabetic()) { " " } else { "" }, part(t)),
            TermKind::Chain(a, v) => write!(f, "{}{}", part(a), join(v, "", |(sign, b), f| write!(f, " {sign} {}", part(b)))),
            TermKind::Let(p, a, b) => write!(f, "let {} = {} in {b}", part(p), part(a)),
            TermKind::By(n, t) => write!(f, "by {n}: {t}"),
            TermKind::If(c, a, b) => write!(f, "{} if {} else {b}", part(a), part(c)),
            TermKind::Answer(t, how) => write!(f, "{}{how}", part(t)),
            TermKind::Closure(p, t) => write!(f, "|{}| {t}", list(p, ", ")),
            TermKind::Every => f.write_str("*"),
            TermKind::Cast(t, y) => write!(f, "{} as {}", part(t), closed(y)),
            TermKind::Repeat(t, n) => write!(f, "[{t}; {n}]"),
        }
    }
}

impl Display for Failing {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Failing::On => f.write_str("?"),
            Failing::Never => f.write_str("!"),
            Failing::None => f.write_str(" or none"),
            Failing::But(e) => write!(f, " but {}", part(e)),
        }
    }
}

/// In brackets, unless nothing could take a piece of it.
fn part(t: &Term) -> impl Display + '_ {
    Show(move |f: &mut Formatter| match t.kind {
        TermKind::Prefix(..) | TermKind::Chain(..) | TermKind::Is(..) | TermKind::Let(..) | TermKind::By(..) | TermKind::If(..) => write!(f, "({t})"),
        TermKind::Closure(..) | TermKind::Cast(..) | TermKind::Answer(_, Failing::None | Failing::But(_)) => write!(f, "({t})"),
        _ => write!(f, "{t}"),
    })
}

/// `sharp` opens what a step of the path is given: `<`, and `::<` in a term.
fn path(t: &Ty, sharp: &str, f: &mut Formatter) -> fmt::Result {
    let TyKind::Path(v) = &t.kind else { return write!(f, "{t}") };
    for s in v {
        write!(f, "{}{}", s.by, s.name)?;
        match &s.args {
            Args::None => {}
            Args::Sharp(v) => write!(f, "{sharp}{}>", list(v, ", "))?,
            Args::Round(v) => write!(f, "({})", list(v, ", "))?,
        }
    }
    Ok(())
}

impl Display for Ty {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match &self.kind {
            TyKind::Path(_) => path(self, "<", f),
            TyKind::Sort(n) | TyKind::Life(n) => f.write_str(n),
            TyKind::Ref(l, mutable, t) => {
                write!(f, "&{}{}{}", Show(|f: &mut Formatter| l.as_ref().map_or(Ok(()), |l| write!(f, "{l} "))), if *mutable { "mut " } else { "" }, closed(t))
            }
            TyKind::Tuple(v) => write!(f, "({})", list(v, ", ")),
            TyKind::Slice(t) => write!(f, "[{t}]"),
            TyKind::Array(t, n) => write!(f, "[{t}; {n}]"),
            TyKind::Bounds("", v) => write!(f, "{}", list(v, " + ")),
            TyKind::Bounds(w, v) => write!(f, "{w} {}", list(v, " + ")),
            TyKind::Arrow(a, b) => write!(f, "{} -> {b}", join(a, " # ", |t, f| write!(f, "{}", closed(t)))),
            TyKind::Bounded(n, t) => write!(f, "{n}: {t}"),
            TyKind::Equal(n, t) => write!(f, "{n} = {t}"),
            TyKind::Either(v) => write!(f, "{}", join(v, " | ", |t, f| write!(f, "{}", closed(t)))),
            TyKind::Record(v) => {
                write!(f, "{{ {} }}", join(v, "; ", |(read, n, t), f| write!(f, "{}{n}: {t}", if *read { "readonly " } else { "" })))
            }
            TyKind::Many(t) => write!(f, "{}[]", closed(t)),
        }
    }
}

fn closed(t: &Ty) -> impl Display + '_ {
    Show(move |f: &mut Formatter| match t.kind {
        TyKind::Arrow(..) | TyKind::Bounds(..) | TyKind::Either(_) => write!(f, "({t})"),
        _ => write!(f, "{t}"),
    })
}
