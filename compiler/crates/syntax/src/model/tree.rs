//! What an mCRL2 file says, with nothing resolved: names are not yet sorts, actions or processes.
use std::collections::BTreeSet;
use text::cursor::Name;
use text::lex::Note;
use text::source::Span;

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct File {
    pub parts: Vec<Part>,
}

impl File {
    /// `sort A;` is taken away for these sorts: they are defined elsewhere in the file, or no longer spoken of.
    pub fn undeclare(&mut self, sorts: &BTreeSet<&str>) {
        for p in &mut self.parts {
            if let PartKind::Sorts(v) = &mut p.kind {
                v.retain(|n| !sorts.contains(&*n.text));
            }
        }
        self.parts.retain(|p| !matches!(&p.kind, PartKind::Sorts(v) if v.is_empty()));
    }
}

/// One declaration, without the word of its section. Equations keep the variables of their section.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    pub span: Span,
    pub notes: Vec<Note>,
    pub kind: PartKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PartKind {
    /// `sort A, B;`
    Sorts(Vec<Name>),
    /// `sort A = B;`
    Sort(Name, Sort),
    Cons(Vars),
    Map(Vars),
    Glob(Vec<Vars>),
    Eqns(Vec<Vars>, Vec<Equation>),
    /// `act a, b: S # T;`
    Act(Vec<Name>, Vec<Sort>),
    Proc(Name, Vec<Vars>, Proc),
    Init(Proc),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vars {
    pub names: Vec<Name>,
    pub sort: Sort,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Equation {
    pub span: Span,
    pub notes: Vec<Note>,
    pub when: Option<Expr>,
    pub left: Expr,
    pub right: Expr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sort {
    pub span: Span,
    pub kind: SortKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SortKind {
    /// A sort by its name; `Bool`, `Pos`, `Nat`, `Int` and `Real` too.
    Name(String),
    /// `List(S)`, `Set`, `Bag`, `FSet`, `FBag`
    Of(&'static str, Box<Sort>),
    Struct(Vec<Constructor>),
    /// `A # B -> C`
    Arrow(Vec<Sort>, Box<Sort>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constructor {
    pub name: Name,
    pub fields: Vec<(Option<Name>, Sort)>,
    pub ask: Option<Name>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub span: Span,
    pub kind: ExprKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binder {
    Lambda,
    Exists,
    Forall,
}

impl Binder {
    pub const ALL: [(Binder, &'static str); 3] = [(Binder::Lambda, "lambda"), (Binder::Exists, "exists"), (Binder::Forall, "forall")];
    pub fn text(self) -> &'static str {
        Binder::ALL[self as usize].1
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    /// A variable, a map, a constructor; `true` and `false` too.
    Name(String),
    Number(String),
    List(Vec<Expr>),
    Set(Vec<Expr>),
    /// `{a: 2, b: 1}`; `{:}` when empty.
    Bag(Vec<(Expr, Expr)>),
    /// `{x: S | e}`
    Such(Name, Sort, Box<Expr>),
    /// `!e`, `-e`, `#e`
    Prefix(&'static str, Box<Expr>),
    /// `a + b - c`: operators of one level in the order written. `ops::right` says from which end they group.
    Chain(Box<Expr>, Vec<(&'static str, Expr)>),
    Bind(Binder, Vec<Vars>, Box<Expr>),
    Where(Box<Expr>, Vec<(Name, Expr)>),
    Apply(Box<Expr>, Vec<Expr>),
    /// `f[k -> v]`
    Update(Box<Expr>, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proc {
    pub span: Span,
    /// On an alternative of a choice, or on a whole process.
    pub notes: Vec<Note>,
    pub kind: ProcKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProcKind {
    Delta,
    Tau,
    /// `a`, `a(1)`, `P(1, 2)`: an action or a process, told apart when names are known.
    Named(Name, Vec<Expr>),
    /// `P(x = 1)`, and `P()` with nothing changed.
    Call(Name, Vec<(Name, Expr)>),
    /// `+`, `||`, `||_`, `<<`, `.` or `|` between two or more.
    Chain(&'static str, Vec<Proc>),
    Sum(Vec<Vars>, Box<Proc>),
    Dist(Vec<Vars>, Expr, Box<Proc>),
    If(Expr, Box<Proc>, Option<Box<Proc>>),
    /// `p @ t`
    At(Box<Proc>, Expr),
    Block(Vec<Name>, Box<Proc>),
    Hide(Vec<Name>, Box<Proc>),
    Allow(Vec<Vec<Name>>, Box<Proc>),
    Rename(Vec<(Name, Name)>, Box<Proc>),
    Comm(Vec<(Vec<Name>, Name)>, Box<Proc>),
}

impl Proc {
    /// The processes that this one is made of, in the order of the text.
    pub fn parts(&self) -> Vec<&Proc> {
        match &self.kind {
            ProcKind::Delta | ProcKind::Tau | ProcKind::Named(..) | ProcKind::Call(..) => vec![],
            ProcKind::Chain(_, v) => v.iter().collect(),
            ProcKind::If(_, a, b) => std::iter::once(&**a).chain(b.as_deref()).collect(),
            ProcKind::Sum(_, p) | ProcKind::Dist(_, _, p) | ProcKind::At(p, _) | ProcKind::Block(_, p) | ProcKind::Hide(_, p) => vec![p],
            ProcKind::Allow(_, p) | ProcKind::Rename(_, p) | ProcKind::Comm(_, p) => vec![p],
        }
    }
    pub fn parts_mut(&mut self) -> Vec<&mut Proc> {
        match &mut self.kind {
            ProcKind::Delta | ProcKind::Tau | ProcKind::Named(..) | ProcKind::Call(..) => vec![],
            ProcKind::Chain(_, v) => v.iter_mut().collect(),
            ProcKind::If(_, a, b) => std::iter::once(&mut **a).chain(b.as_deref_mut()).collect(),
            ProcKind::Sum(_, p) | ProcKind::Dist(_, _, p) | ProcKind::At(p, _) | ProcKind::Block(_, p) | ProcKind::Hide(_, p) => vec![p],
            ProcKind::Allow(_, p) | ProcKind::Rename(_, p) | ProcKind::Comm(_, p) => vec![p],
        }
    }
}

/// How tightly the signs bind, from 1, the loosest. One table for data and one for processes, taken from the language.
pub mod ops {
    pub const PREFIX: u8 = 12;
    pub const BINDER: u8 = 1;
    pub const SUM: u8 = 2;
    pub const COND: u8 = 5;
    pub const AT: u8 = 8;

    pub fn data(op: &str) -> Option<u8> {
        Some(match op {
            "=>" => 2,
            "||" => 3,
            "&&" => 4,
            "==" | "!=" => 5,
            "<" | "<=" | ">" | ">=" | "in" => 6,
            "|>" => 7,
            "<|" => 8,
            "++" => 9,
            "+" | "-" => 10,
            "/" | "div" | "mod" => 11,
            "*" | "." => 12,
            _ => return None,
        })
    }
    pub fn right(level: u8) -> bool {
        matches!(level, 2 | 3 | 4 | 7)
    }
    pub fn process(op: &str) -> Option<u8> {
        Some(match op {
            "+" => 1,
            "||" => 3,
            "||_" => 4,
            "<<" => 6,
            "." => 7,
            "|" => 9,
            _ => return None,
        })
    }
    pub fn process_right(level: u8) -> bool {
        matches!(level, 3 | 4 | 7)
    }
}
