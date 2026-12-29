//! The tree of a wiring: what it says, with nothing resolved. A name is not yet a machine, a table, an event or a function: that needs the other files.
use crate::model::tree::Sort;
use text::cursor::Name;
use text::lex::Note;
use text::source::Span;

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct File {
    pub lines: Vec<Line>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
    pub span: Span,
    pub notes: Vec<Note>,
    pub kind: LineKind,
}

/// A path of files or folders, or the path of a program's module, as one word.
pub type Path = Name;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LineKind {
    Models(Path),
    // How it runs.
    Prompt,
    // Types.
    Sort(Name, Sort),
    /// `rust N = TYPE`
    Rust(Name, Ty, Written),
    /// `alias folder.S = S`
    Alias(Ty, Ty),
    // Names with a type.
    /// The term is the value, or the first one; of an event, what the program promises when it tells it.
    Declare(Word, Name, Params, Option<Ty>, Option<Term>),
    /// `ask n(x: S): y: T when p else event(x)`
    Ask { name: Name, params: Params, answer: Option<Name>, ty: Option<Ty>, when: Option<Term>, fails: Option<Term> },
    // What there is.
    /// `m[k: K, ..] = folder.Process`
    Machine { name: Name, keys: Vec<Param>, folder: Path, process: Name },
    /// `m[k: K, ..] = folder`: a wiring inside this one; with `far` before it, one that another program runs.
    Part { far: bool, name: Name, keys: Vec<Param>, folder: Path },
    /// `through desk = folder`: the words of this wiring inside that cross where the program of the folder has it `far`.
    Through { name: Name, folder: Path },
    Route { left: Vec<Left>, targets: Vec<Target> },
}

/// How a type of the program is seen from here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Written {
    Plain,
    /// `opaque`: it has a name here, and nothing looks into it.
    Opaque,
    /// `: pattern = term | ..`: each value of the sort, and how the program writes it.
    As(Vec<(Term, Term)>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    Event,
    Output,
    Table,
    Prim,
    Fun,
    Question,
}

impl Word {
    pub const ALL: [(Word, &'static str); 6] = [
        (Word::Event, "event"),
        (Word::Output, "output"),
        (Word::Table, "table"),
        (Word::Prim, "prim"),
        (Word::Fun, "fun"),
        (Word::Question, "question"),
    ];
    pub fn text(self) -> &'static str {
        Word::ALL.iter().find(|w| w.0 == self).map_or("", |w| w.1)
    }
}

/// `(x: T, ..)` or `[k: K, ..]`
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Params {
    pub square: bool,
    pub all: Vec<Param>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    /// `mut`: lent to an `ask`.
    pub mutable: bool,
    /// `own`: a `prim` gets the list itself.
    pub own: bool,
    pub name: Name,
    pub ty: Option<Ty>,
    pub value: Option<Term>,
}

/// `a::b::{c, d as e, *}`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Use {
    pub path: Vec<Name>,
    pub end: UseEnd,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UseEnd {
    Here,
    As(Name),
    All,
    Some(Vec<Use>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Left {
    pub word: Term,
    /// `ask(args) = pattern`
    pub answer: Option<Term>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Target {
    pub span: Span,
    /// It tells an event of a wiring inside this one, for which that comes from outside: how many wirings in, `1` for `log.writes`.
    pub inward: usize,
    pub kind: TargetKind,
    pub mods: Vec<Mod>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TargetKind {
    /// `out` alone says the word that was heard.
    Out(Option<Term>),
    Then(Term),
    /// An event, or a machine's word: the names say which.
    Tell(Term),
    Set(Term, &'static str, Term),
    /// `t[k] = none`: the row or the machine goes.
    Gone(Term),
    /// `m[k] = new(..)`; without brackets, as declared.
    New(Term, Option<Vec<Term>>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mod {
    For(Term, Term),
    /// `when c`, also written `if c`.
    When(Term),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Term {
    pub span: Span,
    pub kind: TermKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TermKind {
    /// `_` too
    Name(String),
    Number(String),
    Text(String),
    /// `a::b::C`, `Vec::<T>::new`
    Path(Ty),
    Tuple(Vec<Term>),
    List(Vec<Term>),
    Set(Vec<Term>),
    /// `[t for p in s when c]`, `{..}`
    All(bool, Box<Term>, Vec<Mod>),
    Call(Box<Term>, Vec<Term>),
    Index(Box<Term>, Vec<Term>),
    /// `x.f`, `x.0`; `x?.f` where the field may not be there
    Field(Box<Term>, bool, Name),
    /// `m is P`: whether a machine is in this situation, a process of its role
    Is(Box<Term>, Name),
    /// `C{f: t, ..}`
    Make(Box<Term>, Vec<(Name, Term)>),
    /// `#`, `!`, `&`, `&mut`, `*`, `-`, or one of the words `own copy copied ..`
    Prefix(&'static str, Box<Term>),
    /// Signs of one level, in the order written; they group from the left, `|>` from the right.
    Chain(Box<Term>, Vec<(&'static str, Term)>),
    Let(Box<Term>, Box<Term>, Box<Term>),
    /// `by x: t`, a function
    By(Name, Box<Term>),
    /// `a if c else b`, and `c ? a : b` in a store
    If(Box<Term>, Box<Term>, Box<Term>),
    /// `f()?`, `f()!`, `f() or none`, `f() but E`
    Answer(Box<Term>, Failing),
    /// `|x, y: T| t`; in a store, `(x, y) => t`
    Closure(Vec<Param>, Box<Term>),
    /// `t as T`
    Cast(Box<Term>, Ty),
    /// `[0; 16]`
    Repeat(Box<Term>, Box<Term>),
    /// `*` as a key: every one
    Every,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failing {
    On,
    Never,
    None,
    But(Box<Term>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ty {
    pub span: Span,
    pub kind: TyKind,
}
impl Ty {
    /// `N`, `folder.N`, where it is no more than a name.
    pub fn name(&self) -> Option<String> {
        if let TyKind::Path(v) = &self.kind { Some(v.iter().map(|s| format!("{}{}", s.by, s.name)).collect()) } else { None }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TyKind {
    /// `a::b::C<T, ..>`, `folder.S`, `List(T)`
    Path(Vec<Step>),
    /// In the type of a `rust` line: a sort of the model. Only who joins can tell it from a type of Rust.
    Sort(String),
    Life(String),
    /// `&'a mut T`
    Ref(Option<String>, bool, Box<Ty>),
    Tuple(Vec<Ty>),
    Slice(Box<Ty>),
    Array(Box<Ty>, Box<Term>),
    /// `dyn A + B`, `impl A`, or `A + B` alone; in a store `readonly T`
    Bounds(&'static str, Vec<Ty>),
    /// `Fn(A) -> B`, `A # B -> C`
    Arrow(Vec<Ty>, Box<Ty>),
    /// `I: A + B`, in what a type is given
    Bounded(String, Box<Ty>),
    /// `Item = T`
    Equal(String, Box<Ty>),
    /// In a store: `string | null`
    Either(Vec<Ty>),
    /// In a store: `{ readonly a: T; b: U }`
    Record(Vec<(bool, Name, Ty)>),
    /// In a store: `T[]`
    Many(Box<Ty>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    /// What stands before the name: nothing, `::` or `.`
    pub by: &'static str,
    pub name: String,
    pub args: Args,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Args {
    None,
    Sharp(Vec<Ty>),
    Round(Vec<Ty>),
}
