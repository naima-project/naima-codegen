//! From words to a parser: the tokens, the place reached, and the first messages. All parsers stand on this one.
use crate::STACK;
use crate::lex::{lex, Mode, Note, Tok, Token};
use crate::source::{Message, Source, Span};

pub type Got<T> = Result<T, Box<Message>>;

/// A name and where it stands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Name {
    pub span: Span,
    pub text: String,
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.text)
    }
}

pub struct Cursor<'a> {
    pub source: &'a Source,
    pub mode: Mode,
    tokens: Vec<Token>,
    notes: Vec<(usize, Note)>,
    /// For each opening bracket, its closing one (0 when there is none).
    close: Vec<usize>,
    pub at: usize,
    depth: usize,
    /// Where a quantifier, a `sum` or a condition with no bracket ended last, and how loosely it binds.
    pub open: (usize, u8),
    /// For the arrow of each condition, whether a `<>` answers it.
    others: Vec<bool>,
    /// A sort may be of one of the machines' models: `folder.Sort`. Only in the wiring's own sorts.
    pub folders: bool,
    pub faults: Vec<Message>,
}

/// How much stack a bracket inside a bracket may take, all the calls between the two together. Past the end of `STACK`
/// the message says so, instead of the process ending.
const LEVEL: usize = 16 << 10;

impl<'a> Cursor<'a> {
    pub fn new(source: &'a Source, mode: Mode) -> Cursor<'a> {
        let l = lex(source, mode);
        let others = if mode == Mode::Model { others(source, &l.tokens) } else { vec![] };
        Cursor { source, mode, close: closing(&l.tokens), tokens: l.tokens, notes: l.notes, at: 0, depth: 0, open: (0, 0), others, folders: false, faults: l.faults }
    }

    pub fn tok(&self) -> Tok {
        self.tokens[self.at].tok
    }
    pub fn tok_at(&self, i: usize) -> Tok {
        self.tokens.get(i).map_or(Tok::End, |t| t.tok)
    }
    /// The number of the token after the bracket that closes the one at `i`.
    pub fn after(&self, i: usize) -> Option<usize> {
        self.close.get(i).filter(|c| **c != 0).map(|c| c + 1)
    }
    pub fn has_other(&self, arrow: usize) -> bool {
        self.others.get(arrow).copied().unwrap_or(false)
    }
    pub fn span(&self) -> Span {
        self.tokens[self.at].span
    }
    pub fn span_at(&self, i: usize) -> Span {
        self.tokens[i.min(self.tokens.len() - 1)].span
    }
    /// From a place to the last token read.
    pub fn since(&self, start: Span) -> Span {
        start.to(self.span_at(self.at.saturating_sub(1)))
    }
    pub fn text(&self) -> &'a str {
        self.text_at(self.at)
    }
    pub fn text_at(&self, i: usize) -> &'a str {
        let s = self.span_at(i);
        self.source.at(s)
    }
    pub fn step(&mut self) {
        if self.at + 1 < self.tokens.len() {
            self.at += 1
        }
    }
    /// The text of this token, which is passed.
    pub fn take(&mut self) -> String {
        let t = self.text().to_string();
        self.step();
        t
    }
    /// Nothing stands between this token and the one before.
    pub fn touches(&self, i: usize) -> bool {
        i > 0 && self.span_at(i).start == self.span_at(i - 1).end && self.tok_at(i) != Tok::End
    }

    /// A folder before `.Sort`, where it is more than one name: `lamps/desk`, `time-table`, `../lamps/desk`, with nothing between
    /// its pieces; for one of a wiring inside, `log.lamps/desk`. It is passed; where none is here, nothing is.
    pub fn eat_folder(&mut self) -> Option<Name> {
        let start = self.span();
        let (mut last, mut at) = (self.at, self.at);
        while self.touches(at + 1) && self.touches(at + 2) {
            let name = self.tok_at(at) == Tok::Name;
            let of_a_folder = name && (self.is_at(at + 1, "/") || self.is_at(at + 1, "-")) || self.is_at(at, "..") && self.is_at(at + 1, "/");
            if !of_a_folder && !(name && self.is_at(at + 1, ".")) {
                break;
            }
            at += 2;
            if of_a_folder {
                last = at;
            }
        }
        if last == self.at || self.tok_at(last) != Tok::Name || !self.is_at(last + 1, ".") {
            return None;
        }
        while self.at <= last {
            self.step();
        }
        let span = self.since(start);
        Some(Name { span, text: self.source.at(span).into() })
    }

    pub fn is(&self, s: &str) -> bool {
        matches!(self.tok(), Tok::Sign(t) if t == s)
    }
    pub fn is_at(&self, i: usize, s: &str) -> bool {
        matches!(self.tok_at(i), Tok::Sign(t) if t == s)
    }
    pub fn is_word(&self, w: &str) -> bool {
        self.word_at(self.at, w)
    }
    pub fn word_at(&self, i: usize, w: &str) -> bool {
        self.tok_at(i) == Tok::Name && self.text_at(i) == w
    }
    pub fn eat(&mut self, s: &str) -> bool {
        let y = self.is(s);
        if y {
            self.step()
        }
        y
    }
    pub fn eat_word(&mut self, w: &str) -> bool {
        let y = self.is_word(w);
        if y {
            self.step()
        }
        y
    }
    pub fn want(&mut self, s: &str, after: &str) -> Got<()> {
        if self.eat(s) {
            Ok(())
        } else {
            self.miss(&format!("`{s}` {after}"), "")
        }
    }
    pub fn want_word(&mut self, w: &str, after: &str) -> Got<()> {
        if self.eat_word(w) {
            Ok(())
        } else {
            self.miss(&format!("`{w}` {after}"), "")
        }
    }

    pub fn found(&self) -> String {
        match self.tok() {
            Tok::End => "the end of the file".into(),
            Tok::Line => "the end of the line".into(),
            _ => format!("`{}`", self.text()),
        }
    }
    pub fn miss<T>(&self, wanted: &str, write: &str) -> Got<T> {
        Err(Box::new(Message::fault(self.span(), format!("here {wanted} is expected, and there is {}", self.found()), write)))
    }
    pub fn fault<T>(&self, span: Span, what: impl Into<String>, write: impl Into<String>) -> Got<T> {
        Err(Box::new(Message::fault(span, what, write)))
    }

    /// What stands here is understood, and is not taken.
    pub fn refuse<T>(&self, what: &str, write: &str) -> Got<T> {
        Err(Box::new(Message::refused(self.span(), what, write)))
    }

    /// The notes that stand just before the present token.
    pub fn notes(&mut self) -> Vec<Note> {
        let at = self.at;
        let from = self.notes.partition_point(|(b, _)| *b < at);
        let to = self.notes.partition_point(|(b, _)| *b <= at);
        self.notes.drain(from..to).map(|(_, n)| n).collect()
    }
    /// The notes nobody took: they stand before something that takes none.
    pub fn finish(&mut self) {
        for (_, n) in std::mem::take(&mut self.notes) {
            self.faults.push(Message::fault(n.span, "a `%!` line before something it cannot speak of", "put it before a declaration, an equation, an alternative of a process, or a line of the wiring"));
        }
        self.faults.sort_by_key(|m| (m.span.start, m.span.end));
    }

    pub fn deeper<T>(&mut self, f: impl FnOnce(&mut Self) -> Got<T>) -> Got<T> {
        if self.depth >= STACK / LEVEL {
            return self.fault(self.span(), format!("brackets {} deep: more than the stack of the compiler holds", self.depth), "give the inner parts names of their own");
        }
        self.depth += 1;
        let r = f(self);
        self.depth -= 1;
        r
    }

    /// `a, b, c` up to the closing sign, which is taken too. Never empty when `some`.
    pub fn list<T>(&mut self, end: &str, some: bool, mut one: impl FnMut(&mut Self) -> Got<T>) -> Got<Vec<T>> {
        let mut out = vec![];
        if !some && self.eat(end) {
            return Ok(out);
        }
        loop {
            out.push(one(self)?);
            if self.eat(end) {
                return Ok(out);
            }
            if !self.eat(",") {
                return self.miss(&format!("`,` or `{end}`"), "");
            }
        }
    }
}

/// For each opening bracket, the number of its closing one.
fn closing(tokens: &[Token]) -> Vec<usize> {
    let (mut close, mut open) = (vec![0; tokens.len()], vec![]);
    for (i, t) in tokens.iter().enumerate() {
        match t.tok {
            Tok::Sign("(" | "[" | "{") => open.push(i),
            Tok::Sign(")" | "]" | "}") => open.pop().into_iter().for_each(|o| close[o] = i),
            _ => {}
        }
    }
    close
}

/// Each `<>` answers the nearest `->` before it, in the same brackets, that has none yet.
fn others(source: &Source, tokens: &[Token]) -> Vec<bool> {
    let mut out = vec![false; tokens.len()];
    let mut open: Vec<Vec<usize>> = vec![vec![]];
    let mut variables = false; // between `sum` and `.` an arrow is of a sort
    for (i, t) in tokens.iter().enumerate() {
        match t.tok {
            Tok::Name if matches!(source.at(t.span), "sum" | "dist") => variables = true,
            Tok::Sign(".") => variables = false,
            Tok::Sign("(" | "[" | "{") => open.push(vec![]),
            Tok::Sign(")" | "]" | "}") if open.len() > 1 => {
                open.pop();
            }
            Tok::Sign(";") => open = vec![vec![]],
            Tok::Sign("->") if !variables => open.iter_mut().last().into_iter().for_each(|o| o.push(i)),
            Tok::Sign("<>") => {
                if let Some(a) = open.last_mut().and_then(|o| o.pop()) {
                    out[a] = true
                }
            }
            _ => {}
        }
    }
    out
}
