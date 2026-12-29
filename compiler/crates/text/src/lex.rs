//! From a text to its words: one lexer for the models and for the files beside them. After it nobody looks at text again.
use crate::source::{Message, Source, Span};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// mCRL2: line ends mean nothing, a name may hold `'`, there are no strings.
    Model,
    /// The files beside the models: a line that does not begin with a blank begins something new; strings, lifetimes.
    Lines,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tok {
    Name,
    Number,
    Text,
    /// `'a`
    Life,
    Sign(&'static str),
    /// The end of a line of the wiring, with all that continues it.
    Line,
    End,
}

#[derive(Clone, Copy, Debug)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
}

/// A line `%! word rest`: what the author tells the compiler and the mCRL2 tools read as a comment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Note {
    pub span: Span,
    pub word: String,
    pub rest: String,
}

pub struct Lexed {
    pub tokens: Vec<Token>,
    /// Each note, with the number of the token it stands before.
    pub notes: Vec<(usize, Note)>,
    pub faults: Vec<Message>,
}

const MODEL: &[&str] = &[
    "||_", "->", "<>", "||", "&&", "==", "!=", "<=", ">=", "<<", "=>", "|>", "<|", "++", "+", "-", "*", "/", ".", ",", ";", ":", "(",
    ")", "[", "]", "{", "}", "<", ">", "=", "!", "#", "|", "@", "?",
];
const LINES: &[&str] = &[
    "::", "..", "?.", "->", "=>", "||", "&&", "==", "!=", "<=", ">=", "<<", "++", "+=", "-=", "|>", "<|", "+", "-", "*", "/", ".", ",", ";", ":", "(",
    ")", "[", "]", "{", "}", "<", ">", "=", "!", "#", "|", "@", "?", "&",
];
pub const NOTES: &[&str] = &["ignored", "fact", "carried", "pure", "order"];

/// The words of a text, and what is wrong in it.
pub fn lex(source: &Source, mode: Mode) -> Lexed {
    let out = Lexed { tokens: vec![], notes: vec![], faults: vec![] };
    let mut l = Lexer { text: &source.text, bytes: source.text.as_bytes(), mode, at: 0, line: 0, out };
    while l.at < l.bytes.len() {
        l.next();
    }
    let end = Span { start: l.at, end: l.at };
    l.out.tokens.push(Token { tok: Tok::End, span: end });
    let places = l.out.tokens.iter_mut().map(|t| &mut t.span).chain(l.out.notes.iter_mut().map(|n| &mut n.1.span)).chain(l.out.faults.iter_mut().map(|m| &mut m.span));
    places.for_each(|s| *s = Span { start: s.start + source.from, end: s.end + source.from });
    l.out
}

struct Lexer<'a> {
    text: &'a str,
    bytes: &'a [u8],
    mode: Mode,
    at: usize,
    /// Where the present line begins.
    line: usize,
    out: Lexed,
}

impl Lexer<'_> {
    fn next(&mut self) {
        match self.bytes[self.at] {
            b'\n' => {
                self.at += 1;
                self.line = self.at;
            }
            b' ' | b'\t' | b'\r' => self.at += 1,
            b'%' => self.comment(),
            c => {
                self.line_end();
                self.token(c);
            }
        }
    }

    fn comment(&mut self) {
        let start = self.at;
        self.at = self.text[start..].find('\n').map_or(self.text.len(), |n| start + n);
        if self.text[start..self.at].starts_with("%!") {
            self.note(Span { start, end: self.at });
        }
    }

    fn note(&mut self, span: Span) {
        if !self.text[self.line..span.start].trim().is_empty() {
            self.out.faults.push(Message::fault(span, "a `%!` line after other text", "put it on a line of its own, before what it speaks of"));
            return;
        }
        let body = self.text[span.start + 2..span.end].trim();
        let cut = body.find(|c: char| !c.is_ascii_alphanumeric() && c != '_').unwrap_or(body.len());
        let (word, rest) = body.split_at(cut);
        if !NOTES.contains(&word) {
            let write = format!("one of: {}; or a plain `%` comment", NOTES.join(", "));
            self.out.faults.push(Message::fault(span, format!("`%! {word}` says nothing to the compiler"), write));
            return;
        }
        self.out.notes.push((self.out.tokens.len(), Note { span, word: word.into(), rest: rest.trim().into() }));
    }

    /// A line that begins at its first column ends what the lines before it say.
    fn line_end(&mut self) {
        if let (Mode::Lines, true, Some(last)) = (self.mode, self.at == self.line, self.out.tokens.last()) {
            let end = last.span.end;
            self.out.tokens.push(Token { tok: Tok::Line, span: Span { start: end, end } });
        }
    }

    fn token(&mut self, c: u8) {
        let (start, lines) = (self.at, self.mode == Mode::Lines);
        let after = self.bytes.get(start + 1).copied().unwrap_or(0);
        let tok = match c {
            b'"' if lines => self.string(1),
            b'b' | b'x' if lines && after == b'"' => self.string(2),
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                self.skip(|c| c.is_ascii_alphanumeric() || c == b'_' || !lines && c == b'\'');
                Tok::Name
            }
            b'0'..=b'9' => self.number(c),
            b'\'' if lines && (after.is_ascii_alphabetic() || after == b'_') => {
                self.at += 1;
                self.skip(|c| c.is_ascii_alphanumeric() || c == b'_');
                Tok::Life
            }
            _ => match self.sign() {
                Some(s) => Tok::Sign(s),
                None => return self.stranger(),
            },
        };
        self.out.tokens.push(Token { tok, span: Span { start, end: self.at } });
    }

    fn skip(&mut self, of: impl Fn(u8) -> bool) {
        while self.bytes.get(self.at).is_some_and(|c| of(*c)) {
            self.at += 1;
        }
    }

    /// `open`: how many characters stand before the text itself.
    fn string(&mut self, open: usize) -> Tok {
        let start = self.at;
        self.at += open;
        while self.at < self.bytes.len() && !matches!(self.bytes[self.at], b'"' | b'\n') {
            let two = self.bytes[self.at] == b'\\' && self.bytes.get(self.at + 1) != Some(&b'\n');
            self.at += if two { 2 } else { 1 };
        }
        if self.bytes.get(self.at) == Some(&b'"') {
            self.at += 1;
            return Tok::Text;
        }
        self.at = self.at.min(self.bytes.len());
        while !self.text.is_char_boundary(self.at) {
            self.at += 1;
        }
        self.out.faults.push(Message::fault(Span { start, end: self.at }, "a text that does not end on its line", "close it with `\"`"));
        Tok::Text
    }

    /// In mCRL2 `007` is not a number: a zero stands alone.
    fn number(&mut self, first: u8) -> Tok {
        self.at += 1;
        match self.mode {
            Mode::Lines => self.skip(|c| c.is_ascii_digit() || c == b'_'),
            Mode::Model if first != b'0' => self.skip(|c| c.is_ascii_digit()),
            Mode::Model => {}
        }
        Tok::Number
    }

    fn sign(&mut self) -> Option<&'static str> {
        let signs = if self.mode == Mode::Model { MODEL } else { LINES };
        let s = signs.iter().find(|s| self.bytes[self.at..].starts_with(s.as_bytes()))?;
        self.at += s.len();
        Some(s)
    }

    fn stranger(&mut self) {
        let start = self.at;
        let c = self.text[start..].chars().next().unwrap_or(' ');
        self.at += c.len_utf8();
        let write = if c.is_alphabetic() { "names are made of a-z, A-Z, 0-9 and `_`" } else { "take it away, or put it in a comment after `%`" };
        self.out.faults.push(Message::fault(Span { start, end: self.at }, format!("the character `{}` is not in the language", c.escape_debug()), write));
    }
}
