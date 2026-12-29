//! A file, the places in it, and what is said about them.
use std::fmt;

/// A piece of a file, in bytes. Two spans are always equal: trees are compared by what they say, not by where it stands.
#[derive(Clone, Copy, Debug, Default)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl PartialEq for Span {
    fn eq(&self, _: &Span) -> bool {
        true
    }
}
impl Eq for Span {}

impl Span {
    pub fn to(self, end: Span) -> Span {
        Span { start: self.start, end: end.end.max(self.end) }
    }
}

pub struct Source {
    pub path: String,
    pub text: String,
    lines: Vec<usize>,
    /// Where each file begins, when several are read as one.
    files: Vec<(usize, String, usize)>,
    /// Where this text begins in that of all, for who reads one file of them: the places in it are told so.
    pub from: usize,
}

impl Source {
    pub fn new(path: impl Into<String>, text: impl Into<String>) -> Source {
        let text = text.into();
        let lines = std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect();
        Source { path: path.into(), text, lines, files: vec![], from: 0 }
    }
    pub fn part(text: impl Into<String>, from: usize) -> Source {
        Source { from, ..Source::new("", text) }
    }
    /// What stands in this place, while the file is read.
    pub fn at(&self, span: Span) -> &str {
        &self.text[span.start - self.from..span.end - self.from]
    }

    /// Several files read as one text: a world and a role. Each place is still told in its own file.
    pub fn joined(files: impl IntoIterator<Item = (String, String)>) -> Source {
        Self::fragments(files.into_iter().map(|(path, text)| (path, text, 0)))
    }

    /// Join line-aligned fragments with their original path and skipped line count.
    pub fn fragments(parts: impl IntoIterator<Item = (String, String, usize)>) -> Source {
        let (mut text, mut starts) = (String::new(), vec![]);
        for (path, t, skipped) in parts {
            starts.push((text.len(), path, skipped));
            text.push_str(&t);
            text.push('\n');
        }
        let name = starts.first().map_or(String::new(), |f| f.1.clone());
        Source { files: starts, ..Source::new(name, text) }
    }

    /// The number of the file that holds this place, and its path.
    pub fn file(&self, at: usize) -> (usize, &str) {
        match self.files.partition_point(|f| f.0 <= at) {
            0 => (0, &self.path),
            n => (n - 1, &self.files[n - 1].1),
        }
    }

    pub fn files(&self) -> usize {
        self.files.len()
    }
    /// Where the file of this number begins; the end of the whole after the last.
    pub fn start(&self, file: usize) -> usize {
        self.files.get(file).map_or(self.text.len(), |f| f.0)
    }

    fn row(&self, at: usize) -> usize {
        self.lines.partition_point(|&l| l <= at)
    }

    /// Line and column in the file, both from 1; the column counts characters.
    pub fn place(&self, at: usize) -> (usize, usize) {
        let row = self.row(at);
        let (first, skipped) = self.files.get(self.file(at).0).map_or((1, 0), |f| (self.row(f.0), f.2));
        (row - first + 1 + skipped, self.text[self.lines[row - 1]..at].chars().count() + 1)
    }

    fn line(&self, at: usize) -> &str {
        let line = self.row(at);
        let to = self.lines.get(line).map_or(self.text.len(), |e| e - 1);
        self.text[self.lines[line - 1]..to].trim_end_matches('\r')
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    /// The text is not in the language.
    Fault,
    /// The text is in the language, and this compiler does not compile it.
    Refused,
    /// The text is compiled as it is, and may not be what was meant.
    Warning,
}

/// What is wrong, where, and a way to write it.
#[derive(Clone, Debug)]
pub struct Message {
    pub kind: Kind,
    pub span: Span,
    pub what: String,
    pub write: String,
}

impl Message {
    pub fn fault(span: Span, what: impl Into<String>, write: impl Into<String>) -> Message {
        Message { kind: Kind::Fault, span, what: what.into(), write: write.into() }
    }

    pub fn refused(span: Span, what: impl Into<String>, write: impl Into<String>) -> Message {
        Message { kind: Kind::Refused, span, what: what.into(), write: write.into() }
    }

    pub fn warning(span: Span, what: impl Into<String>, write: impl Into<String>) -> Message {
        Message { kind: Kind::Warning, span, what: what.into(), write: write.into() }
    }

    pub fn show<'a>(&'a self, source: &'a Source) -> Shown<'a> {
        Shown { message: self, source }
    }
}

pub struct Shown<'a> {
    message: &'a Message,
    source: &'a Source,
}

impl fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let (m, s) = (self.message, self.source);
        let (line, column) = s.place(m.span.start);
        let kind = match m.kind {
            Kind::Fault => "fault",
            Kind::Refused => "refused",
            Kind::Warning => "warning",
        };
        writeln!(f, "{}:{line}:{column}: {kind}: {}", s.file(m.span.start).1, m.what)?;
        // The line, cut around the place when it is long, with a mark under the first character.
        let chars: Vec<char> = s.line(m.span.start).chars().map(|c| if c == '\t' { ' ' } else { c }).collect();
        let from = if column > 80 { column - 61 } else { 0 };
        let to = chars.len().min(from + 110);
        writeln!(f, "    {}", chars[from.min(to)..to].iter().collect::<String>())?;
        writeln!(f, "    {}^", " ".repeat(column - 1 - from))?;
        if !m.write.is_empty() {
            writeln!(f, "    write: {}", m.write)?;
        }
        Ok(())
    }
}
