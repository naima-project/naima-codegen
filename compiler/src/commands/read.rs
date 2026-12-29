//! `read`: from folders to a report: which files are ours, and what is or is not understood in each.
use crate::args::Args;
use crate::{cannot_read, Answer};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::io::{Error, Result};
use std::path::{Component, Path, PathBuf};
use syntax::file::{read, Form};
use text::source::{Kind, Message, Source, Span};

pub struct Report {
    pub text: String,
    pub faults: usize,
}

pub fn run(words: &[String]) -> Answer {
    let args = Args::of(words, &["--others"], &[]).filter(|a| !a.paths.is_empty()).ok_or(None)?;
    let paths: Vec<PathBuf> = args.paths.iter().map(PathBuf::from).collect();
    let r = folders(&paths, args.has("--others")).map_err(cannot_read)?;
    Ok((r.text, (r.faults > 0) as u8))
}

/// Every file of ours in these folders, in the order of their names; and, when asked, the names of the others.
pub fn folders(paths: &[PathBuf], others: bool) -> Result<Report> {
    let all = files(paths)?;
    let mut r = Reading { unread: all.iter().filter(|p| Form::of(p).is_none()).cloned().collect(), ..Reading::default() };
    for p in &all {
        if let Some(form) = Form::of(p) {
            r.with_those_inside(p, form)?;
        }
    }
    if others {
        r.unread.iter().for_each(|p| r.out += &format!("not ours    {}\n", p.display()));
    }
    Ok(r.summed())
}

fn files(paths: &[PathBuf]) -> Result<BTreeSet<PathBuf>> {
    let (mut all, mut seen) = (vec![], BTreeSet::new());
    paths.iter().try_for_each(|p| walk(p, &mut seen, &mut all))?;
    Ok(all.into_iter().collect())
}

/// A folder that several names lead to is read once, under the first of them.
fn walk(p: &Path, seen: &mut BTreeSet<PathBuf>, out: &mut Vec<PathBuf>) -> Result<()> {
    let with = |e: Error| Error::new(e.kind(), format!("{}: {e}", p.display()));
    if !p.is_dir() {
        std::fs::symlink_metadata(p).map_err(with)?;
        out.push(plain(p));
        return Ok(());
    }
    if !seen.insert(p.canonicalize().map_err(with)?) {
        return Ok(());
    }
    let mut v = std::fs::read_dir(p).map_err(with)?.map(|e| e.map(|e| e.path())).collect::<Result<Vec<_>>>()?;
    v.sort();
    v.iter().try_for_each(|p| walk(p, seen, out))
}

/// `a/b/../c` is `a/c`, without asking the disk.
fn plain(p: &Path) -> PathBuf {
    let mut o = PathBuf::new();
    for c in p.components() {
        match c {
            Component::ParentDir if matches!(o.components().next_back(), Some(Component::Normal(_))) => {
                o.pop();
            }
            Component::CurDir => {}
            c => o.push(c),
        }
    }
    o
}

/// How many files of one form there are, and what became of them.
#[derive(Clone, Copy, Default)]
struct Count {
    files: usize,
    understood: usize,
    not_read: usize,
    refused: usize,
    not_same: usize,
}

#[derive(Default)]
struct Reading {
    out: String,
    count: BTreeMap<Form, Count>,
    messages: usize,
    /// Wirings that are named inside another and are not there.
    missing: usize,
    unread: BTreeSet<PathBuf>,
}

/// A wiring inside another: the file that says it, the path it says, and where.
type Inside = (PathBuf, String, Span);

impl Reading {
    /// A file; and of the wirings inside it, whether they are there: each is read on its own.
    fn with_those_inside(&mut self, path: &Path, form: Form) -> Result<()> {
        for one in self.one(path, form)? {
            if !path.parent().unwrap_or(Path::new("")).join(&one.1).is_file() {
                self.absent(&one)?;
            }
        }
        Ok(())
    }

    /// One file, read and counted; gives back the wirings inside it.
    fn one(&mut self, path: &Path, form: Form) -> Result<Vec<Inside>> {
        let bytes = std::fs::read(path).map_err(|e| Error::new(e.kind(), format!("{}: {e}", path.display())))?;
        let n = self.count.entry(form).or_default();
        n.files += 1;
        let text = match String::from_utf8(bytes) {
            Ok(t) => t,
            Err(e) => {
                n.not_read += 1;
                self.messages += 1;
                let at = e.utf8_error().valid_up_to();
                let _ = writeln!(self.out, "NOT READ    {} {}\n{0}: fault: the byte {at} is not text in UTF-8", path.display(), form.text());
                return Ok(vec![]);
            }
        };
        let source = Source::new(path.display().to_string(), text);
        let r = read(&source, form);
        let bad = r.messages.iter().any(|m| m.kind == Kind::Fault);
        let (word, to) = match (bad, r.same, r.messages.is_empty()) {
            (true, ..) => ("NOT READ   ", &mut n.not_read),
            (_, false, _) => ("NOT SAME   ", &mut n.not_same),
            (.., false) => ("REFUSED    ", &mut n.refused),
            _ => ("understood ", &mut n.understood),
        };
        *to += 1;
        self.messages += r.messages.len();
        let _ = writeln!(self.out, "{word} {} {}", path.display(), form.text());
        r.messages.iter().for_each(|m| self.out += &m.show(&source).to_string());
        if !bad && !r.same {
            let _ = writeln!(self.out, "{}: a fault of this compiler: written again, the file reads otherwise", path.display());
        }
        Ok(r.inside.into_iter().map(|(p, s)| (path.to_path_buf(), p, s)).collect())
    }

    fn absent(&mut self, (by, path, span): &Inside) -> Result<()> {
        let s = Source::new(by.display().to_string(), std::fs::read_to_string(by)?);
        let m = Message::fault(*span, format!("no file `{path}`"), "the path of a folder with a `wiring.txt`, from the folder of this one");
        self.out += &m.show(&s).to_string();
        self.missing += 1;
        Ok(())
    }

    fn summed(mut self) -> Report {
        let mut total = Count::default();
        let _ = writeln!(self.out, "\n{:<10}{:>8}{:>12}{:>10}{:>10}{:>10}", "", "files", "understood", "not read", "refused", "not same");
        for (form, n) in &self.count {
            row(&mut self.out, form.text(), n);
            total.files += n.files;
            total.understood += n.understood;
            total.not_read += n.not_read;
            total.refused += n.refused;
            total.not_same += n.not_same;
        }
        row(&mut self.out, "all", &total);
        let _ = writeln!(self.out, "messages: {}; files of others, not looked at: {}", self.messages + self.missing, self.unread.len());
        Report { text: self.out, faults: total.not_read + total.not_same + self.missing }
    }
}

fn row(o: &mut String, name: &str, n: &Count) {
    let _ = writeln!(o, "{name:<10}{:>8}{:>12}{:>10}{:>10}{:>10}", n.files, n.understood, n.not_read, n.refused, n.not_same);
}
