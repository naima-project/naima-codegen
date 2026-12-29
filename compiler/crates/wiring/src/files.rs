//! The files of a wiring: its lines with those of the wirings inside it, the roles of its machines, and what the outside gives. All of
//! them are one text, so that every place in them has one number.
use crate::beside;
use crate::inside::{whole, Made, Whole};
use crate::link::Role;
use crate::once;
use crate::tree::Taken;
use crate::tree::Home;
use core_lang::tree::{Core, Machine, SortDef};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{Error, Result};
use std::ops::Range;
use std::path::{Path, PathBuf};
use syntax::wiring::parse;
use syntax::wiring::tree::{Line, LineKind};
use text::cursor::Name;
use text::source::{Message, Source, Span};
use types::names::Places;
use types::world::{load, machines, Alone, With};

pub struct Files {
    /// The path of each, and what it says.
    pub texts: Vec<(String, String)>,
    pub lines: Vec<Line>,
    /// What else is known of these lines.
    pub whole: Whole,
    pub places: Places,
    /// What a line of a wiring inside declares, by its name in the whole.
    pub homes: BTreeMap<String, Home>,
    /// What the outside gives; then the role of each machine, in the order of the lines.
    pub roles: Vec<Role>,
    pub messages: Vec<Message>,
    /// Where the texts are that hold sorts alone, for others to take.
    pub sorts_alone: Vec<Range<usize>>,
    /// The wirings that another program runs.
    pub far: Vec<Beyond>,
    /// Those here whose words another program hears and says, each with that program.
    pub through: Vec<Through>,
    /// What is wrong in a wiring, and refuses nothing yet.
    pub warnings: Vec<Message>,
    pub taken: Vec<Taken>,
}

/// A wiring that another program runs: its name in the whole, its line, how many keys it has here, and all its text, with that of its roles and
/// of what is inside it.
pub struct Beyond {
    pub name: String,
    pub span: Span,
    pub keys: usize,
    pub text: Range<usize>,
    /// Where its `wiring.txt` is.
    pub folder: PathBuf,
    /// Where it was read apart: the words that its rows say, and those that they hear.
    pub says: BTreeSet<String>,
    pub hears: BTreeSet<String>,
}

/// `through desk = ../lamp`: the wiring here, the line that says so, and the text of the other program.
pub struct Through {
    pub here: Beyond,
    pub line: Span,
    pub other: PathBuf,
}

#[derive(Default)]
struct Reading {
    /// What is `far` is read apart, and only its words come here.
    apart: bool,
    /// The lines of the wirings that are being read, one inside the other, each with what stands here before its names.
    around: Vec<(String, Vec<Line>)>,
    texts: Vec<(String, String)>,
    /// Where the next file begins in the text of all.
    end: usize,
    roles: Vec<Role>,
    messages: Vec<Message>,
    /// The folders of the wirings that are being read, one inside the other.
    open: Vec<PathBuf>,
    sorts_alone: Vec<Range<usize>>,
    far: Vec<Beyond>,
    through: Vec<Through>,
    warnings: Vec<Message>,
    taken: Vec<Taken>,
}

/// The file and the place in it, whatever wiring it is taken in by.
pub fn place(taken: &[Taken], at: usize) -> Option<(&Path, usize)> {
    taken.iter().filter(|t| t.from <= at).max_by_key(|t| t.from).map(|t| (&*t.path, at - t.from))
}

pub fn read(wiring: &Path, outside: Option<&Path>, apart: bool) -> Result<Files> {
    Reading { apart, ..Reading::default() }.all(wiring, outside)
}

impl Reading {
    fn all(mut self, wiring: &Path, outside: Option<&Path>) -> Result<Files> {
        let mut whole = self.wiring(wiring, "")?;
        whole.only_the_rests_heard();
        self.outside(outside)?;
        // One inside another that is far is of that program.
        let all: Vec<Range<usize>> = self.far.iter().map(|f| f.text.clone()).collect();
        self.far.retain(|f| !all.iter().any(|t| t.contains(&f.span.start)));
        self.far.iter_mut().chain(self.through.iter_mut().map(|t| &mut t.here)).for_each(|f| f.keys = whole.keys_of(&f.name));
        // It is said first and read last: the places in the wiring are those of its file.
        self.roles.rotate_right(1);
        let lines = std::mem::take(&mut whole.lines);
        Ok(Files { texts: self.texts, places: whole.places(), homes: whole.homes(), lines, whole, roles: self.roles, messages: self.messages, sorts_alone: self.sorts_alone, far: self.far, through: self.through, warnings: self.warnings, taken: self.taken })
    }

    /// Its lines, with those of the wirings inside it. `part`: what stands here before its names.
    fn wiring(&mut self, path: &Path, part: &str) -> Result<Whole> {
        let text = std::fs::read_to_string(path).map_err(|e| Error::new(e.kind(), format!("{}: {e}", path.display())))?;
        let (file, messages) = parse::file(&Source::part(&*text, self.end));
        self.messages.extend(messages);
        let from = self.end;
        self.warnings.extend(once::said(&file.lines, &text, from));
        self.taken.push(Taken::of(path, part, from, &text, &file.lines)?);
        self.add(path.display().to_string(), text);
        let place = from..self.end;
        if file.lines.iter().all(|l| matches!(l.kind, LineKind::Sort(..) | LineKind::Rust(..) | LineKind::Alias(..) | LineKind::Models(_))) {
            self.sorts_alone.push(place.clone());
        }
        let folder = path.parent().filter(|p| *p != Path::new("")).unwrap_or(Path::new("."));
        let models = file.lines.iter().find_map(|l| if let LineKind::Models(p) = &l.kind { Some(folder.join(&p.text)) } else { None });
        let models = models.unwrap_or_else(|| folder.to_path_buf());
        self.open.push(folder.canonicalize()?);
        self.around.push((part.into(), file.lines.clone()));
        let before = self.roles.len();
        let (mut inside, mut parts) = (vec![], vec![]);
        for l in &file.lines {
            match &l.kind {
                LineKind::Machine { folder, process, .. } => self.role_of(&models, folder, process, part)?,
                LineKind::Part { far, name, folder: at, .. } => {
                    let from = self.end;
                    let mut one = Beyond { name: format!("{part}{name}"), span: name.span, keys: 0, text: 0..0, folder: folder.join(&at.text), says: BTreeSet::new(), hears: BTreeSet::new() };
                    let there = if *far && self.apart { self.beside(at, &mut one)? } else { self.inside(&one.folder, at, &format!("{}.", one.name))? };
                    one.text = from..self.end;
                    inside.push((std::fs::canonicalize(&one.folder).unwrap_or_default(), there));
                    if *far { self.far.push(one) } else { parts.push(one) }
                }
                _ => {}
            }
        }
        for l in &file.lines {
            self.through(&l.kind, part, folder, &mut parts);
        }
        self.open.pop();
        self.around.pop();
        let own = self.roles[before..].iter().filter(|r| r.part == part);
        let made = |r: &Role| -> Vec<Made> {
            let one = |s: &SortDef| Some(Made { folder: r.folder[part.len()..].into(), name: s.name.clone(), of: s.cons.as_ref()?.iter().map(|c| (c.name.clone(), c.fields.len())).collect() });
            r.alone.machine.core.sorts.iter().filter_map(one).collect()
        };
        let of_roles = own.flat_map(made).collect();
        let mut whole = whole(file.lines, of_roles, inside, &mut self.messages);
        whole.text = place;
        Ok(whole)
    }
    fn through(&mut self, l: &LineKind, part: &str, folder: &Path, parts: &mut Vec<Beyond>) {
        let LineKind::Through { name, folder: at } = l else { return };
        if !part.is_empty() {
            return self.messages.push(not_the_root(name.span));
        }
        let other = folder.join(&at.text).join("wiring.txt");
        if !other.is_file() {
            return self.messages.push(Message::fault(at.span, format!("no wiring in the folder `{}`", folder.join(&at.text).display()), "the folder of the root of the other program"));
        }
        match parts.iter().position(|p| p.name == name.text) {
            Some(k) => self.through.push(Through { here: parts.remove(k), line: name.span, other }),
            None => self.messages.push(Message::fault(name.span, format!("no line here takes in a wiring `{name}`, or it goes `through` already"), format!("`{name} = folder`, and one line `through {name} = ..`"))),
        }
    }
    fn inside(&mut self, folder: &Path, at: &Name, part: &str) -> Result<Whole> {
        match self.file_of(folder, at)? {
            Some(path) => self.wiring(&path, part),
            None => Ok(Whole::default()),
        }
    }
    fn file_of(&mut self, folder: &Path, at: &Name) -> Result<Option<PathBuf>> {
        let path = folder.join("wiring.txt");
        let wrong = if !path.is_file() {
            Message::fault(at.span, format!("no wiring in the folder `{}`", folder.display()), "a folder with a `wiring.txt`; a machine is `folder.Process`")
        } else if self.open.contains(&folder.canonicalize()?) {
            Message::fault(at.span, "a wiring inside itself", "")
        } else {
            return Ok(Some(path));
        };
        self.messages.push(wrong);
        Ok(None)
    }
    /// One that another program runs: read and looked at as if it stood alone, in a space of names of its own. Of it come here its text, for
    /// the places in it, what is wrong in it, and the words that the lines around it speak of.
    fn beside(&mut self, at: &Name, one: &mut Beyond) -> Result<Whole> {
        let Some(path) = self.file_of(&one.folder, at)? else { return Ok(Whole::default()) };
        let alone = Reading { apart: true, end: self.end, open: self.open.clone(), ..Reading::default() };
        let mut files = alone.all(&path, None)?;
        for (path, text) in std::mem::take(&mut files.texts) {
            self.add(path, text);
        }
        self.warnings.append(&mut files.warnings);
        self.taken.append(&mut files.taken);
        self.messages.append(&mut files.messages);
        self.messages.extend(files.through.iter().map(|t| not_the_root(t.line)));
        if !self.messages.is_empty() {
            return Ok(Whole::default());
        }
        let (there, messages) = beside::words(files, one, &self.around);
        self.messages.extend(messages);
        Ok(there)
    }

    fn add(&mut self, path: String, text: String) {
        self.end += text.len() + 1;
        self.texts.push((path, text));
    }

    fn outside(&mut self, path: Option<&Path>) -> Result<()> {
        let alone = match path {
            Some(p) => {
                let m = load(p, With::Alone, None)?;
                Alone { source: m.source, messages: m.messages, kept: m.kept, file: m.file, machine: Machine { core: m.core, process: 0, start: None } }
            }
            None => Alone { source: Source::new("", ""), messages: vec![], kept: vec![], file: Default::default(), machine: Machine { core: Core::default(), process: 0, start: None } },
        };
        self.role("", "", alone);
        Ok(())
    }

    fn role_of(&mut self, models: &Path, at: &Name, process: &Name, part: &str) -> Result<()> {
        let path = models.join(&at.text);
        if !path.join("spec.mcrl2").is_file() {
            self.messages.push(Message::fault(at.span, format!("no role in the folder `{}`", path.display()), "`folder.Process`, where the folder holds `spec.mcrl2`; `models PATH` says where the folders are"));
            return Ok(());
        }
        // With something wrong in it, a role comes once and nameless.
        match machines(&path, With::Given)?.into_iter().find(|m| !m.messages.is_empty() || m.machine.name() == process.text) {
            Some(m) => self.role(&at.text, part, m),
            None => self.messages.push(Message::fault(process.span, format!("the role has no process `{}` that is a machine", process.text), "one of those in its `faces.txt`")),
        }
        Ok(())
    }

    fn role(&mut self, folder: &str, part: &str, alone: Alone) {
        let base = self.end;
        let there = |s: Span| Span { start: s.start + base, end: s.end + base };
        self.messages.extend(alone.messages.iter().map(|m| Message { span: there(m.span), ..m.clone() }));
        for k in 0..alone.source.files() {
            let from = alone.source.start(k);
            let text = &alone.source.text[from..alone.source.start(k + 1) - 1];
            self.add(alone.source.file(from).1.to_string(), text.to_string());
        }
        self.roles.push(Role { part: part.into(), folder: format!("{part}{folder}"), alone, base });
    }
}

fn not_the_root(line: Span) -> Message {
    Message::refused(line, "only the root of a program says what goes `through`, and this wiring is inside another", "this line in the root")
}
