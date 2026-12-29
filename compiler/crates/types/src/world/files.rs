//! The files of a role, joined in one source so that every place in them has one number.
use super::With;
use std::io::{Error, Result};
use std::path::Path;
use syntax::beside::faces::{self, Face};
use syntax::file::is_role;
use syntax::model::parse;
use syntax::model::tree::{File, Part, PartKind, Proc};
use text::source::{Message, Source, Span};

pub struct Files {
    pub source: Source,
    /// The role, and after it its world where there is one.
    model: Source,
    /// Which file of `source` says how to begin.
    faces: Option<usize>,
    asked: Option<usize>,
}

fn read(p: &Path) -> Result<(String, String)> {
    let text = std::fs::read_to_string(p).map_err(|e| Error::new(e.kind(), format!("{}: {e}", p.display())))?;
    Ok((p.display().to_string(), text))
}

impl Files {
    pub fn read(path: &Path, with: With, start: Option<&str>) -> Result<Files> {
        let folder = path.is_dir();
        let mut files = vec![read(&if folder { path.join("spec.mcrl2") } else { path.to_path_buf() })?];
        let (world, beside) = (path.join("world.mcrl2"), path.join("faces.txt"));
        if folder && with != With::Alone && world.is_file() {
            files.push(read(&world)?);
        }
        let model = Source::joined(files.clone());
        let faces = (folder && beside.is_file()).then_some(files.len());
        if faces.is_some() {
            files.push(read(&beside)?);
        }
        let start = start.filter(|s| s.contains('('));
        let asked = start.map(|_| files.len());
        files.extend(start.map(|s| ("--start".to_string(), format!("init {s};"))));
        Ok(Files { source: Source::joined(files), model, faces, asked })
    }

    pub fn has_world(&self) -> bool {
        self.model.files() == 2
    }
    pub fn is_role(&self) -> bool {
        is_role(self.model.file(0).1.as_ref())
    }

    /// The role with its world, of which only sorts, maps and equations are taken.
    pub fn model(&self) -> (File, Vec<Message>) {
        let (mut file, messages) = parse::file(&self.model);
        let of_a_role = |k: &PartKind| matches!(k, PartKind::Act(..) | PartKind::Proc(..) | PartKind::Init(_));
        file.parts.retain(|p| self.model.file(p.span.start).0 == 0 || !of_a_role(&p.kind));
        (file, messages)
    }

    /// What is wrong in the harness of the world, its actions, its processes and its `init`, which nothing else looks at: the faces
    /// say how a role begins.
    pub fn harness(&self) -> Vec<Message> {
        if !self.has_world() {
            return vec![];
        }
        let (file, _) = parse::file(&self.model);
        let of_a_harness = |p: &&Part| self.model.file(p.span.start).0 == 1 && matches!(p.kind, PartKind::Act(..) | PartKind::Proc(..) | PartKind::Init(_));
        let spans: Vec<Span> = file.parts.iter().filter(of_a_harness).map(|p| p.span).collect();
        let there = |m: &Message| spans.iter().any(|s| s.start <= m.span.start && m.span.start < s.end);
        crate::model(&self.model, &file, false).messages.into_iter().filter(there).collect()
    }

    pub fn faces(&self) -> (Vec<Face>, Vec<Message>) {
        let Some(k) = self.faces else { return (vec![], vec![]) };
        let (lines, messages) = faces::read(&self.alone(k));
        (lines.into_iter().map(|l| l.kind).collect(), messages)
    }

    /// The process to begin with, where one is asked for with its arguments.
    pub fn asked(&self) -> (Option<Proc>, Vec<Message>) {
        let Some(k) = self.asked else { return (None, vec![]) };
        let (file, messages) = parse::file(&self.alone(k));
        (file.parts.into_iter().find_map(|p| if let PartKind::Init(p) = p.kind { Some(p) } else { None }), messages)
    }

    /// One file, read in its own way, which keeps its places in the whole.
    fn alone(&self, k: usize) -> Source {
        let (from, to) = (self.source.start(k), self.source.start(k + 1));
        Source::part(&self.source.text[from..to], from)
    }
}
