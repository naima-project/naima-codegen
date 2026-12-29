//! From a role's folder to one model with an `init`, its names and sorts known: what every later stage is given.
//!
//! The folder holds `spec.mcrl2`, the role; `world.mcrl2`, whose sorts and maps define what the role is given; and
//! `faces.txt`, which says what each process says and how it begins. From the world only sorts, maps and equations are taken.
mod bounds;
mod files;
mod given;

use core_lang::tree::{Core, Id, Machine, ProcKind, E};
use core_lang::walk::one_body;
use files::Files;
use std::path::Path;
use syntax::beside::faces::Face;
use syntax::model::refuse;
use syntax::model::tree::{Expr, File, Part, PartKind, Proc, ProcKind as Written};
use text::cursor::Name;
use text::source::{Message, Source};

/// What a role is read with.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum With {
    /// Nothing: what is given from outside stays so.
    Alone,
    /// The same, and it begins as its faces say: the role as it is outside the small world. Of its world only the names and
    /// the sorts of what is given are taken, and nothing of what they are there.
    Given,
    /// All of its small world: sorts, maps and bounds, so that it can be walked to the end.
    Bounds,
}

/// A role in its world. `core` says something only where there is no message.
pub struct Model {
    pub source: Source,
    pub file: File,
    pub core: Core,
    pub messages: Vec<Message>,
    /// The sorts of its world that the role looks inside: only there it is said what they are, and the program must have the same.
    pub kept: Vec<String>,
    faces: Vec<Face>,
}

/// One file, or a role's folder. `start` is the process to begin with, as `P(1, {})`; `P` alone is its `open` in the
/// faces; without it, the `init` of the file, or the first `open` of the faces.
pub fn load(path: &Path, with: With, start: Option<&str>) -> std::io::Result<Model> {
    let files = Files::read(path, with, start)?;
    let (mut file, mut messages) = files.model();
    let (faces, wrong) = files.faces();
    messages.extend(wrong);
    let (asked, wrong) = files.asked();
    messages.extend(wrong);
    if with != With::Alone {
        begin(&mut file, asked.or_else(|| opened(&faces, start)));
    }
    let mut kept = vec![];
    match with {
        With::Given if files.has_world() => kept = given::only_what_is_given(&mut file, &files.source, messages.is_empty()),
        With::Bounds if files.has_world() => bounds::meet(&mut file),
        _ => {}
    }
    let mut core = Core::default();
    if messages.is_empty() {
        messages = refuse::file(&file, files.is_role());
        let typed = crate::model(&files.source, &file, false);
        messages.extend(typed.messages);
        core = typed.core;
    }
    if messages.is_empty() && with == With::Bounds && start.is_none() {
        messages = files.harness();
    }
    says(&mut core, &faces);
    one_body(&mut core);
    Ok(Model { source: files.source, file, core, messages, kept, faces })
}

/// How the faces open a process: the one called `start`, or the first.
fn opened(faces: &[Face], start: Option<&str>) -> Option<Proc> {
    faces.iter().find_map(|f| match f {
        Face::Open(n, v) if start.is_none_or(|s| n.text == s) => Some(named(n, v)),
        _ => None,
    })
}
fn named(n: &Name, v: &[Expr]) -> Proc {
    Proc { span: n.span, notes: vec![], kind: Written::Named(n.clone(), v.to_vec()) }
}

fn begin(file: &mut File, with: Option<Proc>) {
    if let Some(p) = with {
        file.parts.retain(|p| !matches!(p.kind, PartKind::Init(_)));
        file.parts.push(Part { span: p.span, notes: vec![], kind: PartKind::Init(p) });
    }
}

/// What each process may say, as the faces have it.
fn says(core: &mut Core, faces: &[Face]) {
    for f in faces {
        if let Face::Says(p, v) = f {
            for q in core.procs.iter_mut().filter(|q| q.name == p.text) {
                q.says = Some(v.iter().map(|n| n.text.clone()).collect());
            }
        }
    }
}

/// One machine of a role, with where its parts were written. `machine` says something only where there is no message.
pub struct Alone {
    pub source: Source,
    pub messages: Vec<Message>,
    pub kept: Vec<String>,
    pub file: File,
    pub machine: Machine,
}

/// The role once for each of its machines, each with its own beginning; or once, with what is wrong in it.
pub fn machines(path: &Path, with: With) -> std::io::Result<Vec<Alone>> {
    let role = load(path, with, None)?;
    if !role.messages.is_empty() {
        return Ok(vec![role.alone(0)]);
    }
    let of = role.processes();
    of.into_iter().map(|p| Ok(load(path, with, Some(&role.core.procs[p].name))?.alone(p))).collect()
}

impl Model {
    /// Every process that is a machine: those of the faces, or else the one that `init` begins with.
    fn processes(&self) -> Vec<Id> {
        let called = |n: &str| (0..self.core.procs.len()).filter(|i| self.core.procs[*i].name == n).collect::<Vec<_>>();
        let said: Vec<Id> = self.faces.iter().flat_map(|f| if let Face::Says(n, _) = f { called(&n.text) } else { vec![] }).collect();
        if said.is_empty() { self.init().iter().map(|i| i.0).collect() } else { said }
    }

    fn init(&self) -> Option<(Id, Vec<E>)> {
        match &self.core.init.as_ref()?.kind {
            ProcKind::Call(i, v) => Some((*i, v.clone())),
            _ => None,
        }
    }

    fn alone(self, process: Id) -> Alone {
        let start = self.init().filter(|i| i.0 == process).map(|i| i.1);
        Alone { source: self.source, messages: self.messages, kept: self.kept, file: self.file, machine: Machine { core: self.core, process, start } }
    }
}
