//! From one file to what is or is not understood in it, whichever of our forms it has.
use crate::beside::{self, faces, package, store};
use crate::model::{self, note};
use crate::wiring::{self, tree::LineKind};
use std::path::Path;
use text::source::{Message, Source, Span};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Form {
    Model,
    Wiring,
    Faces,
    Store,
    Package,
}

impl Form {
    /// By the name of the file alone.
    pub fn of(path: &Path) -> Option<Form> {
        Some(match path.file_name()?.to_str()? {
            "wiring.txt" => Form::Wiring,
            "faces.txt" => Form::Faces,
            "store.txt" => Form::Store,
            "crate.txt" => Form::Package,
            n if n.ends_with(".mcrl2") => Form::Model,
            _ => return None,
        })
    }
    pub fn text(self) -> &'static str {
        match self {
            Form::Model => "model",
            Form::Wiring => "wiring",
            Form::Faces => "faces",
            Form::Store => "store",
            Form::Package => "package",
        }
    }
}

/// `spec.mcrl2` is a role, to be compiled; any other model is a world or a harness, which is only walked.
pub fn is_role(path: &Path) -> bool {
    path.file_name().is_some_and(|n| n == "spec.mcrl2")
}

pub struct Read {
    pub messages: Vec<Message>,
    /// The file written again from its tree.
    pub again: String,
    /// The tree of `again` is the same tree. Asked only of a file without faults.
    pub same: bool,
    pub inside: Vec<(String, Span)>,
}

/// One file, read; and if it can be read, written again and read again.
pub fn read(source: &Source, form: Form) -> Read {
    match form {
        Form::Model => a_model(source),
        Form::Wiring => a_wiring(source),
        Form::Faces => twice(source, faces::read, |t| beside::print(t)).1,
        Form::Store => twice(source, store::read, |t| beside::print(t)).1,
        Form::Package => twice(source, package::read, |t| beside::print(t)).1,
    }
}

fn a_model(source: &Source) -> Read {
    let (tree, mut r) = twice(source, model::parse::file, model::print::file);
    r.messages.extend(model::refuse::file(&tree, is_role(source.path.as_ref())));
    r.messages.extend(note::file(source, &tree));
    r
}

fn a_wiring(source: &Source) -> Read {
    let (tree, mut r) = twice(source, wiring::parse::file, wiring::print::file);
    for l in &tree.lines {
        r.messages.extend(l.notes.iter().filter_map(|n| note::read(source, n).err()).map(|m| *m));
        if let LineKind::Part { folder: p, .. } | LineKind::Through { folder: p, .. } = &l.kind {
            r.inside.push((format!("{p}/wiring.txt"), p.span));
        }
    }
    r
}

fn twice<T: PartialEq>(source: &Source, parse: impl Fn(&Source) -> (T, Vec<Message>), print: impl Fn(&T) -> String) -> (T, Read) {
    let (tree, messages) = parse(source);
    let mut r = Read { messages, again: String::new(), same: true, inside: vec![] };
    if r.messages.is_empty() {
        r.again = print(&tree);
        let (other, faults) = parse(&Source::new(source.path.clone(), r.again.clone()));
        r.same = faults.is_empty() && other == tree;
    }
    (tree, r)
}
