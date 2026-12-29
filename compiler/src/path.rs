//! The path from the sources to the program. Everything else in this workspace looks at what goes along it.
use core_lang::tree::Machine;
use rust::Given;
use std::io::Result;
use std::path::Path;
use text::source::{Message, Source};
use types::world::{machines, Alone, With};

/// What is made of one machine, or of a wiring: a module of Rust, or the reasons why there is none.
pub struct Program {
    pub name: String,
    pub rust: Option<String>,
    pub messages: Vec<Message>,
    /// Of a wiring: what may stop a run, and nobody has shown that it cannot.
    pub perhaps: Vec<Message>,
    /// Of a wiring: what is wrong, and refuses nothing yet.
    pub warnings: Vec<Message>,
    pub source: Source,
}

/// The wiring as one module, with its machines inside. The first line reads the wiring and its roles, and gives them one CORE.
/// `words`: with a module of what it and the code around it say to each other, as bytes.
pub fn joined(wiring: &Path, outside: Option<&Path>, given: Given, words: bool) -> Result<Program> {
    let mut j = wiring::load_apart(wiring, outside)?;
    if !j.messages.is_empty() {
        return Ok(Program { name: String::new(), rust: None, messages: j.messages, perhaps: j.perhaps, warnings: j.warnings, source: j.source });
    }
    if given == Given::Invented {
        j.wiring.make_up_sorts();
    }
    let (rust, messages) = if words { rust::with_words(&j.wiring, &j.source) } else { rust::joined(&j.wiring, &j.source, given) };
    let name = wiring.file_stem().map_or(String::new(), |n| n.to_string_lossy().into());
    Ok(Program { name, rust: messages.is_empty().then_some(rust), messages, perhaps: j.perhaps, warnings: j.warnings, source: j.source })
}

/// Every machine of a role, from its folder to Rust. The first line reads the files and joins them (text, syntax), and gives
/// each name its meaning and each term its sort (types): what comes out is CORE.
pub fn programs(role: &Path, with: With, given: Given) -> Result<Vec<Program>> {
    let machines = machines(role, with)?;
    Ok(machines.into_iter().map(|m| program(m, with, given)).collect())
}

/// For a trial: a few values in a small world, else as many as there are numbers.
pub fn make_up_sorts(m: &mut Machine, with: With) {
    if with == With::Bounds { m.core.make_up_small_sorts() } else { m.core.make_up_sorts() }
}

fn program(mut m: Alone, with: With, given: Given) -> Program {
    if !m.messages.is_empty() {
        return Program { name: String::new(), rust: None, messages: m.messages, perhaps: vec![], warnings: vec![], source: m.source };
    }
    if given == Given::Invented {
        make_up_sorts(&mut m.machine, with);
    }
    let table = steps::machine(&m.machine);
    let (rust, refused) = rust::module(&table, &m.source, given);
    let messages = [table.messages, refused].concat();
    Program { name: m.machine.name().into(), rust: messages.is_empty().then_some(rust), messages, perhaps: vec![], warnings: vec![], source: m.source }
}
