//! Names that Rust takes, each used once where it must be.
use core_lang::tree::Id;
use std::collections::{BTreeMap, BTreeSet};

const TAKEN: &[&str] = &[
    "as", "async", "await", "box", "break", "const", "continue", "crate", "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "gen", "if",
    "impl", "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv", "pub", "ref", "return", "self", "static", "struct", "super", "trait",
    "true", "try", "type", "typeof", "unsafe", "unsized", "use", "virtual", "where", "while", "yield", "abstract", "become", "Self",
    // What the printed text uses itself.
    "rt", "given", "found", "said", "steps", "out", "at", "word", "state", "step", "clone", "size", "below", "answers", "Some", "None", "Ok", "Err", "Vec", "String", "bool",
    "u64", "u128", "u32", "State", "Step", "Word", "Option", "Result", "Box", "Eq", "Ord", "Clone", "Debug", "Copy", "Default", "Drop", "Fn", "FnMut", "FnOnce", "Send", "Sync", "Iterator",
];

/// The name of the model as one of Rust.
pub fn clean(n: &str) -> String {
    let n: String = n.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else if c == '.' { '_' } else { 'q' }).collect();
    if TAKEN.contains(&n.as_str()) || n == "_" || n.is_empty() { format!("{n}_") } else { n }
}

/// This name, or `x_2`, `x_3`, .. where it is used already.
pub fn unused(n: String, used: &mut BTreeSet<String>) -> String {
    let mut out = n.clone();
    let mut k = 1;
    while !used.insert(out.clone()) {
        k += 1;
        out = format!("{n}_{k}");
    }
    out
}

/// The names of the model as names of Rust, all different.
pub fn different<'n>(names: impl Iterator<Item = &'n String>, used: &mut BTreeSet<String>) -> Vec<String> {
    names.map(|n| unused(clean(n), used)).collect()
}

/// A variable in the printed text: its name there, and whether it is a reference to the value.
#[derive(Clone)]
pub struct Named {
    pub text: String,
    pub reference: bool,
    /// Of a list: a reference to a part of it, `&[T]`.
    pub part: bool,
    /// Of a reference that leads into the value of another variable: the name of that one.
    pub into: Option<String>,
}

impl Named {
    /// The name of the value that is read under this one.
    pub fn root(&self) -> &str {
        self.into.as_ref().unwrap_or(&self.text)
    }
}

/// The variables that one function has in scope, and every name it has used so far.
#[derive(Clone, Default)]
pub struct Scope {
    pub of: BTreeMap<Id, Named>,
    used: BTreeSet<String>,
}

impl Scope {
    /// Nothing in it, and these names are not to be given.
    pub fn without(names: &[&str]) -> Scope {
        Scope { of: BTreeMap::new(), used: names.iter().map(|n| n.to_string()).collect() }
    }
    /// A name for a value that is no variable of the model.
    pub fn unused(&mut self, n: &str) -> String {
        unused(n.into(), &mut self.used)
    }
    /// A name of its own for the variable, as near to `n` as can be.
    pub fn enter(&mut self, i: Id, n: String, reference: bool) -> String {
        let text = unused(n, &mut self.used);
        self.of.insert(i, Named { text: text.clone(), reference, part: false, into: None });
        text
    }
}
