//! Says to the compiler which compiler it is: a hash of the sources that it is made of, in `COMPILER_BUILD`. The same sources
//! give the same hash on every machine: names are from here with `/`, in order, and line ends are not looked at.
use std::path::Path;

#[path = "src/commands/sha256.rs"]
mod sha256;

const PARTS: [&str; 5] = ["Cargo.lock", "Cargo.toml", "crates", "queue", "src"];
const KINDS: [&str; 5] = ["lock", "mcrl2", "rs", "toml", "ts"];

fn main() {
    let mut files = vec![];
    for part in PARTS {
        println!("cargo:rerun-if-changed={part}");
        find(part, &mut files);
    }
    files.sort();
    let each: String = files.iter().map(|name| format!("{name} {}\n", hash(name))).collect();
    println!("cargo:rustc-env=COMPILER_BUILD={}", sha256::sha256(each.as_bytes()));
}

fn find(name: &str, out: &mut Vec<String>) {
    let path = Path::new(name);
    if !path.is_dir() {
        if path.extension().and_then(|e| e.to_str()).is_some_and(|e| KINDS.contains(&e)) {
            out.push(name.to_string());
        }
        return;
    }
    for entry in std::fs::read_dir(path).expect("a folder of sources") {
        let below = entry.expect("a source").file_name().to_string_lossy().into_owned();
        // What editors and systems put beside the sources begins with a dot.
        if !below.starts_with('.') {
            find(&format!("{name}/{below}"), out);
        }
    }
}

fn hash(name: &str) -> String {
    let mut bytes = std::fs::read(name).expect("a source");
    bytes.retain(|b| *b != b'\r');
    sha256::sha256(&bytes)
}
