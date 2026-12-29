//! What makes a compile of a program repeatable: the manifest says what it was made from and what was written, so that
//! the same compile again writes nothing; and files are replaced whole, the manifest last.
use super::sha256::sha256;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Which compiler this is: see `build.rs`.
const BUILD: &str = env!("COMPILER_BUILD");

const SEAL: &str = ",\n  \"seal\": \"";

/// One hash for all that the outputs depend on. `asked` holds the flags, `sources` each file read with its hash.
pub fn from(asked: &impl std::fmt::Debug, sources: &[(String, String)]) -> String {
    sha256(format!("{:?}", (BUILD, asked, sources)).as_bytes())
}

/// The last fields of the manifest, but for the seal.
fn record(from: &str, outputs: &[(&str, String)]) -> String {
    let each: Vec<_> = outputs.iter().map(|(path, hash)| format!("    {{\n      \"path\": \"{path}\",\n      \"sha256\": \"{hash}\"\n    }}")).collect();
    format!(",\n  \"build\": \"{BUILD}\",\n  \"from\": \"{from}\",\n  \"outputs\": [\n{}\n  ]", each.join(",\n"))
}

/// The manifest with its record, and with the hash of all that as its seal.
pub fn sealed(manifest: &str, from: &str, outputs: &[(&str, String)]) -> String {
    let body = manifest.strip_suffix("\n}\n").expect("the manifest is an object").to_string() + &record(from, outputs);
    let seal = sha256(body.as_bytes());
    format!("{body}{SEAL}{seal}\"\n}}\n")
}

/// Whether the folder holds, untouched, what a compile from `from` wrote: the manifest and each of `names`.
pub fn fresh(folder: &Path, from: &str, names: &[&str]) -> bool {
    let Ok(manifest) = std::fs::read_to_string(folder.join("manifest.json")) else { return false };
    let Some((body, seal)) = manifest.rsplit_once(SEAL) else { return false };
    let found: io::Result<Vec<_>> = names.iter().map(|n| Ok((*n, sha256(&std::fs::read(folder.join(n))?)))).collect();
    seal == format!("{}\"\n}}\n", sha256(body.as_bytes())) && found.is_ok_and(|f| body.ends_with(&record(from, &f)))
}

/// Puts each text in its file and says which files changed. A file that holds its text already is not touched. The others
/// are written whole beside their places; only when all are written are they moved there, in the order given.
pub fn replace(folder: &Path, files: &[(&str, String)]) -> io::Result<Vec<bool>> {
    let changed: Vec<bool> = files.iter().map(|(name, text)| std::fs::read(folder.join(name)).map_or(true, |old| old != text.as_bytes())).collect();
    let mut written = vec![];
    let all = files.iter().zip(&changed).filter(|(_, c)| **c).try_for_each(|((name, text), _)| {
        let (tmp, mut file) = beside(folder, name)?;
        written.push((tmp, folder.join(name)));
        file.write_all(text.as_bytes())
    });
    let all = all.and_then(|()| written.iter().try_for_each(|(tmp, target)| rename(tmp, target)));
    if all.is_err() {
        written.iter().for_each(|(tmp, _)| drop(std::fs::remove_file(tmp)));
    }
    all.map(|()| changed)
}

/// A new file that nobody else has: one left by a compiler that died may have the same number as this one.
fn beside(folder: &Path, name: &str) -> io::Result<(PathBuf, std::fs::File)> {
    let mut k = 0;
    loop {
        let path = folder.join(format!("{name}.{}.{k}.tmp", std::process::id()));
        match std::fs::File::create_new(&path) {
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => k += 1,
            made => return made.map(|file| (path, file)),
        }
    }
}

/// On Windows a file that another program has open for a moment cannot be replaced: it is tried again.
fn rename(from: &Path, to: &Path) -> io::Result<()> {
    for _ in 0..200 {
        match std::fs::rename(from, to) {
            Err(e) if cfg!(windows) && e.kind() == io::ErrorKind::PermissionDenied => std::thread::sleep(Duration::from_millis(10)),
            done => return done,
        }
    }
    std::fs::rename(from, to)
}
