//! What makes a compile of a program repeatable: the manifest says what it was made from and what was written, so that
//! the same compile again writes nothing; and files are replaced whole, all of them or none, the manifest last.
use super::sha256::sha256;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Which compiler this is: see `build.rs`.
const BUILD: &str = env!("COMPILER_BUILD");

/// A name of the outermost object: nothing else has it at this depth.
const WARNS: &str = "\n  \"warnings\": [";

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

/// Whether the folder holds, untouched, what a compile from `from` wrote, with no warning: the manifest and each of `names`.
pub fn fresh(folder: &Path, from: &str, names: &[&str]) -> bool {
    let Ok(manifest) = std::fs::read_to_string(folder.join("manifest.json")) else { return false };
    let Some((body, seal)) = manifest.rsplit_once(SEAL) else { return false };
    let found: io::Result<Vec<_>> = names.iter().map(|n| Ok((*n, sha256(&std::fs::read(folder.join(n))?)))).collect();
    !body.contains(WARNS) && seal == format!("{}\"\n}}\n", sha256(body.as_bytes())) && found.is_ok_and(|f| body.ends_with(&record(from, &f)))
}

/// Puts each text in its file and says which files changed: all of them, or, with an error, none. A file that holds its
/// text already is not touched. The others are written whole beside their places; only when all are written, and the
/// earlier ones have a second name, are they moved there, in the order given; and where one cannot be moved, those that
/// were are put back. One compiler at a time does this in a folder.
pub fn replace(folder: &Path, files: &[(&str, String)]) -> io::Result<Vec<bool>> {
    let _alone = alone(folder)?;
    publish(folder, files, &mut rename)
}

/// A file on its way: the text to come, and the earlier one if there was one.
struct Moving {
    target: PathBuf,
    new: PathBuf,
    old: Option<PathBuf>,
}

fn publish(folder: &Path, files: &[(&str, String)], mv: &mut dyn FnMut(&Path, &Path) -> io::Result<()>) -> io::Result<Vec<bool>> {
    for (name, _) in files {
        // What is not a file cannot be replaced by one, and is of somebody else.
        if std::fs::metadata(folder.join(name)).is_ok_and(|m| !m.is_file()) {
            return Err(io::Error::other(format!("`{name}` is there and is not a file")));
        }
    }
    let changed: Vec<bool> = files.iter().map(|(name, text)| std::fs::read(folder.join(name)).map_or(true, |old| old != text.as_bytes())).collect();
    let mut moving = vec![];
    let ready = files.iter().zip(&changed).filter(|(_, c)| **c).try_for_each(|((name, text), _)| prepare(folder, name, text, &mut moving));
    let mut moved = 0;
    let done = ready.and_then(|()| {
        moving.iter().try_for_each(|m| {
            mv(&m.new, &m.target).map_err(|e| told(&m.target, e))?;
            moved += 1;
            Ok(())
        })
    });
    let mut wrong: Vec<String> = done.err().iter().map(|e| e.to_string()).collect();
    let failed = !wrong.is_empty();
    for (k, m) in moving.iter().enumerate() {
        let undone = match &m.old {
            Some(old) if failed && k < moved => mv(old, &m.target).map_err(|e| format!("the earlier `{}` could not be put back, and is `{}`: {e}", m.target.display(), old.display())),
            None if failed && k < moved => gone(&m.target),
            Some(old) => gone(old),
            None => Ok(()),
        };
        wrong.extend(undone.err());
        if k >= moved {
            wrong.extend(gone(&m.new).err());
        }
    }
    if wrong.is_empty() { Ok(changed) } else { Err(io::Error::other(wrong.join("; "))) }
}

/// Writes the text to come, and gives the earlier file a second name.
fn prepare(folder: &Path, name: &str, text: &str, moving: &mut Vec<Moving>) -> io::Result<()> {
    let target = folder.join(name);
    let (new, mut file) = beside(folder, name)?;
    moving.push(Moving { target: target.clone(), new, old: None });
    file.write_all(text.as_bytes()).map_err(|e| told(&target, e))?;
    if target.try_exists()? {
        let (old, copy) = beside(folder, name)?;
        moving.last_mut().expect("just put there").old = Some(old.clone());
        std::fs::copy(&target, &old).and_then(|_| copy.set_modified(std::fs::metadata(&target)?.modified()?)).map_err(|e| told(&target, e))?;
    }
    Ok(())
}

fn told(path: &Path, e: io::Error) -> io::Error {
    io::Error::new(e.kind(), format!("`{}`: {e}", path.display()))
}

fn gone(path: &Path) -> Result<(), String> {
    std::fs::remove_file(path).map_err(|e| format!("`{}` could not be removed: {e}", path.display()))
}

/// Held by the one compiler that writes in this folder; the system lets it go when the compiler ends, however it ends.
#[cfg(not(windows))]
fn alone(folder: &Path) -> io::Result<std::fs::File> {
    let folder = std::fs::File::open(folder)?;
    folder.lock().map(|()| folder)
}

/// A folder cannot be locked here: a file that only one can have open, and that goes when it is closed.
#[cfg(windows)]
fn alone(folder: &Path) -> io::Result<std::fs::File> {
    use std::os::windows::fs::OpenOptionsExt;
    const DELETE_ON_CLOSE: u32 = 0x0400_0000;
    const IN_USE: i32 = 32;
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create(true).share_mode(0).custom_flags(DELETE_ON_CLOSE);
    for _ in 0..6000 {
        match options.open(folder.join("manifest.json.lock")) {
            Err(e) if e.raw_os_error() == Some(IN_USE) || e.kind() == io::ErrorKind::PermissionDenied => std::thread::sleep(Duration::from_millis(10)),
            done => return done,
        }
    }
    Err(io::Error::other("another compiler has been writing in this folder for a minute"))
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

#[cfg(test)]
mod tests {
    use super::*;

    const NAMES: [&str; 3] = ["program.rs", "program.wit", "manifest.json"];

    fn folder(name: &str) -> PathBuf {
        let folder = std::env::temp_dir().join(format!("again-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir(&folder).unwrap();
        folder
    }

    fn texts(of: &str) -> Vec<(&'static str, String)> {
        NAMES.iter().map(|n| (*n, format!("{of} {n}"))).collect()
    }

    fn held(folder: &Path) -> Vec<(String, String)> {
        let mut all: Vec<_> = std::fs::read_dir(folder).unwrap().map(|e| e.unwrap()).map(|e| (e.file_name().into_string().unwrap(), std::fs::read_to_string(e.path()).unwrap())).collect();
        all.sort();
        all
    }

    /// Whichever move fails, what was there is there, and nothing else.
    #[test]
    fn a_move_that_fails_undoes_those_before_it() {
        for first in [false, true] {
            for bad in 0..NAMES.len() {
                let at = folder(&format!("undo-{first}-{bad}"));
                if !first {
                    replace(&at, &texts("old")).unwrap();
                }
                let before = held(&at);
                let mut moves = 0;
                let failed = publish(&at, &texts("new"), &mut |a, b| {
                    moves += 1;
                    if moves == bad + 1 { Err(io::Error::other("no")) } else { rename(a, b) }
                });
                assert!(failed.unwrap_err().to_string().contains(NAMES[bad]));
                assert_eq!(held(&at), before, "{first} {bad}");
                assert_eq!(replace(&at, &texts("new")).unwrap(), [true; 3]);
                assert_eq!(held(&at).len(), 3);
                std::fs::remove_dir_all(at).unwrap();
            }
        }
    }

    /// Where not even that can be done, it is said, and the earlier text is still in the folder.
    #[test]
    fn what_cannot_be_put_back_is_told_and_kept() {
        let at = folder("kept");
        replace(&at, &texts("old")).unwrap();
        let mut moves = 0;
        let failed = publish(&at, &texts("new"), &mut |a, b| {
            moves += 1;
            if moves > 1 { Err(io::Error::other("no")) } else { rename(a, b) }
        });
        assert!(failed.unwrap_err().to_string().contains("could not be put back"));
        let after = held(&at);
        assert!(after.iter().any(|(name, text)| name.ends_with(".tmp") && text == "old program.rs"), "{after:?}");
        assert!(after.contains(&("manifest.json".into(), "old manifest.json".into())), "{after:?}");
        std::fs::remove_dir_all(at).unwrap();
    }

    #[test]
    fn what_is_not_a_file_is_refused_before_anything_moves() {
        let at = folder("not-a-file");
        std::fs::write(at.join("program.rs"), "old").unwrap();
        std::fs::create_dir(at.join("manifest.json")).unwrap();
        assert!(replace(&at, &texts("new")).unwrap_err().to_string().contains("manifest.json"));
        assert_eq!(std::fs::read_to_string(at.join("program.rs")).unwrap(), "old");
        assert_eq!(std::fs::read_dir(&at).unwrap().count(), 2);
        std::fs::remove_dir_all(at).unwrap();
    }
}
