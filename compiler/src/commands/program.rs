//! Explicit whole-program entry. No role-directory conventions, faces or wiring.
use super::{again, sha256::sha256, shown, FAULT, REFUSED};
use crate::{args::Args, cannot_read, Answer};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use syntax::model::{parse, refuse, tree::PartKind};
use text::source::{Message, Source};

pub(super) fn run(args: Args<'_>) -> Answer {
    let (entry, folder) = match args.paths[..] {
        [entry, folder] if !args.has("--text") => (entry, folder),
        [entry] if args.has("--text") => (entry, entry),
        _ => return Err(None),
    };
    let entry = Path::new(entry).canonicalize().map_err(cannot_read)?;
    let base = match args.value("--source-root") {
        Some(dir) => Path::new(dir).canonicalize().map_err(cannot_read)?,
        None => entry.parent().ok_or(None)?.to_owned(),
    };
    let mut package = Package::default();
    if let Err(why) = package.add(&base, &entry, "") {
        return Ok((why + "\n", FAULT));
    }
    if args.has("--text") {
        return Ok((Source::fragments(package.files).text, 0));
    }
    let sources: Vec<_> = std::mem::take(&mut package.hashes).into_iter().collect();
    let from_root = entry.strip_prefix(&base).ok().and_then(Path::to_str).unwrap_or_default().replace(std::path::MAIN_SEPARATOR, "/");
    let mut inputs = args.values("--input");
    let mut questions = args.values("--ask");
    // Their order and their number say nothing.
    for names in [&mut inputs, &mut questions] {
        names.sort_unstable();
        names.dedup();
    }
    let without = args.values("--without");
    if let Some(w) = without.iter().find(|w| !rust::OPTIMISATIONS.contains(*w)) {
        return Ok((format!("--without {w}: one of {}\n", rust::OPTIMISATIONS.join(", ")), REFUSED));
    }
    let wit = args.value("--wit").map(String::as_str);
    let component = args.has("--component");
    if component && wit.is_none() {
        return Ok(("--component: a component implements a package: give `--wit namespace:name`\n".into(), REFUSED));
    }
    let made_from = again::from(&(&from_root, &inputs, &questions, &without, wit, component, args.has("--joint")), &sources);
    let mut names = vec!["program.rs"];
    names.extend(wit.map(|_| "program.wit"));
    names.extend(component.then_some("component.rs"));
    // Where there was something to warn of, it is told again: only a compile knows it.
    if again::fresh(Path::new(folder), &made_from, &names) {
        names.push("manifest.json");
        return Ok((names.iter().map(|n| told(folder, n, false)).collect(), 0));
    }
    let source = Source::fragments(package.files);
    let (file, mut messages) = parse::file(&source);
    if messages.is_empty() {
        messages.extend(refuse::file(&file, false));
        for part in file
            .parts
            .iter()
            .filter(|p| matches!(p.kind, PartKind::Init(_)))
            .skip(1)
        {
            messages.push(Message::fault(
                part.span,
                "multiple initial processes",
                "one init per program",
            ));
        }
    }
    if !messages.is_empty() {
        return Ok((shown(&messages, &source), REFUSED));
    }
    let typed = types::model(&source, &file, true);
    if !typed.messages.is_empty() {
        return Ok((shown(&typed.messages, &source), REFUSED));
    }
    let asks = rust::Asks { inputs: &inputs, questions: &questions, without: &without, joint: args.has("--joint") };
    let (code, facts) = match rust::program(typed.core, &source, &asks) {
        Ok(made) => made,
        Err(messages) => return Ok((shown(&messages, &source), REFUSED)),
    };
    let flags = rust::Flags {
        compiler: env!("CARGO_PKG_VERSION"),
        entry: &from_root,
        sources: &sources,
        inputs: &inputs,
        asks: &questions,
        wit,
    };
    eprint!("{}", shown(&facts.warnings, &source));
    let (manifest, wit) = match facts.write(&flags) {
        Ok(made) => made,
        Err(why) => return Ok((format!("{why}\n"), REFUSED)),
    };
    let adapter = match component.then(|| facts.component(&flags)).transpose() {
        Ok(made) => made,
        Err(why) => return Ok((format!("{why}\n"), REFUSED)),
    };
    let mut files = vec![("program.rs", code)];
    files.extend(wit.map(|w| ("program.wit", w)));
    files.extend(adapter.map(|a| ("component.rs", a)));
    let outputs: Vec<_> = files.iter().map(|(n, text)| (*n, sha256(text.as_bytes()))).collect();
    // The manifest last: who finds a new one finds what it tells.
    files.push(("manifest.json", again::sealed(&manifest, &made_from, &outputs)));
    // All of them or none: see `again`.
    std::fs::create_dir_all(folder).map_err(cannot_write)?;
    let changed = again::replace(Path::new(folder), &files).map_err(cannot_write)?;
    Ok((files.iter().zip(changed).map(|(f, c)| told(folder, f.0, c)).collect(), 0))
}

/// The line that says what became of an output.
fn told(folder: &str, name: &str, changed: bool) -> String {
    format!("{}    {}\n", if changed { "made" } else { "same" }, Path::new(folder).join(name).display())
}

fn cannot_write(e: std::io::Error) -> Option<String> {
    Some(format!("cannot write: {e}"))
}

/// Expand each dependency at its first include and retain source coordinates.
#[derive(Default)]
struct Package {
    files: Vec<(String, String, usize)>,
    pending: BTreeSet<PathBuf>,
    done: BTreeSet<PathBuf>,
    /// The sha256 of each file, by its name from the root.
    hashes: BTreeMap<String, String>,
}

impl Package {
    /// `site` is where the file is asked for, as a message begins; empty for the entry.
    fn add(&mut self, base: &Path, path: &Path, site: &str) -> Result<(), String> {
        let refused = |why: &str| format!("{site}fault: {why}");
        let relative = path.strip_prefix(base).map_err(|_| refused("file outside the source root"))?;
        if self.done.contains(path) {
            return Ok(());
        }
        if !self.pending.insert(path.to_owned()) {
            return Err(refused("cyclic include"));
        }
        let name = relative
            .to_str()
            .ok_or_else(|| refused("non-UTF8 file name"))?
            .replace(std::path::MAIN_SEPARATOR, "/");
        let text = std::fs::read_to_string(path).map_err(|e| refused(&format!("cannot read `{name}`: {e}")))?;
        self.hashes.insert(name.clone(), sha256(text.as_bytes()));
        let mut start = 0;
        let mut skipped = 0;
        let mut end = 0;
        for (line, s) in text.split_inclusive('\n').enumerate() {
            let before = end;
            end += s.len();
            let mut fields = s.split_whitespace();
            if fields.next() != Some("%include") {
                continue;
            }
            let column = s.chars().take_while(|c| c.is_whitespace()).count() + 1;
            let here = format!("{name}:{}:{column}: ", line + 1);
            let at = |why: &str| format!("{here}fault: {why}");
            let file = Path::new(fields.next().ok_or_else(|| at("missing include path"))?);
            if file.is_absolute() || fields.next().is_some_and(|s| !s.starts_with('%')) {
                return Err(at("expected one relative include path"));
            }
            let child = path
                .parent()
                .ok_or_else(|| at("missing directory"))?
                .join(file)
                .canonicalize()
                .map_err(|e| at(&format!("cannot include `{}`: {e}", file.display())))?;
            if start < before {
                self.files
                    .push((name.clone(), text[start..before - 1].to_owned(), skipped));
            }
            self.add(base, &child, &here)?;
            start = end;
            skipped = line + 1;
        }
        if start < text.len() || skipped == 0 {
            self.files.push((name, text[start..].to_owned(), skipped));
        }
        self.pending.remove(path);
        self.done.insert(path.to_owned());
        Ok(())
    }
}
