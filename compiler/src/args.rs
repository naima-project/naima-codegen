//! The words after a command: its paths, its flags, and the flags that come with a value.
use std::path::Path;

pub struct Args<'a> {
    pub paths: Vec<&'a String>,
    flags: Vec<&'a str>,
    values: Vec<(&'a str, &'a String)>,
}

impl<'a> Args<'a> {
    /// `None` where there is a flag that the command does not have, or one without its value.
    pub fn of(words: &'a [String], flags: &[&str], with_value: &[&str]) -> Option<Args<'a>> {
        let mut a = Args { paths: vec![], flags: vec![], values: vec![] };
        let mut words = words.iter();
        while let Some(w) = words.next() {
            match w.as_str() {
                f if flags.contains(&f) => a.flags.push(f),
                f if with_value.contains(&f) => a.values.push((f, words.next()?)),
                f if f.starts_with("--") => return None,
                _ => a.paths.push(w),
            }
        }
        Some(a)
    }
    pub fn has(&self, flag: &str) -> bool {
        self.flags.contains(&flag)
    }
    pub fn value(&self, flag: &str) -> Option<&'a String> {
        self.values.iter().rfind(|v| v.0 == flag).map(|v| v.1)
    }
    pub fn values(&self, flag: &str) -> Vec<&'a str> {
        self.values.iter().filter(|v| v.0 == flag).map(|v| v.1.as_str()).collect()
    }
    /// `None` where it is no number.
    pub fn number(&self, flag: &str, other: usize) -> Option<usize> {
        self.value(flag).map_or(Some(other), |n| n.parse().ok())
    }
    /// The one path, where there is one.
    pub fn path(&self) -> Option<&'a Path> {
        if let [p] = self.paths[..] { Some(p.as_ref()) } else { None }
    }
}
