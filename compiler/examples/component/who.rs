// The given sort `Who`: a name of ASCII letters and digits. Its bytes in the component are those of the name.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Who(pub String);

impl Who {
    pub fn named(name: &[u8]) -> Option<Who> {
        let good = !name.is_empty() && name.iter().all(u8::is_ascii_alphanumeric);
        good.then(|| Who(String::from_utf8_lossy(name).into_owned()))
    }
}

// The model keeps a `Who` inside a sort with constructors, so it has a text form too.
impl rt::Val for Who {
    fn put(&self, o: &mut String) {
        *o += &self.0;
    }
    fn get(s: &mut &str) -> Option<Who> {
        let t = s.trim_start_matches(' ');
        let end = t.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(t.len());
        *s = &t[end..];
        Who::named(t[..end].as_bytes())
    }
    fn make(seed: &mut u64, _: u32) -> Who {
        Who(format!("w{}", rt::roll(seed) % 4))
    }
}
