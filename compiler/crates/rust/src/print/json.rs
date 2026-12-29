//! JSON as text: the keys in the order given, so that the same data are the same bytes.
use std::fmt::Write;

pub enum Json {
    Null,
    Bool(bool),
    Num(usize),
    Str(String),
    List(Vec<Json>),
    Object(Vec<(&'static str, Json)>),
}

impl Json {
    pub fn str(s: impl Into<String>) -> Json {
        Json::Str(s.into())
    }
    /// With two spaces a level and a line at the end.
    pub fn text(&self) -> String {
        let mut o = String::new();
        self.put(&mut o, 0);
        o.push('\n');
        o
    }
    fn put(&self, o: &mut String, deep: usize) {
        let many = |o: &mut String, ends: [char; 2], n: usize, one: &dyn Fn(&mut String, usize)| {
            o.push(ends[0]);
            for k in 0..n {
                let _ = write!(o, "{}\n{}", if k > 0 { "," } else { "" }, "  ".repeat(deep + 1));
                one(o, k);
            }
            if n > 0 {
                let _ = write!(o, "\n{}", "  ".repeat(deep));
            }
            o.push(ends[1]);
        };
        match self {
            Json::Null => *o += "null",
            Json::Bool(b) => *o += if *b { "true" } else { "false" },
            Json::Num(n) => drop(write!(o, "{n}")),
            Json::Str(s) => quoted(o, s),
            Json::List(v) => many(o, ['[', ']'], v.len(), &|o, k| v[k].put(o, deep + 1)),
            Json::Object(v) => many(o, ['{', '}'], v.len(), &|o, k| {
                quoted(o, v[k].0);
                *o += ": ";
                v[k].1.put(o, deep + 1);
            }),
        }
    }
}

fn quoted(o: &mut String, s: &str) {
    o.push('"');
    for c in s.chars() {
        match c {
            '"' | '\\' => drop(write!(o, "\\{c}")),
            '\n' => *o += "\\n",
            '\r' => *o += "\\r",
            '\t' => *o += "\\t",
            c if c < ' ' => drop(write!(o, "\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
}
