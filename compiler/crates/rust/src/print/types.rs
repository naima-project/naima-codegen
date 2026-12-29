//! The sorts that stand for types of the program: what they are in the module; how a value of one is written as the program's and
//! read back; and the things that the wiring has only a name for.
use super::name::clean;
use super::sort::numbers;
use super::wiring::Shell;
use super::{list_of, Given, Module};
use ::wiring::tree::{Form, How, Shape, Type};
use core_lang::tree::*;
use std::fmt::Write;

impl Module<'_> {
    /// The type of the program, with the sorts in it as they are called here.
    pub fn type_of(&self, t: &Type) -> String {
        t.text(&|s| self.sort(s))
    }
}

impl Shell<'_, '_> {
    /// Whether this sort is a type of the program here, and has no values of its own. In a trial all but the opaque ones do.
    pub fn is_the_programs(&self, t: &Type) -> bool {
        match t.how {
            How::Opaque => true,
            How::Plain => self.m.given == Given::Module,
            How::Written(_) => false,
        }
    }

    pub fn types_of_the_program(&self) -> String {
        let mut o = String::new();
        for (i, t) in self.w.types.iter().filter(|(_, t)| self.is_the_programs(t)) {
            let ty = match t.how {
                How::Opaque if self.m.given == Given::Invented => "rt::Own<()>".into(),
                How::Opaque => format!("rt::Own<{}>", self.m.type_of(t)),
                _ => format!("rt::Of<{}>", self.m.type_of(t)),
            };
            let _ = writeln!(o, "/// `{}`\npub type {} = {ty};\n", t.line, self.m.sorts[*i]);
        }
        if self.m.given == Given::Module {
            o += &self.written_types();
        }
        o
    }

    // Written, and read back.

    fn written_types(&self) -> String {
        let all = self.w.types.iter().filter_map(|(i, t)| if let How::Written(forms) = &t.how { Some(self.written_type(*i, t, forms)) } else { None });
        all.collect()
    }
    fn written_type(&self, sort: Id, t: &Type, forms: &[Form]) -> String {
        let (writes, reads): (Vec<String>, Vec<String>) = forms.iter().map(|f| self.form(sort, f, self.m.at(t.span))).unzip();
        let (name, ty) = (&self.m.sorts[sort], self.m.type_of(t));
        format!(
            "/// `{}`\nimpl {name} {{\n    \
            pub fn written(&self) -> rt::Ran<{ty}> {{\n        Ok(match self {{\n{}        }})\n    }}\n    \
            /// `None`: the program can write this, and no value here is written so.\n    \
            #[allow(unreachable_patterns)]\n    pub fn read(x: {ty}) -> Option<{name}> {{\n        Some(match x {{\n{}            _ => return None,\n        }})\n    }}\n}}\n\n",
            t.line,
            writes.concat(),
            reads.concat(),
        )
    }
    /// The two lines for one constructor.
    fn form(&self, sort: Id, f: &Form, at: usize) -> (String, String) {
        let fields = &self.m.core.sorts[sort].cons.as_ref().expect("it is written by its constructors")[f.con].fields;
        let names: Vec<String> = numbers(fields.len()).iter().map(|k| format!("w{k}")).collect();
        let all = |one: &dyn Fn(&Sort, &str, Option<&Shape>) -> String| -> Vec<String> { names.iter().zip(fields).enumerate().map(|(k, (n, s))| one(&s.1, n, of_each(&f.shape, k))).collect() };
        let written = all(&|s, n, each| self.m.written(s, n, each, at));
        let mut read = all(&|s, n, each| self.m.read_back(s, n, each));
        for (_, x) in read.iter_mut().enumerate().filter(|(j, _)| self.m.is_boxed(sort, f.con, *j)) {
            *x = format!("Box::new({x})");
        }
        let here = self.m.constructor(sort, f.con);
        let line = |from: String, to: String| format!("            {from} => {to},\n");
        (line(here.clone() + &list_of(&names), shape(&f.shape, &written)), line(shape(&f.shape, &names), here + &list_of(&read)))
    }

    // What is opaque.

    pub fn is_opaque(&self, s: &Sort) -> bool {
        self.w.is_opaque(s)
    }
    fn opaque(&self) -> impl Iterator<Item = (Id, &Type)> {
        self.w.types.iter().filter(|(_, t)| matches!(t.how, How::Opaque)).map(|(i, t)| (*i, t))
    }
    pub fn things(&self) -> String {
        let one = |(i, t): (Id, &Type)| format!("    pub {}: rt::Things<{}>,\n", clean(&self.m.sorts[i]), if self.m.given == Given::Module { self.m.type_of(t) } else { "()".into() });
        let all: String = self.opaque().map(one).collect();
        if all.is_empty() { all } else { format!("/// What the wiring has only a name for.\n#[derive(Default)]\npub struct Things {{\n{all}}}\n\n") }
    }
    /// What comes in is put away under a new name; and what nobody names any more goes.
    pub fn things_come_and_go(&self) -> Option<(String, String)> {
        self.opaque().next()?;
        let mut comes = "        match e {\n".to_string();
        for (e, w) in self.w.events.iter().enumerate().filter(|(_, w)| w.sorts.iter().any(|s| self.is_opaque(s))) {
            let named = |(k, s): (usize, &Sort)| if self.is_opaque(s) { format!("w{k}") } else { "_".into() };
            let names: Vec<String> = w.sorts.iter().enumerate().map(named).collect();
            let none = if self.m.given == Given::Module { "None" } else { "Some(())" };
            let one = |(k, s): (usize, &Sort)| format!(" self.things.{}.comes(w{k}, {none}, {})?;", self.m.thing(s), self.m.at(w.span));
            let all: String = w.sorts.iter().enumerate().filter(|(_, s)| self.is_opaque(s)).map(one).collect();
            let _ = writeln!(comes, "            {} => {{{all} }}", self.j.event(e, &list_of(&names)));
        }
        comes += "            _ => {}\n        }\n        Ok(())\n";
        Some((comes, self.opaque().map(|(i, _)| format!("        self.things.{}.forgets();\n", clean(&self.m.sorts[i]))).collect()))
    }
}

impl Module<'_> {
    /// The field of the things of this sort.
    pub fn thing(&self, s: &Sort) -> String {
        if let Sort::Name(i) = s { clean(&self.sorts[*i]) } else { unreachable!("an opaque sort has a name") }
    }

    /// A value lent as `x`, as the program has it; `each`: the shape in which it has every element.
    fn written(&self, s: &Sort, x: &str, each: Option<&Shape>, at: usize) -> String {
        match s {
            Sort::Num(n) if n.low == Low::Int => format!("rt::int_fits(*{x}, {at})?"),
            Sort::Num(_) => format!("rt::fits(*{x}, {at})?"),
            Sort::List(e) | Sort::Set(e, _) => {
                let one = self.written(e, "x", None, at);
                format!("{x}.iter().map(|x| Ok({})).collect::<rt::Ran<_>>()?", each.map_or(one.clone(), |s| shape(s, &[one])))
            }
            Sort::Name(i) if self.typed.contains(i) => format!("{x}.0.clone()"),
            Sort::Name(_) => format!("{x}.written()?"),
            _ => format!("{x}.clone()"),
        }
    }
    /// The same, back: `x` is the program's.
    fn read_back(&self, s: &Sort, x: &str, each: Option<&Shape>) -> String {
        match s {
            Sort::Num(n) if n.low == Low::Int => format!("rt::int({x})?"),
            Sort::Num(n) => format!("rt::number({x}, {})?", if n.low == Low::Pos { 1 } else { 0 }),
            Sort::List(e) | Sort::Set(e, _) => {
                let one = self.read_back(e, "x", None);
                let one = each.map_or(one.clone(), |s| format!("match x {{ {} => {one}, _ => return None }}", shape(s, &["x".into()])));
                format!("{x}.into_iter().map(|x| Some({one})).collect::<Option<_>>()?")
            }
            Sort::Name(i) if self.typed.contains(i) => format!("rt::Of({x})"),
            Sort::Name(i) => format!("{}::read({x})?", self.sorts[*i]),
            _ => x.into(),
        }
    }
}

/// The shape in which the elements of this field are written, where they have one.
fn of_each(s: &Shape, field: usize) -> Option<&Shape> {
    match s {
        Shape::Each(k, one) if *k == field => Some(&**one),
        Shape::Con(_, v) => v.iter().find_map(|(_, s)| of_each(s, field)),
        Shape::Tuple(v) => v.iter().find_map(|s| of_each(s, field)),
        _ => None,
    }
}

/// As Rust writes it, a value and a pattern alike, with these for the values of the constructor.
fn shape(s: &Shape, values: &[String]) -> String {
    let all = |v: &[Shape]| v.iter().map(|s| shape(s, values)).collect::<Vec<_>>().join(", ");
    match s {
        Shape::Field(k) | Shape::Each(k, _) => values[*k].clone(),
        Shape::Is(t) => t.clone(),
        Shape::Tuple(v) => format!("({})", all(v)),
        Shape::Con(name, v) if v.first().is_some_and(|x| x.0.is_some()) => {
            format!("{name} {{ {} }}", v.iter().map(|(n, s)| format!("{}: {}", n.as_deref().unwrap_or(""), shape(s, values))).collect::<Vec<_>>().join(", "))
        }
        Shape::Con(name, v) => name.clone() + &list_of(&v.iter().map(|x| shape(&x.1, values)).collect::<Vec<_>>()),
    }
}
