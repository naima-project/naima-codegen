//! What every printer of a tree needs: pieces with a sign between them, and pieces that may not be there.
use std::fmt::{self, Display, Formatter};

/// What a function writes.
pub struct Show<F>(pub F);

impl<F: Fn(&mut Formatter) -> fmt::Result> Display for Show<F> {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        self.0(f)
    }
}

/// Each piece as `one` writes it, with `by` between two.
pub fn join<'a, T>(v: &'a [T], by: &'a str, one: impl Fn(&'a T, &mut Formatter) -> fmt::Result + 'a) -> impl Display + 'a {
    Show(move |f: &mut Formatter| {
        for (i, x) in v.iter().enumerate() {
            if i > 0 {
                f.write_str(by)?;
            }
            one(x, f)?;
        }
        Ok(())
    })
}

pub fn list<'a, T: Display>(v: &'a [T], by: &'a str) -> impl Display + 'a {
    join(v, by, |x, f| write!(f, "{x}"))
}

/// All the pieces between two signs; nothing at all when there is no piece.
pub fn some<'a, T>(v: &'a [T], open: &'a str, all: impl Display + 'a, close: &'a str) -> impl Display + 'a {
    Show(move |f: &mut Formatter| if v.is_empty() { Ok(()) } else { write!(f, "{open}{all}{close}") })
}

/// A piece that may not be there, with what stands before it.
pub fn after<'a, T: Display>(before: &'a str, x: &'a Option<T>) -> impl Display + 'a {
    Show(move |f: &mut Formatter| x.as_ref().map_or(Ok(()), |x| write!(f, "{before}{x}")))
}
