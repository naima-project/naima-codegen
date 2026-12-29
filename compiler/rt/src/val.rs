//! Values of any sort: compared as mCRL2 does, written and read as text, and made up for a trial.
use crate::rows::Rows;
use crate::{stop, Int, Map, Ran, Rest, Set, What};
use std::fmt::Debug;

pub trait Val: Clone + Ord + Debug + Send + Sync + 'static {
    /// `==`; of maps, key by key.
    fn same(&self, o: &Self, _at: u32) -> Ran<bool> {
        Ok(self == o)
    }
    /// `<`; of sets, "a part, and not all".
    fn less(&self, o: &Self, _at: u32) -> Ran<bool> {
        Ok(self < o)
    }
    /// `true`, `7`, `[a b]`, `{a b}`, `(2 a b)` the third constructor of its sort, `<k v;k v|rest>` a map, `!at` a fault.
    fn put(&self, o: &mut String);
    fn get(s: &mut &str) -> Option<Self>;
    /// Some value; the same for the same seed.
    fn make(seed: &mut u64, deep: u32) -> Self;
}

/// A sort whose values have an end: all of them, in order.
pub trait All: Sized {
    fn all() -> Vec<Self>;
}

/// The next number from a seed.
pub fn roll(seed: &mut u64) -> u64 {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *seed >> 33
}

/// What a map given from outside says, in a trial: anything, but always the same for the same values.
pub fn invent<T: Val>(name: &str, with: &[String]) -> T {
    let mut seed = 0xcbf29ce484222325u64;
    for b in name.bytes().chain(with.iter().flat_map(|w| std::iter::once(b' ').chain(w.bytes()))) {
        seed = (seed ^ b as u64).wrapping_mul(0x100000001b3);
    }
    T::make(&mut seed, 0)
}
pub fn text<T: Val>(v: &T) -> String {
    let mut o = String::new();
    v.put(&mut o);
    o
}

pub fn eat(s: &mut &str, t: &str) -> Option<()> {
    *s = s.trim_start_matches(' ').strip_prefix(t)?;
    Some(())
}
fn word<'a>(s: &mut &'a str) -> &'a str {
    let t = s.trim_start_matches(' ');
    let end = t.find(|c: char| !c.is_ascii_alphanumeric() && c != '-').unwrap_or(t.len());
    *s = &t[end..];
    &t[..end]
}
fn many<T: Val>(s: &mut &str, end: &str) -> Option<Vec<T>> {
    let mut v = vec![];
    while eat(s, end).is_none() {
        v.push(T::get(s)?);
    }
    Some(v)
}

/// The elements of what is always empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Never {}
impl Val for Never {
    fn put(&self, _: &mut String) {}
    fn get(_: &mut &str) -> Option<Never> {
        None
    }
    fn make(_: &mut u64, _: u32) -> Never {
        unreachable!("no value has this sort, and lists of it are made empty")
    }
}
impl All for Never {
    fn all() -> Vec<Never> {
        vec![]
    }
}

impl Val for bool {
    fn put(&self, o: &mut String) {
        *o += if *self { "true" } else { "false" };
    }
    fn get(s: &mut &str) -> Option<bool> {
        word(s).parse().ok()
    }
    fn make(seed: &mut u64, _: u32) -> bool {
        roll(seed) % 2 == 1
    }
}
impl All for bool {
    fn all() -> Vec<bool> {
        vec![false, true]
    }
}
macro_rules! whole {
    ($t:ty) => {
        impl Val for $t {
            fn put(&self, o: &mut String) {
                *o += &self.to_string();
            }
            fn get(s: &mut &str) -> Option<$t> {
                word(s).parse().ok()
            }
            fn make(seed: &mut u64, _: u32) -> $t {
                (roll(seed) % 4) as $t
            }
        }
    };
}
whole!(u64);
whole!(u128);
impl Val for Int {
    fn put(&self, o: &mut String) {
        *o += if self.below() { "-" } else { "" };
        *o += &self.size().to_string();
    }
    fn get(s: &mut &str) -> Option<Int> {
        let w = word(s);
        let n = w.strip_prefix('-').unwrap_or(w).parse().ok()?;
        Some(Int::new(w.starts_with('-'), n))
    }
    fn make(seed: &mut u64, _: u32) -> Int {
        let n = roll(seed) % 6;
        Int::new(n > 3, if n > 3 { n - 3 } else { n } as u128)
    }
}

fn lexical<'a, T: Val>(a: impl Iterator<Item = &'a T>, b: impl Iterator<Item = &'a T>, longer: bool, at: u32) -> Ran<bool> {
    for (x, y) in a.zip(b) {
        if !x.same(y, at)? {
            return x.less(y, at);
        }
    }
    Ok(longer)
}
fn count<T>(seed: &mut u64, deep: u32) -> u64 {
    // Of `Never` there is none to put in.
    if deep > 3 || std::mem::size_of::<T>() == 0 && std::any::type_name::<T>().ends_with("Never") { 0 } else { roll(seed) % 3 }
}

/// Where a sort holds itself.
impl<T: Val> Val for Box<T> {
    fn same(&self, o: &Self, at: u32) -> Ran<bool> {
        (**self).same(o, at)
    }
    fn less(&self, o: &Self, at: u32) -> Ran<bool> {
        (**self).less(o, at)
    }
    fn put(&self, o: &mut String) {
        (**self).put(o)
    }
    fn get(s: &mut &str) -> Option<Self> {
        T::get(s).map(Box::new)
    }
    fn make(seed: &mut u64, deep: u32) -> Self {
        Box::new(T::make(seed, deep))
    }
}

impl<T: Val> Val for Vec<T> {
    fn same(&self, o: &Self, at: u32) -> Ran<bool> {
        if self.len() != o.len() {
            return Ok(false);
        }
        for (x, y) in self.iter().zip(o) {
            if !x.same(y, at)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn less(&self, o: &Self, at: u32) -> Ran<bool> {
        lexical(self.iter(), o.iter(), self.len() < o.len(), at)
    }
    fn put(&self, o: &mut String) {
        o.push('[');
        for x in self {
            x.put(o);
            o.push(' ');
        }
        o.push(']');
    }
    fn get(s: &mut &str) -> Option<Self> {
        eat(s, "[")?;
        many(s, "]")
    }
    fn make(seed: &mut u64, deep: u32) -> Self {
        (0..count::<T>(seed, deep)).map(|_| T::make(seed, deep + 1)).collect()
    }
}
impl<T: Val> Val for Set<T> {
    fn less(&self, o: &Self, _: u32) -> Ran<bool> {
        Ok(self.is_subset(o) && self != o)
    }
    fn put(&self, o: &mut String) {
        o.push('{');
        for x in self {
            x.put(o);
            o.push(' ');
        }
        o.push('}');
    }
    fn get(s: &mut &str) -> Option<Self> {
        eat(s, "{")?;
        Some(many(s, "}")?.into_iter().collect())
    }
    fn make(seed: &mut u64, deep: u32) -> Self {
        (0..count::<T>(seed, deep)).map(|_| T::make(seed, deep + 1)).collect()
    }
}
impl<T: All + Ord + Clone> All for Set<T> {
    fn all() -> Vec<Self> {
        let mut v = T::all().into_iter().fold(vec![Set::new()], |sets, x| {
            let with: Vec<Set<T>> = sets.iter().map(|s| s.iter().cloned().chain([x.clone()]).collect()).collect();
            sets.into_iter().chain(with).collect()
        });
        v.sort();
        v
    }
}

impl<K: Val, V: Val> Val for Map<K, V> {
    fn same(&self, o: &Self, at: u32) -> Ran<bool> {
        self.equal(o, at)
    }
    fn less(&self, _: &Self, at: u32) -> Ran<bool> {
        stop(What::Endless, at)
    }
    fn put(&self, o: &mut String) {
        let one = |v: &Ran<V>, o: &mut String| match v {
            Ok(v) => v.put(o),
            Err(e) => *o += &format!("!{}", e.at),
        };
        o.push('<');
        for (k, v) in self.rows.iter() {
            k.put(o);
            o.push(' ');
            one(v, o);
            o.push(';');
        }
        o.push('|');
        match &self.rest {
            Rest::None => {}
            Rest::Same(v) => one(v, o),
            Rest::Rule(..) => o.push('~'),
        }
        o.push('>');
    }
    fn get(s: &mut &str) -> Option<Self> {
        let one = |s: &mut &str| match eat(s, "!") {
            Some(()) => word(s).parse().ok().map(|at| stop(What::Endless, at)),
            None => V::get(s).map(Ok),
        };
        eat(s, "<")?;
        let mut rows = Rows::new();
        while eat(s, "|").is_none() {
            let k = K::get(s)?;
            rows.insert(k, one(s)?);
            eat(s, ";")?;
        }
        if eat(s, ">").is_some() {
            return Some(Map { rows, rest: Rest::None });
        }
        let rest = Rest::Same(one(s)?);
        eat(s, ">")?;
        Some(Map { rows, rest })
    }
    fn make(seed: &mut u64, deep: u32) -> Self {
        Map::same_everywhere(Ok(V::make(seed, deep + 1)))
    }
}
impl<K: All + Val, V: All + Val> All for Map<K, V> {
    fn all() -> Vec<Self> {
        let mut out = vec![Rows::new()];
        for k in K::all() {
            out = out.into_iter().flat_map(|m| V::all().into_iter().map(move |v| (m.clone(), v))).map(|(mut m, v)| { m.insert(k.clone(), Ok(v)); m }).collect();
        }
        let mut v: Vec<Self> = out.into_iter().map(|rows| Map { rows, rest: Rest::None }).collect();
        v.sort();
        v
    }
}

/// Several keys of one map: they are compared, written and read one after the other.
macro_rules! keys {
    ($($t:ident $n:tt),*) => {
        impl<$($t: Val),*> Val for ($($t,)*) {
            fn same(&self, o: &Self, at: u32) -> Ran<bool> {
                Ok($(self.$n.same(&o.$n, at)?)&&*)
            }
            fn less(&self, o: &Self, at: u32) -> Ran<bool> {
                $(if !self.$n.same(&o.$n, at)? { return self.$n.less(&o.$n, at); })*
                Ok(false)
            }
            fn put(&self, o: &mut String) {
                $(self.$n.put(o); if !o.ends_with(' ') { o.push(' '); })*
            }
            fn get(s: &mut &str) -> Option<Self> {
                Some(($($t::get(s)?,)*))
            }
            fn make(seed: &mut u64, deep: u32) -> Self {
                ($($t::make(seed, deep),)*)
            }
        }
        impl<$($t: All + Clone),*> All for ($($t,)*) {
            #[allow(non_snake_case)]
            fn all() -> Vec<Self> {
                let mut v = vec![];
                each!(v () $($t)*);
                v
            }
        }
    };
}
/// A loop in a loop for each: the last changes first.
macro_rules! each {
    ($v:ident ($($of:ident)*)) => { $v.push(($($of.clone(),)*)) };
    ($v:ident ($($of:ident)*) $t:ident $($more:ident)*) => { for $t in $t::all() { each!($v ($($of)* $t) $($more)*) } };
}
/// No key at all: there is one row.
impl Val for () {
    fn put(&self, _: &mut String) {}
    fn get(_: &mut &str) -> Option<()> {
        Some(())
    }
    fn make(_: &mut u64, _: u32) {}
}
// As many as Rust compares by itself: more are printed as one inside the other.
keys!(A 0, B 1);
keys!(A 0, B 1, C 2);
keys!(A 0, B 1, C 2, D 3);
keys!(A 0, B 1, C 2, D 3, E 4);
keys!(A 0, B 1, C 2, D 3, E 4, F 5);
keys!(A 0, B 1, C 2, D 3, E 4, F 5, G 6);
keys!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7);
keys!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8);
keys!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9);
keys!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10);
keys!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10, L 11);

/// What a sort of the model needs beside its declaration: `val!(Reply 3 { no 0 (), yes 1 (), later 2 (0 a0 b0) })`, how many
/// constructors, and for each its place and its fields, with two names for the values of two terms.
#[macro_export]
macro_rules! val {
    ($s:ident $n:literal { $($c:ident $k:literal ($($f:tt $a:ident $b:ident),*)),+ }) => {
        impl $crate::Val for $s {
            #[allow(unused_variables, unreachable_patterns)]
            fn same(&self, o: &Self, at: u32) -> $crate::Ran<bool> {
                Ok(match (self, o) {
                    $(($s::$c { $($f: $a),* }, $s::$c { $($f: $b),* }) => true $(&& $crate::Val::same($a, $b, at)?)*,)+
                    _ => false,
                })
            }
            #[allow(unused_variables, unreachable_patterns)]
            fn less(&self, o: &Self, at: u32) -> $crate::Ran<bool> {
                let turn = |x: &Self| match x { $($s::$c { .. } => $k),+ };
                match (self, o) {
                    $(($s::$c { $($f: $a),* }, $s::$c { $($f: $b),* }) => {
                        $(if !$crate::Val::same($a, $b, at)? { return $crate::Val::less($a, $b, at); })*
                        Ok(false)
                    })+
                    _ => Ok(turn(self) < turn(o)),
                }
            }
            fn put(&self, o: &mut String) {
                match self {
                    $($s::$c { $($f: $a),* } => { *o += concat!("(", $k); $(o.push(' '); $crate::Val::put($a, o);)* })+
                }
                o.push(')');
            }
            fn get(s: &mut &::core::primitive::str) -> Option<Self> {
                $crate::eat(s, "(")?;
                let k: ::core::primitive::u64 = $crate::Val::get(s)?;
                let v = match k {
                    $($k => $s::$c { $($f: $crate::Val::get(s)?),* },)+
                    _ => return None,
                };
                $crate::eat(s, ")")?;
                Some(v)
            }
            #[allow(unused_variables)]
            fn make(seed: &mut u64, deep: u32) -> Self {
                match $crate::roll(seed) % $n {
                    $(k if k == $k => $s::$c { $($f: $crate::Val::make(seed, deep + 1)),* },)+
                    _ => unreachable!(),
                }
            }
        }
    };
}
