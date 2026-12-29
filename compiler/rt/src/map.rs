//! A map as a value: `lambda k: K . v`, and the same with another value at some keys.
use crate::rows::Rows;
use crate::{stop, Ran, Set, Val, What};
use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;
use std::sync::Arc;

/// Where the keys are finitely many, a row for each and nothing else; else what holds at every key, and the keys that differ
/// from it. A row may be a fault: it is one for who reads it.
#[derive(Clone, Debug)]
pub struct Map<K, V> {
    pub(crate) rows: Rows<K, Ran<V>>,
    pub(crate) rest: Rest<K, V>,
}

#[derive(Clone)]
pub enum Rest<K, V> {
    None,
    Same(Ran<V>),
    /// A rule: where it is written, what its other variables are, and the rule itself.
    Rule(u32, String, Rule<K, V>),
}
type Rule<K, V> = Arc<dyn Fn(&K) -> Ran<V> + Send + Sync>;

impl<K: Ord + Clone, V: Val> Map<K, V> {
    /// Every key has its row.
    pub fn rows(keys: Vec<K>, f: impl Fn(&K) -> Ran<V>) -> Map<K, V> {
        let rows = keys.into_iter().map(|k| { let v = f(&k); (k, v) }).collect();
        Map { rows, rest: Rest::None }
    }
    pub fn same_everywhere(v: Ran<V>) -> Map<K, V> {
        Map { rows: Rows::new(), rest: Rest::Same(v) }
    }
    pub fn rule(at: u32, with: String, f: impl Fn(&K) -> Ran<V> + Send + Sync + 'static) -> Map<K, V> {
        Map { rows: Rows::new(), rest: Rest::Rule(at, with, Arc::new(f)) }
    }

    /// The same map with a row for each of these keys, and one value at all others; the rule, if the keys could not be told.
    pub fn told(self, near: Ran<Set<K>>, far: Ran<V>, at: u32) -> Map<K, V> {
        let Ok(near) = near else { return self };
        let is_told = |v: &Ran<V>| !matches!((v, &far), (Ok(v), Ok(far)) if v.same(far, at) == Ok(true));
        let rows = near.into_iter().map(|k| { let v = self.at(&k, at); (k, v) }).filter(|r| is_told(&r.1)).collect();
        Map { rows, rest: Rest::Same(far) }
    }

    /// The keys that have a row, where all others have one value.
    pub fn keys(&self, at: u32) -> Ran<impl Iterator<Item = &K>> {
        if let Rest::Rule(..) = self.rest { stop(What::Endless, at) } else { Ok(self.rows.keys()) }
    }
    /// Each value that it has somewhere.
    pub fn values(&self, at: u32) -> Ran<Vec<V>> where V: Ord {
        let rest = match &self.rest {
            Rest::None => None,
            Rest::Same(v) => Some(v.clone()),
            Rest::Rule(..) => return stop(What::Endless, at),
        };
        Ok(self.rows.values().cloned().chain(rest).collect::<Ran<Set<V>>>()?.into_iter().collect())
    }
    /// The value at every key that has no row.
    pub fn elsewhere(&self, at: u32) -> Ran<V> {
        if let Rest::Same(v) = &self.rest { v.clone() } else { stop(What::Endless, at) }
    }

    pub fn at(&self, k: &K, at: u32) -> Ran<V> {
        match (self.rows.get(k), &self.rest) {
            (Some(v), _) => v.clone(),
            (None, Rest::Same(v)) => v.clone(),
            (None, Rest::Rule(_, _, f)) => f(k),
            (None, Rest::None) => stop(What::Endless, at),
        }
    }

    /// The same value, lent where the map keeps it.
    pub fn see(&self, k: &K, at: u32) -> Ran<Cow<'_, V>> {
        match (self.rows.get(k), &self.rest) {
            (Some(v), _) | (None, Rest::Same(v)) => v.as_ref().map(Cow::Borrowed).map_err(|e| *e),
            (None, Rest::Rule(_, _, f)) => f(k).map(Cow::Owned),
            (None, Rest::None) => stop(What::Endless, at),
        }
    }

    /// The same map with another value at one key.
    pub fn put(&self, k: K, v: V, at: u32) -> Ran<Map<K, V>> {
        self.clone().with(k, v, at)
    }
    /// The same, of a map that nobody else has.
    pub fn with(mut self, k: K, v: V, at: u32) -> Ran<Map<K, V>> {
        self.set(k, v, at)?;
        Ok(self)
    }
    /// Another value at one key, where the map stands; after a fault it is as before.
    /// A row that says what holds anyway is none: one map is written in one way.
    pub fn set(&mut self, k: K, v: V, at: u32) -> Ran<()> {
        let anyway = match &self.rest {
            Rest::None => false,
            Rest::Same(r) => r.as_ref().map_err(|e| *e)?.same(&v, at)?,
            Rest::Rule(_, _, f) => f(&k)?.same(&v, at)?,
        };
        if anyway {
            self.rows.remove(&k);
        } else {
            self.rows.insert(k, Ok(v));
        }
        Ok(())
    }

    pub(crate) fn equal(&self, o: &Map<K, V>, at: u32) -> Ran<bool> {
        for k in self.rows.keys().chain(o.rows.keys()) {
            if !self.at(k, at)?.same(&o.at(k, at)?, at)? {
                return Ok(false);
            }
        }
        match (&self.rest, &o.rest) {
            (Rest::Same(a), Rest::Same(b)) => a.clone()?.same(&b.clone()?, at),
            (a, b) if a == b => Ok(true),
            _ => stop(What::Endless, at),
        }
    }
}

impl<K, V: Ord> Ord for Rest<K, V> {
    fn cmp(&self, o: &Self) -> Ordering {
        match (self, o) {
            (Rest::None, Rest::None) => Ordering::Equal,
            (Rest::Same(a), Rest::Same(b)) => a.cmp(b),
            (Rest::Rule(a, b, _), Rest::Rule(c, d, _)) => (a, b).cmp(&(c, d)),
            (Rest::None, _) | (Rest::Same(_), Rest::Rule(..)) => Ordering::Less,
            _ => Ordering::Greater,
        }
    }
}
impl<K, V: Ord> PartialOrd for Rest<K, V> {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl<K, V: Ord> PartialEq for Rest<K, V> {
    fn eq(&self, o: &Self) -> bool {
        self.cmp(o) == Ordering::Equal
    }
}
impl<K, V: Ord> Eq for Rest<K, V> {}
impl<K: Ord, V: Ord> Ord for Map<K, V> {
    fn cmp(&self, o: &Self) -> Ordering {
        self.rows.cmp(&o.rows).then_with(|| self.rest.cmp(&o.rest))
    }
}
impl<K: Ord, V: Ord> PartialOrd for Map<K, V> {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl<K: Ord, V: Ord> PartialEq for Map<K, V> {
    fn eq(&self, o: &Self) -> bool {
        self.cmp(o) == Ordering::Equal
    }
}
impl<K: Ord, V: Ord> Eq for Map<K, V> {}

impl<K, V: fmt::Debug> fmt::Debug for Rest<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Rest::None => write!(f, "-"),
            Rest::Same(v) => write!(f, "{v:?}"),
            Rest::Rule(at, with, _) => write!(f, "rule {at} {with}"),
        }
    }
}
