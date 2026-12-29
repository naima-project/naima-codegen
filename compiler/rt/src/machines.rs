//! The machines of one name in a wiring, by their keys: which there are, where each is, and what it takes and says.
use crate::machine::{rest, take, words};
use crate::{stop, Did, Ran, Role, Val, What};
use std::collections::BTreeMap;

/// A role that stands in a wiring.
pub trait Joined: Role {
    /// Whether the whole of a process is left, and not the middle of a sequence.
    fn at_home(at: &Self::Place) -> bool;
}

/// What becomes of a word.
#[derive(Debug, PartialEq)]
pub enum Takes<W> {
    /// It takes it, and may have something to say when its turn comes.
    Later,
    /// It takes it in the middle of a sequence, and says these at once.
    Now(Vec<W>),
    /// It changes nothing, and here it is.
    Loses(Lost, W),
}

impl<W> Takes<W> {
    pub fn map<V>(self, mut f: impl FnMut(W) -> V) -> Takes<V> {
        match self {
            Takes::Later => Takes::Later,
            Takes::Now(said) => Takes::Now(said.into_iter().map(f).collect()),
            Takes::Loses(why, w) => Takes::Loses(why, f(w)),
        }
    }
}

/// Why a word changes nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lost {
    /// The author wrote that this is no harm.
    Ignored,
    /// No step takes it here, and nobody said that this can be.
    Untaken,
    /// The machine is not there, or no more.
    Gone,
}

pub struct Machines<R: Joined, K: Ord> {
    /// How each begins that nobody makes: until it changes it is not among `now`.
    opened: Option<Option<R>>,
    /// `None` is one that has ended.
    now: BTreeMap<K, Option<R>>,
}

impl<R: Joined, K: Val> Machines<R, K> {
    /// There only from `make` to `end`.
    pub fn made() -> Machines<R, K> {
        Machines { opened: None, now: BTreeMap::new() }
    }
    /// There for every key at any time. If there are many, no row says when one begins: so it has nothing to say then.
    pub fn always(many: bool, at: u32) -> Ran<Machines<R, K>> {
        let opened = R::begin()?;
        if let Some(s) = opened.as_ref().filter(|_| many) {
            s.facts()?;
            if s.clone().speaks(&mut vec![])? != Did::Nothing(()) {
                return stop(What::Opens, at);
            }
        }
        Ok(Machines { opened: Some(opened), now: BTreeMap::new() })
    }

    pub fn make(&mut self, k: K, home: R::Home) {
        self.now.insert(k, Some(R::made(home)));
    }
    pub fn end(&mut self, k: &K) {
        self.now.remove(k);
    }

    /// The machine, to read what it remembers. It stops where there is none, or where it has ended.
    pub fn read(&self, k: &K, at: u32) -> Ran<&R> {
        let Some(now) = self.now.get(k).or(self.opened.as_ref()) else { return stop(What::NoMachine, at) };
        now.as_ref().map_or_else(|| stop(What::InASequence, at), Ok)
    }
    pub fn has(&self, k: &K) -> bool {
        self.now.contains_key(k)
    }
    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.now.keys()
    }
    /// The same in their order, for those whose keys begin with some values.
    pub fn by_key(&self) -> &BTreeMap<K, impl Sized> {
        &self.now
    }
    /// Those that are not as they were opened.
    pub(crate) fn all(&self) -> impl Iterator<Item = (&K, &Option<R>)> {
        self.now.iter()
    }

    pub fn hear(&mut self, k: &K, w: R::Word) -> Ran<Takes<R::Word>> {
        let heard = self.changes(k, w, |now, w| {
            let mut out = vec![];
            if let Some(w) = take(now, w, &mut out)? {
                let is_no_harm = now.as_ref().map_or(Ok(false), |s| s.ignores(&w))?;
                return Ok(Takes::Loses(if is_no_harm { Lost::Ignored } else { Lost::Untaken }, w));
            }
            if out.is_empty() && now.as_ref().is_none_or(|s| R::at_home(s.place())) {
                return Ok(Takes::Later);
            }
            rest(now, &mut out)?;
            Ok(Takes::Now(words(out)))
        })?;
        Ok(heard.unwrap_or_else(|w| Takes::Loses(Lost::Gone, w)))
    }

    /// Its turn has come: all that it has to say.
    pub fn speak(&mut self, k: &K) -> Ran<Vec<R::Word>> {
        let said = self.changes(k, (), |now, ()| {
            let mut out = vec![];
            rest(now, &mut out)?;
            Ok(words(out))
        })?;
        Ok(said.unwrap_or_default())
    }

    /// The machine is changed where it stands. One that is as it was opened is a copy, kept only when it is not so any more.
    /// Where there is none, `with` is given back.
    fn changes<A, T>(&mut self, k: &K, with: A, does: impl FnOnce(&mut Option<R>, A) -> Ran<T>) -> Ran<Result<T, A>> {
        if let Some(now) = self.now.get_mut(k) {
            let done = does(now, with)?;
            if self.opened.as_ref() == Some(now) {
                self.now.remove(k);
            }
            return Ok(Ok(done));
        }
        let Some(mut now) = self.opened.clone() else { return Ok(Err(with)) };
        let done = does(&mut now, with)?;
        if self.opened.as_ref() != Some(&now) {
            self.now.insert(k.clone(), now);
        }
        Ok(Ok(done))
    }
}
