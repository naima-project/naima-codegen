//! What a composed program is made of while it runs: its processes in pools, one for each kind; the scopes that hold them; the
//! indexes that find them by a value; and the search for a step. For the text that the compiler prints, and nobody else.
use crate::steps::Cursor;
use crate::Ran;
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;

/// Where a process stands: one of the places of its kind.
pub trait Placed {
    const PLACES: usize;
    fn place(&self) -> usize;
}

/// The processes of one kind. The number of one is its own as long as it lives, and then another's.
#[derive(Clone)]
pub struct Pool<T> {
    all: Vec<Option<Member<T>>>,
    free: Vec<u32>,
    /// How many stand at each place.
    at: Vec<u32>,
    /// When one of them last changed.
    stamp: u64,
}

#[derive(Clone)]
pub struct Member<T> {
    /// The scope that it is in, and which birth of the program it was.
    pub home: u32,
    pub birth: u64,
    pub it: T,
}

impl<T: Placed> Default for Pool<T> {
    fn default() -> Pool<T> {
        Pool { all: vec![], free: vec![], at: vec![0; T::PLACES], stamp: 0 }
    }
}

impl<T: Placed> Pool<T> {
    pub fn stamp(&self) -> u64 {
        self.stamp
    }
    pub fn get(&self, k: u32) -> Option<&Member<T>> {
        self.all.get(k as usize)?.as_ref()
    }
    /// Every number that may be one's, from this on.
    pub fn look(&self, from: u64) -> impl Iterator<Item = u32> {
        from.min(u32::MAX as u64) as u32..self.all.len() as u32
    }
    pub fn count(&self, place: usize) -> u32 {
        self.at[place]
    }
    fn add(&mut self, m: Member<T>) -> u32 {
        self.at[m.it.place()] += 1;
        match self.free.pop() {
            Some(k) => {
                self.all[k as usize] = Some(m);
                k
            }
            None => {
                self.all.push(Some(m));
                self.all.len() as u32 - 1
            }
        }
    }
    fn set(&mut self, k: u32, it: T) {
        if let Some(m) = &mut self.all[k as usize] {
            self.at[m.it.place()] -= 1;
            self.at[it.place()] += 1;
            m.it = it;
        }
    }
    fn remove(&mut self, k: u32) -> Option<Member<T>> {
        let m = self.all[k as usize].take()?;
        self.at[m.it.place()] -= 1;
        self.free.push(k);
        if self.free.len() == self.all.len() {
            self.all.clear();
            self.free.clear();
        }
        Some(m)
    }
    // What a step does with one of them; `clock` is the number of the step.
    pub fn is_born(&mut self, home: u32, it: T, homes: &mut Homes, births: &mut u64, clock: u64) -> u32 {
        homes.holds(home);
        *births += 1;
        self.stamp = clock;
        self.add(Member { home, birth: *births, it })
    }
    pub fn becomes(&mut self, k: u32, it: T, clock: u64) {
        self.stamp = clock;
        self.set(k, it);
    }
    pub fn is_gone(&mut self, k: u32, homes: &mut Homes, clock: u64) {
        self.stamp = clock;
        if let Some(m) = self.remove(k) {
            homes.lets_go(m.home);
        }
    }
    pub fn members(&self) -> impl Iterator<Item = &Member<T>> {
        self.all.iter().flatten()
    }
    fn seen(&self) -> impl Iterator<Item = (u32, &T)> {
        self.members().map(|m| (m.home, &m.it))
    }
}

/// The same where there is never more than one.
#[derive(Clone)]
pub struct Solo<T> {
    it: Option<Member<T>>,
    stamp: u64,
}
impl<T> Default for Solo<T> {
    fn default() -> Solo<T> {
        Solo { it: None, stamp: 0 }
    }
}
impl<T: Placed> Solo<T> {
    #[inline]
    pub fn stamp(&self) -> u64 {
        self.stamp
    }
    #[inline]
    pub fn get(&self, _: u32) -> Option<&Member<T>> {
        self.it.as_ref()
    }
    #[inline]
    pub fn look(&self, _: u64) -> impl Iterator<Item = u32> {
        self.it.is_some().then_some(0).into_iter()
    }
    pub fn count(&self, place: usize) -> u32 {
        self.it.as_ref().is_some_and(|m| m.it.place() == place) as u32
    }
    pub fn is_born(&mut self, home: u32, it: T, homes: &mut Homes, births: &mut u64, clock: u64) -> u32 {
        homes.holds(home);
        *births += 1;
        *self = Solo { it: Some(Member { home, birth: *births, it }), stamp: clock };
        0
    }
    #[inline]
    pub fn becomes(&mut self, _: u32, it: T, clock: u64) {
        self.stamp = clock;
        if let Some(m) = &mut self.it {
            m.it = it;
        }
    }
    pub fn is_gone(&mut self, _: u32, homes: &mut Homes, clock: u64) {
        self.stamp = clock;
        if let Some(m) = self.it.take() {
            homes.lets_go(m.home);
        }
    }
    fn seen(&self) -> Option<(u32, &T)> {
        self.it.as_ref().map(|m| (m.home, &m.it))
    }
}
impl<T: Placed + PartialEq> PartialEq for Solo<T> {
    fn eq(&self, o: &Self) -> bool {
        self.seen() == o.seen()
    }
}
impl<T: Placed + Eq> Eq for Solo<T> {}
impl<T: Placed + Ord> PartialOrd for Solo<T> {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl<T: Placed + Ord> Ord for Solo<T> {
    fn cmp(&self, o: &Self) -> Ordering {
        self.seen().cmp(&o.seen())
    }
}
impl<T: Placed + fmt::Debug> fmt::Debug for Solo<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.seen()).finish()
    }
}

// Two pools are equal when the same stand in the same order; how they came there is nobody's business.
impl<T: Placed + PartialEq> PartialEq for Pool<T> {
    fn eq(&self, o: &Self) -> bool {
        self.seen().eq(o.seen())
    }
}
impl<T: Placed + Eq> Eq for Pool<T> {}
impl<T: Placed + Ord> PartialOrd for Pool<T> {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl<T: Placed + Ord> Ord for Pool<T> {
    fn cmp(&self, o: &Self) -> Ordering {
        self.seen().cmp(o.seen())
    }
}
impl<T: Placed + fmt::Debug> fmt::Debug for Pool<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.seen()).finish()
    }
}

/// The scopes: each has a kind, the scope that it is in, and goes when nothing is left in it. Number 0 holds all.
#[derive(Clone, Default)]
pub struct Homes {
    all: Vec<Option<Home>>,
    free: Vec<u32>,
    /// Kind, home and number of each.
    inside: BTreeSet<(u32, u32, u32)>,
}
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Home {
    kind: u32,
    home: u32,
    holds: u32,
}

// The rest follows from these, or is the order in which numbers will be used again.
impl PartialEq for Homes {
    fn eq(&self, o: &Self) -> bool {
        self.all == o.all
    }
}
impl Eq for Homes {}
impl PartialOrd for Homes {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Homes {
    fn cmp(&self, o: &Self) -> Ordering {
        self.all.cmp(&o.all)
    }
}
impl fmt::Debug for Homes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.all.fmt(f)
    }
}

/// A scope that is there already, or one that is made by the same step.
#[derive(Clone, Copy, Debug)]
pub enum Where {
    Is(u32),
    Made(u32),
}

/// What a step changes, worked out whole before any of it is done.
#[derive(Debug)]
pub struct Change<N> {
    pub new: Vec<N>,
    /// Who goes: the kind, and which of it.
    pub outs: Vec<(u32, u32)>,
    /// How many scopes begin, and those that did.
    pub homes: u32,
    pub made: Vec<u32>,
    /// How many processes can do nothing any more, and never end.
    pub stuck: u64,
}
impl<N> Default for Change<N> {
    fn default() -> Change<N> {
        Change { new: vec![], outs: vec![], homes: 0, made: vec![], stuck: 0 }
    }
}
impl<N> Clone for Change<N> {
    fn clone(&self) -> Change<N> {
        Change::default()
    }
}
impl<N> Change<N> {
    pub fn clear(&mut self) {
        (self.homes, self.stuck) = (0, 0);
        self.new.clear();
        self.outs.clear();
        self.made.clear();
    }
    /// The next of the scopes that begin.
    pub fn home(&mut self) -> Where {
        self.homes += 1;
        Where::Made(self.homes - 1)
    }
}
impl Where {
    pub fn of(self, made: &[u32]) -> u32 {
        match self {
            Where::Is(k) => k,
            Where::Made(k) => made[k as usize],
        }
    }
}

impl Homes {
    pub fn add(&mut self, kind: u32, home: u32) -> u32 {
        let one = Some(Home { kind, home, holds: 0 });
        let k = match self.free.pop() {
            Some(k) => {
                self.all[k as usize] = one;
                k
            }
            None => {
                self.all.push(one);
                self.all.len() as u32 - 1
            }
        };
        // The first is in no other.
        if k > 0 {
            self.holds(home);
            self.inside.insert((kind, home, k));
        }
        k
    }
    fn holds(&mut self, k: u32) {
        if let Some(h) = &mut self.all[k as usize] {
            h.holds += 1;
        }
    }
    /// Whether it was made for nobody; then it goes.
    pub fn is_idle(&mut self, k: u32) {
        if self.all[k as usize].as_ref().is_some_and(|h| h.holds == 0) {
            self.holds(k);
            self.lets_go(k);
        }
    }
    /// One less in it.
    fn lets_go(&mut self, mut k: u32) {
        while let Some(h) = &mut self.all[k as usize] {
            h.holds -= 1;
            if h.holds > 0 || k == 0 {
                return;
            }
            let (kind, home) = (h.kind, h.home);
            self.all[k as usize] = None;
            self.inside.remove(&(kind, home, k));
            self.free.push(k);
            k = home;
        }
    }
    /// The one that it is in, and the kind of that.
    pub fn up(&self, k: u32) -> (u32, u32) {
        let home = self.all[k as usize].as_ref().map_or(0, |h| h.home);
        (home, self.all[home as usize].as_ref().map_or(0, |h| h.kind))
    }
    /// The scopes of a kind that are in this one.
    pub fn of(&self, kind: u32, home: u32, from: u64) -> impl Iterator<Item = u32> + '_ {
        let from = from.min(u32::MAX as u64) as u32;
        self.inside.range((kind, home, from)..=(kind, home, u32::MAX)).map(|x| x.2)
    }
    pub fn all_of(&self, kind: u32) -> impl Iterator<Item = u32> + '_ {
        self.inside.range((kind, 0, 0)..=(kind, u32::MAX, u32::MAX)).map(|x| x.2)
    }
    /// Whether nobody is left in the first, which holds all.
    pub fn holds_none(&self) -> bool {
        self.all[0].as_ref().is_none_or(|h| h.holds == 0)
    }
    pub fn len(&self) -> usize {
        self.all.len() - self.free.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// The members that can say a word, by what they would say. One whose value is a fault is under every key, so that who looks
/// for it meets the fault.
#[derive(Clone, Debug)]
pub struct Index<K> {
    by: BTreeSet<(K, u32)>,
    odd: BTreeSet<u32>,
}
impl<K: Ord> Default for Index<K> {
    fn default() -> Index<K> {
        Index { by: BTreeSet::new(), odd: BTreeSet::new() }
    }
}
impl<K: Ord + Clone> Index<K> {
    /// The key of a member is another; `None`: it cannot say the word.
    pub fn change(&mut self, k: u32, was: Ran<Option<K>>, is: Ran<Option<K>>) {
        if was == is {
            return;
        }
        match was {
            Ok(None) => {}
            Ok(Some(key)) => drop(self.by.remove(&(key, k))),
            Err(_) => drop(self.odd.remove(&k)),
        }
        match is {
            Ok(None) => {}
            Ok(Some(key)) => drop(self.by.insert((key, k))),
            Err(_) => drop(self.odd.insert(k)),
        }
    }
    pub fn look(&self, key: K, from: u64) -> impl Iterator<Item = u32> + '_ {
        let from = from.min(u32::MAX as u64) as u32;
        let mut by = self.by.range((key.clone(), from)..=(key, u32::MAX)).map(|x| x.1).peekable();
        let mut odd = self.odd.range(from..).copied().peekable();
        std::iter::from_fn(move || match (by.peek(), odd.peek()) {
            (Some(a), Some(b)) if b < a => odd.next(),
            (Some(_), _) => by.next(),
            (None, _) => odd.next(),
        })
    }
}

/// What a search leaves for the next one: room, and no meaning.
pub struct Room<M, A> {
    pub moves: Vec<M>,
    pub label: Vec<A>,
    pub at: Vec<usize>,
    who: Vec<(u32, u32, usize)>,
    homes: Vec<u32>,
}
impl<M, A> Default for Room<M, A> {
    fn default() -> Room<M, A> {
        Room { moves: vec![], label: vec![], at: vec![], who: vec![], homes: vec![] }
    }
}
impl<M, A> Clone for Room<M, A> {
    fn clone(&self) -> Room<M, A> {
        Room::default()
    }
}

pub type Accept<'a, A> = dyn FnMut(&[A], &[usize]) -> bool + 'a;

/// One search: who takes part so far, and who is asked when all are found.
pub struct Search<'a, M, A> {
    pub room: &'a mut Room<M, A>,
    cursor: Option<&'a mut Cursor>,
    accept: &'a mut Accept<'a, A>,
    /// The steps seen, where one can be found in several ways.
    seen: Option<BTreeSet<(Vec<M>, Vec<A>)>>,
}

impl<'a, M: Ord + Clone, A: Ord + Clone> Search<'a, M, A> {
    pub fn new(room: &'a mut Room<M, A>, births: u64, mut cursor: Option<&'a mut Cursor>, accept: &'a mut Accept<'a, A>) -> Search<'a, M, A> {
        room.moves.clear();
        room.who.clear();
        room.homes.clear();
        if let Some(c) = &mut cursor {
            c.begin(births);
        }
        Search { room, cursor, accept, seen: None }
    }

    // The order of the alternatives, which matters only to who comes back for the next.

    #[inline]
    pub fn from(&self) -> u64 {
        self.cursor.as_ref().map_or(0, |c| c.from())
    }
    #[inline]
    pub fn enter(&mut self, key: u64) -> bool {
        self.cursor.as_mut().is_none_or(|c| c.enter(key))
    }
    #[inline]
    pub fn enter_value(&mut self, key: u64) -> bool {
        self.cursor.as_mut().is_none_or(|c| c.enter_value(key))
    }
    #[inline]
    pub fn leave(&mut self) {
        if let Some(c) = &mut self.cursor {
            c.leave();
        }
    }
    /// A kind of joint action; `stamp`: when any that can have a share in it last changed. One that was searched whole and had
    /// nothing has nothing still.
    pub fn open(&mut self, key: u64, stamp: u64) -> bool {
        self.cursor.as_mut().is_none_or(|c| c.open(key, stamp))
    }
    pub fn close(&mut self, key: u64, stamp: u64) {
        if let Some(c) = &mut self.cursor {
            c.close(key, stamp);
        }
    }

    // Who takes part.

    /// Whether this one can: it was born in time, and does not already.
    pub fn may(&mut self, kind: u32, k: u32, birth: u64, again: bool) -> bool {
        self.cursor.as_mut().is_none_or(|c| c.is_here(birth)) && !(again && self.room.who.iter().any(|w| w.0 == kind && w.1 == k))
    }
    pub fn push(&mut self, kind: u32, k: u32, at: usize) {
        self.room.who.push((kind, k, at));
    }
    pub fn pop(&mut self) {
        self.room.who.pop();
    }
    pub fn push_move(&mut self, m: M) {
        self.room.moves.push(m);
    }
    pub fn pop_move(&mut self) {
        self.room.moves.pop();
    }
    pub fn has_home(&self, k: u32) -> bool {
        self.room.homes.contains(&k)
    }
    pub fn push_home(&mut self, k: u32) {
        self.room.homes.push(k);
    }
    pub fn pop_home(&mut self) {
        self.room.homes.pop();
    }

    /// All are found and the label is written: whether this is the step. `twice`: it could have been found before.
    pub fn offer(&mut self, twice: bool) -> bool {
        self.room.label.sort_unstable();
        if twice && self.cursor.is_none() {
            let mut all = self.room.moves.clone();
            all.sort_unstable();
            if !self.seen.get_or_insert_default().insert((all, self.room.label.clone())) {
                return false;
            }
        }
        if self.cursor.as_mut().is_some_and(|c| !c.take()) {
            return false;
        }
        let (who, at) = {
            let room = &mut *self.room;
            (&room.who, &mut room.at)
        };
        at.clear();
        // In the order of the kinds, whoever was found first.
        at.extend(0..who.len());
        at.sort_unstable_by_key(|i| who[*i]);
        at.iter_mut().for_each(|i| *i = who[*i].2);
        (self.accept)(&self.room.label, &self.room.at)
    }
}

/// Of each stage of a search: who could be found there, and where that leads; and another stage beside it.
pub type Ways = [(&'static [(Can, usize)], usize)];
/// A process of a kind at a place, or what these stages find; or one that was found before.
pub enum Can {
    Known,
    Is(u32, usize),
    All(&'static [usize]),
}
/// All are found; and there is no other stage.
pub const FOUND: usize = usize::MAX;
pub const NONE: usize = usize::MAX - 1;

/// Whether those are there who could make one of these joint actions, whatever values they need to agree on.
pub fn could(ways: &Ways, begins: &[usize], is_there: &dyn Fn(u32, usize) -> bool) -> bool {
    fn go(ways: &Ways, k: usize, is_there: &dyn Fn(u32, usize) -> bool, known: &mut [Option<bool>]) -> bool {
        if k == FOUND || k == NONE {
            return k == FOUND;
        }
        if let Some(b) = known[k] {
            return b;
        }
        // One that is asked about while it is worked out adds nothing.
        known[k] = Some(false);
        let (alts, also) = &ways[k];
        let found = alts.iter().any(|(who, then)| {
            let here = match who {
                Can::Known => true,
                Can::Is(kind, place) => is_there(*kind, *place),
                Can::All(begins) => begins.iter().any(|b| go(ways, *b, is_there, known)),
            };
            here && go(ways, *then, is_there, known)
        }) || go(ways, *also, is_there, known);
        known[k] = Some(found);
        found
    }
    let mut known = vec![None; ways.len()];
    begins.iter().any(|b| go(ways, *b, is_there, &mut known))
}
