/// A sequence of distinct elements, each put right after another or at the start, read from a place onward: a step
/// changes it in place and finds an element by lookup, never by a scan of the whole. Positions are spread numbers, all
/// spread again only when two neighbours leave no room between them.
#[derive(Clone, Debug)]
pub struct Line<T: Ord + Clone> { by: BTreeMap<u128, T>, at: BTreeMap<T, u128> }
impl<T: Ord + Clone> Default for Line<T> { fn default() -> Self { Line { by: BTreeMap::new(), at: BTreeMap::new() } } }
impl<T: Ord + Clone> Line<T> {
    const GAP: u128 = 1 << 64;
    pub fn new() -> Self { Self::default() }
    pub fn len(&self) -> usize { self.by.len() }
    pub fn is_empty(&self) -> bool { self.by.is_empty() }
    pub fn contains(&self, x: &T) -> bool { self.at.contains_key(x) }
    pub fn iter(&self) -> impl Iterator<Item = &T> { self.by.values() }
    /// The elements after `m` (`None`: all), in order.
    pub fn after(&self, m: Option<&T>) -> Vec<T> {
        match m.and_then(|x| self.at.get(x)) {
            Some(p) => self.by.range((std::ops::Bound::Excluded(*p), std::ops::Bound::Unbounded)).map(|(_, x)| x.clone()).collect(),
            None if m.is_some() => Vec::new(),
            None => self.by.values().cloned().collect(),
        }
    }
    /// The latest of these that it holds.
    pub fn last_of<'a>(&self, s: impl IntoIterator<Item = &'a T>) -> Option<T> where T: 'a {
        s.into_iter().filter_map(|x| self.at.get(x).map(|p| (*p, x))).max_by_key(|(p, _)| *p).map(|(_, x)| x.clone())
    }
    /// The place right before the earliest of these that it holds: `Some(None)` the start, `None` when it holds none.
    pub fn before_first<'a>(&self, s: impl IntoIterator<Item = &'a T>) -> Option<Option<T>> where T: 'a {
        let p = s.into_iter().filter_map(|x| self.at.get(x).copied()).min()?;
        Some(self.by.range(..p).next_back().map(|(_, x)| x.clone()))
    }
    /// Which of two places comes first (`None`: the start).
    pub fn earlier(&self, a: Option<T>, b: Option<T>) -> Option<T> {
        let at = |m: &Option<T>| m.as_ref().and_then(|x| self.at.get(x).copied()).map_or(0, |p| p + 1);
        if at(&b) < at(&a) { b } else { a }
    }
    fn spread(&mut self) {
        let all: Vec<T> = self.by.values().cloned().collect(); self.by.clear(); self.at.clear();
        for (i, x) in all.into_iter().enumerate() { let p = (i as u128 + 1) * Self::GAP; self.by.insert(p, x.clone()); self.at.insert(x, p); }
    }
    fn room(&self, m: Option<&T>) -> Option<u128> {
        let lo = m.and_then(|x| self.at.get(x).copied()).unwrap_or(0);
        let hi = self.by.range((std::ops::Bound::Excluded(lo), std::ops::Bound::Unbounded)).next().map(|(p, _)| *p);
        match hi { Some(h) if h - lo > 1 => Some(lo + (h - lo) / 2), Some(_) => None, None => lo.checked_add(Self::GAP) }
    }
    /// `x` put right after `m` (`None`: at the start); taken from where it was first.
    pub fn put(&mut self, m: Option<&T>, x: T) {
        self.remove(&x);
        let p = match self.room(m) { Some(p) => p, None => { self.spread(); self.room(m).expect("room after spreading") } };
        self.by.insert(p, x.clone()); self.at.insert(x, p);
    }
    pub fn remove(&mut self, x: &T) { if let Some(p) = self.at.remove(x) { self.by.remove(&p); } }
    /// Everything after `m` is, from now on, `l`.
    pub fn replace_after(&mut self, m: Option<&T>, l: Vec<T>) {
        for x in self.after(m) { self.remove(&x); }
        let mut last = m.cloned();
        for x in l { self.put(last.as_ref(), x.clone()); last = Some(x); }
    }
}
impl<T: Ord + Clone> PartialEq for Line<T> { fn eq(&self, o: &Self) -> bool { self.iter().eq(o.iter()) } }
impl<T: Ord + Clone> Eq for Line<T> {}
impl<T: Ord + Clone> PartialOrd for Line<T> { fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(o)) } }
impl<T: Ord + Clone> Ord for Line<T> { fn cmp(&self, o: &Self) -> std::cmp::Ordering { self.iter().cmp(o.iter()) } }
impl<T: Ord + Clone + std::hash::Hash> std::hash::Hash for Line<T> { fn hash<H: std::hash::Hasher>(&self, h: &mut H) { for x in self.iter() { x.hash(h); } } }

/// Elements with a size, in the order of their last use: which is held, its size, the least recently used, each by lookup.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Recent<T: Ord + Clone> { tick: u64, at: BTreeMap<T, (u64, u64)>, by: BTreeMap<u64, T> }
impl<T: Ord + Clone> Default for Recent<T> { fn default() -> Self { Recent { tick: 0, at: BTreeMap::new(), by: BTreeMap::new() } } }
impl<T: Ord + Clone> Recent<T> {
    pub fn new() -> Self { Self::default() }
    pub fn len(&self) -> usize { self.at.len() }
    pub fn is_empty(&self) -> bool { self.at.is_empty() }
    pub fn holds(&self, x: &T) -> bool { self.at.contains_key(x) }
    pub fn size(&self, x: &T) -> u64 { self.at.get(x).map_or(0, |(_, n)| *n) }
    /// The least recently used; `None` when it holds nothing.
    pub fn oldest(&self) -> Option<T> { self.by.values().next().cloned() }
    /// `x` used now, keeping its size; nothing when it is not held.
    /// The least recently used: stops the program when it holds nothing, as the head of an empty list does.
    pub fn least(&self) -> T { self.by.values().next().cloned().expect("the least recently used of nothing") }
    pub fn touch(&mut self, x: &T) { if let Some(n) = self.at.get(x).map(|(_, n)| *n) { self.add(x, &n); } }
    pub fn forget(&mut self, x: &T) { if let Some((t, _)) = self.at.remove(x) { self.by.remove(&t); } }
    /// `x` held, of size `n`, used now.
    pub fn add(&mut self, x: &T, n: &u64) { self.forget(x); self.tick += 1; self.by.insert(self.tick, x.clone()); self.at.insert(x.clone(), (self.tick, *n)); }
}
