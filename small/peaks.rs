/// A function from numbers to values that only rise: each number has the greatest value it was raised to. Kept as the
/// stretches of one value, so it is as big as they are many.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Peaks<T>(BTreeMap<u64, (u64, T)>);
impl<T> Default for Peaks<T> { fn default() -> Self { Peaks(BTreeMap::new()) } }
impl<T: Ord + Clone> Peaks<T> {
    /// Every number from `a` to `z`, `z` excluded, is at least `x`.
    pub fn raise(&mut self, a: u64, z: u64, x: &T) {
        if a >= z { return; }
        let first = self.0.range(..=a).next_back().filter(|(_, (e, _))| *e >= a).map_or(a, |(s, _)| *s);
        let hit: Vec<(u64, u64, T)> = self.0.range(first..=z).map(|(s, (e, v))| (*s, *e, v.clone())).collect();
        let mut got: Vec<(u64, u64, T)> = vec![]; let mut at = a;
        let mut put = |s: u64, e: u64, v: &T| if s < e { match got.last_mut() { Some(l) if l.1 == s && l.2 == *v => l.1 = e, _ => got.push((s, e, v.clone())) } };
        for (s, e, v) in &hit {
            put(at, (*s).min(z), x); put(*s, (*e).min(a), v);
            put((*s).max(a), (*e).min(z), v.max(x)); put((*s).max(z), *e, v); at = at.max(*e);
        }
        put(at, z, x);
        for (s, _, _) in &hit { self.0.remove(s); }
        for (s, e, v) in got { self.0.insert(s, (e, v)); }
    }
    pub fn at(&self, i: u64) -> Option<&T> { self.0.range(..=i).next_back().filter(|(_, (e, _))| *e > i).map(|(_, (_, v))| v) }
    /// The stretches that hold some of the numbers from `a` to `z`, in order: the first, the one after the last, the value.
    pub fn over(&self, a: u64, z: u64) -> impl Iterator<Item = (u64, u64, &T)> {
        let first = self.0.range(..=a).next_back().filter(|(_, (e, _))| *e > a).map_or(a, |(s, _)| *s);
        self.0.range(first..z.max(first)).map(|(s, (e, v))| (*s, *e, v))
    }
    /// The values, to change in a way that keeps their order.
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut T> { self.0.values_mut().map(|(_, v)| v) }
    pub fn len(&self) -> usize { self.0.len() }
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
}
