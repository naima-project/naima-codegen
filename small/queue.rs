/// A list the model only takes from the front of, puts at the back of, and asks whether it holds something: kept as a
/// queue with a count of each element, so a step changes it in place and a question looks it up, never a copy or a scan.
#[derive(Clone, Debug)]
pub struct Queue<T: Ord + Clone> { v: std::collections::VecDeque<T>, n: BTreeMap<T, u32> }
impl<T: Ord + Clone> Queue<T> {
    pub fn push_back(&mut self, x: T) { *self.n.entry(x.clone()).or_insert(0) += 1; self.v.push_back(x); }
    pub fn pop_front(&mut self) -> Option<T> {
        let x = self.v.pop_front()?;
        if let Some(c) = self.n.get_mut(&x) { *c -= 1; if *c == 0 { self.n.remove(&x); } }
        Some(x)
    }
    pub fn contains(&self, x: &T) -> bool { self.n.contains_key(x) }
    pub fn is_empty(&self) -> bool { self.v.is_empty() }
    pub fn len(&self) -> usize { self.v.len() }
    pub fn iter(&self) -> std::collections::vec_deque::Iter<'_, T> { self.v.iter() }
}
impl<T: Ord + Clone> Default for Queue<T> { fn default() -> Self { Queue { v: Default::default(), n: BTreeMap::new() } } }
impl<T: Ord + Clone> From<Vec<T>> for Queue<T> { fn from(l: Vec<T>) -> Self { let mut q = Self::default(); for x in l { q.push_back(x); } q } }
impl<T: Ord + Clone> std::ops::Index<usize> for Queue<T> { type Output = T; fn index(&self, i: usize) -> &T { &self.v[i] } }
impl<T: Ord + Clone> PartialEq for Queue<T> { fn eq(&self, o: &Self) -> bool { self.v == o.v } }
impl<T: Ord + Clone> Eq for Queue<T> {}
impl<T: Ord + Clone> PartialOrd for Queue<T> { fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(o)) } }
impl<T: Ord + Clone> Ord for Queue<T> { fn cmp(&self, o: &Self) -> std::cmp::Ordering { self.v.cmp(&o.v) } }
impl<T: Ord + Clone + std::hash::Hash> std::hash::Hash for Queue<T> { fn hash<H: std::hash::Hasher>(&self, h: &mut H) { self.v.hash(h); } }
