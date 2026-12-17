/// Sets that have their own way of joining and parting, whole: the plain one, and [`Runs`].
pub trait Sets { fn plus(&self, o: &Self) -> Self; fn minus(&self, o: &Self) -> Self; fn both(&self, o: &Self) -> Self; }
impl<T: Ord + Clone> Sets for BTreeSet<T> {
    fn plus(&self, o: &Self) -> Self { self | o }
    fn minus(&self, o: &Self) -> Self { self - o }
    fn both(&self, o: &Self) -> Self { self & o }
}
/// Numbers, kept as runs (first, how many): as big as the gaps, not as the numbers.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Runs(BTreeMap<u64, u64>);
impl Runs {
    pub fn of(l: impl IntoIterator<Item = (u64, u64)>) -> Self { let mut r = Self::default(); for (a, n) in l { if n > 0 { r = r.plus(&Runs([(a, n)].into())); } } r }
    pub fn runs(&self) -> Vec<(u64, u64)> { self.0.iter().map(|(a, n)| (*a, *n)).collect() }
    pub fn contains(&self, i: &u64) -> bool { self.0.range(..=*i).next_back().is_some_and(|(a, n)| i - a < *n) }
    pub fn insert(&mut self, i: u64) {
        let (mut a, mut n) = (i, 1);
        if let Some((x, k)) = self.0.range(..=i).next_back().map(|(x, k)| (*x, *k)) { if i - x < k { return; } if i - x == k { (a, n) = (x, k + 1); } }
        if let Some(k) = i.checked_add(1).and_then(|j| self.0.remove(&j)) { n += k; }
        self.0.insert(a, n);
    }
    pub fn remove(&mut self, i: &u64) {
        let Some((a, n)) = self.0.range(..=*i).next_back().map(|(a, n)| (*a, *n)).filter(|(a, n)| i - a < *n) else { return };
        self.0.remove(&a); if *i > a { self.0.insert(a, i - a); } if a + n > i + 1 { self.0.insert(i + 1, a + n - i - 1); }
    }
    pub fn iter(&self) -> impl Iterator<Item = u64> + '_ { self.0.iter().flat_map(|(a, n)| *a..a + n) }
    pub fn len(&self) -> usize { self.0.values().sum::<u64>() as usize }
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
    /// The stretches where `keep(in this, in the other)` holds.
    fn walk(&self, o: &Self, keep: fn(bool, bool) -> bool) -> Self {
        let mut edges: Vec<(u64, bool, bool)> = vec![];
        for (which, r) in [(true, self), (false, o)] { for (a, n) in &r.0 { edges.push((*a, which, true)); edges.push((a + n, which, false)); } }
        edges.sort_unstable(); let (mut x, mut y, mut from, mut got) = (false, false, None, BTreeMap::new()); let mut l = edges.into_iter().peekable();
        while let Some((at, which, on)) = l.next() {
            if which { x = on; } else { y = on; }
            if l.peek().is_some_and(|e| e.0 == at) { continue; }
            match (from, keep(x, y)) { (None, true) => from = Some(at), (Some(a), false) => { got.insert(a, at - a); from = None; } _ => {} }
        }
        Runs(got)
    }
}
impl Sets for Runs {
    fn plus(&self, o: &Self) -> Self { self.walk(o, |x, y| x || y) }
    fn minus(&self, o: &Self) -> Self { self.walk(o, |x, y| x && !y) }
    fn both(&self, o: &Self) -> Self { self.walk(o, |x, y| x && y) }
}
/// What a [`Tree`] adds up.
pub trait Weigh<K>: Clone + Default { fn of(k: &K) -> Self; fn plus(self, o: &Self) -> Self; fn less(self, o: &Self) -> Self; }
/// A number of 256 bits that goes round, of 32 bytes the first the highest.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Big([u64; 4]);
impl Big { pub fn bytes(&self) -> [u8; 32] { let mut b = [0; 32]; for i in 0..4 { b[i * 8..i * 8 + 8].copy_from_slice(&self.0[i].to_be_bytes()); } b } }
impl Weigh<[u8; 32]> for Big {
    fn of(k: &[u8; 32]) -> Self { let mut n = [0; 4]; for i in 0..4 { let mut w = [0; 8]; w.copy_from_slice(&k[i * 8..i * 8 + 8]); n[i] = u64::from_be_bytes(w); } Big(n) }
    fn plus(self, o: &Self) -> Self { let mut r = [0; 4]; let mut c = false; for i in (0..4).rev() { let (x, p) = self.0[i].overflowing_add(o.0[i]); let (x, q) = x.overflowing_add(c.into()); r[i] = x; c = p || q; } Big(r) }
    fn less(self, o: &Self) -> Self { let mut r = [0; 4]; let mut c = false; for i in (0..4).rev() { let (x, p) = self.0[i].overflowing_sub(o.0[i]); let (x, q) = x.overflowing_sub(c.into()); r[i] = x; c = p || q; } Big(r) }
}
const WIDE: usize = 32;
/// The work of the trees on this thread, counted in tests only: the parts looked at, summed or moved.
#[cfg(test)]
pub mod work { std::thread_local!(static N: std::cell::Cell<u64> = const { std::cell::Cell::new(0) }); pub fn add(n: usize) { N.with(|c| c.set(c.get() + n as u64)); } pub fn take() -> u64 { N.with(|c| c.replace(0)) } }
#[cfg(not(test))]
mod work { #[inline(always)] pub fn add(_: usize) {} }
fn looked(n: usize) -> usize { n.ilog2() as usize + 1 }
/// An ordered set, copied in one step, that knows how many lie below a place and what any stretch of it adds up to.
#[derive(Clone, Debug)]
pub struct Tree<K, S>(Option<Part<K, S>>);
#[derive(Clone, Debug)]
struct Part<K, S> { node: Arc<Node<K, S>>, count: usize, sum: S, last: K }
#[derive(Clone, Debug)]
enum Node<K, S> { Leaf(Vec<K>), Inner(Vec<Part<K, S>>) }
impl<K: Clone + Ord, S: Weigh<K>> Part<K, S> {
    fn of(node: Node<K, S>) -> Self {
        work::add(match &node { Node::Leaf(l) => l.len(), Node::Inner(l) => l.len() });
        let (count, sum, last) = match &node {
            Node::Leaf(l) => (l.len(), l.iter().fold(S::default(), |s, k| s.plus(&S::of(k))), l[l.len() - 1].clone()),
            Node::Inner(l) => (l.iter().map(|p| p.count).sum(), l.iter().fold(S::default(), |s, p| s.plus(&p.sum)), l[l.len() - 1].last.clone()),
        };
        Part { node: Arc::new(node), count, sum, last }
    }
    /// `k`, which is not there, added; the upper half when this one has grown too wide.
    fn add(&mut self, k: K) -> Option<Self> {
        let half = match Arc::make_mut(&mut self.node) {
            Node::Leaf(l) => { let i = l.partition_point(|x| *x < k); work::add(looked(l.len()) + l.len() - i); l.insert(i, k.clone()); (l.len() > 2 * WIDE).then(|| Node::Leaf(l.split_off(WIDE))) }
            Node::Inner(l) => {
                let i = l.partition_point(|p| p.last < k).min(l.len() - 1); work::add(looked(l.len()));
                if let Some(p) = l[i].add(k.clone()) { l.insert(i + 1, p); }
                (l.len() > 2 * WIDE).then(|| Node::Inner(l.split_off(WIDE)))
            }
        };
        self.count += 1; self.sum = self.sum.clone().plus(&S::of(&k)); if k > self.last { self.last = k; }
        half.map(|h| { let h = Part::of(h); self.count -= h.count; self.sum = self.sum.clone().less(&h.sum); self.last = match &*self.node { Node::Leaf(l) => l[l.len() - 1].clone(), Node::Inner(l) => l[l.len() - 1].last.clone() }; h })
    }
    fn until(&self, n: usize) -> S {                                  // what the first n add up to
        if n == 0 { return S::default(); } if n >= self.count { return self.sum.clone(); }
        match &*self.node {
            Node::Leaf(l) => { work::add(n); l[..n].iter().fold(S::default(), |s, k| s.plus(&S::of(k))) }
            Node::Inner(l) => { let (mut s, mut n) = (S::default(), n); for p in l { work::add(1); if n >= p.count { s = s.plus(&p.sum); n -= p.count; } else { s = s.plus(&p.until(n)); break; } } s }
        }
    }
}
impl<K: Clone + Ord, S: Weigh<K>> Tree<K, S> {
    pub fn of(l: impl IntoIterator<Item = K>) -> Self {
        let l: Vec<K> = l.into_iter().collect::<BTreeSet<K>>().into_iter().collect();
        let mut up: Vec<Part<K, S>> = l.chunks(WIDE).map(|c| Part::of(Node::Leaf(c.to_vec()))).collect();
        while up.len() > 1 { up = up.chunks(WIDE).map(|c| Part::of(Node::Inner(c.to_vec()))).collect(); }
        Tree(up.pop())
    }
    pub fn len(&self) -> usize { self.0.as_ref().map_or(0, |p| p.count) }
    pub fn is_empty(&self) -> bool { self.0.is_none() }
    pub fn contains(&self, k: &K) -> bool {
        let Some(p) = &self.0 else { return false }; let mut n = &*p.node;
        loop { match n { Node::Leaf(l) => return l.binary_search(k).is_ok(), Node::Inner(l) => match l.get(l.partition_point(|p| p.last < *k)) { Some(p) => n = &*p.node, None => return false } } }
    }
    pub fn insert(&mut self, k: K) {
        if self.contains(&k) { return; }
        match &mut self.0 { None => self.0 = Some(Part::of(Node::Leaf(vec![k]))), Some(p) => if let Some(q) = p.add(k) { let p = p.clone(); self.0 = Some(Part::of(Node::Inner(vec![p, q]))); } }
    }
    /// How many come before the first for which `below` is false.
    pub fn rank(&self, below: impl Fn(&K) -> bool) -> u64 {
        let Some(p) = &self.0 else { return 0 }; let (mut n, mut r) = (&*p.node, 0);
        loop { match n { Node::Leaf(l) => { work::add(looked(l.len())); return (r + l.partition_point(&below)) as u64 } Node::Inner(l) => { let i = l.partition_point(|p| below(&p.last)); work::add(looked(l.len()) + i); r += l[..i].iter().map(|p| p.count).sum::<usize>(); match l.get(i) { Some(p) => n = &*p.node, None => return r as u64 } } } }
    }
    /// What those from place a to place b add up to.
    pub fn sum(&self, a: u64, b: u64) -> S { self.0.as_ref().map_or_else(S::default, |p| p.until(b as usize).less(&p.until(a as usize))) }
    pub fn nth(&self, i: u64) -> K {
        let (mut n, mut i) = (&*self.0.as_ref().expect("a place within").node, i as usize);
        loop { match n { Node::Leaf(l) => return l[i].clone(), Node::Inner(l) => for p in l { work::add(1); if i < p.count { n = &*p.node; break; } i -= p.count; } } }
    }
    pub fn from(&self, a: u64, b: u64) -> BTreeSet<K> { (a..b).map(|i| self.nth(i)).collect() }
    pub fn iter(&self) -> impl Iterator<Item = &K> {
        let mut left: Vec<&Node<K, S>> = self.0.iter().map(|p| &*p.node).collect();
        std::iter::from_fn(move || loop { match left.pop()? { Node::Leaf(l) => return Some(l.iter()), Node::Inner(l) => left.extend(l.iter().rev().map(|p| &*p.node)) } }).flatten()
    }
}
impl<K, S> Default for Tree<K, S> { fn default() -> Self { Tree(None) } }
/// Two are the same when as many add up to the same: for names that are hashes.
impl<K: Clone + Ord, S: Weigh<K> + PartialEq> PartialEq for Tree<K, S> { fn eq(&self, o: &Self) -> bool { self.len() == o.len() && self.sum(0, self.len() as u64) == o.sum(0, o.len() as u64) } }
impl<K: Clone + Ord, S: Weigh<K> + PartialEq> Eq for Tree<K, S> {}
impl<K: Clone + Ord, S: Weigh<K> + PartialEq> PartialOrd for Tree<K, S> { fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(o)) } }
impl<K: Clone + Ord, S: Weigh<K> + PartialEq> Ord for Tree<K, S> { fn cmp(&self, o: &Self) -> std::cmp::Ordering { if self == o { std::cmp::Ordering::Equal } else { self.iter().cmp(o.iter()) } } }
impl<K, S> std::hash::Hash for Tree<K, S> { fn hash<H: std::hash::Hasher>(&self, h: &mut H) { h.write_usize(self.0.as_ref().map_or(0, |p| p.count)); } }
/// A list in parts of up to `most` of what `size` measures, each with whether it is the last; one at least.
pub fn cut<T: Clone>(l: &[T], most: u64, size: impl Fn(&T) -> u64) -> Vec<(bool, Vec<T>)> {
    let mut r = vec![vec![]]; let mut n = 0;
    for x in l { let k = size(x); if n > 0 && n + k > most { r.push(vec![]); n = 0; } n += k; if let Some(p) = r.last_mut() { p.push(x.clone()); } }
    let k = r.len(); r.into_iter().enumerate().map(|(i, p)| (i + 1 == k, p)).collect()
}
impl IntoIterator for Runs { type Item = u64; type IntoIter = std::vec::IntoIter<u64>; fn into_iter(self) -> Self::IntoIter { self.iter().collect::<Vec<_>>().into_iter() } }
impl<K: Clone + Ord, S: Weigh<K>> IntoIterator for Tree<K, S> { type Item = K; type IntoIter = std::vec::IntoIter<K>; fn into_iter(self) -> Self::IntoIter { self.iter().cloned().collect::<Vec<_>>().into_iter() } }
/// A set of few, in a row.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Few<T>(Vec<T>);
impl<T> Default for Few<T> { fn default() -> Self { Few(Vec::new()) } }
impl<T: Ord> Few<T> {
    pub fn insert(&mut self, x: T) { if let Err(i) = self.0.binary_search(&x) { self.0.reserve_exact(1); self.0.insert(i, x); } }
    pub fn remove(&mut self, x: &T) { if let Ok(i) = self.0.binary_search(x) { self.0.remove(i); } }
    pub fn contains(&self, x: &T) -> bool { self.0.binary_search(x).is_ok() }
    pub fn len(&self) -> usize { self.0.len() }
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
    pub fn iter(&self) -> std::slice::Iter<'_, T> { self.0.iter() }
}
impl<T> IntoIterator for Few<T> { type Item = T; type IntoIter = std::vec::IntoIter<T>; fn into_iter(self) -> Self::IntoIter { self.0.into_iter() } }
/// Things each with its weight: as long as they weigh together.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Load<K: Ord> { set: BTreeSet<(K, u64)>, sum: u64 }
impl<K: Ord> Default for Load<K> { fn default() -> Self { Load { set: BTreeSet::new(), sum: 0 } } }
impl<K: Ord> Load<K> {
    pub fn insert(&mut self, x: (K, u64)) { let n = x.1; if self.set.insert(x) { self.sum += n; } }
    pub fn remove(&mut self, x: &(K, u64)) { if self.set.remove(x) { self.sum -= x.1; } }
    pub fn contains(&self, x: &(K, u64)) -> bool { self.set.contains(x) }
    pub fn len(&self) -> usize { self.sum as usize }
    pub fn is_empty(&self) -> bool { self.set.is_empty() }
    pub fn iter(&self) -> impl Iterator<Item = &(K, u64)> { self.set.iter() }
}
/// Small words of a wiring.
pub trait Nth<T> { fn nth_(&self, i: u64) -> T; }
impl<T: Clone> Nth<T> for Vec<T> { fn nth_(&self, i: u64) -> T { self[i as usize].clone() } }
impl<K: Clone + Ord, S: Weigh<K>> Nth<K> for Tree<K, S> { fn nth_(&self, i: u64) -> K { self.nth(i) } }
impl<T: Clone> Nth<T> for [T] { fn nth_(&self, i: u64) -> T { self[i as usize].clone() } }
pub fn nth<T, L: Nth<T> + ?Sized>(l: &L, i: &u64) -> T { l.nth_(*i) }
pub fn sum<K: Clone + Ord, S: Weigh<K>>(t: &Tree<K, S>, a: &u64, b: &u64) -> S { t.sum(*a, *b) }
pub fn stretch<K: Clone + Ord, S: Weigh<K>>(t: &Tree<K, S>, a: &u64, b: &u64) -> BTreeSet<K> { t.from(*a, *b) }
pub fn front<T: Clone>(l: &[T], n: &u64) -> Vec<T> { l[..l.len().min(*n as usize)].to_vec() }
pub fn rest<T: Clone>(l: &[T], n: &u64) -> Vec<T> { l[l.len().min(*n as usize)..].to_vec() }
pub fn some<T: Clone + Ord>(s: &BTreeSet<T>, n: &u64) -> BTreeSet<T> { s.iter().take(*n as usize).cloned().collect() }
pub fn either<T: Clone + Ord>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> BTreeSet<T> { a | b }
pub fn lowest<T: Clone + Ord>(s: &BTreeSet<T>) -> T { s.first().expect("one at least").clone() }
pub fn numbers(n: &u64) -> std::ops::Range<u64> { 0..*n }
pub fn numbered<T: Clone>(l: &[T]) -> Vec<(u64, T)> { l.iter().cloned().enumerate().map(|(i, x)| (i as u64, x)).collect() }
pub fn runs_of(l: &[(u64, u64)]) -> Runs { Runs::of(l.iter().copied()) }
pub fn beyond(a: &Runs, b: &Runs) -> bool { !a.minus(b).is_empty() }
pub fn firsts(s: &Runs, n: &u64) -> Runs { s.both(&Runs::of([(0, *n)])) }
pub fn zero<T: Default>() -> T { T::default() }
/// Bytes: a whole number of them, the highest first; and of so many; as many as a fixed place takes, none when they are not as many.
pub fn be(b: &[u8]) -> u64 { b.iter().fold(0, |n, x| n << 8 | u64::from(*x)) }
pub fn le(b: &[u8]) -> u64 { b.iter().rev().fold(0, |n, x| n << 8 | u64::from(*x)) }
pub fn as_be(n: &u64, k: &u64) -> Vec<u8> { n.to_be_bytes()[8 - *k as usize..].to_vec() }
pub fn as_le(n: &u64, k: &u64) -> Vec<u8> { n.to_le_bytes()[..*k as usize].to_vec() }
pub fn fixed<const N: usize>(b: &[u8]) -> [u8; N] { b.try_into().unwrap_or([0; N]) }
pub fn nat<T: Copy + Into<u64>>(x: &T) -> u64 { (*x).into() }
pub fn byte(n: &u64) -> u8 { *n as u8 }
pub fn micros(n: &u64) -> std::time::Duration { std::time::Duration::from_micros(*n) }
pub fn shared(b: &[u8]) -> Arc<Vec<u8>> { Arc::new(b.to_vec()) }
pub fn flat<T: Clone>(l: &[Vec<T>]) -> Vec<T> { l.concat() }
/// Each once, where it first is.
pub fn once<T: Clone + Ord>(l: &[T]) -> Vec<T> { let mut s = BTreeSet::new(); l.iter().filter(|x| s.insert(*x)).cloned().collect() }
pub fn sum_of(l: &[u64]) -> u64 { l.iter().sum() }
pub fn unit() {}
/// Shares as parts of a million, and back; letters as bytes, bytes as letters; two digits of sixteen a byte.
pub fn share(n: &u64) -> f64 { *n as f64 / 1e6 }
pub fn ppm(x: &f64) -> u64 { (x.clamp(0.0, 1.0) * 1e6).round() as u64 }
pub fn letters(t: &str) -> Vec<u8> { t.as_bytes().to_vec() }
pub fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
pub fn unhex(t: &str) -> Vec<u8> { if t.len() % 2 != 0 || !t.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) { return vec![]; } (0..t.len() / 2).map(|i| u8::from_str_radix(&t[2 * i..2 * i + 2], 16).unwrap_or(0)).collect() }
/// Each more than the one before.
pub fn rising<T: Ord>(l: &[T]) -> bool { l.is_sorted_by(|a, b| a < b) }
pub fn all_of<T: Clone>(l: &[T]) -> Vec<T> { l.to_vec() }
pub fn first_or_default<T: Clone + Default>(l: &[T]) -> T { l.first().cloned().unwrap_or_default() }
pub fn nothing<T>() -> Option<T> { None }
pub fn only<T: Clone>(x: &T) -> Option<T> { Some(x.clone()) }
pub fn list_of<T: Clone>(x: &Option<T>) -> Vec<T> { x.iter().cloned().collect() }
pub fn string(t: &str) -> String { t.to_owned() }
pub fn count(n: &u64) -> usize { *n as usize }
/// The i-th piece of n bytes.
pub fn piece<'a>(b: &'a [u8], i: &u64, n: &u64) -> &'a [u8] { let at = (*i * *n) as usize; &b[at.min(b.len())..(at + *n as usize).min(b.len())] }
pub fn as_option<T: Clone>(l: &[T]) -> Option<T> { l.first().cloned() }
/// A path as text.
pub fn text_of(p: &std::path::Path) -> String { p.to_string_lossy().into_owned() }
pub fn one<T>(x: T) -> Vec<T> { vec![x] }
pub fn last_of<T: Clone>(l: &[T]) -> Vec<T> { l.last().cloned().into_iter().collect() }
pub fn most_of(l: &[u64]) -> u64 { l.iter().copied().max().unwrap_or(0) }
pub fn tree_of<K: Clone + Ord, S: Weigh<K>>(l: &[K]) -> Tree<K, S> { Tree::of(l.iter().cloned()) }
pub fn narrow(n: &u128) -> u64 { u64::try_from(*n).unwrap_or(u64::MAX) }
pub fn wide(n: &usize) -> u64 { *n as u64 }
pub fn bytes_of(b: &[u8]) -> Vec<u8> { b.to_vec() }
pub fn read_well<T, E>(r: Result<T, E>) -> Vec<Arc<T>> { r.into_iter().map(Arc::new).collect() }
pub fn each_of<T: IntoIterator, E>(r: Result<T, E>) -> Vec<T::Item> { r.into_iter().flatten().collect() }
pub fn parts_of(t: &str, by: &str) -> Vec<String> { t.split(by).map(str::to_owned).collect() }
pub fn wider(n: &u64) -> u128 { u128::from(*n) }
pub fn drawn_out<T: IntoIterator>(l: Vec<T>) -> Vec<T::Item> { l.into_iter().flatten().collect() }
pub fn number_of(t: &str) -> Vec<u64> { t.parse().into_iter().collect() }
pub fn number32(k: &u64) -> Vec<u32> { u32::try_from(*k).into_iter().collect() }
pub fn all_well<T, E>(l: impl IntoIterator<Item = Result<T, E>>) -> Result<Vec<T>, E> { l.into_iter().collect() }
pub fn utf8(t: &str) -> Vec<u8> { t.as_bytes().to_vec() }
pub fn queued<T: Ord + Clone>(q: &Queue<T>) -> Vec<T> { q.iter().cloned().collect() }
