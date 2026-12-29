//! Rows by key, that two values may share: a copy costs nothing, and one more row or one less costs the way to it, not the whole.
use std::cmp::Ordering;
use std::fmt;
use std::sync::Arc;

/// A balanced tree; whoever changes it makes anew only what somebody else has too.
pub struct Rows<K, V>(Tree<K, V>);
type Tree<K, V> = Option<Arc<Node<K, V>>>;

struct Node<K, V> {
    row: Arc<(K, V)>,
    height: u8,
    left: Tree<K, V>,
    right: Tree<K, V>,
}

impl<K, V> Clone for Rows<K, V> {
    fn clone(&self) -> Self {
        Rows(self.0.clone())
    }
}
impl<K, V> Clone for Node<K, V> {
    fn clone(&self) -> Self {
        Node { row: self.row.clone(), height: self.height, left: self.left.clone(), right: self.right.clone() }
    }
}

fn height<K, V>(t: &Tree<K, V>) -> u8 {
    t.as_ref().map_or(0, |n| n.height)
}
fn side<K, V>(t: &mut Tree<K, V>) -> &mut Node<K, V> {
    Arc::make_mut(t.as_mut().expect("the higher side is not empty"))
}

impl<K, V> Node<K, V> {
    fn measure(&mut self) {
        self.height = 1 + height(&self.left).max(height(&self.right));
    }
    /// The right side comes to the top, and the left one.
    fn turn_left(&mut self) {
        let mut top = self.right.take();
        let below = side(&mut top);
        std::mem::swap(self, below);
        below.right = self.left.take();
        below.measure();
        self.left = top;
        self.measure();
    }
    fn turn_right(&mut self) {
        let mut top = self.left.take();
        let below = side(&mut top);
        std::mem::swap(self, below);
        below.left = self.right.take();
        below.measure();
        self.right = top;
        self.measure();
    }
    /// After a change of one row below: no side is higher than the other by more than one.
    fn even(&mut self) {
        let (l, r) = (height(&self.left), height(&self.right));
        if r > l + 1 {
            let n = side(&mut self.right);
            if height(&n.left) > height(&n.right) {
                n.turn_right();
            }
            self.turn_left();
        } else if l > r + 1 {
            let n = side(&mut self.left);
            if height(&n.right) > height(&n.left) {
                n.turn_left();
            }
            self.turn_right();
        } else {
            self.measure();
        }
    }
}

fn insert<K: Ord, V>(t: &mut Tree<K, V>, row: Arc<(K, V)>) {
    let Some(n) = t else {
        *t = Some(Arc::new(Node { row, height: 1, left: None, right: None }));
        return;
    };
    let n = Arc::make_mut(n);
    match row.0.cmp(&n.row.0) {
        Ordering::Less => insert(&mut n.left, row),
        Ordering::Greater => insert(&mut n.right, row),
        Ordering::Equal => return n.row = row,
    }
    n.even();
}

/// The first row, out of a tree that has one.
fn first<K, V>(t: &mut Tree<K, V>) -> Arc<(K, V)> {
    let n = side(t);
    if n.left.is_some() {
        let row = first(&mut n.left);
        n.even();
        return row;
    }
    let (row, right) = (n.row.clone(), n.right.take());
    *t = right;
    row
}

/// The row is there.
fn remove<K: Ord, V>(t: &mut Tree<K, V>, k: &K) {
    let n = side(t);
    match k.cmp(&n.row.0) {
        Ordering::Less => remove(&mut n.left, k),
        Ordering::Greater => remove(&mut n.right, k),
        Ordering::Equal if n.right.is_none() => {
            let left = n.left.take();
            *t = left;
            return;
        }
        Ordering::Equal => n.row = first(&mut n.right),
    }
    n.even();
}

impl<K, V> Rows<K, V> {
    pub fn new() -> Self {
        Rows(None)
    }
    pub fn iter(&self) -> Iter<'_, K, V> {
        let mut i = Iter(vec![]);
        i.down(&self.0);
        i
    }
    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|r| r.0)
    }
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|r| r.1)
    }
}
impl<K: Ord, V> Rows<K, V> {
    pub fn get(&self, k: &K) -> Option<&V> {
        let mut t = &self.0;
        while let Some(n) = t {
            t = match k.cmp(&n.row.0) {
                Ordering::Less => &n.left,
                Ordering::Greater => &n.right,
                Ordering::Equal => return Some(&n.row.1),
            };
        }
        None
    }
    pub fn insert(&mut self, k: K, v: V) {
        insert(&mut self.0, Arc::new((k, v)));
    }
    pub fn remove(&mut self, k: &K) {
        if self.get(k).is_some() {
            remove(&mut self.0, k);
        }
    }
}
impl<K: Ord, V> FromIterator<(K, V)> for Rows<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(rows: I) -> Self {
        let mut all = Rows::new();
        rows.into_iter().for_each(|(k, v)| all.insert(k, v));
        all
    }
}

/// In the order of the keys: the nodes whose row, and whose right side, are still to come.
pub struct Iter<'a, K, V>(Vec<&'a Node<K, V>>);
impl<'a, K, V> Iter<'a, K, V> {
    fn down(&mut self, mut t: &'a Tree<K, V>) {
        while let Some(n) = t {
            self.0.push(n);
            t = &n.left;
        }
    }
}
impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);
    fn next(&mut self) -> Option<Self::Item> {
        let n = self.0.pop()?;
        self.down(&n.right);
        Some((&n.row.0, &n.row.1))
    }
}

/// What two trees still have to compare: a side of one, or a row.
enum Part<'a, K, V> {
    Side(&'a Arc<Node<K, V>>),
    Row(&'a Arc<(K, V)>),
}
fn open<'a, K, V>(parts: &mut Vec<Part<'a, K, V>>, n: &'a Node<K, V>) {
    parts.pop();
    parts.extend(n.right.as_ref().map(Part::Side));
    parts.push(Part::Row(&n.row));
    parts.extend(n.left.as_ref().map(Part::Side));
}

/// Row by row in the order of the keys; what both have in common is not looked at.
impl<K: Ord, V: Ord> Ord for Rows<K, V> {
    fn cmp(&self, o: &Self) -> Ordering {
        let mut a: Vec<_> = self.0.iter().map(Part::Side).collect();
        let mut b: Vec<_> = o.0.iter().map(Part::Side).collect();
        loop {
            match (a.last(), b.last()) {
                (Some(&Part::Side(x)), Some(&Part::Side(y))) => {
                    if Arc::ptr_eq(x, y) {
                        a.pop();
                        b.pop();
                        continue;
                    }
                    let (p, q) = (x.height, y.height);
                    if p >= q {
                        open(&mut a, x);
                    }
                    if q >= p {
                        open(&mut b, y);
                    }
                }
                (Some(&Part::Side(x)), Some(_)) => open(&mut a, x),
                (Some(_), Some(&Part::Side(y))) => open(&mut b, y),
                (Some(&Part::Row(x)), Some(&Part::Row(y))) => {
                    if !Arc::ptr_eq(x, y) {
                        let found = x.cmp(y);
                        if found.is_ne() {
                            return found;
                        }
                    }
                    a.pop();
                    b.pop();
                }
                (x, y) => return x.is_some().cmp(&y.is_some()),
            }
        }
    }
}
impl<K: Ord, V: Ord> PartialOrd for Rows<K, V> {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl<K: Ord, V: Ord> PartialEq for Rows<K, V> {
    fn eq(&self, o: &Self) -> bool {
        self.cmp(o).is_eq()
    }
}
impl<K: Ord, V: Ord> Eq for Rows<K, V> {}
impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for Rows<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    fn check(t: &Tree<u64, u64>) -> u8 {
        let Some(n) = t else { return 0 };
        let (l, r) = (check(&n.left), check(&n.right));
        assert!(l.abs_diff(r) <= 1 && n.height == 1 + l.max(r));
        n.height
    }

    /// The same as a map that is copied whole, after every change, also for the copies of before.
    #[test]
    fn as_a_map_of_the_library() {
        let (mut ours, mut theirs) = (Rows::new(), BTreeMap::new());
        let mut before = vec![];
        let mut x = 7u64;
        for n in 0..6000u64 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let (k, v) = ((x >> 33) % 150, (x >> 50) % 3);
            if (x >> 60) % 2 == 0 || (n / 1000) % 2 == 0 && v > 0 {
                ours.insert(k, v);
                theirs.insert(k, v);
            } else {
                ours.remove(&k);
                theirs.remove(&k);
            }
            check(&ours.0);
            assert_eq!(ours.get(&k), theirs.get(&k));
            assert!(ours.iter().eq(theirs.iter()));
            if n % 40 == 0 {
                before.push((ours.clone(), theirs.clone()));
            }
        }
        for (a, b) in &before {
            assert!(a.iter().eq(b.iter()));
            for (c, d) in &before {
                assert_eq!(a.cmp(c), b.cmp(d));
            }
        }
    }
}
