//! The bytes of a value that goes from one program to another, both printed from the same text. A value has one form, and a form one
//! value: what is left over, what is missing, a place that is not there, a number or a set written in another way, all are `None`.
use crate::{Int, Of, Set};
use std::sync::Arc;

pub trait Form: Sized {
    fn put(&self, o: &mut Vec<u8>);
    /// Takes its bytes from the front.
    fn get(b: &mut &[u8]) -> Option<Self>;

    /// Many, one after the other, with nothing between them: of `u8` these are the bytes themselves.
    fn put_all(v: &[Self], o: &mut Vec<u8>) {
        v.iter().for_each(|x| x.put(o));
    }
    fn get_all(n: usize, b: &mut &[u8]) -> Option<Vec<Self>> {
        (0..n).map(|_| Self::get(b)).collect()
    }
}

/// Where a sort holds itself.
impl<T: Form> Form for Box<T> {
    fn put(&self, o: &mut Vec<u8>) {
        (**self).put(o)
    }
    fn get(b: &mut &[u8]) -> Option<Self> {
        T::get(b).map(Box::new)
    }
}

/// The place of a constructor in its sort, or of a word among those that cross. Seven bits in each byte, the low ones first; the
/// highest bit says that more follow.
pub fn put_place(mut n: u128, o: &mut Vec<u8>) {
    while n > 127 {
        o.push(n as u8 | 128);
        n >>= 7;
    }
    o.push(n as u8);
}
pub fn place(b: &mut &[u8]) -> Option<u128> {
    let mut n = 0;
    // 18 bytes have 126 bits.
    for k in 0..19 {
        let (first, rest) = b.split_first()?;
        *b = rest;
        let bits = (first & 127) as u128;
        if k == 18 && bits > 3 {
            return None;
        }
        n |= bits << (7 * k);
        if *first < 128 {
            return (k == 0 || bits > 0).then_some(n);
        }
    }
    None
}

fn put_length(n: usize, o: &mut Vec<u8>) {
    put_place(n as u128, o);
}
/// No more than the bytes that are left: each element has one or more.
fn length(b: &mut &[u8]) -> Option<usize> {
    place(b).and_then(|n| usize::try_from(n).ok()).filter(|n| *n <= b.len())
}

/// A list whose elements are written by `one`.
pub fn put_each<'a, T: 'a>(v: impl ExactSizeIterator<Item = &'a T>, o: &mut Vec<u8>, one: impl Fn(&'a T, &mut Vec<u8>)) {
    put_length(v.len(), o);
    v.for_each(|x| one(x, o));
}
pub fn get_list<T>(b: &mut &[u8], one: impl Fn(&mut &[u8]) -> Option<T>) -> Option<Vec<T>> {
    let n = length(b)?;
    (0..n).map(|_| one(b)).collect()
}
/// A set: its elements in the order of their own bytes, the first byte first, so that who writes it needs no order of the values.
pub fn put_set<'a, T: 'a>(v: impl ExactSizeIterator<Item = &'a T>, o: &mut Vec<u8>, one: impl Fn(&'a T, &mut Vec<u8>)) {
    put_length(v.len(), o);
    let bytes = |x| {
        let mut o = vec![];
        one(x, &mut o);
        o
    };
    let mut all: Vec<Vec<u8>> = v.map(bytes).collect();
    all.sort_unstable();
    all.iter().for_each(|x| o.extend_from_slice(x));
}
/// In that order, and none twice.
pub fn get_set<T: Ord>(b: &mut &[u8], one: impl Fn(&mut &[u8]) -> Option<T>) -> Option<Set<T>> {
    let (mut all, mut last) = (Set::new(), None);
    for _ in 0..length(b)? {
        let from = *b;
        let x = one(b)?;
        let bytes = &from[..from.len() - b.len()];
        if last.is_some_and(|l| l >= bytes) || !all.insert(x) {
            return None;
        }
        last = Some(bytes);
    }
    Some(all)
}
/// A number of a sort that has no 0.
pub fn no_zero<T: From<bool> + PartialEq>(n: T) -> Option<T> {
    (n != T::from(false)).then_some(n)
}

impl Form for u8 {
    fn put(&self, o: &mut Vec<u8>) {
        put_place(*self as u128, o);
    }
    fn get(b: &mut &[u8]) -> Option<u8> {
        place(b)?.try_into().ok()
    }
    fn put_all(v: &[u8], o: &mut Vec<u8>) {
        o.extend_from_slice(v);
    }
    fn get_all(n: usize, b: &mut &[u8]) -> Option<Vec<u8>> {
        let (all, rest) = b.split_at_checked(n)?;
        *b = rest;
        Some(all.to_vec())
    }
}
macro_rules! number {
    ($($n:ty)*) => { $(impl Form for $n {
        fn put(&self, o: &mut Vec<u8>) {
            put_place(*self as u128, o);
        }
        fn get(b: &mut &[u8]) -> Option<$n> {
            place(b)?.try_into().ok()
        }
    })* };
}
number!(u16 u32 u64 u128);

/// Whether it is below 0, and its size.
impl Form for Int {
    fn put(&self, o: &mut Vec<u8>) {
        self.below().put(o);
        self.size().put(o);
    }
    fn get(b: &mut &[u8]) -> Option<Int> {
        let (below, size) = (bool::get(b)?, u128::get(b)?);
        (!below || size > 0).then(|| Int::new(below, size))
    }
}
macro_rules! with_sign {
    ($($n:ty)*) => { $(impl Form for $n {
        fn put(&self, o: &mut Vec<u8>) {
            (*self < 0).put(o);
            put_place(self.unsigned_abs() as u128, o);
        }
        fn get(b: &mut &[u8]) -> Option<$n> {
            let n = Int::get(b)?;
            let size = if n.below() { 0u128.wrapping_sub(n.size()) } else { n.size() } as i128;
            ((size < 0) == n.below()).then_some(size)?.try_into().ok()
        }
    })* };
}
with_sign!(i8 i16 i32 i64 i128);

impl Form for bool {
    fn put(&self, o: &mut Vec<u8>) {
        o.push(*self as u8);
    }
    fn get(b: &mut &[u8]) -> Option<bool> {
        match place(b)? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
}
impl Form for String {
    fn put(&self, o: &mut Vec<u8>) {
        put_length(self.len(), o);
        o.extend_from_slice(self.as_bytes());
    }
    fn get(b: &mut &[u8]) -> Option<String> {
        String::from_utf8(Form::get(b)?).ok()
    }
}
impl<T: Form> Form for Vec<T> {
    fn put(&self, o: &mut Vec<u8>) {
        put_length(self.len(), o);
        T::put_all(self, o);
    }
    fn get(b: &mut &[u8]) -> Option<Vec<T>> {
        let n = length(b)?;
        T::get_all(n, b)
    }
}
impl<T: Form + Ord> Form for Set<T> {
    fn put(&self, o: &mut Vec<u8>) {
        put_set(self.iter(), o, T::put);
    }
    fn get(b: &mut &[u8]) -> Option<Set<T>> {
        get_set(b, T::get)
    }
}
impl<T: Form, const N: usize> Form for [T; N] {
    fn put(&self, o: &mut Vec<u8>) {
        T::put_all(self, o);
    }
    fn get(b: &mut &[u8]) -> Option<[T; N]> {
        T::get_all(N, b)?.try_into().ok()
    }
}
impl<T: Form> Form for Arc<T> {
    fn put(&self, o: &mut Vec<u8>) {
        T::put(self, o);
    }
    fn get(b: &mut &[u8]) -> Option<Arc<T>> {
        T::get(b).map(Arc::new)
    }
}
impl<T: Form> Form for Of<T> {
    fn put(&self, o: &mut Vec<u8>) {
        self.0.put(o);
    }
    fn get(b: &mut &[u8]) -> Option<Of<T>> {
        T::get(b).map(Of)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn same<T: Form + PartialEq + std::fmt::Debug>(x: T, bytes: &[u8]) {
        let mut o = vec![];
        x.put(&mut o);
        assert_eq!(o, bytes);
        let mut b = &o[..];
        assert_eq!((T::get(&mut b), b.len()), (Some(x), 0));
    }
    #[test]
    fn what_is_written_is_read() {
        same(300u64, &[172, 2]);
        same(i128::MIN, &[&[1][..], &[128; 18], &[2]].concat());
        same(u128::MAX, &[&[255; 18][..], &[3]].concat());
        same(vec![200u8, 1], &[2, 200, 1]);
        same([200u8, 1], &[200, 1]);
        same("è".to_string(), &[2, 195, 168]);
        same(Set::from([1u64, 2]), &[2, 1, 2]);
        // By bytes: 256 is 128, 2 and 129 is 129, 1.
        same(Set::from([129u64, 256]), &[2, 128, 2, 129, 1]);
    }
    #[test]
    fn there_is_one_form() {
        assert_eq!(u64::get(&mut &[129, 0][..]), None);
        assert_eq!(<Set<u64> as Form>::get(&mut &[2, 2, 1][..]), None);
        assert_eq!(<Set<u64> as Form>::get(&mut &[2, 1, 1][..]), None);
        assert_eq!(<Set<u64> as Form>::get(&mut &[2, 129, 1, 128, 2][..]), None);
        assert_eq!(Vec::<u8>::get(&mut &[3, 1, 1][..]), None);
        assert_eq!(Int::get(&mut &[1, 0][..]), None);
        assert_eq!(bool::get(&mut &[2][..]), None);
    }
}
