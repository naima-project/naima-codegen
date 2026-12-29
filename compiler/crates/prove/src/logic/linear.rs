//! Linear inequalities over whole numbers, by elimination: whether they contradict each other.
use super::term::Term;
use std::collections::BTreeMap;

/// `sum + than <= 0`.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Line {
    pub sum: BTreeMap<Term, i128>,
    pub than: i128,
}

/// How many lines are kept before it gives up, which proves nothing.
const MOST: usize = 600;

/// `zero` are all 0 and `lines` all at most 0: can that not be?
pub fn contradict(zero: Vec<Line>, mut lines: Vec<Line>) -> bool {
    if !put_in(zero, &mut lines) {
        return true;
    }
    loop {
        lines = tidy(lines);
        if lines.iter().any(|l| l.sum.is_empty() && l.than > 0) {
            return true;
        }
        lines.retain(|l| !l.sum.is_empty());
        let Some(x) = cheapest(&lines) else { return false };
        lines = without(x, lines);
        if lines.len() > MOST {
            return false;
        }
    }
}

/// An equality with a variable that counts once says what that variable is, and goes; false where one cannot be.
fn put_in(mut zero: Vec<Line>, lines: &mut Vec<Line>) -> bool {
    while let Some(e) = zero.pop() {
        if e.sum.is_empty() {
            if e.than != 0 {
                return false;
            }
            continue;
        }
        let Some((x, k)) = e.sum.iter().find(|(_, k)| k.abs() == 1).map(|(t, k)| (*t, *k)) else {
            let below = Line::default().plus(&e, -1);
            lines.extend([Some(e), below].into_iter().flatten());
            continue;
        };
        let put = |l: &Line| match l.sum.get(&x) {
            Some(n) => l.plus(&e, -n * k),
            None => Some(l.clone()),
        };
        zero = zero.iter().filter_map(put).collect();
        *lines = lines.iter().filter_map(put).collect();
    }
    true
}

/// Each as tight as it can be, and of two with the same sum the one that says more.
fn tidy(lines: Vec<Line>) -> Vec<Line> {
    let mut lines: Vec<Line> = lines.into_iter().map(Line::tight).collect();
    lines.sort();
    lines.reverse();
    lines.dedup_by(|a, b| a.sum == b.sum);
    lines
}

/// The variable that leaves the fewest lines when it goes.
fn cheapest(lines: &[Line]) -> Option<Term> {
    let mut count: BTreeMap<Term, (usize, usize)> = BTreeMap::new();
    for (t, n) in lines.iter().flat_map(|l| &l.sum) {
        let c = count.entry(*t).or_default();
        if *n > 0 { c.0 += 1 } else { c.1 += 1 }
    }
    count.iter().min_by_key(|(t, (a, b))| (a * b, **t)).map(|x| *x.0)
}

/// What the lines say of the rest, whatever `x` is.
fn without(x: Term, lines: Vec<Line>) -> Vec<Line> {
    let (with, mut rest): (Vec<Line>, Vec<Line>) = lines.into_iter().partition(|l| l.sum.contains_key(&x));
    let (up, down): (Vec<&Line>, Vec<&Line>) = with.iter().partition(|l| l.sum[&x] > 0);
    for a in &up {
        for b in &down {
            rest.extend(Line::default().plus(a, -b.sum[&x]).and_then(|l| l.plus(b, a.sum[&x])));
        }
    }
    rest
}

impl Line {
    pub fn num(n: i128) -> Line {
        Line { sum: BTreeMap::new(), than: n }
    }
    pub fn var(t: Term) -> Line {
        Line { sum: BTreeMap::from([(t, 1)]), than: 0 }
    }
    /// `self + k * o`; `None` where the numbers get too large to be worth it.
    pub fn plus(&self, o: &Line, k: i128) -> Option<Line> {
        let mut out = self.clone();
        out.than = out.than.checked_add(o.than.checked_mul(k)?)?;
        for (t, n) in &o.sum {
            let at = out.sum.entry(*t).or_insert(0);
            *at = at.checked_add(n.checked_mul(k)?)?;
            if *at == 0 {
                out.sum.remove(t);
            }
        }
        Some(out)
    }
    /// `self - o + n`.
    pub fn minus(&self, o: &Line, n: i128) -> Option<Line> {
        self.plus(o, -1).and_then(|l| l.plus(&Line::num(1), n))
    }
    /// The same over whole numbers, divided by what divides all of the sum.
    fn tight(mut self) -> Line {
        let g = self.sum.values().fold(0, |a, b| common(a, *b));
        if g > 1 {
            self.sum.values_mut().for_each(|n| *n /= g);
            self.than = -(-self.than).div_euclid(g);
        }
        self
    }
}

/// The greatest number that divides both.
fn common(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
