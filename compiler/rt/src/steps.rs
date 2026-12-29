//! What a composed program offers to the loop that runs it: its enabled steps, in one fixed order, begun again from where the
//! last search stopped.
//!
//! Every alternative has a key: which joint action, which candidate and which instance for each participant, which value of a
//! `sum`. Keys are ordered. A round goes through them once, in order, and takes at each call the next that is enabled. Who is
//! born after a round began waits for the next one, so a round has an end whatever the program makes meanwhile, and what stays
//! enabled is taken at the latest in the round after the one in which it became so.
//!
//! One thing bounds this promise. The values of a `sum` over a collection have no name but their position in it: the
//! promise is for a value whose position does not grow for ever.
use crate::process::Process;
use crate::Ran;

pub trait Steps: Process {
    /// Take the next enabled step of this round: one that hears `input`, or, with none, one that needs no input. Its label and
    /// its origins are put in place of what `label` and `at` had. `false`: this round has no more, and nothing was changed.
    fn next(&mut self, cursor: &mut Cursor, input: Option<&Self::Action>, label: &mut Vec<Self::Action>, at: &mut Vec<usize>) -> Ran<bool>;
    /// Grows with every change that could let this input be heard: as long as it is the same, an input refused is refused still.
    fn stamp(&self, input: &Self::Action) -> u64;
    /// Whether some input, of some value, could be heard now. `false` is sure; `true` is not.
    fn listens(&self) -> bool;
}

/// Take one enabled step, whoever's turn it is. `false`: none is enabled.
pub fn take<P: Steps>(program: &mut P, cursor: &mut Cursor, input: Option<&P::Action>, label: &mut Vec<P::Action>, at: &mut Vec<usize>) -> Ran<bool> {
    if program.next(cursor, input, label, at)? {
        return Ok(true);
    }
    // A search that takes nothing leaves `last` as it was; the round after begins without it.
    std::mem::swap(&mut cursor.last, &mut cursor.kept);
    loop {
        // What was held back is not absent: the round after goes further.
        cursor.renew();
        if program.next(cursor, input, label, at)? {
            return Ok(true);
        }
        if !cursor.held {
            // Nobody had a turn, so nobody loses one.
            std::mem::swap(&mut cursor.last, &mut cursor.kept);
            return Ok(false);
        }
    }
}

/// How far a round has come.
#[derive(Clone, Debug)]
pub struct Cursor {
    /// The key of the step taken last, and that of the alternative looked at now.
    last: Vec<u64>,
    now: Vec<u64>,
    /// `last`, as it was before a search that may find nothing.
    kept: Vec<u64>,
    /// Whether all of `now` is the beginning of `last`.
    on: bool,
    /// Who takes part in this round: nobody born later, and of a `sum` so many values.
    born: u64,
    values: u64,
    held: bool,
    /// Of each kind of joint action: when it was searched whole and had nothing.
    dry: Vec<u64>,
    /// Whether something was held back before the kind that is searched now; and whether that is searched whole.
    before: bool,
    whole: bool,
}

impl Default for Cursor {
    fn default() -> Cursor {
        Cursor { last: vec![], now: vec![], kept: vec![], on: false, born: 0, values: 8, held: false, dry: vec![], before: false, whole: false }
    }
}

impl Cursor {
    /// Begin a round: from the first key, with all who are there at the next search.
    pub fn renew(&mut self) {
        if self.held {
            self.values = self.values.saturating_mul(2);
        }
        self.last.clear();
        self.born = 0;
        self.held = false;
    }

    /// Whether nothing was held back for the round after: neither one who was born later, nor a value of a `sum` too far on.
    pub fn is_whole(&self) -> bool {
        !self.held
    }

    // For the text that the compiler prints.

    /// Before a search. `births`: how many were born so far, those of the beginning among them; never 0.
    #[doc(hidden)]
    #[inline]
    pub fn begin(&mut self, births: u64) {
        self.now.clear();
        self.on = !self.last.is_empty();
        if self.born == 0 {
            self.born = births;
        }
    }
    /// The first key that is worth a look at this level.
    #[doc(hidden)]
    #[inline]
    pub fn from(&self) -> u64 {
        if self.on { self.last.get(self.now.len()).copied().unwrap_or(0) } else { 0 }
    }
    /// Whether to look under this key; then `leave` comes after.
    #[doc(hidden)]
    #[inline]
    pub fn enter(&mut self, key: u64) -> bool {
        if self.on {
            match self.last.get(self.now.len()) {
                Some(last) if key < *last => return false,
                last => self.on = last == Some(&key),
            }
        }
        self.now.push(key);
        true
    }
    #[doc(hidden)]
    #[inline]
    pub fn leave(&mut self) {
        self.now.pop();
    }
    #[doc(hidden)]
    #[inline]
    pub fn open(&mut self, key: u64, stamp: u64) -> bool {
        if self.dry.get(key as usize) == Some(&(stamp + 1)) || !self.enter(key) {
            return false;
        }
        self.whole = !self.on;
        self.before = std::mem::replace(&mut self.held, false);
        true
    }
    /// The kind was gone through, and nothing was taken.
    #[doc(hidden)]
    #[inline]
    pub fn close(&mut self, key: u64, stamp: u64) {
        self.leave();
        if self.whole && !self.held {
            let k = key as usize;
            if self.dry.len() <= k {
                self.dry.resize(k + 1, 0);
            }
            self.dry[k] = stamp + 1;
        }
        self.held |= self.before;
    }
    /// The same, for who was born with this number, and for a value of a `sum`.
    #[doc(hidden)]
    #[inline]
    pub fn is_here(&mut self, birth: u64) -> bool {
        self.held |= birth > self.born;
        birth <= self.born
    }
    #[doc(hidden)]
    #[inline]
    pub fn enter_value(&mut self, key: u64) -> bool {
        if key >= self.values {
            self.held = true;
            return false;
        }
        self.enter(key)
    }
    /// A whole alternative stands at `now`: whether it comes after the last, and then it is the last.
    #[doc(hidden)]
    #[inline]
    pub fn take(&mut self) -> bool {
        if std::mem::replace(&mut self.on, false) {
            return false;
        }
        self.last.clone_from(&self.now);
        // The kind is not gone through to its end, and what was held back before it is held back still.
        self.held |= std::mem::replace(&mut self.before, false);
        true
    }
}
