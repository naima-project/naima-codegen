//! Cooperative execution for generated process compositions. No threads,
//! clocks, I/O, implicit retries or application-specific scheduling rules.
use crate::Ran;

pub type Selector<'a, A> = dyn FnMut(&[A], &[usize]) -> bool + 'a;

/// One pure search over a fixed snapshot. Accepting a label selects its
/// simultaneous update. External effects may begin only after Ok(true).
pub trait Process {
    type Action: Clone;
    const OPEN: bool;
    fn terminated(&self) -> bool;
    fn choose(&mut self, input: Option<&Self::Action>, accept: &mut Selector<'_, Self::Action>) -> Ran<bool>;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Progress {
    /// An autonomous step, including a possible tau.
    Internal,
    /// The caller can now remove the offered input.
    Received,
    /// No match with the current input. A different input may enable a step.
    Waiting,
    /// No step in a closed program.
    Blocked,
    Terminated,
}

/// An optional policy. Alternates sources on contention, rotating through
/// alternatives of each source. A stable finite list gets round-robin service.
/// Changing lists require a stronger identity contract for fairness.
#[derive(Default)]
pub struct Rotation {
    prefer_input: bool,
    autonomous: usize,
    external: usize,
}

impl Rotation {
    /// At most one committed transition per call. The observer sees the
    /// committed multi-action once, including an empty slice for tau.
    /// Input remains owned by the caller on refusal or fault.
    pub fn advance<P: Process>(
        &mut self,
        process: &mut P,
        input: Option<&P::Action>,
        observe: impl FnOnce(&[P::Action]),
    ) -> Ran<Progress> {
        if process.terminated() {
            return Ok(Progress::Terminated);
        }
        let mut label = Vec::new();
        for external in [self.prefer_input, !self.prefer_input] {
            if external && (!P::OPEN || input.is_none()) {
                continue;
            }
            let offered = if external { input } else { None };
            let cursor = if external {
                &mut self.external
            } else {
                &mut self.autonomous
            };
            let mut seen = 0;
            let target = *cursor;
            let selected = process.choose(offered, &mut |actions, _| {
                seen += 1;
                if seen - 1 != target {
                    return false;
                }
                label.extend_from_slice(actions);
                true
            })?;
            let next = if selected {
                seen
            } else if seen == 0 {
                continue;
            } else {
                // Wrap without assuming that either past eligibility or the
                // previous number of alternatives is still current.
                if !process.choose(offered, &mut |actions, _| {
                    label.extend_from_slice(actions);
                    true
                })? {
                    continue;
                }
                1
            };
            *cursor = next;
            self.prefer_input = !external;
            observe(&label);
            return Ok(if external {
                Progress::Received
            } else {
                Progress::Internal
            });
        }
        Ok(if P::OPEN { Progress::Waiting } else { Progress::Blocked })
    }
}
