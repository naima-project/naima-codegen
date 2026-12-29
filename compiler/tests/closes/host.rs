//! The host of `wiring.txt`: it keeps each request by its ticket, ends those whose answer comes, and lets go of the others at the close.
#[path = "wiring.rs"]
mod wiring;
use std::collections::BTreeMap;
use wiring::{Event, Outside, World};

#[derive(Default)]
struct Kept {
    next: u64,
    reads: BTreeMap<u64, rt::Open<wiring::reads>>,
}
impl Outside for Kept {
    fn reads(&mut self, ask: rt::Open<wiring::reads>) -> Option<rt::End<Event>> {
        self.reads.insert(self.next, ask);
        self.next += 1;
        None
    }
}

fn main() {
    let mut kept = Kept::default();
    let see = &mut |_: rt::Moment<World>| ();
    let closed = match rt::Running::<World>::begin(&mut kept, see) {
        Ok(mut running) => {
            // After a fault each call gives it again: there is only the close.
            let mut _went = running.tell(Event::opens(1), &mut kept, see).and_then(|()| running.tell(Event::opens(2), &mut kept, see));
            if let Some(ask) = kept.reads.remove(&0) {
                _went = running.ends(ask.answer(7), &mut kept, see);
            }
            running.close()
        }
        Err(fault) => rt::Closed::never_begun(fault),
    };
    std::mem::take(&mut kept.reads).into_values().for_each(|ask| ask.let_go(&closed));
}
