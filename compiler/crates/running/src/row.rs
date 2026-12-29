//! 2. The rows: what is done when something is heard, target by target, each of which reads the tables when its turn comes.
use crate::outside::{self, Open};
use crate::queue::{Joined, Todo, Told};
use crate::world::each;
use crate::{Event, Moment, Who};
use core_lang::tree::*;
use meaning::value::*;
use text::source::Span;
use wiring::tree::{Does, On, Target};

impl Joined<'_> {
    /// All the rows about this whose patterns fit, in the order written.
    pub(crate) fn rows(&self, about: Event, todo: &mut Todo) -> Ran<()> {
        let (on, values) = match &about {
            Event::Plain(e, v) => (On::Event(*e), v.clone()),
            Event::Word((m, keys), a, v) => (On::Says(*m, *a), [&keys[..], v].concat()),
        };
        let mut heard = false;
        for r in self.wiring.rows.iter().filter(|r| r.on == on) {
            if let Some(env) = self.run.fits(&mut r.with.iter().zip(&values), &Env::default())? {
                heard = true;
                r.targets.iter().try_for_each(|t| self.target(t, &env, todo))?;
            }
        }
        if !heard {
            todo.seen.push(Moment::Passes(about));
        }
        Ok(())
    }

    fn target(&self, t: &Target, env: &Env, todo: &mut Todo) -> Ran<()> {
        each(&self.run, &t.mods, env, &mut |env| self.does(&t.does, env, todo))
    }

    fn does(&self, d: &Does, env: &Env, todo: &mut Todo) -> Ran<()> {
        let all = |v: &[E]| v.iter().map(|e| self.run.eval(e, env)).collect::<Ran<Vec<Value>>>();
        match d {
            // At once.
            Does::Out(o, v) => {
                let given = all(v)?;
                self.handed(&self.wiring.outputs[*o].sorts, &[], &given, &places(v))?;
                todo.seen.push(Moment::Out(*o, given));
            }
            Does::Ask(a, v) => {
                let (given, ask) = (all(v)?, &self.wiring.asks[*a]);
                self.handed(&ask.word.sorts, &ask.lent, &given, &places(v))?;
                self.asks((*a, given), todo)?;
            }
            Does::Put { table, keys, value, thin } => {
                let (keys, value) = (all(keys)?, self.run.eval(value, env)?);
                if *thin && matches!(&value, Value::Set(v) if v.is_empty()) {
                    self.world.forget(*table, &keys);
                } else {
                    self.world.put(*table, keys, value);
                }
            }
            Does::Drop(t, keys) => self.world.forget(*t, &all(keys)?),
            Does::New(m, keys, v) => self.begins((*m, all(keys)?), all(v)?, todo),
            Does::End(m, keys) => {
                let who = (*m, all(keys)?);
                self.world.goes(&who);
                todo.due.remove(&who);
            }
            // At the end of the queue.
            Does::Name(e, v, by) => todo.names(Event::Plain(*e, all(v)?), by.is_around()),
            Does::Tell(m, keys, a, v) => todo.names(Event::Word((*m, all(keys)?), *a, all(v)?), false),
            // When all is at rest.
            Does::Later(e, v, by) => {
                let given = all(v)?;
                let held = self.of_these(self.wiring.held_by(*e, *by), &given);
                let e = Event::Plain(*e, given);
                todo.seen.push(Moment::PutsOff(e.clone()));
                todo.put_off.push_back((Told { event: e, bound: by.is_around() }, held));
            }
        }
        Ok(())
    }

    /// The outside does it now; how it ends is heard when all rests.
    fn asks(&self, ask: Open, todo: &mut Todo) -> Ran<()> {
        todo.seen.push(Moment::Asks(ask.0, ask.1.clone()));
        let done = outside::does(self, &ask, self.done.borrow().len());
        self.done.borrow_mut().push(done.clone());
        match outside::end(self, &ask, done)? {
            Some(e) => todo.ended.push_back((ask, e)),
            None => self.open.borrow_mut().push(ask),
        }
        Ok(())
    }

    /// A new machine may have something to say: its turn comes like that of one that has heard something.
    fn begins(&self, who: Who, v: Vec<Value>, todo: &mut Todo) {
        let process = self.wiring.machines[who.0].role.process;
        self.world.becomes(&who, self.steps[who.0].opened(process, v));
        todo.due.insert(who);
    }
}

fn places(v: &[E]) -> Vec<Span> {
    v.iter().map(|e| e.span).collect()
}

impl Todo {
    pub(crate) fn names(&mut self, e: Event, bound: bool) {
        self.seen.push(Moment::Names(e.clone()));
        self.queue.push_back(Told { event: e, bound });
    }
}
