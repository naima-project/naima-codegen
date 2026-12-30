//! A whole program: processes under their operators, with those that begin while it runs. What each process can offer is worked
//! out here, and in which order the others are looked for; who is there, is known when the program runs.
mod emit;
mod join;
mod never;
pub use never::Never;
mod soup;
mod sure;
mod want;

use super::{headed, Found, Given, Module};
use core_lang::tree::*;
use emit::{Plan, Question, Root};
use join::{Joins, Request, ENDLESS};
use std::collections::BTreeSet;
use steps::Table;
use text::source::{Message, Source, Span};

type Check<T> = Result<T, Message>;

/// What the caller asks of a program.
pub struct Asks<'a> {
    /// The actions that the host says.
    pub inputs: &'a [&'a str],
    /// The actions whose last value answers a question; they are never a step.
    pub questions: &'a [&'a str],
    /// Of `OPTIMISATIONS`, those that are left out: only to be measured.
    pub without: &'a [&'a str],
    /// Whether a silent step is also offered together with others that have nothing to do with it, as in mCRL2. There are as many
    /// more steps as there are sets of silent ones, and each is one after the other as well: so not without being asked.
    pub joint: bool,
}

/// None changes what a program can do. `indexes`: a process is found by its values, and not one by one. `parts`: who knows a part
/// of a step is asked for that first. `sharing`: two ways to one question lead to one text. `orders`: of those
/// who could change places in a step, one order is enough.
pub const OPTIMISATIONS: &[&str] = &["indexes", "parts", "sharing", "orders"];

/// Produce a complete Rust module or diagnostics. Never emit a partial program.
pub fn program(mut core: Core, source: &Source, asks: &Asks<'_>) -> Result<(String, super::Facts), Vec<Message>> {
    core_lang::room::make_room(&mut core);
    let found = Found::new(source, vec![]);
    let written = core.clone();
    let made = printed(core, &found, asks).map_err(|m| vec![m])?;
    let errors = found.messages(Some(&written));
    if errors.is_empty() { Ok(made) } else { Err(errors) }
}

fn printed(mut core: Core, found: &std::rc::Rc<Found<'_>>, asks: &Asks<'_>) -> Check<(String, super::Facts)> {
    let init = core.init.clone().ok_or_else(|| Message::refused(Span::default(), "no initial process", "one init declaration"))?;
    let soup = soup::soup(&mut core, &init)?;
    let mut joins = Joins::new(&mut core, &soup);
    joins.joint = asks.joint;
    joins.without = asks.without.iter().map(|w| w.to_string()).collect();
    let (roots, questions) = roots(&mut joins, asks, init.span)?;
    let Joins { asked, stages, indexes, homes, .. } = joins;
    let plan = Plan::new(&soup, homes, asked, stages, indexes, roots, questions);
    if let Some(at) = plan.questions.iter().find_map(|q| plan.moves(q.asks)) {
        return Err(Message::refused(at, "a question that changes who answers it", "the same process with the same values after it"));
    }
    let named = ["State", "Action", "Move", "New", "Soup", "Cx", "Program", "Result", "Option", "Vec", "String", "usize", "str"];
    let reserved = named.into_iter().map(String::from).chain((0..soup.leaves.len()).flat_map(|i| [format!("Place{i}"), format!("Moves{i}")])).collect();
    // The printer of terms needs the sorts and the maps, and no table of steps.
    let data = Table { core: &core, places: vec![], steps: vec![], start: None, proc: Id::MAX, messages: vec![] };
    let mut m = Module::new(&data, Given::Module, found, reserved);
    for (i, name) in m.funs.iter_mut().enumerate() {
        if core.funs[i].cases.is_some() {
            *name = format!("map_{name}");
        }
    }
    let out = [m.types(), m.maps(), m.values(), plan.print(&m), m.locations(true)].concat();
    let mut facts = super::manifest::facts(&m);
    let unsaid = plan.unsaid();
    // Where steps may be missing, that nobody was found is no proof: only what is seen from the operators is told.
    facts.tell(plan.never().into_iter().filter(|n| unsaid.is_empty() || !n.removed.is_empty() || n.from.iter().any(|x| !x.1)).collect(), &m);
    facts.tell_unsaid(unsaid, &m);
    Ok((headed(out, Given::Module), facts))
}

/// The joint actions that the whole can show, each asked of the outermost scope.
fn roots(joins: &mut Joins<'_>, asks: &Asks<'_>, at: Span) -> Check<(Vec<Root>, Vec<Question>)> {
    let named = |joins: &Joins<'_>, names: &[&str]| -> Check<BTreeSet<Id>> {
        let mut all = BTreeSet::new();
        for n in names {
            let before = all.len();
            all.extend((0..joins.core.acts.len()).filter(|a| joins.core.acts[*a].name == *n));
            if all.len() == before {
                return Err(Message::refused(at, format!("no action `{n}`"), "a declared action"));
            }
        }
        Ok(all)
    };
    let (inputs, wanted) = (named(joins, asks.inputs)?, named(joins, asks.questions)?);
    let (scope, mut roots, mut questions) = (joins.soup.root, vec![], vec![]);
    let mut taken: BTreeSet<String> = ["initial", "terminated", "select", "receive", "step", "look", "plans", "install", "clone", "cmp", "eq", "next", "stamp", "listens", "choose"].map(String::from).into();
    for label in joins.labels(scope)? {
        let of = |acts: &BTreeSet<Id>| label.iter().enumerate().filter(|x| acts.contains(x.1)).map(|x| x.0).collect::<Vec<_>>();
        let (heard, asked) = (of(&inputs), of(&wanted));
        let values = |joins: &Joins<'_>, k: usize| joins.core.acts[label[k]].sorts.len();
        let known: BTreeSet<(usize, usize)> = match (&heard[..], &asked[..]) {
            (_, []) => heard.iter().flat_map(|k| (0..values(joins, *k)).map(move |a| (*k, a))).collect(),
            ([], [0]) if label.len() == 1 && values(joins, 0) > 0 => (0..values(joins, 0) - 1).map(|a| (0, a)).collect(),
            _ => return Err(Message::refused(joins.core.acts[label[asked[0]]].span, "a question that is more than an answer", "an action with a value, alone in its label")),
        };
        let k = joins.ask(Request { scope, label: label.clone(), hidden: BTreeSet::new(), known, later: BTreeSet::new(), same: label.iter().map(|a| label.iter().position(|b| a == b).expect("it is there")).collect(), home: false }).map_err(|mut m| {
            if m.what.starts_with(ENDLESS) && !label.is_empty() {
                let names: Vec<&str> = label.iter().map(|a| joins.core.acts[*a].name.as_str()).collect();
                m.what += &format!(", in `{}`", names.join("|"));
            }
            m
        })?;
        if joins.is_dead(k) {
            continue;
        }
        if heard.len() > 1 {
            return Err(Message::refused(joins.core.acts[label[heard[1]]].span, "multiple host inputs in one transition", "an `allow` that has them apart"));
        }
        match asked[..] {
            [] => roots.push(Root { label: label.clone(), asks: k, input: heard.first().copied() }),
            _ => {
                let name = super::name::unused(super::name::clean(&joins.core.acts[label[0]].name), &mut taken);
                questions.push(Question { act: label[0], name, asks: k });
            }
        }
    }
    for a in inputs {
        if !roots.iter().any(|r| r.input.is_some_and(|k| r.label[k] == a)) && !joins.core.acts.iter().enumerate().any(|(b, x)| b != a && x.name == joins.core.acts[a].name) {
            return Err(Message::refused(joins.core.acts[a].span, "input absent from the outer labels", "bind an action that survives every composition operator"));
        }
    }
    Ok((roots, questions))
}
