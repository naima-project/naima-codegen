//! A host: makes a component of the module, gives it the two functions, and runs the script.
use wasmtime::component::{Component, HasSelf, Linker, ResourceAny};
use wasmtime::{Engine, Store};

wasmtime::component::bindgen!({ path: "../generated/program.wit", world: "program" });

use example::tally::types::{Integer, ReadingReading};
use exports::example::tally::events::{Fault, Input, Output, Status, Turn};
// Under the names that the interfaces of the package give them.
use example::tally::types::{Colour, Reading};

struct Given;

impl example::tally::types::Host for Given {}

impl example::tally::functions::Host for Given {
    fn greet(&mut self, who: Vec<u8>) -> Vec<u8> {
        who.to_ascii_uppercase()
    }
    fn weigh(&mut self, all: Vec<u64>, who: Vec<u8>) -> u64 {
        all.first().map_or(0, |n| n / 2) + who.len() as u64
    }
}

fn fault(f: &Fault) -> String {
    format!("fault {}:{}:{} {}", f.file, f.line, f.column, f.what)
}

fn int(x: &Integer) -> String {
    let size = u128::from(x.high) << 64 | u128::from(x.low);
    format!("{}{size}", if x.negative { "-" } else { "" })
}

fn show(o: &Output) -> String {
    match o {
        Output::Total((who, t, change, tags, l)) => format!("total({}, {t}, {}, {tags:?}, {l:?})", String::from_utf8_lossy(who), int(change)),
        Output::Idle((colour, past)) => {
            let colour = match colour {
                Colour::Red => "red",
                Colour::Green => "green",
            };
            format!("idle({colour}, {past})")
        }
        Output::Bye(n) => format!("bye({n})"),
    }
}

fn turned(t: &Turn) -> String {
    let status = match t.status {
        Status::Step => "step",
        Status::Waiting => "waiting",
        Status::Deadlock => "deadlock",
        Status::Terminated => "terminated",
        Status::Fault => return fault(t.fault.as_ref().expect("a fault says what it is")),
    };
    assert!(t.fault.is_none());
    format!("{status} [{}]", t.outputs.iter().map(show).collect::<Vec<_>>().join(", "))
}

/// `change`: a signed number, or `-0` for the negative zero that no program has.
fn input(words: &[&str]) -> Input {
    match words {
        ["leave", n] => Input::Leave(n.parse().unwrap()),
        ["nothing"] => Input::Put(Reading::Nothing),
        ["put", who, value, change, tags] => {
            let size: u128 = change.trim_start_matches('-').parse().unwrap();
            let change = Integer { negative: change.starts_with('-'), high: (size >> 64) as u64, low: size as u64 };
            let tags = tags.split(',').filter(|t| *t != "-").map(|t| t.parse().unwrap()).collect();
            Input::Put(Reading::Reading(ReadingReading { who: who.as_bytes().to_vec(), value: value.parse().unwrap(), change, tags }))
        }
        other => panic!("no input: {other:?}"),
    }
}

fn main() -> wasmtime::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let [_, module, script] = &args[..] else { panic!("tally-host MODULE SCRIPT") };
    let bytes = std::fs::read(module)?;
    let encoded = wit_component::ComponentEncoder::default().validate(true).module(&bytes).and_then(|e| e.encode()).map_err(|e| wasmtime::Error::msg(format!("{e:?}")))?;
    let engine = Engine::default();
    let component = Component::new(&engine, encoded)?;
    let mut linker = Linker::new(&engine);
    Program::add_to_linker::<Given, HasSelf<Given>>(&mut linker, |g| g)?;
    let mut store = Store::new(&engine, Given);
    let program = Program::instantiate(&mut store, &component, &linker)?;
    let events = program.example_tally_events();
    let mut machine: Option<ResourceAny> = None;
    for line in std::fs::read_to_string(script)?.lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let words: Vec<&str> = line.split_whitespace().collect();
        let told = match words[..] {
            ["new"] => {
                if let Some(old) = machine.take() {
                    old.resource_drop(&mut store)?;
                }
                match events.machine().call_start(&mut store)? {
                    Ok(m) => machine = Some(m),
                    Err(f) => panic!("{}", fault(&f)),
                }
                "new".into()
            }
            ["advance"] => turned(&events.machine().call_advance(&mut store, machine.expect("new"))?),
            _ => turned(&events.machine().call_offer(&mut store, machine.expect("new"), &input(&words))?),
        };
        println!("{line} => {told}");
    }
    Ok(())
}
