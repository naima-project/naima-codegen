//! The host of `values.mcrl2`, with the values of the host and no bindings: what goes over is what is built here. It has the
//! one function, which answers 0, no `Pos`, to 13.
use wasmtime::component::{Component, Linker, Val};
use wasmtime::{Engine, Store};

/// `-0` is the negative zero that no program has.
fn integer(text: &str) -> Val {
    let size: u128 = text.trim_start_matches('-').parse().unwrap();
    let field = |name: &str, value| (name.to_string(), value);
    Val::Record(vec![field("negative", Val::Bool(text.starts_with('-'))), field("high", Val::U64((size >> 64) as u64)), field("low", Val::U64(size as u64))])
}

fn input(word: &str, rest: &str) -> Val {
    let case = |value: Option<Val>| Val::Variant(word.into(), value.map(Box::new));
    case(match word {
        "num" => Some(integer(rest)),
        "tree" | "tab" => Some(Val::String(rest.into())),
        "bag" => Some(Val::List(rest.split(',').filter(|n| *n != "-").map(integer).collect())),
        "ask" => Some(Val::U64(rest.parse().unwrap())),
        "quit" => None,
        other => panic!("no input: {other}"),
    })
}

fn field<'a>(record: &'a Val, name: &str) -> &'a Val {
    let Val::Record(fields) = record else { panic!("no record: {record:?}") };
    &fields.iter().find(|f| f.0 == name).expect("the field").1
}

fn show(v: &Val) -> String {
    let all = |v: &[Val]| v.iter().map(show).collect::<Vec<_>>().join(", ");
    match v {
        Val::U64(n) => n.to_string(),
        Val::String(s) => s.clone(),
        Val::List(l) => format!("[{}]", all(l)),
        Val::Record(_) => {
            let (Val::Bool(negative), Val::U64(high), Val::U64(low)) = (field(v, "negative"), field(v, "high"), field(v, "low")) else { panic!("no integer: {v:?}") };
            format!("{}{}", if *negative { "-" } else { "" }, u128::from(*high) << 64 | u128::from(*low))
        }
        Val::Variant(name, None) => name.clone(),
        Val::Variant(name, Some(value)) => match &**value {
            Val::Tuple(t) => format!("{name}({})", all(t)),
            one => format!("{name}({})", show(one)),
        },
        other => panic!("not of this package: {other:?}"),
    }
}

fn turned(turn: &Val) -> String {
    let Val::Enum(status) = field(turn, "status") else { panic!("no status") };
    if status == "fault" {
        let Val::Option(Some(f)) = field(turn, "fault") else { panic!("a fault says what it is") };
        let (Val::String(file), Val::U32(line), Val::U32(column), Val::String(what)) = (field(f, "file"), field(f, "line"), field(f, "column"), field(f, "what")) else { panic!("no fault: {f:?}") };
        return format!("fault {file}:{line}:{column} {what}");
    }
    let Val::List(outputs) = field(turn, "outputs") else { panic!("no outputs") };
    format!("{status} [{}]", outputs.iter().map(show).collect::<Vec<_>>().join(", "))
}

fn main() -> wasmtime::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let [_, module, script] = &args[..] else { panic!("values MODULE SCRIPT") };
    let bytes = std::fs::read(module)?;
    let encoded = wit_component::ComponentEncoder::default().validate(true).module(&bytes).and_then(|e| e.encode()).map_err(|e| wasmtime::Error::msg(format!("{e:?}")))?;
    let engine = Engine::default();
    let component = Component::new(&engine, encoded)?;
    let mut linker: Linker<()> = Linker::new(&engine);
    linker.instance("test:values/functions")?.func_new("draw", |_, _, args, results| {
        let Val::U64(k) = args[0] else { panic!("no number") };
        results[0] = Val::U64(if k == 13 { 0 } else { k.saturating_add(1) });
        Ok(())
    })?;
    linker.define_unknown_imports_as_traps(&component)?;
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &component)?;
    let events = instance.get_export_index(&mut store, None, "test:values/events").expect("the events");
    let function = |store: &mut Store<()>, name: &str| {
        let at = instance.get_export_index(&mut *store, Some(&events), name).expect("a function of the machine");
        instance.get_func(&mut *store, at).expect("a function")
    };
    let (start, offer, advance) = (function(&mut store, "[static]machine.start"), function(&mut store, "[method]machine.offer"), function(&mut store, "[method]machine.advance"));
    let mut machine = None;
    for line in std::fs::read_to_string(script)?.lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let (word, rest) = line.split_once(' ').unwrap_or((line, ""));
        let mut answer = [Val::Bool(false)];
        let called = match word {
            "new" => {
                start.call(&mut store, &[], &mut answer)?;
                let Val::Result(Ok(Some(made))) = &answer[0] else { panic!("no machine: {answer:?}") };
                machine = Some((**made).clone());
                println!("{line} => new");
                continue;
            }
            "advance" => advance.call(&mut store, &[machine.clone().expect("new")], &mut answer),
            _ => offer.call(&mut store, &[machine.clone().expect("new"), input(word, rest)], &mut answer),
        };
        match called {
            Ok(()) => println!("{line} => {}", turned(&answer[0])),
            // Nothing can be asked of a component after a trap.
            Err(e) => {
                println!("{line} => trap: {}", format!("{e:?}").contains("wasm trap"));
                break;
            }
        }
    }
    Ok(())
}
