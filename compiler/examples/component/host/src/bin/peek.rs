//! For any package of a program: starts the machine and takes the turns asked for, told as the values of the host. No
//! input is offered and no function is there: a call of one stops.
use wasmtime::component::types::ComponentItem;
use wasmtime::component::{Component, Linker, Val};
use wasmtime::{Engine, Store};

fn main() -> wasmtime::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let [_, module, turns] = &args[..] else { panic!("peek MODULE TURNS") };
    let bytes = std::fs::read(module)?;
    let encoded = wit_component::ComponentEncoder::default().validate(true).module(&bytes).and_then(|e| e.encode()).map_err(|e| wasmtime::Error::msg(format!("{e:?}")))?;
    let engine = Engine::default();
    let component = Component::new(&engine, encoded)?;
    let mut linker = Linker::new(&engine);
    linker.define_unknown_imports_as_traps(&component)?;
    let mut store = Store::new(&engine, ());
    let instance = linker.instantiate(&mut store, &component)?;
    let ty = component.component_type();
    let (name, _) = ty.exports(&engine).find(|(_, i)| matches!(i.ty, ComponentItem::ComponentInstance(_))).expect("the events");
    let events = instance.get_export_index(&mut store, None, name).expect("the events");
    let function = |store: &mut Store<()>, name: &str| {
        let at = instance.get_export_index(&mut *store, Some(&events), name).expect("a function of the machine");
        instance.get_func(&mut *store, at).expect("a function")
    };
    let start = function(&mut store, "[static]machine.start");
    let advance = function(&mut store, "[method]machine.advance");
    let mut made = [Val::Bool(false)];
    start.call(&mut store, &[], &mut made)?;
    let Val::Result(Ok(Some(machine))) = &made[0] else { panic!("no machine: {made:?}") };
    for _ in 0..turns.parse::<usize>().expect("a number") {
        let mut turn = [Val::Bool(false)];
        advance.call(&mut store, &[(**machine).clone()], &mut turn)?;
        println!("{:?}", turn[0]);
    }
    Ok(())
}
