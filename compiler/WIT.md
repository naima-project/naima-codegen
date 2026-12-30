# The program as a WIT package

`compiler rust --program --wit namespace:name ...` writes `program.wit`. It is made from the
same data as `manifest.json`, which gives for each thing its name in the package (`wit`).

## What the standards settle

The [Component Model](https://component-model.bytecodealliance.org/) says how a WebAssembly
component tells its types and functions ([WIT](https://github.com/WebAssembly/component-model/blob/main/design/mvp/WIT.md))
and how values cross its border, so hosts and bindings in many languages can be generated.
[WASI](https://wasi.dev/releases) is a set of such interfaces for what a host offers: 0.2 is
stable since 2024, 0.3 adds `async`, `stream` and `future`. The package imports no WASI
interface and uses nothing of 0.3: a turn is a pure step, and clocks, files and streams
belong to whoever drives it.

`interface functions` is what the model declares and does not define. `interface events`
has the inputs, the outputs, what a turn returns, and a `resource machine`. `world program`
imports the first and exports the second.

## Rules

* Identifiers: the name in lower case, every run of other characters one `-`, `n` before a
  word that begins with a digit. In one space of names, those that only had `_` to change
  come first, then the others in the order declared; a taken one gets `-n2`, `-n3`, ...
  A keyword is written with `%`.
* A sort with constructors is an `enum`, a `record` (one constructor) or a `variant`.
  `list` and sets are `list` (a set in ascending order, each value once).
* `Nat`, `Pos`: `u64`. `Int` is `record integer` and a 128-bit `Nat` is `record wide`,
  in halves of 64 bits, so that no value is cut.
* A given sort is `list<u8>`: an encoding chosen by who provides it, one value in one
  form. It is not a `resource`, since values are compared and ordered.
* A sort made of itself, and any map, is a `string` with the text form of `rt::Val` (WIT
  has no recursive types, and its `map` has other keys and no value for the rest). A map
  that is a rule has no such form: the adapter must fail, not send one.
* An action that asks has no form yet and is refused.

## The component

With `--component` also `component.rs` is made: the Rust that implements `events` with
`program.rs` and `rt::host::Host`. It is a module beside `program` and `given` in a `cdylib`
that depends on `rt` and `wit-bindgen`; the package is written in it. Built for
`wasm32-unknown-unknown` it is a module that `wit-component` (or `wasm-tools component new`)
makes a component of, with no import but `functions`.

* `offer` puts the input behind those that wait and takes one turn; `advance` takes one turn.
  An input stays until it is heard: there is no withdrawing it.
* A fault of the program is `status: fault` with its place in the model, and the program is as
  before. As in `Host`, an input whose step faults still waits, so the same fault comes again.
* A value that the program has no form for (0 as a `Pos`, a negative zero, a set with a value
  twice, bytes or text that are not the one form of a value) is a fault at its action, `what`
  beginning `input:`; nothing is offered. A set may come in any order. In a text the form is
  that of `rt::text`, a `Pos` is not 0, and a map has one value for all the keys without a row,
  no row that says that value, and no fault.
* A map with finitely many keys (`Bool -> Nat`) is refused at compile time where it would come
  from the host, in an input or in the answer of a function: that it has them all is not checked.
* Nothing is 128 bits wide in a whole program; `integer` has its size in two halves.
* An output that has no form (a map that is a rule) is a fault, and the machine takes no
  further step: that step is taken and cannot be told whole.

## What stays by hand

* The crate: its `Cargo.toml` and the three `mod` lines.
* In `given`, the types of the given sorts, and `impl component::Encoded` for each that
  crosses the border: their bytes. Without it the crate does not compile.
* In `given`, the functions: `pub use super::component::functions::*;` takes them from the
  host, or `given` writes its own. They take no error: where an answer is no value of its sort
  the component traps and can be asked nothing more; an import that can fail must be decided by
  the host.
* The host.

Actions that ask are refused. `examples/component` has all of it, with a host on wasmtime.

The direct Rust module stays the main output: it needs no tool besides `rustc`, lets the
selector look at each alternative before it commits, and passes values without copies. A
plain `wasm32-unknown-unknown` build stays for hosts without the Component Model.

## Check

`scripts/accept_component.py` builds `examples/component`, runs one script in the host and
in the native program and compares, does the same with `examples/component/values` (an `Int` past 64 bits, a sort made of itself, a
map, sets, the end, what a host cannot send, a trap), breaks the adapter to see that it notices,
and compiles
it for a model with awkward names. It needs the target `wasm32-unknown-unknown` and the crates
that the `Cargo.lock` files name; the first run fetches them.

`scripts/accept_manifest.py` has `wasm-tools` read each package, when it is found on the
path or here:

    cargo install --root ../target/tools --locked wasm-tools
    ../target/tools/bin/wasm-tools component wit OUT/program.wit
