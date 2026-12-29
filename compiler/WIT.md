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

## What stays by hand

The component itself. The package is an interface, not an implementation: somebody writes
the Rust crate that implements `events` with `program.rs`, chooses among enabled steps (for
example with `rt::process::Rotation`), turns faults and `AT` into `fault`, encodes the
given sorts, and passes `functions` on to `given`. The given functions take no error, so an
import that can fail must be decided there.

The direct Rust module stays the main output: it needs no tool besides `rustc`, lets the
selector look at each alternative before it commits, and passes values without copies. A
plain `wasm32-unknown-unknown` build stays for hosts without the Component Model.

## Check

`scripts/accept_manifest.py` has `wasm-tools` read each package, when it is found on the
path or here:

    cargo install --root ../target/tools --locked wasm-tools
    ../target/tools/bin/wasm-tools component wit OUT/program.wit
