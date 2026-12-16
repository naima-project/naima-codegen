# Changelog

## Unreleased

### Silent steps

An output declared `silent = true` (docs/spec.md §3.6.3) is a step of the machine's own: the Rust code takes it and does not
give it back, so that a machine goes through a work list inside one answer.

### Sets and lists grown where they are

A function found by hash whose value at a key is a set or a list grown by its own value there is changed in place
(docs/spec.md §3.10.9), an update may read the old value it replaces, and the key may be a record with a foreign field.

### A function written in place after what reads it

Two functions found by hash, changed in one step, one reading the other's old value: the one read is now changed last.
Before, the order of the parameters decided, and the reader could see the new value. Fields of a list's head are read where
they are, and `HashFun` says how many entries it has.

### Keyed lists: ordered maps

A list parameter kept sorted by a field of its elements, with no key twice (`repr = "keyed"`, `key = "<field>"`,
docs/spec.md §3.10.8), is an ordered map in the Rust backend: the element after a key, before it or at it, whether there is
one, and cutting a stretch off cost a look-up instead of a walk of the list. The model writes the list operations out;
the generator recognises them, refuses any other write (G6), and the Python and TypeScript backends evaluate them.
`tests/fixtures/ledger` shows it. A walk over the list, or over the part after or before a key, reads the elements where
they are. A function over a foreign sort can be found by hash (`repr = "hash"`, §3.10.9).

### Methods

`[[method]]` (docs/spec.md §3.6.11) writes a method of `State` per declared input in the Rust backend, answering with the
arguments of a declared output: the first part of the public face.

### Observables

`[[observable]]` (docs/spec.md §3.6.7) now gives a getter in the Rust backend: a question on the machine's state, typed by
mCRL2 like an init expression, with an optional argument of any sort, and the new key `type` for the sort of its value.
Process parameters declared together (`p, q: Nat`) are now all seen by the init and observable maps; only the last was.

### Walks read their list in place

A walk over a list reads each element where it is instead of copying it, and the rest of the list it returns is built once,
not copied a second time. A machine holding a list of program values (a window's rows, say) no longer copies every row
at each step it looks at them.

### Foreign sorts

A sort the model only compares, stores and passes on can be written in Rust as a type of the program (`[foreign]` in
`codegen.toml`, docs/spec.md §3.6.10), so that a machine holds names of 32 bytes or whole documents without translating them
to numbers. `tests/test_codegen_foreign.py` and its fixture show it. Models without `[foreign]` generate the same code.

### Every generated system linearises

Three defects kept the systems of §3.9.7 from linearising, so their checks never ran (found on a project's models, 11 Dec
2026): the probe system allowed `x|probe_refused` when the environment names the result of `c_x | e_x` otherwise than `x`
(as `x_`), and probe.mcf read `x`: both now use the environment's name; two id sorts with one first letter (Prv, Per) both
got `P0`: such sorts now default to their names as prefix; an environment variable named as an id sort's constructor or
projection clashed with the map it becomes: its applications are renamed in the system. An input the environment never synchronises
was probed as an undefined action: it is no longer probed. Nothing new is refused: generated code is unchanged, and
only `model/` files (probe.mcf, the probe systems, and the systems of models with clashing id names) differ, so every model
needs `generate` once. `tests/test_codegen_systems.py` shows each. Generated probe systems and probe.mcf change for such models; no generated code does.

### A selector map over columns written in place is accepted

A policy selector calling a map that returns no function (a walk over two columns, say) in a summand that writes those same
columns in place was refused with G10. Such a map is an ordinary value evaluated before any write (§3.4.8, §3.8.4); only
in-place calls, maps returning a function, read when the writes run. `tests/test_codegen_selector_reads.py` and its fixture
show it. The examples' manifest hashes change; no generated code does.

### Documentation and one-script reproduction

The README presents the tool on its own: what it does, how to install it with the pinned versions, a quick start, the files a
project has, the backends and the limits. `docs/` has a reference of every key of `codegen.toml` and `policy.toml`
(`tests/test_docs.py` checks it against the code), a page on the generic event loop and a page per example, and every
example has a README with a command and its expected output. `versions.env` pins Python, Rust, mCRL2, Deno, Svelte and
TypeScript in one place. `scripts/reproduce.sh` and `scripts/reproduce.ps1` go from a fresh clone to a report: they install
the toolchain, check every example byte-identical with `generate --check`, run the tests and the scheduler demo, and, with
the mCRL2 tools on `PATH`, the refinement checks and properties; what is skipped is named at the end.

### A generic event loop and handlers, for Rust

With `rust_loop = "<crate>"` in the `[project]` table, naima-codegen writes a second crate beside the unchanged stepper: a trait `Handlers`
with one method per output action, typed from the model's sorts, a `Context` with one typed method per input event, and an `App` over a
small generic event loop, the same text for every project (docs/spec.md §3.19). A project writes its handlers and a main, and changes its
actions and events by changing the model, regenerating and writing new handlers. The example `examples/scheduler` is the scheduler of the
CAV paper's model-checking example on that loop, with fake tasks. Projects without the key generate the same files as before; the
manifest's hashes of the generator's own sources changed, so a project's manifest is regenerated once.

### Portable: it runs through uv, with no Python on the machine

`naima-codegen` and `naima-codegen.cmd` run the tool with `uv run --project`, which downloads the Python that
`pyproject.toml` pins (3.13) on first use, with no administrator rights; with no uv on the machine uv's official installer is
run for the user. `NAIMA_PYTHON` still names a Python to run it with instead. `naima-codegen --version` prints the version and
the commit of the checkout. `generate --check` also works on Windows now: it named the files under `generated/` with backslashes and reported every file in a subfolder as missing. The generator's own files changed, so a project's manifest is regenerated once.

### `generate --check` is neutral to line endings

The manifest hashed the model's files and the generator's own sources as they lie on disk, so a checkout that converts line
endings (Windows, `core.autocrlf`) holds them with CRLF and `generate --check` reported the manifest as differing (the
hash of `naima-codegen` or of an input). It now hashes the text with LF, whatever the checkout holds; the generated files
were already written with LF and read back with universal newlines. Files with LF hash as before. The hash of
`naima_codegen/outputs.py` changed with this fix, so a project's manifest is regenerated once (`naima-codegen generate`).

### Trace inclusion ignores the observers' steps

`check-refinement` compared the refined system with the model by the strong `trace-ac` preorder, under which the
hidden observer steps still count: a model that breaks an invariant, so that an observer fires, also failed trace
inclusion and the refinement was blamed. It now uses `weak-trace-ac` (docs/spec.md §3.9.2). A fired observer is
reported only by the separate "observers fired" line.

### A dropped instance's columns free their storage

The generated Rust kept a function's entries at id keys in a vector grown to the largest id ever written, and a growing
list's per-id slots likewise, so a long run held about a kilobyte of columns per instance it ever made, live or not
(VoxLogicA-2's frame model on a flat loop). Both now keep their id entries in pages of 256 ids, each freed once all its
entries are back to the default (docs/spec.md §3.11.5): ids are still never reused, their storage is. Reading and
writing an id entry stays an index; values read are unchanged.

### A selected variable is bound once per expression

The refined Core used to copy a selector's term (`first(...)`, `if(some(a), first(a), ...)`) at every occurrence of
its variable in the summand's condition, action and assignments, and into the enabledness maps built from them: a
selector of several cases used often made the refined, probe and stepper code grow with the product of the two.
VoxLogicA-2's frame model wrote one four-case admission choice 971 times into its refined Core; compiling the rewriter
of a 415-state probe system took 229 s instead of 133 s. Each expression that reads a selected variable is now
bound once with `whr` (docs/spec.md §3.7.2), in mCRL2 and in the Rust, Python and TypeScript steppers (a `let`), and a
selector is still evaluated only after its `when` holds. The behaviour of the generated code is unchanged.

Regenerate a project (`naima-codegen generate`) to pick this up; `generate --check` refuses a generated directory written
by the earlier generator.

### TypeScript a strict project and Node import as it is

The generated TypeScript declared some classes with parameter properties (`constructor(readonly b: V)`), which are not
erasable syntax: Node, which runs TypeScript by type stripping, refused the module, and a project compiling with
`erasableSyntaxOnly` or `noUncheckedIndexedAccess` got errors in it. Both modules now use erasable syntax only and
type-check under the strictest options (docs/spec.md §3.18.1); the tests check them under those options and import the
plain module with Node. What the modules do is unchanged.

A project whose only backend is TypeScript (or Python) no longer fails to generate: the cost check of §3.13.1 reads Rust
step code emitted for it alone when Rust is not a chosen backend.

Regenerate a project (`naima-codegen generate`) to pick this up; `generate --check` refuses a generated directory written
by the earlier generator, since the files and the generator's hashes in `MANIFEST.json` both change.

### A Svelte machine's port is now its outputs

The interface through which a generated Svelte machine carries out its output actions was called its port. It is now
called its outputs, matching the model's input and output labels: the input methods are the inputs, the object passed to
the constructor is the outputs.

- `<module>.svelte.ts` exports `<Name>Outputs` instead of `<Name>Port`, and the constructor is
  `constructor(config: Config, outputs: <Name>Outputs)`. The methods are unchanged: one per output label, and
  `refused?(event)`.
- The generated comments say outputs where they said port (docs/spec.md §3.18.4).

Deprecated, for one release, then removed: every generated Svelte module still exports `<Name>Port`, marked
`@deprecated`, as an alias of `<Name>Outputs`, so code that names the old type keeps compiling.

Regenerate a project (`naima-codegen generate`) to pick this up; `generate --check` refuses a generated directory written
by the earlier generator, since the files and the generator's hashes in `MANIFEST.json` both change.
