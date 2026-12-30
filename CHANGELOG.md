# Changelog

## Unreleased

### A program as a WebAssembly component

`compiler rust --program --wit ns:name --component` writes `component.rs`, which implements the exported `events` of the package
with `program.rs`. The consumer still writes the bytes of the given sorts and says where the given functions come from
(`compiler/WIT.md`). `compiler/examples/component` runs one in wasmtime, and `compiler/scripts/accept_component.py` compares it
with the native program. An action that asks is now refused with its file and line.

### `check-program`: a compiled program against mCRL2

`naima-codegen check-program MODEL` compiles a whole mCRL2 program with the compiler of `compiler/` and compares its steps with
those that mCRL2 gives, by strong bisimilarity. It exits 0 only for `same`, 1 only for `different`, a difference that was found, and 2
for whatever cannot be told: a refusal, a bound, a tool that failed or took too long, and `disputed`, where mCRL2 asked in another way
gives the steps of the program and asked as usual does not. The first version (2d20580) took a model that is the same only up to
silent steps, or only for another way of asking, for the same, expanded includes by itself where the compiler refuses them, and
called a failure of a tool a difference: what it said is to be asked again. `--weak` asks the weaker question, and answers `weakly
same`. `tests/test_codegen_program.py` shows each. The generated code of a project does not change; the manifest's hash of the
generator's command line does, so a project runs `generate` once.

The compiler puts its files in place all or none: where one cannot be put there, those before it are put back. `compiler rust
--program --text` gives the text that is compiled, with its includes. `scripts/stable.py` checks the very binary and runtime that it
delivers, also when they were delivered before.

A value is compared with a term that is written with a constructor by the constructor first: `w == moved(place(w))` is false of a
`w` of another shape, as in mCRL2, and stopped the program with `Field`. An offer whose condition holds of all values but a few
(`sum k: Nat . (f(k) == 0) -> say(k)`, with `f` 0 of what is not a key) is asked after the partner who tells the value, and stopped
the program with `Endless`, also when there was nobody to meet. Where no partner tells
it, and whoever hears it only listens, the few values at which the function was changed are gone through. A round of the common loop that finds more values than it takes at once
goes on with them in the next also when another kind of step came after them; it could leave them out for good. An interrupted
comparison with mCRL2 ends the tools that it started.

`compiler rust --program --joint` makes a program that offers silent steps together with each other and with the visible ones, as mCRL2
does, and `check-program --joint` holds it to be strongly bisimilar to its model; without it the two are offered one after the other,
as before. A step in which each process leads to the next, in a family without a bound, comes to an end in the compiler too.

`compiler rust --program` warns of each communication that is written in a `comm` and that no step ever has: where it is, who says its
actions, and which `allow`, `block`, `hide` or `rename` is in the way. The program is made all the same, and is the same. The
manifest has them in `warnings`, a field that is there only when there are any.

A step that hides the same action three times or more, said by processes that stand under operators of their own, was missing from the
program: `hide({f}, comm(.., rename({b -> f}, comm({b|c -> b}, P || Q)) || R))`, with `c|f` said by `P` and `b|b` by `Q`. And hidden
communications around a process that says two of the same action could keep the compiler looking without end.
Where such steps can hide more than four of an action that has values and somebody outside to meet, or nothing says how many processes
there are, the compiler does not look for all, and says so: the warning `hidden-steps-may-be-missing`, also in the manifest.

In a compiled program a number that is only on the way to where it is kept has 128 bits: `(a + b) div 2` is that of the model for all `a`
and `b` of 64 bits, and stopped the program with `Range`. What does not fit where it is kept is that fault as before. `compiler/PROGRAM.md`
says so under "Numbers", and no more that a program can have wide numbers.

### A compiler of whole mCRL2 programs, beside the generator

`compiler/` is a tool of its own, in Rust, with no dependency on the generator, which is unchanged: no file outside `compiler/`
but this one and the README differs, and no project has to be generated again. `compiler rust --program ENTRY.mcrl2 OUT` compiles a
model with its parallel composition, `allow`, `comm`, `hide`, `rename`, `block`, and processes created while it runs, to one Rust
module that runs with the small crate `compiler/rt`, natively and in WebAssembly, and a manifest of its interface.
`compiler/PROGRAM.md` says what a program can be, what is promised and what it costs, and names the check of each. Checked on macOS and
Linux; on Windows it is type checked and has not been run.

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

### The test suite passes on Windows

The tests read and write every text file, and read every tool's output, as UTF-8, so the suite no longer depends on the code page of the machine that runs it.

### Models without outputs or observers, labels that are mCRL2 words, UTF-8 on Windows

`observers.mcrl2` is optional, as the specification says: `generate` accepts a model with a policy and no such file.
The TypeScript of a model with no output type-checks under the strictest options and under svelte-check: the output list has a
type, and `Action` is `{ readonly type: never }`. A label whose name without `c_` is a word of mCRL2 (an input `c_hide`) is
refused by `generate` with G6, since the systems would write it as an action name that `mcrl22lps` rejects. The tool writes
standard output and standard error as UTF-8 and reads every file and every tool's output as UTF-8, so on Windows with another
code page the check lines (with the section sign) are read back intact.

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
