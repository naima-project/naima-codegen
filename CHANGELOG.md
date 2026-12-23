# Changelog

## Unreleased

### The generated Rust stepper computes a term once per firing

The refined Core binds a selected variable once per expression, but a summand has many: its guard, its action's
arguments and each parameter it assigns, so the selector's term was computed for each of them, and so was any map the
summand calls with the same arguments in several places. VoxLogicA-2's frame model picks the kernel to launch by a
search over the placed ones, written some 30 times in that summand's function. The Rust of a summand now computes such
a term at most once per call, where it is first read. The traces are the same: the state is written only after the last
read. The head, an element or the length of a list read from a function no longer copies the list.

### The generated Rust stepper costs less per step

Measured on VoxLogicA-2's frame model (100,000 short jobs: a refresh of every index at every written id and an
allocation per overlay were much of its cost). Four changes, each keeping the traces: a record of the earlier stepper
replays through the new one entry for entry.

- An index is refreshed only at the ids where a parameter it reads was written (an index within another also on the
  outer's), in a reused buffer instead of a set per refresh.
- An overlay holds its first write in place, so a summand writing one entry of a function allocates nothing.
- An output reads its index's first member once per firing, when its guard requires that index not empty.
- A function's entry lent to a map that borrows it is read in place instead of copied.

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
