# Whole programs: mCRL2 processes as one Rust module

From the compiler directory, with this revision of the companion rt crate:

```sh
cargo run --offline --bin compiler -- rust --program model.mcrl2 generated
python3 scripts/accept_program.py
```

The first command writes generated/program.rs. Import it as a Rust module and
depend on rt by path. The second builds the compiler and runtime, generates
independent fixtures, compiles the emitted modules together and runs them.
It also checks refusal and reproducibility across source directories.

## Numbers

mCRL2's `Nat` and `Pos` have no greatest value. A program keeps them in 64 bits: in a field, an argument of a map or of a process,
the result of a map, a value of an action. What is only on the way to such a place is worked out in 128 bits wherever 64 might
not do, a name of `whr` too: `(a + b) div 2`, `(a * b) mod m`, `a + b < c + d` and `Int2Nat((a + b) - c)` are those of the model
for all `a`, `b`, `c`, `d` that a program can have. There is nothing to declare.

A number that does not fit where it is kept is the fault `Range`, with its line; never another number. Two more are that fault though
the model has an answer: what is past 128 bits on the way (`a * b * c`), and what is past 64 bits and said to be equal to a
variable by itself (`x == a + b`), for that is also how a `sum` finds its values.

So a total that is kept has to fit. Where values from outside are added up, the model says what it does with one that would not:
`(t + v <= most) -> ..` is asked without a fault.

No alias makes a sort of a program wider: `sort Wide = Nat` is `Nat`, as in mCRL2. Only the roles of Naima have a `Wide`.

## Manifest

Beside `program.rs`, every successful run writes `manifest.json`, the form of which is
[manifest.schema.json](manifest.schema.json). With `--wit namespace:name[@1.0.0]` it also
writes `program.wit`, and with `--component` also `component.rs`, which implements that package
with `program.rs` ([WIT.md](WIT.md)). All are written whole and then moved into
place, the manifest last. A `program.wit` left by an earlier run belongs to the manifest
only when its `wit` is not null. The same sources and flags give the same bytes: paths are
from the source root, and there is no time and no host.

It is made from the typed model and the flags, never from the printed text:

* `sorts`: constructors, fields, the Rust type, and whether it is `given`, then with the
  traits that the `given` type must have. Names that stand for another sort are expanded
  and not listed. A list is `Vec`, a set `rt::Set`, a map `rt::Map`, `Nat` and `Pos` are
  `u64`, always, and `Int` is `rt::Int`: see [Numbers](#numbers).
* `actions`: the Rust variant of `Action`, the sorts of its values, and `direction`:
  `input` when named by `--input`; `ask` when named by `--ask` (the last value is the answer); else `output` when the name can be in an outer label; else `inner`.
* `functions`: those without equations, which `given` has. Each parameter says how it is
  passed: by `value`, as `ref` `&T`, or as `slice` `&[E]` for a list. The result is owned.
* `sources` with the sha256 of their bytes; each declared thing has file, line, column.
  Constructors and fields have none of their own.

"Can be in an outer label" is an upper bound, by name, over the initial process: `block`
and `hide` take names away, `rename` replaces them, `comm` adds the result of a group all
of whose names are there and keeps those, `allow` keeps the names that are in one of its
bags. Data, conditions and numbers of occurrences are not looked at, so an `output` may
never happen; an `inner` action is never seen.

* `warnings`, only where there are any: each communication that is written in a `comm` around processes that can begin, and that
  no step of the program ever has. Its place; its actions, and whether a process there says each; what it makes; and operators
  that are in its way, with what they do not let through. The same is told on the error output, at each compile, and the exit
  status is 0: mCRL2 gives the model the same meaning, without the communication. Told are only those that no choice of values
  can bring about: whether data can ever agree is not asked. That a listed operator is in the way is sure; that nothing else is, is not.

Check with `python3 scripts/accept_manifest.py`, and `accept_never.py`, which counts the steps of random compositions out by the
definition of the operators, and finds the same communications missing.

Another kind of warning, `hidden-steps-may-be-missing`, tells a limit of the compiler, and then the program may have fewer steps than the
model. One step can hide the same action several times, said by processes under operators of their own (a `comm` inside, and a `hide`
further out). Every such step is in the program, for any number of processes that lead one to the next, where the hidden action has no
values or nobody whom it had to meet could stand alone in the same step; and otherwise for up to four hidden words at once. Where there can be more, or nothing says how many processes there are, it is told: the operator, and the
action. That a step is missing is not said, only that one may be. An `allow` right around those processes, with the joint actions that are
meant, says how many there can be, and then none is missing.

## Compiling again

The manifest ends with `build`, a hash of the compiler's own sources (`build.rs`;
line ends are not looked at), `from`, one hash of `build`, the flags and each
file read, `outputs`, the hash of each file written, and `seal`, the hash of all
the manifest before it.

* When the seal holds, `from` is that of this compile and the outputs have the
  hashes written, nothing is written and each is told as `same`. The model is
  read and hashed, not parsed. Else it is compiled again, and a file that comes
  out byte-identical is still not touched, so cargo does not rebuild for it.
* Files are written beside their places and moved there, the manifest last, by
  one compiler at a time in a folder. Where one cannot be moved, those before it
  are put back: after an error the outputs are those of before, or it is said
  where the earlier text is. Only a compiler that is killed between two moves
  leaves outputs of different compiles; then the hashes differ and the next
  compile writes them. Who takes a folder without compiling, or reads it while
  another compiles, must check `outputs` and `seal`.
* The bytes do not depend on the folder, the environment or the build profile.
  The compiler of Rust that built this one is not part of `build`.

Check with `python3 scripts/accept_again.py`.

## Source and boundary

Use the existing typed model language with one init. A standalone line
`%include sub/name.mcrl2` names a file relative to its importer. Dependencies
expand at the first include site, retaining original line numbers. Canonical files are read once. The
root defaults to the entry directory. Set `--source-root DIR` to admit sibling
directories. Cycles and paths escaping the root are errors. Diagnostics retain
source coordinates. A failed command leaves all of the previous output in
place. Check its exit status. `compiler rust --program --text model.mcrl2` gives
the text that is compiled, with each include in its place, for other tools.

For example, save this as model.mcrl2 and add `--input birth` after `--program`.

```mcrl2
act birth, ack: Nat;
proc F = sum n:Nat . birth(n) . (Child(n) || F);
     Child(n:Nat) = ack(n) . delta;
init allow({birth,ack}, F);
```

```rust
use generated::{Action, State};
let mut state = State::initial()?;
assert!(state.receive(&Action::birth(8), |_, _| true)?);
assert!(state.select(|label, _| matches!(label, [Action::ack(8)]))?);
```

Each `--input` names an action of the outer labels that the host says; at most one can be in a label. Each `--ask` names an
action whose last value answers a question: it is never a step, and `State` has a function of its name instead,
`fn NAME(&self, &V, ..) -> rt::Ran<Option<Last>>`; `None` when nobody answers, a fault when two answers differ. Who answers
must go on as it was, or as the process that it had become with no action and with nothing else to choose. All other steps are autonomous. Functions and sorts that the model declares and does not define are in
the module `given`, beside this one. They must be pure: a search can call them more than once.

## What a program can be

Processes under `||`, `allow`, `comm`, `hide`, `rename` and `block`, nested in any way. A step of a process can lead to several:
`a . (P || Q)` begins them in the scope of the one that made the step, and what begins can be a composition with operators of its
own, in which others can begin. There is no limit on how many there are; two with the same values are two; one that ends is
forgotten, and so is a scope with nobody left in it. One that can do nothing any more and has not ended (`delta`) needs no room
either, but the program then never terminates.

A step is refused at compile time, never left out, where

* a `sum` ranges over a sort without end and nothing says which values are meant: a partner, an input, a condition `n == ..`
  or `n in ..`;
* nothing bounds how many processes act together: an `allow` around a family does;
* a label would have two inputs of the host;
* a process is made of itself with no action on the way;
* the joint actions that the operators permit are too many to be told one by one (a million, counted while they are worked out).

Of `sum k: Nat . (f(k) == 0) -> say(k)`, where `f` is a map, the keys of `f` are gone through; but where `f` is 0 also of what is
not a key, every other `k` is meant too, and that is known only when it runs. There the partner who tells `k` is asked first, and
the condition only judges what it tells: no value that both allow is left out, and with nobody to meet there is no step and no
fault (`tests/program/sum_told_or_counted.mcrl2`, `tests/needs/told_by_partner.mcrl2`). A step that nobody tells and that has a
value without end stops the program there with `Endless`, for its steps have no end. Where the values are the few at which
a function was changed, whoever hears them need not know them (`tests/needs/told_to_hearer.mcrl2`).

Two values made by different constructors differ, whatever their fields are. So `w == moved(place(w))` is false of a `w` that has no
`place`, and `place(w)` is not worked out. This holds of `==` and `!=` with a term written with a constructor; `<`, `<=` and `in` a
list work out both sides first, and stop the program with `Field`.

**Silent steps together.** In mCRL2 a step that nobody sees is also offered together with any other that has nothing to do with it:
in `init hide({b}, a || b)` the `a` can also lead to the end at once. A program does not offer that, only the one and then the other,
unless it is made with `--joint`; then it offers every step that mCRL2 does, and is held to be strongly bisimilar to its model with
no exception (`tests/program/silent_joint_visible.mcrl2`, `silent_joint_ordered.mcrl2`). Without `--joint` such a program may not be strongly
bisimilar: every state that is reached with the two together is reached with one and then the other, and every visible label that
is possible stays possible, a weaker relation that is checked apart. It is a choice and not the default, for the joint steps are as
many as the sets of silent ones: where 30 processes can each be silent, a selector that takes nothing would be asked a thousand million times.
`--joint` is for exploring every step, not for running. A model in which nothing is silent gives the same program with it.

## Execution

* `select` and `receive` go through the alternatives until the selector takes one. A label is a sorted multiset; empty is tau.
  The other argument has, for each participant, a row of `AT`: the place in the model of its step. Distinct alternatives can
  have the same label.
* A search changes nothing. What is new is worked out whole from the state as it is, and only then put in its place: after an
  `Err` the state is as it was. Begin effects, and take the input as heard, only after `Ok(true)`. `Ok(false)`: no step was taken.
* `terminated()`: every process has ended. At rest and not terminated is a deadlock, or waits for an input:
  `rt::steps::Steps::listens` tells the two apart, and errs only towards waiting.
* `rt::host::Host` is the loop to use: inputs that wait, steps that need none, one committed step at a time. Its text says what
  it promises of fairness, and from what: an input that stays possible is heard after a bounded number of turns, whatever else
  can be done. It has no rule of an application: order between sources, priorities, retries and timeouts belong to the model.
  An effect that ends inside its own step gives its answer with `answer`: it is heard before all that waits, and when it cannot
  be, that is told (`Turn::Unheard`), for the program and its effects do not agree.
  `rt::host::native` sleeps and wakes with threads; `rt::host::Woken` is for the scheduler of a page.
* `rt::process::Rotation` is the driver of before. It tries one input at a time and cannot see that others wait: with it an
  input can wait for ever while another cannot be heard. Use `Host`.

## How it is made

`crates/rust/src/print/program`, in the order in which a program goes through them; the run time is `rt/src/soup.rs`.

1. `soup`: the program as kinds of processes and kinds of scopes. Relabellings (`hide`, `rename`, `block`) are done in the
   offers already; only `allow` and `comm` are left between a process and the outside.
2. `want`: the operators read backwards, from a label to the words that must be said together.
3. `join`: a joint step as a chain of stages, each of which finds one participant. Who can be found by what is known already comes
   first; one that knows only a part is asked for that part, and for the rest when the others have told it. One that could choose
   a value by itself (`n in todo`) does so only where nobody else tells it, and where one order leads to two who wait for each
   other another is taken. Participants who could change places are met in one order. Two ways that come to the same question
   share the stage, so the text grows with the offers and not with their products.
4. `emit`: a pool for each kind, an index for each question that has a key, a function for each stage.

The text of a program is linear in the model for processes side by side and for many that hear one word. A step costs a search
through the stages, and in a family a look in an ordered index; once warm it asks for no memory, but for the values that the
model itself makes and for an index that grows. `scripts/measure_program.py` measures all this, and once more without each
optimisation that `--without NAME` leaves out: `indexes`, `parts` (who knows only a part is asked for it first), `sharing` (of
stages) and `orders` (those who could change places are met in one order). On a recent Linux desktop, x86-64, rustc -O, one
thread, the time of a step in nanoseconds, median and 99th percentile:

| Program | all | without `indexes` | without `parts` |
|---|---|---|---|
| three processes that meet (456 lines, 6 ms to compile) | 22, 80 | the same | the same |
| one word heard by 32 (2 012 lines) | 278, 466 | the same | the same |
| 32 pairs closed in themselves (4 595 lines) | 59, 105 | the same | the same |
| 20 philosophers and their forks | 133, 181 | the same | 214, 285 |
| a question to one of 1 000 members | 45, 89 | 757, 1 411 | 3 189, 4 066 |
| a question to one of 50 000 members | 82, 139 | 40 185, 57 283 | 172 681, 177 728 |

Without `orders` a search through all that 8 alike processes can do together takes 373 milliseconds, and 0.07 with it: the step
was met in each of their 8! orders, and a round of the loop came to what else is possible only after all of them. Without
`sharing` the text of `tests/needs/many_hear` is 504 106 lines and not 2 736. A program of 200 processes, 6 600 offers and ten
thousand actions has 275 000 lines, made in 1 second; the Rust compiler takes 24 for it (not optimised, 3 GB). For very small
programs with a fixed number of processes the compiler of before, which multiplied the steps out, made faster code (three
processes that meet: 8 nanoseconds a step in its loop, and not 22), and a text that had no bound; with 20 philosophers its loop
took 1 347 nanoseconds a step, and not 133. A map that a step changes in one place is shared for the rest with the one of before
(`rt/src/rows.rs`): with 10 000 rows a step takes 1.9 microseconds, and took 111 when it was copied. Lists and sets are still
copied by the step that changes them: what grows large is best a map.

Checks: `scripts/accept_program.py`, `accept_needs.py` (each model of `tests/needs` with what it must do), `accept_names.py`,
`accept_manifest.py`, `accept_host.py`, and `program_against_mcrl2.py`: the steps of each model of `tests/program`, and of random
ones, are those that mCRL2 itself gives, up to strong bisimilarity (the ten kept models with silent steps that mCRL2 offers together are told as such,
and asked beside only up to that; with `--joint` all are asked strongly; `alphabet_reduction` is disputed, for mCRL2 gives two answers); with `--without NAME` also when an optimisation is left out, and with `--mutants` it
shows that it notices a compiler that is wrong.
