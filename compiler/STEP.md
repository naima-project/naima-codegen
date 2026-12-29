# STEP

Each machine as a table of steps: what the checks ask about and what the Rust is made from. `crates/steps` makes it from CORE;
`compiler step <role>` prints it, `compiler prove <role>` asks its questions.

## The table
A **place** is where the machine is between two steps: the whole of its process, or what is left of one after a word. It has the
variables that it remembers. `proc P = Q;`, with no parameters and no facts, is another name for `Q`: one place. A process entered with no word on the way is written out in place; one that comes back to itself
with no word is refused. A **step** starts at one place and has:

| Part | What it says |
|---|---|
| kind | *heard*, *said*, or *asked*: a word that it says, after which the whole process goes on with nothing changed. Told by this form alone, so `prove` lists every one |
| path | from the outside in: values chosen for variables with all that must hold of them; conditions; a process entered |
| word | the word and its values, or `tau` |
| after | the words that follow at once, conditions, and one next place with all its values, read before any is written; or the end |

**Where a value comes from**, tried in this order: the word that came; an equation; a set or list that it is in; a number below
another; every value of a sort that has an end. One that comes from nowhere is *endless*: a question must bring it, and in a
word heard or said it is refused, or in a small world given by `some_word: List(S)`.

**Order.** Of two things to say, the one first in the text; of several values, the least. `prove` lists each such *choice*.

## The table judged by the mCRL2 tools
`compiler linear` prints the table back as one linear process, beside the author's model in its world, and
`scripts/table_against_mcrl2.py` has the tools walk both: they must be strongly bisimilar. The process is made of the table alone,
and the values of the variables come from what the table finds, as in the Rust; only sorts, maps, equations and actions are the
author's text. So a wrong path, find, word, condition or next place is seen; `scripts/breaks.py --table` breaks each on purpose.
Not seen, for the author's model does not say it: who says a word, the order in which values are tried, and what a question must
bring. Only worlds that have an end can be walked.

## The questions
| Check | What is asked | A run can refute it |
|---|---|---|
| `Pair`, `Again` | two steps for one word heard, or one step with different values: not both open, or both do the same | yes |
| `Overlap`, `Cover` | two equations that fit say the same; one always fits | yes |
| `Partial` | `head`, `tail`, `end`, `nth`, a field, `a - b` in `Nat`, division: under the conditions before it, it is there | yes |
| `Row` | a number, or another value that says something, read in a map: the row is there. Free where a row that nobody wrote says something plain: true or false, an empty list or set, a constructor with no fields, a constant given for it | no: it reads as a value |
| `Descent` | something gets smaller at every call of a map to itself, or through others; of several, the first that changes | no: it is seen as undecided |
| `Rest` | the same for what it says by itself | yes, in the small world |

What a map needs of its arguments is asked where it is called, with the way there (`<`).

**Proved** is for every size and for any values given from outside: the small world is not looked at. If the role names the
constructors of a sort that only its world declares, that `shape` is printed, and the program must have the same. What holds in
every state is found by the prover, or is a `%! fact`: each is listed with whether it is seen to hold after every step; if not
it is *assumed*, and the runs look at it in every state. Numbers are as large as needed: that a sum passes 64 bits is not asked,
and is a fault when it happens.
**Refuted**: a run came there. The state, and the words that lead to it: `in its small world`, or `with words made up`, with
values that the program may never give.
**Undecided**: neither. The conditions under which it stays open are printed; one that excludes them, or a fact, settles it.
A question both proved and refuted is an error of the prover, and says so.

`compiler check` tells of each `Pair` that is not proved, for there a run would stop; the rest is asked by `prove` alone.

**Words not taken** are no question that must be proved. `lost`: a run came to a state where nobody takes the word and no
`%! ignored` speaks of it. `perhaps`: no run did, and it is not seen that somebody always does. While the machine has something
to say the word waits, and is not lost.

## The Rust
`crates/rust` turns the table into loops, tests and assignments, and prints them; `rt/` has the values and the machine, no other
dependency and no `unsafe`. Each machine is an actor: a struct with what the process remembers, and a method for each word that it
hears, with the steps in the order of the text. Where the process has several places, `at` says in which it is, with the values
that this place alone has. A step works out all its values before one of them is spoiled, and writes only the fields that change.
The first step that fits is done where the form of the conditions says that no other can fit and that none after it can stop
(`print/settled.rs`); for the other words all steps are looked at, so two that differ are still a fault. The first lines of the
print say how many words are of each kind. Nothing is planned or kept beside the state. A fault stops the machine where the last whole event left it, and says file, line and column. A map that
calls itself without end takes the stack: that is what `Descent` is for.
`scripts/rust_against_interpreter.py` runs both, in every state of a small world or on words made up; `scripts/breaks.py --rust`
breaks the generator in one place at a time, and the comparison must see it.
