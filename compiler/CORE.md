# CORE

What a model means once every name is found and every sort is known. All that comes after works on it and on nothing else;
`crates/core_lang` declares it, `crates/meaning` gives it its meaning as a program. `compiler core <model>` prints it.
A place in the text goes with every construct. There are no comments, no signs with two readings, nothing optional.

## Sorts
`Bool`; `Pos`, `Nat` of 64 bits, `WidePos`, `Wide` of 128; `Int`, exact for the difference of any two of these;
`List(S)`; `FSet(S)`, `Set(S)`, both finite here; a named sort, with its constructors or given from outside; `(S # T -> U)`,
a map as a value. `?` is the sort of the elements of what is always empty.
**A number out of its sort is a fault, never another number.** `Wide` is written `sort Wide = Nat`; where it is wanted, what
leads there is worked out in 128 bits.

## Terms
| Construct | Its value |
|---|---|
| `Var`, `Bool`, `Num`, `List`, `Set`, `Con` | the variable, the constant, the list, the set, the constructor with its fields |
| `Field f of e` | the field `f`; a fault if the constructor that made `e` has none |
| `Made by c, e` | whether a constructor among `c` made `e` |
| `Call f(..)` | see Maps |
| `Cast e` | the same value in the sort of the cast; a fault if a number in it does not fit there |
| `If`, `And`, `Or` | left to right, and no further than needed: what stands before protects what stands after |
| `Let x = e in b` | `b`, with `x` once worked out |
| `Some xs . b`, `Such x . b` | whether some values make `b` true; the set of those that do |
| `Map xs . b`, `At`, `Put` | a map as a value: made, read at a key, changed at one key. A fault at one key is one only for who reads it |
| `Equal`, `Less`, `AtMost` | on every sort. `Less`: numbers; `false` before `true`; constructors as declared, then their fields; lists word by word; a set less than another is a part of it. Two maps are equal when they agree at every key; they have no order |
| `Not`; `Add Take Times Div Mod Max Min` | as in mCRL2; `Div` rounds down |
| `Size In Union Minus Meet Pick` | `Pick` is the least element; of nothing, a fault |
| `First Last Join Head Tail End Front Nth` | `x \|> l`, `l <\| x`, `++`, the first, the rest, the last, all but the last, the one numbered from 0; of nothing, a fault |

**Values of a variable** (`Some`, `Such`, `Sum`): from a condition that says where they are, `x in s`, `x == e`, `c(x) in s`,
`[x] == l`, `x < n`; else all those of its sort, when they have an end. Else, from the conditions together: the keys that they tell from all
others (`x == a`, `x in s`, the rows of a map read at `x`), when they are false for every other key, by the value that a map has
where it has no row; and what a call says by its equations, `f(x) == {y}` as well as `y in s`. Else it is *undecided*, and said so. All are tried: a fault at one
of them is a fault of the whole, whatever the others say.
Rust prints the same three ways, and refuses the search that none of them bounds: say `x in s`, with a finite set that the state holds.
**Order of values**, for sets, for the rows of a map and for `Sum`: by sort, as in `Less`, but sets element by element.

## Maps of the model
A map has its equations or is given from outside. An equation has patterns (a variable, a constructor, `x |> l`, a value
without variables), a condition or none, and a result. All the equations that fit must give the same value, and one must fit:
otherwise a fault. `f(a)(b) = r` is `f(a) = Map b . g(a, b)`.

## Processes
| Construct | What can happen |
|---|---|
| `Stop` | nothing |
| `Word a(..)` | the word, and it is done. With no word it is `tau`; several at once only in a harness |
| `Call P(..)` | what `P` can do with these values: every parameter is given |
| `Then p q` | what `p` can, and once `p` is done, `q` |
| `Choice` | what any of them can, in the order of the text |
| `Sum xs . p` | what `p` can for any values of `xs`; the conditions right under it say which |
| `If c p q` | what `p` can, or else `q` |
| `Both p q`, `Under rule p` | worlds and harnesses only: `\|\|`, and `block`, `hide`, `allow`, `rename`, `comm` |

**Three kinds of step.** A word that the process does not say is *heard*. A word that it says is *said* by itself; but when
what follows is the whole process again with nothing changed, `P(x, y)` in `P` itself, it is an answer: it is *asked*, given to who asks, and never said unasked.
**Running:** a word heard must lead to one state only, or it is a fault. Then the machine says what it has to say until nothing
is left; of several things, the first in the text, and of several values, the least. If it comes back to where it was, it
never rests: a fault. A word that nothing takes is `ignored` where the author said so, and told otherwise.
**Comparing:** every step is followed, whoever makes it.
**A fault stops the program** at that step and says where. A stop that is *undecided* is no fault of the model: the interpreter
does not know, or the world does not say.

## What the author adds
`fact name: formula`, true in every state of the process, and looked at in each; `ignored word(patterns) when condition`;
`carried name: formula`; `pure name` and `order name`, of maps given from outside. Each with its reason after `--`.
