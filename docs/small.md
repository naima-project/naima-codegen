# Small models, read as they are written

`small/small.py <folder> <out.rs>` writes one Rust module from `<folder>/spec.mcrl2`: a struct for each process named in
`<folder>/faces.txt`, with `step` (something happened; false when it cannot be now), `may` (what it may say now) and `say`
(the next thing it says, done). Sorts and maps the specification uses and `world.mcrl2` declares are the program's.

It accepts finite sets, lists, functions that give sets, user maps (recursive on a list), quantifiers and sums over
anything whose values the condition says where to find (`d in open`, `r in seen(d)`), an action followed by others, and
several processes in one file. Anything else is refused.

`small/check_small.py <folder>...` walks the generated machine through every state of the folder's world, with everything
that can happen to it, and compares it with the model's own transition system (strong bisimulation, `ltscompare`).

A sort the program names itself keeps its name (it may be any type that offers what a set does: a tree copied in one
step, say). A map that changes a function, or a set, element after element along a list of everything is done in place, only
where something changes; the few are looked up in the many. `some_<action>: List(...)` in a world gives the values the walk
tries for an action whose values are too many.

A line `begin x w` in faces.txt: where something is said of any `x` of a set, the first tried is the one at or after the world's `w`,
then those after it, round to the start: two programs given different `w` choose in different orders.

`small/wire.py <folder> <out.rs>` joins the machines of `<folder>/*`. `<folder>/wiring.txt` has a line for each machine,
`name[keys] = folder.Process`, one machine for each value of its keys, made when first spoken to and let go when it is back
as it began (`given`: the program makes it; `given(values)`: made for each thing it hears, and not kept), and a line for each
thing said: `machine[keys].action(args) -> what hears it; ...`, `then e(...)` for what comes in once everything told so far is done and every machine rests, `out` for what leaves, `for x in set` for several, and
`in name(args) -> ...` for what comes in, and `driven m...` for modules whose machines the program steps itself: only their world is written. `prompt` on a line of its own: a machine that has something to say
says it before it hears what comes next. A thing said that no line speaks of is refused; one with nothing after its arrow is heard by nobody. The module has one function,
`tell(world, event, out)`: no clock, no random number, nothing read.

Not done: `say` finds what may be said and `step` checks it again; the joined machines are not model-checked; a projection of the wrong
constructor and the head of an empty list stop the program, as they have no value in the model.

A whole number is 64 bits. `sort Wide = Nat;` in a model names one of 128, for a sum or a product that may pass them: a `Nat` is
widened where a `Wide` is wanted, before the sum or the product, and two numbers are compared as `Wide` when one is. Two `fun` of one
name in a wiring are refused; a machine's first values may be a `given`, a `fun` or a `prim` without parameters.

## Lists kept as queues

A list parameter that a process only takes the front of (`head`, `tail`), adds to at the back (`l <| x`) and asks of
(`x in l`, `l == []`, `#l`) is written as `Queue` (`small/queue.rs`): a step changes it in place and a membership is
looked up, so neither grows with the list. `small/queues.py` decides it. Any other use keeps the list a `Vec`, made
anew. `new` takes a `Vec` in both cases.

`small/check_ts.py <folder>...` does the same for the TypeScript back end. A generated class says everything that follows an
input before the call returns, so the comparison is run to completion: in every state where the class rests it takes an
input exactly when the model does, what it says is a path of the model, and where it rests the model has nothing left to
say. `MAX=n`: the first n states of a model without end.

## Swift and Kotlin

`small/mobile_small.py swift|kotlin <folder> <out file> [package=<p>] [<Sort>=<type>]...` writes a class for each process of
`faces.txt`, for the code a phone's system calls in its own language. A method for each input answers whether the machine took
it; all it says is then handed, in order, to the function given. Data: Bool, sets, and sorts named on the command line.

## The program around the machines (`shell.rs`)

`shell Name path::Host path::Error store: &mut dyn Store` makes `wire.py` write it too. Nothing in it is decided by hand.

- `effect [now|first] [free] name(args): Answer`: one call of the host, `host.name(store, &args..)`; its answer comes back as `name(args) = x -> ...`.
  `now`: done at once; `first`: before what waits; `free`: without the store. Answer `Told`: a list of events, told as they come.
- `pub name(params) -> Type | clause | ...`: a function of the program. Clauses, in order: `tell targets`, `from call()` (events of the host),
  `run` (until all rests), `turn` (what was ready, `begin`, `run`), `act a b` (only these effects), `unless c`, `gate`, `stir`, `let x = t`,
  `host call()`, `give t`, `give host call()` (`!`: it cannot fail), `take given`, `count name t`, `text "..." t, t for ...`, `call` (as written),
  `world w | make new(..)` for the one that makes it.
- `event rest`: told whenever everything asked is done. `given time: Nat`: read from the host whenever something is told.
- `include file`: a part of the wiring in a file of its own.

