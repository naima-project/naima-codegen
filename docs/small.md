# Small models, read as they are written

`small/small.py <folder> <out.rs>` writes one Rust module from `<folder>/spec.mcrl2`: a struct for each process named in
`<folder>/faces.txt`, with `step` (something happened; false when it cannot be now), `may` (what it may say now) and `say`
(the next thing it says, done). Sorts and maps the specification uses and `world.mcrl2` declares are the program's.

It accepts finite sets, lists, functions that give sets, user maps (recursive on a list), quantifiers and sums over
anything whose values the condition says where to find (`d in open`, `r in seen(d)`), an action followed by others, and
several processes in one file. Anything else is refused.

`small/check_small.py <folder>...` walks the generated machine through every state of the folder's world, with everything
that can happen to it, and compares it with the model's own transition system (strong bisimulation, `ltscompare`).
A process whose state grows (a counter, a queue) is checked within a bound its world declares, `map bound_P: S -> Bool`
with an equation over P's state: on both sides a state of P where it is false is reached and not left. The verdict line
names the bound (`bounded: every state where ...`) or says `whole`.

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

## Maps as state, and a keyed machine's state where no machine is

A struct field, a parameter or an equation variable may be a function, `bag: Rec -> List(Seen)`: applied as a term
(`bag(s)(r)`, `f(r)` with `f` a variable), updated (`bag(s)[r -> [x]]`) and made by a lambda (`lambda d: Dev . e`,
over the keys of the maps `e` reads at `d`). It is written as `Val` (or `Fun` when it gives a set) of `small/fun.rs`: a
tree holding only the keys whose value is not the default, so a lookup and an update cost log n and nothing recurses
per key. The default of a value sort is the model's: `[]`, `{}`, `0`, or, for a struct of the model, the body of a
constant lambda giving it (`lambda d: Dev . fresh`, in an equation or in an open line of faces.txt), written as its
`Default`; two different are refused. A step `P(next(s, i))` whose `next` is matched on constructors changes only the
fields of `s` that differ, a map at the keys it is updated at, in place: the state is not made anew.

A step costs what it changes (`small/stepin.py`): a field given again is not touched, `f(s) + E` and `f(s) - E` insert
and remove E's elements, `f(s) <| e` pushes, `f(s)[k -> f(s)(k) + E]` adds at k, `if` does one side. A map that gives a
new state from the one it is given (`next(s, x) = reask(ups(core(s, x)), core(s, x))`, `gain(s, b)`) has a version
`f_in_place(.., &mut s, ..)`; one that goes through a list changing the state at each element is a loop. When the outputs
speak of the next state as well (`out(s, x) = says(s, x) ++ asks(next(s, x), s)`), the parts that do not are said of the
state before, the state is changed in place, and the others read it then, with only the fields of the state before they
read copied first. Every value is read before anything changes, so the behaviour is the model's.

A keyed machine (`m[k] = mo.P`) whose state is read where no machine is (`m[k].s`) needs a `Default` of each struct
sort of its parameters: wire.py writes it from the model's `open P(...)` line, unless the wiring says `default T = ...`
or the model gives one. Nothing to write by hand.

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

What is held, and what is asked of it (an effect needs no host when it says what it does):

- `hold name[k: K]: Type [= value | = given]`: a thing of another module, handed only to what uses it. `effect n(args): T by OP`: one call,
  `path::f(args)` or `held.method(args)`; a failure ends the function, `OP!` cannot fail, `OP or none` answers a list, `OP but NotFound` too,
  `caught h` keeps it. Arguments: a term (read), `own t` (given), `take h[k]`, `copy h`, `made OP`, `ask OP`, `telling w.wake when f`.
  `into h[k]` holds what came (`once`: unless it is there; after `or none` it answers whether it came); `first x, rest`.
- `effect n(args): T = term`: a term over what is held: `h[k]` gone through gives what is there, `(h)(args)` calls it.
- `effect n(args) drops h[k]`; `fails ERROR`; `by nothing`; `background .. into h[k] waking w`: by a thread of its own, told as an event.
- `time = term` or `time by OP!`: `given time` before each event. `waits g`: it is pending while g holds something.
- In a term: `let x = e in e2`, `by x: term` and `by none: term` (functions), `inside f` (a pattern looked into), `found t[k]`, `x.f(args)!`,
  `path::f(args)!`, `itself.f()!`, constants in capitals.

Types of other modules: `foreign path::T = A(1) | B | C{x, y}` (`as N`: its constructors are `N_A`), `public Name(field: T, ..) [derives]`,
`uses <folder> as <path>`, `import path`, `rust Name = type`, `trait Name | op(args) -> T [= default] | ..`,
`object Name(field: T, ..) [derives]` with `of A, B as Trait` and a line `op(me, args) -> T = a ; b ; term` for each op, `default T = term`,
`on Type f(me, args) -> T = term`, `on . f(..)`, `pure` (no machines at all), `under CFG: ..` (only in a build made so).

More clauses of `pub`: `say EVENT`, `put h = x`, `keep h[k] = x [for p in xs]`, `do [for x in xs:] OP`, `by OP`, `held h[k]`, `lend h[k]`, `cast h[k]`,
`each|all|any h.f(args)`, `raise h`, `taken h`, `drain h event`, `as other(args)`, `view Name`, `own`, `first x = v`. `macro name | clause | ..`
names several. `impl Trait`, `impl view Name` .. `impl`: what follows is of that.

### The program's loop, and its tasks

A program whose inputs are sockets, channels or the system's reports, each arriving on its own, gets its one loop from
the wiring: `wait name(args) [each pub] [last pub]`, then for each thing it waits on `arrives x = <future> [if <guard>]`
and the `case <pattern> => <Rust>` lines that say what is done with what arrived (calls of the program's `pub`s;
`skip`: not `each` this time; `stop`: the loop ends). The generator writes `pub async fn name(mut self, args)`: one
`tokio::select!` over all of them, for ever, `each` after every arrival that was not skipped, `last` once nothing can
arrive any more. No clock and no polling: only what arrives wakes it. `<future>` and `<guard>` are Rust over `self` and
the arguments, such as `self.listener.as_ref()`.

An effect `by task f(args)` starts `f(args)` on the runtime: its future owns its arguments (`own x`, `copied h`), and
what it finds comes back to the loop as one of the things it waits on (a channel it was handed), so as events of the
machines. With `into h[k]` its handle is held; otherwise it runs to its end.

## The crate

`small/crate.py <wirings> <generated> <prefix>` writes the module of each wiring and the root of the crate from `crate.txt`: what it shows, its
error, its tests. The clauses are at the top of `small/crate.py`.

## A strict wiring

`small/strict.py <folder>...` lists every line of a wiring that is a rule outside the models: a variable or a table of the
wiring, a condition, a list made from another, a sum, a comparison, a function with a body, an effect or a `pub` that
works something out. A strict wiring only names machines, binds each effect to one call of another module, routes what a
machine says to what another hears, and shows functions that tell an event and give what a machine answers; its count is 0.
A function (`fun`, `on`) that reads nothing the program holds is an atomic, stateless operation (bytes, hashes,
arithmetic, configuration set once as the program is made) and stays by hand; one that reads a table, a machine, a held
thing or a variable a route sets decides, and is a rule.

`answer m.a(x, y) [= term]` in a `pub`: what the function gives is what machine `m` says as `a` while it is called (the
first; `answers`: all, in order), made into the function's type by the term (constructors and conversions only). No
variable of the wiring holds it: the generator writes the one it needs.

A wiring asks a machine's model a question by calling one of its maps on what the machine holds, `m.f(m.x)`: the
answer is worked out by the model's own equations. A line `asks f g` in the model's faces.txt makes small.py write
those maps even where it would write them inline.
