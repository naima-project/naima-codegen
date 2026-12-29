# The wiring

A wiring names the machines, one for each value of their keys, and says who hears what when a machine speaks, when something comes
in, or when what was asked of the outside has its answer. It never says how the outside does a thing: that is one function of the
program for each `ask`. `compiler read <folder>` says what is not in the language, and an old form is refused with how it is
written now.

## One example with everything
It is `tests/example/wiring.txt`, which a test joins and runs.
```
models models                                     % where the folders of the machines are
sort Id = Nat                                     % sorts as in mCRL2; a sort of a model is `folder.Sort`
sort Found = struct nothing | text(body: Text)
rust Text = String                                % a type of the program: the wiring gives it on and does not look inside

lamp[n: Id] = lamp.Lamp                           % a machine for each key: the folder of its model, and its process
desk = desk.Desk                                  % one alone: it begins by itself
log = log                                         % a wiring inside this one; `floor[f: Floor] = log` is one for each floor

table title[n: Id]: Text                          % rows by key
table lit: FSet(Id)                               % one value: `{}` or `false` until a row puts another
table opened: Nat = 0                             % what it is until a row puts another

prim size(t: Text): Nat                           % a function of the program: no state, the same value for the same arguments
fun long(t: Text): Bool = size(t) > 1
question dark(n: Id): Bool = !(n in lit)          % what the program may ask at any time; it changes nothing

event opens(n: Id)                                % what the program tells, or a row says: never both
event unread(n: Id)
event closes(n: Id)
event stops when opened > 0                       % the program promises: only then does it tell this; else the run stops
output shown(n: Id, t: Text)                      % what goes out; nobody waits for an answer
ask reads(n: Id): Found else unread(n)            % asked of the program: its answer, and what is told if it fails
ask saves(n: Id, t: Text)                         % no `else`: if it fails the program stops
ask picks(from: FSet(Id)): n: Id when n in from   % the answer has a name, and what it promises

opens(n) -> lamp[n] = new(0); lamp[n].press; out reads(n); opened = opened + 1
reads(n) = text(t) -> title[n] = t; out saves(n, t) when long(t); then closes(n) when n > 3
reads(_) = nothing ->                             % heard, and nothing is done
saves(n, _) -> log.writes(n)
unread(n) -> closes(n)
closes(n) -> lamp[n] = none; title[n] = none; lit -= n
lamp[n].shines(level) -> lit += n; out shown(n, title[n]) when level > 1 && n in title; desk.sees(n)
desk.tired -> lamp[n].rests for n in lit when n in lamp; out picks(lit) when lit != {}; lit = {}
picks(_) = n -> closes(n)
stops -> closes(n) for n in lit
log.wrote(n) -> closes(n) when n > 1              % an output of the wiring inside, heard here
```

## The lines
`{x}` is any number of times, `[x]` at most once, `x,..` a list with commas. A line that begins with a blank continues the one before,
over empty lines and comments too. `%` begins a comment, except in a text. A name can be used before its line. A word that begins a
line is still free as a name: `time(t) -> ..`.

```
models PATH | prompt                              prompt: a machine of this wiring says all that it owes before it hears more
sort N = SORT | alias folder.S = S                two sorts that are one
rust N = TYPE [opaque] | rust N = TYPE: C[(x,..)] = SHAPE {| C[(x,..)] = SHAPE}
                                                  a type of the program; or how each value of the sort N is written in one
event N[PARAMS] [when TERM] | output N[PARAMS]    `when`: what the program promises when it tells it
ask N[PARAMS][: [n:] SORT] [when TERM] [else N[(TERM,..)]]
table N[KEYS]: SORT [= TERM]                      what a row is that nobody has put
prim N[PARAMS]: SORT | fun N[PARAMS]: SORT = TERM | question N[PARAMS]: SORT = TERM
M[KEYS] = folder.Process                          a machine: the folder is looked for from `models`
W[KEYS] = folder                                  a wiring inside this one: the folder of a `wiring.txt`, from the folder of this one
far W[KEYS] = folder                              the same, but that another program runs it: only its words are here
through W = folder                                the other side: W is run here, and the root of the program in that folder has it `far`
LEFT,.. -> [TARGET {; TARGET}]                    a row; nothing after the arrow: nobody wants it

KEYS   := "[" n: SORT,.. "]"       PARAMS := "(" n: SORT,.. ")"; `mut n: SORT` in an `ask`, `own n: List(S)` in a `prim`
LEFT   := WORD | ask(PATTERN,..) = PATTERN        what is heard; with `=`, the answer
WORD   := N[(..)] | M[..].a[(..)] | W[..].N[(..)]   on the left with patterns, on the right with terms
TARGET := (out [WORD] | then WORD | WORD | PLACE = TERM | PLACE += TERM | PLACE -= TERM | PLACE = none | M[..] = new[(TERM,..)]) {MOD}
MOD    := for PATTERN in TERM | when TERM         of its own target alone; `if` is read as `when`
SHAPE  := x | number | true | false | (SHAPE,..) | [SHAPE for x in s] | T[(SHAPE,..) | {field: SHAPE,..}]       T: `Self`, a constructor `C`, or `a::B`
```
Terms are those of mCRL2, with `/` for its `div` and nothing for `mod`; and `a if c else b`, `x in t` for a table or a machine that a row makes, `t[k]`, `m[k].name` for what a
machine remembers, `m[k] is P`, `[t {MOD}]`, `{t {MOD}}`. From the loosest: `if`, `||`, `&&`, `== != < <= > >= in is`, `|>`, `<|`, `<< + ++ -`, `* /`,
`! # -`. `_` is anything, in a pattern alone. A pattern is a name, `_`, a number, `true`, `false`, or a constructor with patterns in it; after `for` it is
no number and no truth value.

## Each form alone
What `crates/syntax/src/wiring/parse` reads and the compiler then joins. `S`, `K`, `D` are sorts, `lamp` a machine, `t` a table.

| Form | Example |
|---|---|
| where the roles are | `models ../roles` |
| each machine of this wiring says all before it hears more | `prompt` |
| a sort | `sort D = struct d1 \| at(hour: Nat)?is_at` ; `sort Id = Nat` ; `sort Few = FSet(D)` |
| a sort of a model: the folder as its machine's line writes it, whole, then `.Sort` | `lamp.Level` ; `lamps/desk.Level` ; `time-table.Why` ; `../lamps/desk.Level` ; in a wiring inside, `log.lamps/desk.Level` |
| two sorts that are one | `alias lamp.Level = Nat` ; of a wiring inside, `alias log.Id = Write`: the same `struct` or the same type in both, and for `Nat` the type `u64`; anything else is refused |
| a short name for a sort of a wiring inside, however deep | `alias Id = log.disk.Id`, or `sort Id = log.disk.Id`: here `Id` is that sort. The new name is on the left; the other way round, `alias log.disk.Id = Id` needs a line here that makes `Id` |
| a name that a role has too | the wiring's own goes first; the role's constructor or function is taken where only its sorts fit; its sort is `lamp.Level` |
| a type of the program | `rust Name = String` |
| the same, never looked into | `rust Session = some_crate::Session opaque` |
| a field that two forms have with two sorts | `sort Step = struct read(s: Span) \| signal(s: Raw)`: `s(x)` is the one whose sort is wanted there; where both would do it is refused. In the Rust they are `s` and `s_2` |
| how each value is written in a type | `rust Said = some_crate::Message: holds(s, n) = Have{tags: s, number: n} \| bye = Bye` |
| .. in a type that is a struct: `Self`; a name alone, `Joined(k, p)`, is a constructor of an `enum`, `Joined::Joined` | `rust Joined = some_crate::Joined: joined_by(k, p) = Self(k, p)` |
| one machine; one for each key | `desk = desk.Desk` ; `lamp[n: Id, k: K] = lamp.Lamp` |
| a wiring inside; one for each key | `log = ../log` ; `floor[f: Floor] = ../floor` |
| what comes in, and with a promise | `event opens(n: Id)` ; `event starts when !begun` |
| what goes out | `output shown(n: Id)` |
| what is asked: nothing comes back | `ask saves(n: Id)` |
| .. an answer; or what is told if it fails | `ask reads(n: Id): Found else unread(n)` |
| .. an answer that promises something | `ask picks(from: FSet(Id)): n: Id when n in from` |
| .. something opaque is lent for the act | `ask seals(mut s: Session, b: Raw): Raw` |
| one value; with what it is at first | `table last: FSet(D)` ; `table opened: Nat = 0` |
| rows by one key, by several | `table title[n: Id]: Name` ; `table on[k: K, d: D]: Bool = false` |
| a function of the program | `prim size(t: Name): Nat` ; `prim root: Id` |
| .. that gets a list as its own, `Vec<T>`, and not lent, `&[T]` | `prim joined_all(n: Nat, own l: List(Piece)): Raw` |
| a function worked out here | `fun long(t: Name): Bool = size(t) > 1` |
| a text, for a sort with `rust Name = String` | `fun list_name: Name = "kept"` |
| a number of the program, `rust Port = u16`, as a `Nat`; and back, none or one | `fun next(p: Port): List(Port) = (p as Nat + 1) as List(Port)` |
| a text of one sort as one of another, both `rust N = String`; and the same for bytes of one type | `fun label(d: Device): Text = d as Text` |
| bytes of a fixed length, `rust K = [u8; 32]`, as bytes of any, `rust Raw = Vec<u8>` or `std::sync::Arc<Vec<u8>>`; and back, none or one | `fun raw_of(k: K): Raw = k as Raw` ; `fun key_in(r: Raw): List(K) = r as List(K)` |
| bytes, for a sort with `rust Raw = Vec<u8>`, `std::sync::Arc<Vec<u8>>` or `[u8; N]` | `fun asks_outside: Raw = x"00 00"` |
| a long text, or one of several lines, in pieces | `fun script: Name = "#!/bin/sh\n"`, and on the next line, after a blank, `"exec real\n"` |
| the text of any value | `fun name_of(q: Quest): Name = text(q)` |
| the name of the form of a value, as the model writes it | `fun step_name(s: Step): Name = form_name(s)` |
| what the program may ask | `question dark(n: Id): Bool = !(n in lit)` |
| a row | `opens(n) -> lamp[n].press` |
| an answer is heard | `reads(n) = text(t) -> title[n] = t` |
| one that brings nothing is heard | `saves(n) -> closes(n)` |
| several things heard alike | `opens(n), wakes(n) -> lamp[n].press` |
| heard, and nobody wants it | `unread(_) ->` |
| a machine speaks | `lamp[n].shines(level) -> lit += n` |
| a wiring inside speaks | `floor[f].wrote(n) -> out shown(n)` |
| a wiring inside has nothing more under way | `floor[f].comes_to_rest -> out brought(f, news[f]); news[f] = []` |
| a wiring that another program runs | `far desk[g: Page] = ../desk` ; to it and from it `desk[g].lit(n)`, `desk[g].presses(n) ->` |
| .. the bytes of a word for it go; bytes come; they are no word of it | `desk[g].tells(w) -> out sent(g, w)` ; `came(g, w) -> desk[g].said(w)` ; `desk[g].unread(_) -> open -= g` |
| .. what it says goes out of the whole where no row hears it; heard, and nobody wants it: then it is no word of `Out` | `log.ends(_) ->` |
| only some values are heard | `sets(n, true) -> lit += n` ; `comes(k, at(h)) -> hour[k] = h` |
| goes out: the word heard; another | `lamp[n].shown(_) -> out` ; `-> out shown(n)` |
| is asked | `-> out reads(n)` ; lent: `-> out seals(mut sessions[d], b)` |
| an event is named; when all is at rest | `-> closes(n)` ; `-> then closes(n)` |
| a machine, or a wiring inside, is told | `-> lamp[n].press` ; `-> log.writes(n)` ; `-> then log.writes(n)` |
| a row of a table is put, and goes | `-> title[n] = t` ; `-> title[n] = none` |
| into a set, and out of it | `-> lit += n` ; `-> lit -= n` |
| a machine is made: as its faces open it; so | `-> lamp[n] = new` ; `-> lamp[n] = new(0)` |
| a machine goes | `-> lamp[n] = none` |
| only if | `-> out shown(n) when n in title && opened > 0` |
| for each of a set, a list, the keys of a table | `-> closes(n) for n in lit` ; `-> title[n] = none for n in title` |
| for those of one constructor | `-> closes(h) for at(h) in times` |
| for each, and for each in that | `-> out seen(k, d) for k in marks for d in marks[k] when d != d1` |

Terms, each in a `fun f(..): S = ..`, after `when`, or where a value goes:

| Form | Example |
|---|---|
| numbers, truth values, lists, sets | `7` `true` `[a, b]` `[]` `{a, b}` `{}` |
| a constructor, a function, a field | `at(3)` `size(t)` `x.hour` , the same as `hour(x)` |
| a choice; a name for a value | `a if c else b` , the same as `if(c, a, b)` ; `let x = size(t) in x * x` ; known in what is gathered there too: `let x = size(t) in [y for y in l when y > x]` |
| gathered as a set, as a list | `{size(t) for t in names when long(t)}` ; `[x for x in l]` |
| one value; the row of a table; what a machine remembers | `opened` ; `title[n]` ; `lamp[n].level` |
| there is a row; a machine that a row makes is there | `n in title` ; `n in lamp` |
| .. with several keys | `(k, d) in on` , the same as `d in on[k]` |
| the last keys, where all others are given | `for d in on[k]` |
| for a `question` alone: which situation a machine is in, a process of its role | `lamp[n] is On` |
| .. and what only that situation has, or one of several, with what to answer elsewhere | `lamp[n].level if lamp[n] is On else 0` ; `door.why if door is Locked \|\| door is Shut else nobody` |
| numbers | `a + b` `a - b`, an `Int` , `a * b` ; `a / 2`, the whole part, rounded down, where what divides is a `Pos`: `a / Nat2Pos(b)` , and what is left is `Int2Nat(a - a / 2 * 2)` ; `min(a, b)` `max(a, b)` `succ(a)` `pred(a)` , and `Int2Nat(i)`, `Nat2Pos(n)` and the like from one sort to another |
| compared, and truth values | `a == b` `!=` `<` `<=` `>` `>=` ; `p && q` `p \|\| q` `!p` |
| lists | `#l` `x \|> l` `l <\| x` `l ++ m` `head(l)` `tail(l)` `rhead(l)` `rtail(l)` `x in l` |
| sets | `s + r` `s - r` `s * r` `x in s` `s <= r` `s < r` `#s` `pick(s)` |

**A table with several keys** can be gone through only over its last key, with all the others given: `for d in on[k]`. To go through all its rows, one key that
holds the several: `sort Spot = struct spot(k: K, d: D)`, `table on[s: Spot]: Bool`, `-> on[s] = none for s in on`, `-> closes(d) for spot(_, d) in on`.

**A type of a `rust` line** is copied as it is written, but for the sorts of the wiring in it, `rust Shown = std::collections::BTreeMap<Spot, u64>`: each is
printed by the name that it has in the module. A name with no path that is no sort here and no type that Rust knows by its name alone, or that is both, is refused. In a wiring inside another it stands in the module of the outermost one, so it needs the name of
its crate: `rust Id = some_crate::names::Id`, never `crate::names::Id`, which would be another crate there.

**A text** is the whole of a `fun` without parameters, of a sort whose line is `rust N = String`. Between the quotes each character is itself, `%` too, on
one line, but for five: `\n` is an end of line, `\r` a return, `\t` a tab, `\"` a quote, `\\` a `\`; a `\` before anything else is refused. `fun ends: Name = "OK\r\n"`. `""` is the empty one.
The smallest example is `tests/printed/escapes`. **In pieces**: `"one, " "two"` is `"one, two"`, and each piece may stand on a line of its own that begins with a blank, with a comment after it.
Nothing is put between them: an end of line is there only as `\n`. So are bytes, `x"00" x"ff"`; a text and bytes are not joined. The smallest example is `tests/printed/pieces`. Two `fun` with the same
text are equal. For a trial it is a value made up, as that of a `prim`; `--outside` may say which.

**`own l: List(S)`, in a `prim`**: the function gets the list and can let go of each element as it is done with it. Where a step of a role calls it with a list that the present process has among its parameters, `pieces` or
`pieces <| x`, and nothing after reads that list, it is taken out of the machine before the call: nobody else has it, and bytes in pieces are not in memory twice while they are joined. Elsewhere the function gets a copy of the list:
where the call is inside a `fun` of the role, where the first process has that parameter too, and where the list is read again. Only a list has it. The smallest example is `tests/printed/owned`.

**Bytes** are written in the same place as a text, with an `x` before the quote: `fun asks_outside: Raw = x"00 00"`, of a sort whose line is `rust N = Vec<u8>`, `std::sync::Arc<Vec<u8>>` or `[u8; N]`. Two hexadecimal
digits for each byte, `a` or `A`, with blanks between the bytes or not; `x""` is none. For `[u8; N]` there must be N. The smallest example is `tests/printed/bytes`.

**`text(x)`, the text of any value**: `fun name_of(q: Quest): Name = text(q)`, of a sort whose line is `rust N = String`. Two values of one sort have the same text only where they are the same.
Not of a map, of something `opaque`, or of what is a text already. Where a line of the wiring declares a `text`, that is meant; one that only a role has is taken where its sorts fit.
- **The form of this text is the compiler's own, and is the same only within one print of one version of the compiler.** It is for a name in memory: a key, a lane, a line for who reads a log.
  A text that goes on a disk, on a wire or to another program is joined from its parts, or is a `prim`.
- The compiler does not refuse such a use: one `String` is as another to it. To see each one, give these texts a sort of their own, `rust Shown = String`, and let no word that goes to a disk or a wire have it.
- For a trial it is a value made up, as that of a `prim`. `--outside` may say what the `fun` is in which it stands, by the name of that `fun`; `compiler whole` needs it said. The smallest example is `tests/printed/as_text`.

**`form_name(x)`, the name of the form of a value**: of a sort that is a `struct`, the constructor that the value was made with, as a sort whose line is `rust N = String`; `goes` for `goes(1, 2)`. What it is made with is not told.
It is the word of the model, so it is the same in every print and may go on a disk or to another program: who changes the name in the `struct` changes what is told there. Where a line, or a role where it fits, has a
`form_name`, that is meant. For a trial and for `compiler whole` it is as `text(x)`. The smallest example is `tests/printed/form_name`.

**`x as S`, one value in another sort.** `as` holds tighter than `*`: `p as Nat + 1` is `(p as Nat) + 1`. It is never done unasked. After it stands a sort, `S`, `log.S` or `List(S)`:
- *A number of the program*, of a sort whose line is `rust N = u8`, `u16`, `u32` or `u64` and nothing more: `p as Nat` is always there. Back, `n as List(N)` is `[..]` with the number where it fits, and `[]` where it does not:
  `head(n as List(Port) ++ [other])` for what stands in its place. `n as Port` is refused, for nothing is cut in silence. An `Int` goes by `Int2Nat`.
- *Two sorts of one type of the program*, `String`, `Vec<u8>`, `std::sync::Arc<Vec<u8>>` or `[u8; N]`, the same after `rust` in both and nothing more: `d as Text`. Two names are two meanings, so it is
  always written. Of any other type it is refused, and from one of bytes to another but for the next.
- *Bytes of a fixed length*, `rust K = [u8; 32]`, and those of any, `rust Raw = Vec<u8>` or `std::sync::Arc<Vec<u8>>`: `k as Raw` is all of them, always. Back, `r as List(K)` is `[..]` with the bytes where they
  are as many as `K` has, and `[]` where they are not: nothing is cut or filled up. `r as K` is refused. The smallest example is `tests/printed/as_bytes`.
- For a trial and for `compiler whole` it is as `text(x)`: made up, where `--outside` does not say what the `fun` is. So there `p as Nat as List(Port)` need not be `[p]`.
- The smallest example is `tests/printed/as_sort`.

**Two `rust` lines for one sort** are one where they say the same: the same type, and each constructor written in the same way, whatever the names of its values and
the order of the forms.

## Read, and then not taken
The grammar is wider than the language. `compiler read` lets these through and `compiler join` refuses them, with their place:

| Form | Written instead |
|---|---|
| `for (a, b) in t` | `for spot(a, b) in t`, with one key as above; for a table by one key `for a in t`, and `t[a]` where its value is wanted |
| `t[_] = none`, `lamp[*].press` | `t[k] = none for k in t`, `lamp[k].press for k in lamp`: for machines that a row makes |
| `lamp[n].bright(3)` as a value | what it remembers, `lamp[n].level`, and a `fun` of it |
| `let (a, b) = ..`, `(a, b)` as a value, `a::b`, `C{f: t}`, `[0; 16]`, `\|x\| t`, `by x: t`, `f(x)?`, `f(x)!`, `or none`, `but`, `own` `move` `copy` and the like | a `prim`, or a `fun`. In the forms of a `rust` line `(a, b)`, `a::b` and `C{f: t}` are taken |
| `"text"` inside a term, `size("kept")` | `fun kept: Name = "kept"`, and `size(kept)` |
| `Real`; a sort that is a `Bag(S)` | `Nat` in a smaller unit; a map to `Nat` |
| `a << n` | the product, where the number is known: `a * 4` for `a << 2`; else a `prim` |
| `a div b`, `a mod b`, `div(a, b)`, `mod(a, b)` | `a / b`; `Int2Nat(a - a / b * b)` |
| `abs` `exp` `sqrt` `floor` `ceil` `round` `count`, and all from or to a `Real` or a bag | the signs above, or a `prim` |
| `Vec<T>`, `(A, B)`, `[T]` as the sort of a value | `List(S)`, `FSet(S)`, a `struct`; or `rust N = Vec<T>`, and `N` |
| `rust N = T: ..`, where `N` is `Nat`, `Bool`, `List(S)` or the like by its `sort` line: it would be for all that is a `Nat` | `sort N = struct n_of(x: Nat)`, and `rust N = T: n_of(x) = x` |
| a `question`, in a function given to a role | a `fun`, and a `question` that says the same |
| `[t {MOD}]`, `{t {MOD}}` or a `question` in the `else` of an `ask`, or in what its answer promises | values of what was asked, and the row that hears it does the rest; the signs of sets, as `s <= r`; or a `prim` |
| `rust Nat = T`, `sort Nat = ..`: mCRL2 has its own | another name |
| `rust lamp.N = T`, plain or `opaque`, where the role makes `N` with constructors | `rust lamp.N = T: c(x) = ..` |
| a `rust` line for a sort that nothing here has: no word, key, table, function, field, nor the type of another line | no line where its role says `sort N = Nat`; `rust lamp.N = T: c(x) = ..` where the role makes it |
| `lamp = none` where no row makes `lamp` | `lamp = new` in the row where it begins |
| a `%!` line | a comment |

Refused already by `compiler read`, since nothing would use it: a type after an event or an output, `event a(n: Nat): Bool`, for which there is `ask`; and a value
of a parameter or of a key, `fun f(n: Nat = 1): ..`, since each value is given where the whole is named.

## No longer written
Refused with these words (`crates/syntax/src/wiring/parse/old.rs`):

| Then | Now |
|---|---|
| `given x: T` | `prim x: T` when it never changes; else `table x: T`, and the event that brings it: `begins(v) -> x = v` |
| `m[k] = f.P given` | `m[k] = f.P`, and the event that brings it: `begins(k, a) -> m[k] = new(a)` |
| `hold x: T = v` | `table x: T = v`; for a type of the program that nobody looks into, `rust T = PATH opaque` |
| `effect n(..) by ..` | `ask n(..): T else event(..)`, and `n(..) = v -> ..` for its answer; how it is done is a function of the program |
| `in w(..) -> ..` | `event w(x: S)`, and `w(x) -> ..`; `scripts/in_to_event.py` writes them, with `?` for a sort that it cannot tell |
| `born m[k] -> ..` | nothing: the row that makes the machine knows that it begins |
| `include f.txt`, `uses P as m` | `name = folder`, a wiring inside this one; its words are `name.word` |
| `driven a b` | nothing: `compiler rust <role>` prints a role that the program steps itself |
| `foreign`, `shape`, `public` | `rust S = PATH: pattern = term \| ..` |
| `change f(..)` | `prim f(x: S, ..): S`, and `x = f(x, ..)` |
| `prim f(..): T = path` | `prim f(..): T`: the program gives the function by this name, in its module `given` |
| `pub f(..)` | an `event` that is told, or a `question` that is asked |
| `pure` | nothing: it changed nothing |
| `under BUILD` | nothing: another build is another function for the same `ask` |
| `wake m` | a word told to the machine; or an `ask` whose answer comes when it is time |
| `import` `shell` `shared` `impl` `on` `trait` `time` `default` `share` `view` `macro` | nothing: what stands around the machines is the program that tells the events and answers the asks |

## What it means
`crates/wiring` and `crates/running` are the definition: the interpreter. `rt/src/queue.rs` keeps the same order in the Rust. Both are
compared with `queue/queue.mcrl2`, whose promises are proved, but for 4b, which it does not have.

1. There is one queue. What is at its front leaves it, and all the rows that fit it are run, in the order written.
2. In a row, target by target. At once: a table changes, `out` goes out, a machine begins or goes. At the end of the queue: an event
   that is named, a word told to a machine. `when`, `for` and the terms read the tables when the turn of their target comes.
3. A machine that takes a word in the middle of a sequence says at once all that it has to say until it rests. Any other waits: when
   the queue is empty the first that has heard something speaks, in the order of the lines and then of the keys, and the rows of its
   words are run one after the other.
4. What is asked is done at once, inside the row. Its answer waits: it is heard when the queue is empty and nobody has anything to
   say, in the order asked. The program may also keep an ask and end it later: then it comes like an event from outside. Each ask has
   one end: its answer, the event of its `else`, or a stop of the program.
   **4b.** When nothing is left of 1 to 4, a wiring inside in which something has happened **comes to rest**: `W[k].comes_to_rest` goes in the queue, for
   the rows of the wiring that has it. One at a time, the first stirred first, and 1 to 4 again before the next. See below.
5. `then x` waits until nothing is left of 1 to 4b; one at a time, the first said first.

`when` after an event or an ask is a promise of the outside. It is looked at just before the rows of the event, or as the answer
is given; where it is false the run stops, in the program too, and nothing is dropped in silence. "Once" and "in this order" are said
with a table that a row sets: `event starts when !begun`, `starts -> begun = true; ..`. The promise of an answer speaks only of what was
asked and of the answer. A row that tells an event of its own wiring is not checked. A row of a wiring around it is: for `log`, who
writes `log.writes(f)` or `then log.writes(f)` is the outside, and the promise is looked at when the event leaves the queue.
**An event that a row says is inside.** Whoever says it, a row of its own wiring or of one around it, it is no word for the code around the program: in the Rust it is in the one
variant `Event::inside(Inside(..))`, whose field only the printed module sees, so nobody else can make one, or look into it; and `say` of `compiler words` does not have it. This is seen
at the root that is printed: `log.writes` comes from outside where `log` is printed alone, and is inside where a row around it says `log.writes(n)`. So a `when` that only
rows have to keep is no promise of the code around: `compiler play` does not tell that event, and `compiler whole` does not let it come. One of the root's own that its own rows say has a `when` that nobody looks at.
To have one both ways, write a second event in the root, which no row says and whose row says the first:
```
event hand_closes(n: Id)                          % for the code around
hand_closes(n) -> closes(n)                       % `closes` stays inside: of a wiring in here, `log.closes(n)`
```
**Promise only what our own program does, or what the declaration of the answer itself guarantees.** Never what comes from another
device or a person, what a file holds, or when the system answers: a machine has to bear those. `compiler join` lists every promise,
and says which goes through a whole table; `compiler play` keeps them, and one under which nothing ever comes is a fault.

`rust Session = crate::Session opaque`: the wiring has only a name for it. It is brought by an event or an answer, kept as the value of a
table, lent for one act, `ask seals(mut s: Session, ..)` with `out seals(mut sessions[d], ..)`, or given, to an ask without `mut` or to
an output. Nothing looks into it or compares it. The function of a lent one gets `&mut Session`, so it cannot keep it. The name may be in
two places; once the thing is given away, whoever lends or gives it by another name stops the run. When nobody names it, it is dropped.
`rust Said = crate::Message: holds(s, n) = Have{tags: s, number: n} | ..` prints `Said::written` and `Said::read` from the same line, so
they cannot disagree: every constructor has one form, every value is in it once, and no two forms meet. What a sort has inside must have
its own `rust` line. A number that does not fit the program's is a stop; what has no form here is read as `None`. A message has one
spelling: where a form says `version: 1`, or `late: false`, one that comes with another value there is `None` too, not read as if it had
this one. A set that the program has as a list is read without what is there twice.

A wiring inside, `log = ../log` or `engine[d: Dev] = ../sync`, means its lines written here with `log.` before each name, and with
its keys before all others. There is one queue and no other rule. Here one tells its events `log.writes(f)`, hears its outputs
`engine[d].wrote(f) -> ..`, asks its questions, reads its tables, and names its sorts `log.File`. An output that is heard here is an
event of the queue; one that is not goes out of the whole. A sort, a `prim` or a `fun` without state that is written in the same way
in both is one thing, once each `alias` has put one sort in the place of another; and a wiring taken in again, here or in one inside,
shares all of these with the first, but for what an `alias` makes another. Two sorts by one name that are not written in the same way, `sort At = struct ..` here and `rust At = ..` in `log`, are two: `At` is that
of the lines that are read, `log.At` the other, and neither is ever taken for the other; `alias log.At = ..` says which is meant where they should be one. A name in the lines of a wiring is one of its own lines, of its roles or
of what is inside it, never of what is around it or beside it: a wiring that joins alone joins the same inside any other. `log.size` is the `size` that a line of `log` declares and nothing else, whatever a role, a field, a value given or a wiring around has by that name. And a sort that is said by its name alone, where no line of that wiring declares it and one of its roles makes it, is that of the role, whatever a wiring inside has by that name. `prompt` holds for the machines of the wiring that says it, not for those of the wirings inside it or around it: each
says it for itself, and does in a whole what it does alone.

**`W.comes_to_rest`, `W[k].comes_to_rest`**: each wiring that is taken in has this word, with its keys and no other value; no line declares it. It is heard by a row on
the left alone, and says: since you heard this last, something happened in `W[k]`, and now nothing more of it is under way.
- *Something happened*: an event of it was run, told by a row, by the outside or by an answer that came later, or a machine of it spoke. However many words it was told
  meanwhile, it comes to rest once. To have it once for each word, give it the next word in the row of `comes_to_rest`.
- *Nothing more under way*: all that it said has been heard, all its machines have spoken, the answers given at once have had their rows, its own `then` have come, and
  each wiring inside it whose `comes_to_rest` it hears has come to rest before it. An ask that the outside keeps is not waited for: when it ends, the wiring comes to rest again.
- *When*: before any other event from outside, and before each `then` that waits, but for its own and those said before its own. A `then W.x` of a row around it is not its own.
- So the news of two that work at once do not mix: `swarm[k].found(x) -> news[k] = news[k] <| x`, and the row of `swarm[k].comes_to_rest` does the rest with the whole list,
  and all that follows from it, before the next one comes to rest. What goes `out` in the meantime goes at once, as always.
- A row that tells it is refused. A wiring whose own lines declare a name `comes_to_rest` has that instead. `queue/queue.mcrl2` does not have 4b, and `compiler whole` refuses a
  wiring where a row hears it. The smallest example is `tests/printed/to_rest`.

**`far desk[g: Page] = ../desk`**: a wiring that another program runs, one or many by a key. Rows tell it words and hear its words as if it were inside.
- *What is read of it*: two programs are two spaces of names. `../desk` is read, joined and looked at alone, as `compiler join ../desk/wiring.txt` does, and what is wrong in it is told at its
  place there. Of it come here only its events and outputs that the lines here name, those are the words that cross, and the sorts that these words carry or an `alias` here names. A sort
  that a role there makes is that role's here too: its constructors and fields may have the names of others, here or in another role there. Nothing else of it
  is here: no name in it can clash with one here or be taken for one, also where both programs take in the same wirings. Its tables, machines, asks, questions, `prim` and `fun` are no words of it, and a line
  that names one is refused; a `prim` or a `fun` that both need is of a wiring that both take in.
- *What is checked*: that one of its rows hears each word that is said to it, and one says each that is heard; and that the sorts that cross are one with those here. A sort that is written in the same way
  here by the same name, or is of a wiring that is taken in here too, made by a line or by a role, is that one; any other is `desk.Found`, and `alias desk.Found = Seen` says which it is here: refused
  once, at the line of `Found` there and with both names, where the two are not the same.
- *Its three words*, which nobody declares, with its keys. `desk[g].tells(w)` is heard: `w` has the bytes of one word that a row said to it. `desk[g].said(w)` is told with the
  bytes that came, and is heard as the word that they are: `desk[g].presses(n) -> ..`. `desk[g].unread(w)` is heard where they are none. A row for `tells` and one for `unread`
  must stand. `w` is a `Raw`: `rust Raw = Vec<u8>` or `rust Raw = std::sync::Arc<Vec<u8>>`, beside the line `far`. A wiring with an event or an output by one of these names is refused here.
- *The bytes*: a word is its place among those that cross in that direction, in the order of the lines of `../desk`, then its values. A constructor is its place in its sort,
  then its fields; a number 7 bits in a byte, the low ones first, the high bit where more follow; an `Int` its sign, then its size; a list or a set its length, then what is in
  it, a set in the order of the bytes of each, first byte first; a text or bytes the length and the bytes; `[u8; N]` its N bytes. Each value has one form only. A byte too many or too few, a place that is not there, a number
  longer than it must be, a set out of order: no word. `rt::Form` does it. For a type of a `rust` line that `rt` does not know, `given` has two functions, which the print names.
- `const WORDS: u64`, or `desk_WORDS` where several wirings are `far`, is made from what crosses: the words each way and the constructors of their sorts, by name and in
  order, the sort of each value, and the Rust text of each type of a `rust` line. The name of a sort or of a field changes nothing, nor does a word that no row here says or hears.
  Two programs with the same `WORDS` read each other. `compiler join` says it, with how many words cross.
- A map, or something opaque, in a word that crosses is refused, at the line of that word.
- That is so for `compiler join`, `rust`, `rust --trial`, `words` and `measure`. For `compiler play` and `compiler whole` it is still a wiring inside, with all that it does, in one space of names. What an event of
  it promises with `when` its own program looks at.
- *The trial print*, `compiler rust --trial`, has the same words, the same places and the same `WORDS`, and `rustc` can look at its types. The sorts of the program are made up there, `Raw` too: so what makes a `Raw` of
  a word, and a word of a `Raw`, gives a value made up, as a `prim` does. The bytes of each word are printed beside, with nothing asked of `given`. `compiler compare` refuses a wiring with `far` or `through`: the
  print has one program, and the interpreter runs the two as one.
- The smallest example is `tests/printed/far`.

**`through desk = ../lamp`**, in the root of the program that runs the desk, beside `desk = ../desk`: the other side of `far desk[g: Page] = ../desk` in the root of `../lamp`. That text is read for
one thing: which words of `../desk` its rows say and hear. These cross; every other word of `desk` stays here, with its rows.
- *Its three words* are those of `far`, seen from here. `desk.tells(w)` is heard with the bytes of a word that the desk said and the lamp's program hears; `desk.said(w)` is told with the bytes that came, and the
  desk hears the word that they are; `desk.unread(w)` is heard where they are none. A row for `tells` and one for `unread` must stand, and `Raw` beside them.
- A word that crosses may have a row here too: both are done. One that only the lamp's program hears needs none.
- Both prints have the same places and the same `WORDS`, for both have them from the rows of `../lamp`. Each word is compared: where a constructor, its order or a `rust` type is another here, that is refused.
- A promise (`when`) of a word that comes is looked at here, as for a row around that wiring.
- Refused in a wiring that is inside another; and where `../lamp` has not this folder as `far`. For `compiler play` and `compiler whole` no bytes come or go: a word for the desk comes from outside, as any other. The trial print is as that of `far`.
- The smallest example is `tests/printed/through`.

**`compiler words WIRING FOLDER`** writes `words.ts`: what the code around a program says to it, hears from it and asks it, for code that is not Rust. `compiler rust --words` prints the same root with the other side,
a module `words`. No line of the wiring speaks of it.
- *What crosses*: `say.turned(n)`, for each event that comes from outside (one that no row says and no ask tells; one that an ask tells where it fails is there too if it promises something with `when`); `told(bytes)`, what each `output` is; `see.is_lit(n)`, for each `question`.
  An `ask` does not: the program's own `Outside` answers it.
- *The bytes* are those of a word that is `far`: the place of the word among the events of `say`, the outputs or the questions, then its values. Both sides have one `WORDS`, made as there.
- *The types*: a sort is a union by `is`, or of texts alone where no constructor has a value; a value with no name in the model is `x1`, `x2`. A `Nat`, a `Pos` and an `Int` are a `bigint`, exact
  whatever they are, for no model bounds them, and so are `u64`, `i64` and those of 128 bits; a `number` is only what a `rust` line keeps in 32 bits or fewer. What the program itself has no room for stops with a `RangeError`. Bytes and `[u8; N]` are a `Uint8Array`. A set is a list, in any order when it is said; one that is
  read is in the order of the bytes, which is not that of the numbers. A type that `rt` does not know is of a
  module `given.ts` beside it, as in the program.
- `words(host)` keeps nothing but this: where `host.see` gives back the same object for the same bytes, the answer is the same object too.
- A map, or something opaque, in a word that crosses is refused at its line.
- The smallest example is `tests/printed/border`.

**`compiler measure [--names] [--page NAME,..] WIRING`** says how much of a program is for the hand to do. It reads what `compiler rust` reads, writes no Rust, and tells a line for each number: a key, the
number, and names (for `functions` always, for most others with `--names`). Where the wiring is refused it says why, as `join` does. A `far` wiring is left out, but for the words that cross.

| Key | What is counted |
|---|---|
| `all.functions` | the functions of the printed `Outside`, by their names in Rust. One `ask` of a wiring that is taken in several times is one function, so `job_job` is one |
| `all.out` | the variants of the printed `Out`: each `output` that no row hears |
| `all.out.said`, `all.out.never` | those that some row can say, and the others. A row can be run where what it hears can come: an event told by hand, the answer or the failure of an ask that a row that can be run asks, what such a row names, the words of a machine that is alone or that such a row makes or tells something. So `ends` of a job that is taken in for its forms alone is in `never`, though a row of the job says it |
| `all.outside` | the events of `say` in `compiler words`: no row says it, and it is the end of no ask (but one told where an ask fails, with a promise). An event of a wiring that is taken in several times is one for each time |
| `all.outside.of_jobs` | those of them that a line declares in a file with an `ask job`, `says` and `does`: who does the jobs tells the one, and nobody the other |
| `all.outside.by_hand` | the others: **the events that only the code by hand can tell**. `.lines`: the lines that declare them |
| `all.prims` | the `prim` lines, each file once however often it is taken in |
| `all.prims.again` | the names that two or more of these lines have with the same sorts, given and got; `words.Raw` and `Raw` are the same here |
| `all.funs` | the `fun` lines, each file once |
| `all.wirings`, `all.wirings.times` | the files that are taken in, with the root; and how many times in all |
| `longest` | the lines of the longest of these files, empty ones and comments too, and its path |

With `--page app.screens,app.pages` the same keys come again as `page.` , for what is of these wirings inside, by their names in the whole, and as `rest.` for the others. A function or a file that is in both is in both numbers.
Not counted in any: the variants of the printed `Event` that no row says. That is a larger number: it has the answers of the asks, the events told where one fails and `comes_to_rest` too.

**In one wiring one name is one word**: one line `event`, `output`, `ask`, `table`, `prim`, `fun`, `question`, machine or wiring inside for each name, also where what they are given
would tell two apart, `question read_of(h: Hub, l: List(Ev))` beside `fun read_of(h: Hub, e: Ev)`. In this version it is a **warning**, `warning FILE:LINE: ..`, told by `compiler join` and
`compiler rust` once for each file, with both lines; it is to be refused. A constructor or a field may have the name of a word, and a wiring inside its own. The smallest example is `tests/printed/one_word`.

**`lock is Locked`**, in a `question`: whether what is left to the machine is the whole of its process `Locked`. One that is nothing but a call of it, `proc Lock = Off(none)`, is in
that situation too. While a machine waits in the middle of a sequence it is in none.
- `lock.why if lock is Locked else nobody`: under such a condition `lock.why` is the parameter `why` of `Locked`, though other processes of the role have none. With `||` each of those named
  must have it, of one sort; with `&&` other conditions may stand beside; after `if !(lock is Locked)` it holds in the `else`. The machine and its keys are written there as in the condition.
- It only reads: a row, a promise, an `else` of an ask or the first value of a table that asks it, itself or through a `question` or a `fun`, is refused. So `compiler whole` leaves it out, and no formula changes.
- Refused: a process that is only a part of another, for no word leads to it; a parameter that the process never reads itself. The smallest example is `tests/printed/situations`.

A sort that only a role has is named by the role, `keeper.Kept`, or alone, `Kept`, where all roles that have a `Kept` mean the same: written
in the same way, and what is in it is the same here. A role used twice with other sorts, in one wiring or in two, is two machines, each
with its own `Kept`; then `Kept` alone is refused, and in the lines around a wiring inside it is `log.Kept`.

| Where there are two readings | What is taken |
|---|---|
| `a; b for x in s when c` | `for` and `when` are of `b` alone |
| a machine that no row makes | is there for every key at any time; if there are many it must begin with nothing to say |
| a machine that a row makes | has its turn as if it had heard something |
| a word to a machine that is not there, or that nothing takes | changes nothing, and is told; it is never silent |
| `m[k].name`, where the role has several processes, or `m[k]` is in the middle of a sequence | what the process that is there has under this name, with the same sort; in the middle of a sequence, the value from before it. `compiler join` refuses it where a place of the role has no such name |
| `t[k]` without a row | what its line says, else `false` or `{}`; of any other sort it stops the run, and `compiler join` says where |
| `t[k] -= v` that leaves nothing | the row goes |
| `x in t[k]`, `for x in t[k]`, where `t` has one key more | of the rows that begin with `k` |
| a pattern in `for` that a value does not fit | the value is passed over |
| a stop | nothing is taken back and nothing more comes in: the program begins anew from what it stored |

Refused: an event, an answer or a word said that has no row; an ask that no row asks; a row for a word that is only an answer to a
question; a machine with no beginning, or of which no line of a `faces.txt` says what it says; a function given to a role that reads tables or machines; one name for two things in two roles, where it is used.

## What is written by hand
The compiler prints `trait Outside` with one function for each `ask`, each under its line. A function is one call to the outside: it
keeps no state and makes no choice. It is given `ask`, which cannot be copied, and gives back `Some(ask.answer(v))`,
`Some(ask.fails())` where there is an `else`, or `None` when it keeps `ask` to end it later through `Running::ends`. An `ask` that is
dropped without an end stops the program with a panic, at the close too: it would be waited for without end, and the panic says which one.

**The close.** `let closed = running.close();` ends the run, also after a fault; then `ask.let_go(&closed)` for each ask still kept. `close` takes `running` away, so nothing
can be told after it, and no ask can be let go before it. Where `Running::begin` gave a fault, `rt::Closed::never_begun(fault)` is `closed`. No row hears of it: what
the wiring has to do before the end is an event of its own, told before `close`. `tests/closes/host.rs` is a whole host that does it.

A type of a `rust` line is `rt::Of<TYPE>`, an opaque one `rt::Own<TYPE>`: `rt::Own::new(x)` brings it, `take` has it from an output. A
`prim` is a function of the module `given`, beside the printed one: its line has no `=`. A list comes to it as `&[T]`, any other value that is not a number as `&T`; a list with `own` before its name as `Vec<T>`. The `ask` of a wiring that is taken in several times is one function and one type of what is written by hand, `file_read_reads` for `reads` of `../machine/file_read`: `ask.by` says who asks, with its keys. No other line asks anything of `given`: a term that cannot be printed is refused by `compiler join`.
Its name there is that of the line, with `_` for each `.` (`log.tag` is `log_tag`), and with a `_` after it where Rust has the word or the
printed text uses it itself, as `size_`, `type_`, `at_` (all of them: `TAKEN` in `crates/rust/src/print/name.rs`); of two that are then the same,
the second is `tag_2`. `compiler rust` tells what may stop a run, in the words of `compiler join`.

## The whole as one model
`compiler whole <wiring> <folder>` prints the machines, the tables, the rows and the queue as one specification of mCRL2, so that its
tools prove formulas about the wiring as it runs, with the words that wait. The actions are those of `queue/queue.mcrl2`, which stands in
it as it was proved: `comes(e)`, `runs(e)`, `says(m, a)`, `out(o)`, `asks(a)`, `ends(a, e)`, `rests`. A name that was taken has `'''2` after it.
Every event that can come from outside comes, with every value that keeps its promise, so its sorts must have an end: give small ones
with `--outside`, and what each `prim` says. `--most N`: no more than N events; `--open N`: only while fewer than N asks are open. Without
them the model has an end only if the tables and the machines have one.

Not in it: a stop. Where the program stops with a fault a term has no value, and the tools say so and end. That a row around a wiring
keeps the promise of an event is not looked at.

Judged by `scripts/whole_against_interpreter.py`: each run of the interpreter is one of the model, step by step. `queue/check.py` has the
model of the kitchen made so, and it does the same as the one written by hand (strong bisimulation).

## The files beside
One line for each thing, with the same comments and continuations.

```
faces.txt   P: {a}                      what a process says; all else happens to it
            open P[(TERM,..)]           its first values, in mCRL2
            begin P a | asks {f} | change {f}
store.txt   use [type] N,.. from PATH | type S = TYPE | option {S} | record {S} | map f = (.field | TERM)
            store N of P,..(PARAM,..) | fields {p} | start p = TERM | view n[: TYPE] = TERM | give a = TERM | begin TERM
            hear m(PARAM,..) = TERM | query m(PARAM,..) = TERM
            WORD -> (TERM [then TERM] [else TERM] [lacking TERM] [hears TERM] | forget a) {; ..}
            its terms add `c ? a : b`, `(x) => t`, `x?.f`, `f?(x)`; its types `A | B`, `T[]`, `{ readonly f: T; .. }`
crate.txt   use USE | const N: TYPE = TERM | file N = PATH | under BUILD: one of these
            module N [private] {| one of these} | machines N | tests {N}
            error N {| C[(TYPE,..)] [from TYPE] [["="] "text"]} | from TYPE = C("text")
```
