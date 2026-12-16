# Small models, read as they are written

`small/small.py <folder> <out.rs>` writes one Rust module from `<folder>/spec.mcrl2`: a struct for each process named in
`<folder>/faces.txt`, with `step` (something happened; false when it cannot be now), `may` (what it may say now) and `say`
(the next thing it says, done). Sorts and maps the specification uses and `world.mcrl2` declares are the program's.

It accepts finite sets, lists, functions that give sets, user maps (recursive on a list), quantifiers and sums over
anything whose values the condition says where to find (`d in open`, `r in seen(d)`), an action followed by others, and
several processes in one file. Anything else is refused.

`small/check_small.py <folder>...` walks the generated machine through every state of the folder's world, with everything
that can happen to it, and compares it with the model's own transition system (strong bisimulation, `ltscompare`).

Not done: no measure of its speed; a user map over a whole list copies as it goes; a projection of the wrong
constructor and the head of an empty list stop the program, as they have no value in the model.
