#!/usr/bin/env python3
"""The promises of the queue, asked of the mCRL2 tools; and each once more of a queue broken on purpose, which must not keep it.

With the compiler, the same kitchen as roles and a wiring (tests/kitchen) is run by the interpreter: every run is one of the model.

usage: check.py [folder for what is made] [compiler]        The tools (mcrl22lps, lps2lts, ltsconvert, ltscompare, lts2pbes, pbessolve) are looked for in PATH.
"""
import os, re, subprocess, sys, tempfile

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'scripts'))
import bounded

bounded.needed()

HERE = os.path.dirname(os.path.abspath(__file__))
KITCHEN = ['not-lost', 'own-order', 'not-cut', 'then-waits', 'not-starved', 'born-hears', 'tables-now', 'one-end', 'end-waits']

# Broken so, a list grows without end: the promise is asked of the states as they are met.
WITHOUT_END = ['who heard is forgotten when another speaks']


def main():
    folder = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
    os.makedirs(folder, exist_ok=True)
    wrong = 0
    for name, world, broken, promises, wanted in cases():
        states = model(folder, name, world, broken)
        for p in promises:
            said = holds(states, p)
            wrong += said != wanted
            print(f"{'as wanted' if said == wanted else 'WRONG    '}  {p:12} {'holds' if said else 'does not hold':14} {name}", flush=True)
    for name, more, changes, wanted in runs() if len(sys.argv) > 2 else []:
        left = strange(sys.argv[2], more, model(folder, name, 'kitchen', changes))
        wrong += (left is None) != wanted
        print(f"{'as wanted' if (left is None) == wanted else 'WRONG    '}  {name}: {left or 'each run of the interpreter is one of the model'}", flush=True)
    if len(sys.argv) > 2:
        same = is_the_kitchen(sys.argv[2], folder)
        wrong += not same
        print(f"{'as wanted' if same else 'WRONG    '}  the model that is made from the wiring of the kitchen (`compiler whole`) and this one do the same, step by step", flush=True)
    return 1 if wrong else 0


def is_the_kitchen(compiler, folder):
    """All the states of both. In the wiring the bell, alone of its name, has its turn before anything comes."""
    by_hand = model(folder, 'the kitchen where the bell begins', 'kitchen', [('may_speak = {}', 'may_speak = {bell}')])
    made = os.path.join(folder, 'made')
    tool(compiler, 'whole', '--open', '2', f'{HERE}/../tests/kitchen/wiring.txt', made)
    tool('mcrl22lps', '-lregular2', made + '/whole.mcrl2', made + '/whole.lps')
    tool('lps2lts', '-q', '-rjitty', made + '/whole.lps', made + '/whole.aut')
    # A name that the queue has too has a number there.
    with open(made + '/named.aut', 'w') as f:
        f.write(re.sub(r"'''\d+", '', open(made + '/whole.aut').read()))
    tool('ltsconvert', '-q', by_hand, made + '/by-hand.aut')
    r = subprocess.run(['ltscompare', '-q', '-ebisim', made + '/by-hand.aut', made + '/named.aut'], capture_output=True, text=True)
    return r.stdout.strip().endswith('true')


def cases():
    """A name, the world, what is changed in the text, the promises asked, and what is to be answered."""
    yield 'the kitchen', 'kitchen', [], KITCHEN, True
    prompt = [('prompt(m) = false', 'prompt(m) = true')]
    of = lambda who: [('prompt(m) = false', f'prompt(m) = m in [{who}(k1), {who}(k2)]')]
    yield 'the kitchen, prompt', 'kitchen', prompt, KITCHEN + ['prompt'], True
    yield 'the kitchen without prompt', 'kitchen', [], ['prompt'], False
    yield 'the kitchen, prompt for the cooks alone', 'kitchen', of('cook'), KITCHEN + ['prompt'], True
    yield 'the kitchen, prompt for the pots alone', 'kitchen', of('pot'), ['prompt'], False
    yield 'a machine that never rests', 'endless', [], ['clerk-waits'], False
    yield 'the same, last in the order', 'endless', [('turns = [ping, clerk]', 'turns = [clerk, ping]')], ['clerk-waits'], True
    for why, promise, changes in breaks():
        yield why, 'kitchen', changes, [promise], False


def runs():
    """What is added to the wiring of the kitchen, what is changed in the model, and whether every run is one of it."""
    yield 'the wiring', '', [], True
    yield 'the wiring with prompt', 'prompt', [('prompt(m) = false', 'prompt(m) = true')], True
    yield 'prompt only in the wiring', 'prompt', [], False
    yield 'the machines in another order', '', [('cook(k1), cook(k2), pot', 'cook(k2), cook(k1), pot')], False


def breaks():
    """One rule of the queue changed, and the promise that this does not keep."""
    name = 'Queue(q = q <| named(what_(head(todo))), todo = '
    talk = 'todo == [] && words_ != []'
    owes = '((owes(hear(listener(head(q)), told(head(q)), w)))'
    asked = 'Queue(ended = ended <| end_(asked_(what_(head(todo))), may_end(asked_(what_(head(todo))), w) . n), '
    ends = '&& due == {} && ended != []'
    later = 'puts_off(named(what_(head(todo)))) .\n         Queue(put_off = put_off <| named(what_(head(todo))), '
    yield 'a word is lost when the queue is not empty', 'not-lost', [(name, 'Queue(q = if(q == [], [named(what_(head(todo)))], q), todo = ')]
    yield 'the last named is run first', 'own-order', [(name, 'Queue(q = named(what_(head(todo))) |> q, todo = ')]
    yield 'in a sequence it waits like any other', 'not-cut', [(owes, '(false')]
    yield 'the rows wait for the queue between two words', 'not-cut', [(talk, 'todo == [] && q == [] && words_ != []'), ('words_ == [] && q != []', 'q != []')]
    yield '`then` goes behind the queue', 'then-waits', [(later, 'puts_off(named(what_(head(todo)))) .\n         Queue(q = q <| named(what_(head(todo))), ')]
    yield '`then` does not wait for who may speak', 'then-waits', [('due == {} && ended == [] && put_off != []', 'ended == [] && put_off != []')]
    yield 'an answer is lost', 'one-end', [(asked, 'Queue(')]
    yield 'an ask that is kept and has ended too', 'one-end', [(asked, asked + 'open = open <| asked_(what_(head(todo))), ')]
    yield 'an ask that is kept is forgotten', 'one-end', [('Queue(open = open <| asked_(what_(head(todo))), ', 'Queue(')]
    yield 'an answer does not wait for who may speak', 'end-waits', [(ends, '&& ended != []')]
    yield 'an answer does not wait for the queue', 'end-waits', [('q == [] ' + ends, ends[3:]), ('Queue(q = [is_(head(ended))]', 'Queue(q = q <| is_(head(ended))')]
    yield 'what was put off comes before an answer', 'end-waits', [(ends, '&& due == {} && put_off == [] && ended != []'), ('due == {} && ended == [] && put_off != []', 'due == {} && put_off != []')]
    yield 'who heard is forgotten when another speaks', 'not-starved', [('Speak(w, q, due - {next_(due)}, ended', 'Speak(w, q, {}, ended')]
    yield 'a machine that begins is not there yet', 'born-hears', [('pots(w)[k -> empty]', 'pots(w)')]
    yield 'a machine that goes is still there', 'born-hears', [('pots(w)[k -> gone]', 'pots(w)')]
    yield 'one that begins has no turn', 'born-hears', [('ready(l, changed(c, w), s + {m})', 'ready(l, changed(c, w), s)')]
    yield 'one that has gone still has its turn', 'born-hears', [('ready(l, changed(c, w), s - {m})', 'ready(l, changed(c, w), s)')]
    yield 'a row reads the tables when it is named', 'tables-now', [('does(call(rings(d))), does(change(is_last({})))', 'hears_last(d), does(change(is_last({})))')]


def strange(compiler, more, states):
    """The first thing that happens in a run and not in the model; None if there is none."""
    tool('ltsconvert', '-q', states, states[:-4] + '.aut')
    steps = {}
    for line in open(states[:-4] + '.aut'):
        if line.startswith('('):
            a, rest = line[1:].split(',', 1)
            word, b = rest.rsplit(',', 1)
            steps.setdefault((int(a), word.strip('"')), set()).add(int(b.strip().rstrip(')')))
        elif line.startswith('des'):
            first = int(line.split('(')[1].split(',')[0])
    kitchen = os.path.abspath(f'{HERE}/../tests/kitchen')
    with open(states[:-4] + '.txt', 'w') as f:
        f.write(f'models {kitchen}\n{open(kitchen + "/wiring.txt").read()}\n{more}\n')
    for n, run in enumerate(tool(compiler, 'play', '--trace', '--runs', '300', states[:-4] + '.txt').splitlines()):
        at = {first}
        # It rests once before anything comes, for nobody has something to say yet.
        for k, what in enumerate(['rests'] + run.split('\t')[1:]):
            at = {b for a in at for b in steps.get((a, what), ())}
            if not at:
                return f'run {n + 1}, step {k}: {what} is not in the model'
    return None


def model(folder, name, world, changes):
    """All the states of the model, those that nothing tells apart as one: a promise is asked of them in seconds."""
    text = open(f'{HERE}/{world}.mcrl2').read() + open(f'{HERE}/queue.mcrl2').read()
    for old, new in changes:
        if old not in text:
            sys.exit(f'{name}: this is not in the model any more: {old}')
        text = text.replace(old, new)
    at = os.path.join(folder, ''.join(c if c.isalnum() else '-' for c in name))
    with open(at + '.mcrl2', 'w') as f:
        f.write(text)
    tool('mcrl22lps', '-lregular2', at + '.mcrl2', at + '.lps')
    if name in WITHOUT_END:
        return at + '.lps'
    tool('lps2lts', '-q', '-rjitty', at + '.lps', at + '-all.lts')
    tool('ltsconvert', '-q', '-ebisim', at + '-all.lts', at + '.lts')
    return at + '.lts'


def holds(states, promise):
    pbes = f'{states[:-4]}-{promise}.pbes'
    tool('lps2pbes' if states.endswith('.lps') else 'lts2pbes', '-c', f'-f{HERE}/promises/{promise}.mcf', states, pbes)
    return tool('pbessolve', '-q', '-rjitty', '-s2', pbes).strip() == 'true'


def tool(*words):
    r = subprocess.run(words, capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"{' '.join(words)}\n{r.stderr.strip()[-800:]}")
    return r.stdout


if __name__ == '__main__':
    sys.exit(main())
