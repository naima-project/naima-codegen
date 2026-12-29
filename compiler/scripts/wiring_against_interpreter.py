#!/usr/bin/env python3
"""The Rust of a wiring beside the interpreter: wiring_against_interpreter.py [--runs N] [--long N] [--outside MODEL] <compiler> <scratch folder> <wiring>...
                                             wiring_against_interpreter.py --breaks <compiler> <scratch folder>

Each wiring is printed as one program with what it is given made up, or as MODEL says it, compiled with rustc, and told the same events
as the interpreter: all that happens, all that is kept and every answer must be the same. With `--breaks`, one line of the queue in `rt`
or of a printed kitchen is changed at a time, and a difference must be found. Ends with 1 at a BAD."""
import os, shutil, subprocess, sys
import bounded

bounded.needed()

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

KITCHEN, SHELF = HERE + '/tests/kitchen', HERE + '/tests/shelf/wiring.txt'

PROMISED, CARELESS, WIRE = HERE + '/tests/promised/wiring.txt', HERE + '/tests/around/careless/wiring.txt', HERE + '/tests/wire/wiring.txt'

BREAKS = [
    ('the last named runs first', 'queue.rs', 'self.queue.push_back(Told { event: e, bound });', 'self.queue.push_front(Told { event: e, bound });'),
    ('the last machine speaks first', 'queue.rs', 'then.due.pop_first()', 'then.due.pop_last()'),
    ('`then` does not wait', 'queue.rs', 'self.put_off.push_back(Told { event: e, bound });', 'self.queue.push_back(Told { event: e, bound });'),
    ('an answer goes in the queue at once', 'queue.rs', 'self.ended.push_back(end.0?);', 'self.queue.push_back(Told { event: end.0?, bound: false });'),
    ('the last answer is heard first', 'queue.rs', 'then.ended.pop_front()', 'then.ended.pop_back()'),
    ('what was put off comes before an answer', 'queue.rs', 'self.put_off.push_back(Told { event: e, bound });', 'self.ended.push_front(e);'),
    ('what fails is told as if it had not', 'printed', 'Ok(Event::unknown(', 'Ok(Event::knocks_at('),
    ('a first value is another', 'printed', 'rt::add::<u64>(0u64, 1u64', 'rt::add::<u64>(1u64, 1u64'),
    ('a machine in a sequence waits its turn', 'queue.rs', 'say(world, said, then)?;\n        }\n    }', 'then.due.insert(who); let _ = said;\n        }\n    }'),
    ('it speaks again after what it owed', 'queue.rs', '            then.due.remove(&who);\n', '            then.due.insert(who);\n'),
    ('one that begins has no turn', 'queue.rs', 'self.due.insert(who);', 'let _ = who;'),
    ('one that has gone still has its turn', 'queue.rs', 'self.due.remove(who);', 'let _ = who;'),
    ('what nobody takes is no harm', 'machines.rs', 'Lost::Ignored } else { Lost::Untaken }', 'Lost::Ignored } else { Lost::Ignored }'),
    ('the middle of a sequence is as its end', 'machines.rs', 'is_none_or(|s| R::at_home(s.place()))', 'is_none_or(|_| true)'),
    ('a table keeps what it had', 'printed', 'self.orders_of.insert(key, value);', 'self.orders_of.entry(key).or_insert(value);'),
    ('an empty set stays as a row', 'printed', ' if row.is_empty() { self.marks.remove(&key); }', ''),
    ('a truth value that nobody wrote is true', 'printed', 'Ok(false), |v|', 'Ok(true), |v|'),
    ('a broken promise is let through', 'queue.rs', 'world.promised(&e)?;', 'let _ = world.promised(&e);'),
    ('an answer promises nothing', 'promised', 'if !((w1).contains(w2))', 'if false && !((w1).contains(w2))'),
    ('a row around it breaks what an event promises', 'around', 'then.names(Event::inside(Inside(InsideWord::door_opens(w1.clone()))), true)', 'then.names(Event::inside(Inside(InsideWord::door_opens(w1.clone()))), false)'),
    ('what is put off promises nothing', 'around', 'then.puts_off(Event::inside(Inside(InsideWord::door_shuts(w1))), true)', 'then.puts_off(Event::inside(Inside(InsideWord::door_shuts(w1))), false)'),
    ('what is given away stays', 'wire', 'self.things.Line.gives_out(&given, 14)?', '{ let _ = self.things.Line.gives_out(&given, 14); given }'),
    ('what is brought has the name of another', 'own.rs', 'self.came += 1;', 'self.came = 1;'),
    ('prompt is forgotten', 'prompt', 'Who::cook { .. } => true', 'Who::cook { .. } => false'),
]


def main():
    args = sys.argv[1:]
    runs, long, outside, breaks = '300', [], [], False
    while args and args[0].startswith('--'):
        if args[0] == '--breaks':
            breaks, args = True, args[1:]
        elif args[0] == '--runs':
            runs, args = args[1], args[2:]
        elif args[0] == '--outside':
            outside, args = args[:2], args[2:]
        elif args[0] == '--long':
            long, args = args[:2], args[2:]
        else:
            sys.exit(__doc__)
    ours, scratch, wirings = args[0], args[1], args[2:]
    os.makedirs(scratch, exist_ok=True)
    if breaks:
        return with_breaks(ours, scratch)
    lib = library(HERE + '/rt', scratch)
    bad = 0
    for n, w in enumerate(wirings):
        code, said = compared(ours, w, f'{scratch}/{n}', lib, ['--runs', runs, *long], outside)
        bad += code != 0
        print(f"{'same' if code == 0 else 'BAD '} {w}\n     {said}", flush=True)
    return 1 if bad else 0


def with_breaks(ours, scratch):
    bad = 0
    for name, where, old, new in BREAKS:
        rt, folder = HERE + '/rt', scratch + '/break'
        change = None
        if where.endswith('.rs'):
            rt = scratch + '/rt-broken'
            shutil.rmtree(rt, ignore_errors=True)
            shutil.copytree(HERE + '/rt', rt, ignore=shutil.ignore_patterns('target'))
            replace(f'{rt}/src/{where}', old, new, name)
        else:
            change = lambda path: replace(path, old, new, name)
        kitchens = [with_prompt(scratch)] if where == 'prompt' else [PROMISED] if where == 'promised' else [CARELESS] if where == 'around' else [WIRE] if where == 'wire' or where == 'own.rs' else [SHELF] if change else [KITCHEN + '/wiring.txt', SHELF, PROMISED]
        lib = library(rt, scratch)
        said = [compared(ours, k, folder, lib, ['--runs', '300'], [], change) for k in kitchens]
        found = [s for code, s in said if s.startswith('DIFFER')]
        bad += not found
        print(f"{'seen' if found else 'BAD '} {name}: {(found or [s for _, s in said])[0][:200]}", flush=True)
    return 1 if bad else 0


def with_prompt(scratch):
    path = scratch + '/prompt.txt'
    with open(path, 'w') as f:
        f.write(f'models {KITCHEN}\n{open(KITCHEN + "/wiring.txt").read()}\nprompt\n')
    return path


def replace(path, old, new, name):
    text = open(path).read()
    if old not in text:
        sys.exit(f'{name}: this is not in {path} any more: {old}')
    open(path, 'w').write(text.replace(old, new))


def library(rt, scratch):
    # Two sources never share a target: the library of one would stand for the other.
    target = scratch + '/target-of-' + os.path.basename(rt)
    b = subprocess.run(['cargo', 'build', '--release', '-q', '--manifest-path', rt + '/Cargo.toml', '--target-dir', target], capture_output=True, text=True)
    if b.returncode:
        sys.exit(b.stderr[-2000:])
    return target + '/release/librt.rlib'


def compared(ours, wiring, folder, lib, runs, outside, change=None):
    """The code of `compiler compare`, and what it said on one line."""
    os.makedirs(folder, exist_ok=True)
    p = subprocess.run([ours, 'rust', '--trial', *outside, wiring, folder], capture_output=True, text=True)
    if p.returncode:
        return p.returncode, 'not printed: ' + ' '.join(p.stdout.split())[:300]
    file = f"{folder}/{os.path.basename(wiring)[:-4]}.rs"
    if change:
        change(file)
    c = subprocess.run(['rustc', '--edition', '2021', '-C', 'debug-assertions=off', '--crate-name', 'm', '--extern', 'rt=' + lib, file, '-o', file + '.bin'], capture_output=True, text=True)
    if c.returncode or c.stderr:
        return 1, 'rustc: ' + c.stderr[:600]
    r = subprocess.run([ours, 'compare', *outside, wiring, folder, *runs], capture_output=True, text=True)
    return r.returncode, ' '.join((r.stdout + r.stderr).split())


if __name__ == '__main__':
    sys.exit(main())
