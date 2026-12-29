#!/usr/bin/env python3
"""The types of the program: wire.py [--breaks] <compiler> <scratch folder>

The wiring in tests/wire is printed as a module and compiled into the small program beside it, which was there first: messages made up
go from the program to the wiring and back, and from the wiring to the program, and their bytes are those that the program writes by
its own code; and what is opaque is lent, given and dropped. With `--breaks` the printed module is changed at one place at a time,
and the program must stop. Ends with 1 at a fault."""
import os, shutil, subprocess, sys
import bounded

bounded.needed()

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

BREAKS = [
    ('two fields change places', 'upto(rt::number(w0, 1)?, Mode::read(w1)?)', 'upto(rt::number(w0, 1)? ^ 1, Mode::read(w1)?)'),
    ('a constant is another', 'Hello { version: 1, number: rt::', 'Hello { version: 2, number: rt::'),
    ('any version is read', 'Hello { version: 1, number: w0 }', 'Hello { version: _, number: w0 }'),
    ('a number begins lower', 'rt::number(w0, 1)?', 'rt::number(w0, 0)?'),
    ('one constructor is written as another', 'Said::bye => crate::wire::Message::Bye', 'Said::bye => crate::wire::Message::Groups(vec![])'),
    ('an element loses what is around it', 'crate::wire::Wide(rt::fits(*x, 4)?)', 'crate::wire::Wide(rt::fits::<_, u64>(*x, 4)? + 1)'),
    ('nothing is dropped', 'self.things.Line.forgets();', ''),
    ('what is given away stays', 'self.things.Line.gives_out(&given, 18)?', 'given'),
]

def main():
    args = sys.argv[1:]; breaks = args[0] == '--breaks'; ours, scratch = args[breaks:]
    folder = scratch + '/program'
    shutil.rmtree(folder, ignore_errors=True); shutil.copytree(HERE + '/tests/wire/program', folder)
    done(['cargo', 'build', '--release', '-q', '--manifest-path', HERE + '/rt/Cargo.toml', '--target-dir', scratch + '/rt'])
    done([ours, 'rust', HERE + '/tests/wire/wiring.txt', folder])
    if not breaks:
        code, said = run(scratch, folder); print(said); return code
    printed = open(folder + '/wiring.rs').read(); bad = 0
    for name, old, new in BREAKS:
        if old not in printed: sys.exit(f'{name}: there is no {old}')
        with open(folder + '/wiring.rs', 'w') as f: f.write(printed.replace(old, new, 1))
        code, said = run(scratch, folder); bad += code != 101
        print(f"{'seen' if code == 101 else 'BAD '} {name}: {said[:140]}", flush=True)
    return bad > 0

def run(scratch, folder):
    """Its code, and what it says; a panic is 101."""
    done(['rustc', '--edition', '2021', '-A', 'warnings', '--extern', f'rt={scratch}/rt/release/librt.rlib', folder + '/main.rs', '-o', scratch + '/post'])
    p = subprocess.run([scratch + '/post'], capture_output=True, text=True)
    return p.returncode, (p.stdout + p.stderr).strip().replace('\n', ' ')

def done(command):
    p = subprocess.run(command, capture_output=True, text=True)
    if p.returncode: sys.exit((p.stdout + p.stderr)[:3000])

if __name__ == '__main__': sys.exit(main())
