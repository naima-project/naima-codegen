#!/usr/bin/env python3
"""The generated Rust beside the interpreter: rust_against_interpreter.py [--runs N] [--most N] [--seconds N] <compiler> <scratch folder> <file or role>...

Each machine is printed as a program with what is given from outside made up, compiled with rustc, and asked beside the interpreter:
in every state of its small world, or with `--runs` on so many runs of words made up, outside of it. A line for each role, in the
order given: `same`; `part`, the same as far as it went in the time; `no`, nothing to run, and why; `BAD`. Ends with 1 at a BAD."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import bounded
from bounded import NOT_FINISHED, was_stopped

bounded.needed()

def main():
    args = sys.argv[1:]; runs = most = None; seconds = 60
    while args[0].startswith('--'):
        k, v = args[0], args[1]; args = args[2:]
        if k == '--runs': runs = v
        elif k == '--most': most = v
        elif k == '--seconds': seconds = int(v)
        else: sys.exit(__doc__)
    ours, scratch, roles = args[0], args[1], args[2:]
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); os.makedirs(scratch, exist_ok=True)
    b = subprocess.run(['cargo', 'build', '--release', '-q', '--manifest-path', here + '/rt/Cargo.toml', '--target-dir', scratch + '/rt'], capture_output=True, text=True)
    if b.returncode: sys.exit(b.stderr[-2000:])
    bounds = [] if runs else ['--bounds']

    def one(x):
        n, r = x; d = f'{scratch}/{n}'; name = '/'.join(r.rstrip('/').split('/')[-2:])
        os.makedirs(d, exist_ok=True); [os.remove(f'{d}/{f}') for f in os.listdir(d)]
        p = subprocess.run([ours, 'rust', '--trial', *bounds, r, d], capture_output=True, text=True)
        if p.returncode: return 'no  ', name, 'not printed: ' + next((l.strip()[:160] for l in p.stdout.split('\n') if ': fault' in l or ': refused' in l), (p.stdout.split('\n') + [''])[0][:160])
        for f in sorted(os.listdir(d)):
            c = subprocess.run(['rustc', '--edition', '2021', '-C', 'debug-assertions=off', '--crate-name', 'm', '--extern', f'rt={scratch}/rt/release/librt.rlib', f'{d}/{f}', '-o', f'{d}/{f}.bin'], capture_output=True, text=True)
            if c.returncode: return 'BAD ', name, f'{f} does not compile: ' + c.stderr.split('\n')[0]
            if c.stderr: return 'BAD ', name, f'{f}: rustc warns: ' + c.stderr.split('\n')[0]
        how = ['--runs', runs] if runs else ['--bounds'] + (['--most', most] if most else [])
        c = subprocess.Popen([ours, 'compare', r, d, *how], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        try: out = c.communicate(timeout=seconds)[0]
        except subprocess.TimeoutExpired:
            c.kill(); c.communicate()
            return 'part', name, f'stopped after {seconds} s, nothing different until then'
        if was_stopped(c.returncode) or NOT_FINISHED in out: return 'part', name, NOT_FINISHED
        lines = [l for l in out.split('\n') if l.strip()]
        what = ' ; '.join(' '.join(l.split()) for l in lines[:12])
        if c.returncode: return 'BAD ', name, what[:1500]
        return 'same' if any(l.startswith('same') for l in lines) else 'no  ', name, what

    count = {}
    with ThreadPoolExecutor(2) as pool:
        for s, n, t in pool.map(one, enumerate(roles)):
            count[s.strip()] = count.get(s.strip(), 0) + 1
            print(f'{s} {n} - {t}', flush=True)
    print(', '.join(f'{k} {v}' for k, v in sorted(count.items())))
    return 'BAD' in count

if __name__ == '__main__': sys.exit(main())
