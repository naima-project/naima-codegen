#!/usr/bin/env python3
"""A wiring as one model (`compiler whole`) beside its interpreter: each run of the interpreter must be one of the model, step by step.

Each run has a model of its own, in which nothing comes but what came there, and in which each ask can end as it did there, be kept or stop.
A tool that takes longer than `--seconds` is not finished, which is neither same nor wrong: `no`.

usage: whole_against_interpreter.py [--outside MODEL] [--runs N] [--long N] [--seconds N] <compiler> <folder for what is made> <wiring>...
"""
import argparse, os, subprocess, sys
import bounded


def main():
    a = argparse.ArgumentParser()
    a.add_argument('--outside')
    a.add_argument('--runs', type=int, default=20)
    a.add_argument('--long', type=int, default=8)
    a.add_argument('--seconds', type=int)
    a.add_argument('compiler')
    a.add_argument('folder')
    a.add_argument('wirings', nargs='+')
    a = a.parse_args()
    bounded.needed()
    wrong = 0
    for n, wiring in enumerate(a.wirings):
        said = compare(a, wiring, os.path.join(a.folder, str(n)))
        wrong += not said.startswith('same')
        print(f"{said[:4]} {wiring} - {said[5:]}", flush=True)
    return 1 if wrong else 0


def compare(a, wiring, folder):
    outside = ['--outside', a.outside] if a.outside else []
    r = subprocess.run([a.compiler, 'whole', '--runs', str(a.runs), '--long', str(a.long), *outside, wiring, folder], capture_output=True, text=True)
    if r.returncode:
        return 'no   ' + ' '.join((r.stdout + r.stderr).split())[:300]
    things = 0
    for k in range(1, a.runs + 1):
        at = os.path.join(folder, str(k))
        for words in (['mcrl22lps', '-lregular2', at + '.mcrl2', at + '.lps'], ['lps2lts', '-rjitty', at + '.lps', at + '.aut']):
            try:
                r = subprocess.run(words, capture_output=True, text=True, timeout=a.seconds)
            except subprocess.TimeoutExpired:
                return f'no   run {k}: {words[0]} not finished in {a.seconds} seconds'
            if r.returncode:
                return f'BAD  run {k}: {words[0]}: {(r.stderr + r.stdout).strip()[-600:]}'
        run = [w for w in open(at + '.txt').read().rstrip('\n').split('\t')[1:] if not w.startswith('passes(')]
        things += len(run)
        left = first_strange(at + '.aut', run)
        if left:
            return f'BAD  run {k}, {left}'
    return f'same {a.runs} runs, {things} things that happened'


def first_strange(aut, run):
    """The first thing that happens in the run and not in the model; None if there is none."""
    first, steps = states(aut)
    at = {first}
    for k, what in enumerate(run):
        at = {b for a in at for b in steps.get((a, what), ())}
        if not at:
            return f'step {k}: {what} is not in the model'
    return None


def states(aut):
    steps, first = {}, 0
    for line in open(aut):
        if line.startswith('des'):
            first = int(line.split('(')[1].split(',')[0])
        elif line.startswith('('):
            a, rest = line[1:].split(',', 1)
            word, b = rest.rsplit(',', 1)
            steps.setdefault((int(a), word.strip('"')), set()).add(int(b.strip().rstrip(')')))
    return first, steps


if __name__ == '__main__':
    sys.exit(main())
