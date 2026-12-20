#!/usr/bin/env python3
"""The generated Rust against the model itself: check_small.py <folder>... For every `open` line of <folder>/faces.txt
(a process, and its first values), the machine is walked through every state of the world in world.mcrl2 with everything
that can happen to it, and the two transition systems must be strongly bisimilar. A model with a tau (the closing tau of a
helper that says a list of outputs, the step-function form) is compared by divergence-preserving branching bisimulation
instead, and then the generated machine must have no tau at all. The model is linearised with -lregular2: the default
does not end on `in . Say(out(s, x)) . P(next(s, x))` (results-stepcheck/ has the measurement).

A process whose state grows (a counter, a queue) has no finite state space: the world then declares a bound,
`map bound_P: S -> Bool` with its equation over P's state, and on both sides a state of P where it is false is reached
and not left (the model's definition of P guarded by it; the walk does not go on from it). The verdict line says the
bound, and covers exactly every state where it holds and every step out of one; `whole` when there is none."""
import sys, os, re, subprocess as S, tempfile, small
LIN = os.environ.get('CHECK_SMALL_LIN', 'regular2')          # only to measure another linearisation
def taus(path): return any(re.search(r',"?tau"?,', l) for l in open(path))
def run(*c, **k):
    p = S.run(c, capture_output=True, text=True, **k)
    if p.returncode: raise SystemExit(f'{" ".join(c[:2])}: {(p.stderr + p.stdout)[:3500]}')
    return p.stdout
def canon(text):                                       # the elements of a set in one order
    def one(l):
        while True:
            n = re.sub(r'\{([^{}]*)\}', lambda m: '<<' + ';'.join(sorted(x.strip() for x in m[1].split(','))) + '>>', l)
            if n == l: return l
            l = n
    return '\n'.join(one(l) for l in text.split('\n'))
def cut(spec, proc, b):
    """The process's definition guarded by the world's bound: a state outside it is reached and not left."""
    m = re.search(r'\b' + proc + r'\(((?:[^()]|\([^()]*\))*:(?:[^()]|\([^()]*\))*)\)\s*=', spec); i = m.end(); j = i
    state = re.findall(r'(\w+)\s*:', m[1])[-1]        # the state: the last parameter (a family's key comes first)
    while spec[j] != ';':
        j = spec.index('\n', j) if spec[j] == '%' else j + 1
    return spec[:i] + f' {b}({state}) -> (' + spec[i:j] + ')' + spec[j:]
bad = 0
for d in sys.argv[1:]:
    d = os.path.abspath(d); opens = re.findall(r'^open (\w+)\((.*)\)\s*$', open(d+'/faces.txt').read(), re.M); n = '_'.join(d.split('/')[-2:])
    for proc, vals in opens:
        t = tempfile.mkdtemp(); spec = open(d+'/spec.mcrl2').read(); sorts = re.split(r'(?:^|\n)(?=act |proc |init )', open(d+'/world.mcrl2').read())[0]
        for a in re.findall(r'\bsome_(\w+)(?=[,:])', sorts): spec = re.sub(r'(sum (\w+): (?:List\(\w+\)|\w+) \. )(?=(?:\w+ -> )?' + a + r'\()', lambda x: f'{x[1]}({x[2]} in some_{a}) -> ', spec)
        for a in re.findall(r'\bsome_(\w+)(?=[,:])', sorts):        # a sum over several: each number or list among some_<a>
            def nats(x, a=a):
                vs, pend = [], []
                for part in x[2].split(','):
                    n_, _, s_ = part.partition(':'); pend.append(n_.strip())
                    if s_: vs += [v for v in pend if s_.strip() == 'Nat' or s_.strip().startswith('List(')]; pend = []   # a number or a list: no end
                return x[1] + (' && '.join(f'{v} in some_{a}' for v in vs).join('()') + ' -> ' if vs else '')
            spec = re.sub(r'(sum ((?:\w+(?:: [\w()]+)?, )+\w+: [\w()]+) \. )(?=(?:\w+ -> )?' + a + r'\()', nats, spec)
        m, w = small.load(d); nat = re.findall(r'sum (\w+): Nat', spec)
        bound = re.search(r'\bbound_' + proc + r'\s*\((\w+)\)\s*=\s*([^;]*);', sorts)
        if bound: spec = cut(spec, proc, 'bound_' + proc)
        open(t+'/m.mcrl2', 'w').write(sorts + '\n' + spec + f'\ninit {proc}({vals});\n'.replace('()', ''))
        run('mcrl22lps', '-l'+LIN, t+'/m.mcrl2', t+'/m.lps'); run('lps2lts', '-q', '--cached', t+'/m.lps', t+'/m.aut')
        open(t+'/a.aut', 'w').write(canon(open(t+'/m.aut').read()))
        ws, prog = small.walk(d, 'world.mcrl2', n, (proc, vals)); os.makedirs(t+'/world')
        open(f'{t}/world/{n}.rs', 'w').write(ws); open(t+'/world/mod.rs', 'w').write(f'pub mod {n};'); open(t+'/fun.rs', 'w').write(small.FUN); open(t+'/walk.rs', 'w').write(prog)
        small.main(d, f'{t}/{n}.rs'); open(t+'/main.rs', 'w').write(f'mod fun; mod world; mod {n}; mod walk; fn main() {{ walk::main() }}')
        run('rustc', '--edition', '2021', '-O', '-A', 'warnings', '-o', t+'/walk', t+'/main.rs')
        open(t+'/b.aut', 'w').write(canon(run(t+'/walk')))
        eq = 'dpbranching-bisim' if taus(t+'/a.aut') else 'bisim'; codetau = taus(t+'/b.aut')
        p = S.run(['ltscompare', '-q', '--equivalence='+eq, t+'/a.aut', t+'/b.aut'], capture_output=True, text=True); ok = 'true' in p.stdout + p.stderr and 'not' not in p.stdout and not codetau
        a, b = open(t+'/a.aut').readline().strip(), open(t+'/b.aut').readline().strip(); bad += not ok
        print('ok  ' if ok else 'BAD ', n, proc, eq, 'model', a, 'code', b, f'bounded: every state where {" ".join(bound[2].split())} (bound_{proc}, world.mcrl2) and every step out of it' if bound else 'whole', '' if ok else t + (' (the code has a tau)' if codetau else ''), flush=True)
sys.exit(bool(bad))
