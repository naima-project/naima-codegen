#!/usr/bin/env python3
"""The generated TypeScript against the model itself: check_ts.py <folder>... For every `open` line of <folder>/faces.txt
(a process, and its first values), the generated class is walked through every state it can rest in, in the world of
world.mcrl2, beside the model's own transition system. A class says what follows an input before the call returns, so one
call is one input of the model and then what the model says, until it has nothing more to say. In every state reached:
the class takes an input exactly when the model does; what it says, in its order, is a path of the model; where it rests
the model has nothing left to say but what it may say at any time (a method `<action>Now`), and exactly that. A model with
no end of states (a queue) is walked through its first MAX states, breadth first (MAX=n in the environment)."""
import sys, os, re, json, subprocess as S, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import small
MAX = int(os.environ.get('MAX', '20000'))
from tsback_small import TS, RUNTIME
def run(*c):
    p = S.run(c, capture_output=True, text=True)
    if p.returncode: raise SystemExit(f'{" ".join(c[:2])}: {(p.stderr + p.stdout)[:3000]}')
    return p.stdout
DRIVER = r'''
import { eq, set } from "./small-runtime.ts";
import * as M from "./machine.ts";
import { world } from "./world.ts";
import { lts, labels, outs, proc, first, cut } from "./lts.ts";
const P = (M as any)[proc], key = (x: any) => JSON.stringify(x), W: any = world;
const next = (ms: number[], act: string, args: any[]) => [...new Set(ms.flatMap((m) => lts[m]!.filter(([l]) => labels[l]!.act === act && eq(labels[l]!.args, args)).map(([, t]) => t)))].sort((a, b) => a - b);
const can = (ms: number[]) => new Set(ms.flatMap((m) => lts[m]!.map(([l]) => l)));
let said: [string, any[]][] = [];
const out = new Proxy({}, { get: (_, n) => (...a: any[]) => { said.push([String(n), a]); } });
const bad = (why: string, at: any) => { console.log(`BAD ${why} in ${key(at)}`); process.exit(1); };
const beyond = (ms: number[]) => cut && ms.some((m) => lts[m]!.length === 0);   // past the states explored
const follow = (ms: number[], at: any) => { for (const [n, a] of said) { if (beyond(ms)) break; ms = next(ms, n, a); if (!ms.length) bad(`says ${n}(${a.map(key)}), which the model does not`, at); } said = []; return ms; };
const s0 = new P(out, first, W); let m0 = follow([0], "the start");
const seen = new Map<string, [any, number[]]>(), todo: [any, number[]][] = [];
const reach = (s: any, ms: number[]) => { if (beyond(ms)) return; const k = key([s, ms]); if (!seen.has(k)) { seen.set(k, [s, ms]); todo.push([s, ms]); } };
reach(s0.view, m0); let calls = 0;
while (todo.length) {
  const [s, ms] = todo.pop()!; const c = can(ms);
  const left = new Set([...c].filter((l) => outs.includes(labels[l]!.act)).map((l) => labels[l]!.act));
  const fresh = () => { said = []; const x = new P(out, s, W); if (said.length) bad(`says ${said[0]![0]} where it rests`, s); return x; };
  const may = new Set(outs.filter((a: string) => typeof P.prototype[a + "Now"] === "function" && (() => { const x = fresh(); const r = x[a + "Now"](); if (r) { if (!eq(x.view, s)) bad(`${a}Now changes it`, s); follow(ms, s); } said = []; return r; })()));
  for (const a of left) if (!may.has(a)) bad(`rests, and the model may still say ${a}`, s);
  for (const a of may) if (!left.has(a as string)) bad(`may say ${a}, and the model may not`, s);
  labels.forEach((l: any, i: number) => {
    if (outs.includes(l.act)) return;
    const x = fresh(), allowed = x.allowed({ type: l.act, ...Object.fromEntries(l.args.map((a: any, j: number) => [`a${j}`, a])) });
    const took = x[l.act](...l.args); calls++;
    if (allowed !== took) bad(`${l.text}: allowed says ${allowed}, the method ${took}`, s);
    if (took !== c.has(i)) bad(`${l.text}: the class ${took ? "takes" : "refuses"} it, the model ${took ? "does not" : "does"}`, s);
    if (took) reach(x.view, follow(next(ms, l.act, l.args), [s, l.text]));
  });
}
console.log(`ok   ${seen.size} states, ${calls} calls`);
'''
def parse(text, cons):
    """A value in a label, as the generated code holds it."""
    toks = re.findall(r"[\w']+|[{}\[\](),]", text); i = 0
    def v():
        nonlocal i
        t = toks[i]; i += 1
        if t in '{[':
            close = '}' if t == '{' else ']'; xs = []
            while toks[i] != close:
                if toks[i] == ',': i += 1; continue
                xs.append(v())
            i += 1
            return {'$set': xs} if t == '{' else xs
        if t in ('true', 'false'): return t == 'true'
        if t.isdigit(): return int(t)
        if i < len(toks) and toks[i] == '(':
            i += 1; xs = []
            while toks[i] != ')':
                if toks[i] == ',': i += 1; continue
                xs.append(v())
            i += 1
            return {'tag': t, **{f: x for (f, _), x in zip(cons[t], xs)}}
        return t
    return v()
def args(text):
    d = 0; out = ['']
    for c in text:
        if c in '([{': d += 1
        if c in ')]}': d -= 1
        if c == ',' and d == 0: out.append('')
        else: out[-1] += c
    return [x.strip() for x in out if x.strip()]
def js(x):
    if isinstance(x, dict) and '$set' in x: return f'set([{", ".join(js(y) for y in x["$set"])}])'
    if isinstance(x, dict): return '{ ' + ', '.join(f'{k}: {js(y)}' for k, y in x.items()) + ' }'
    if isinstance(x, list): return '[' + ', '.join(js(y) for y in x) + ']'
    return json.dumps(x)
def main(folders):
    bad = 0
    for d in folders:
        d = os.path.abspath(d); g = TS(d); n = g.name
        spec = open(d+'/spec.mcrl2').read(); sorts = re.split(r'(?:^|\n)(?=act |proc |init )', open(d+'/world.mcrl2').read())[0]
        for a in re.findall(r'\bsome_(\w+)(?=[,:])', sorts): spec = re.sub(r'(sum (\w+): List\(\w+\) \. )(?=(?:\w+ -> )?' + a + r'\()', lambda x: f'{x[1]}({x[2]} in some_{a}) -> ', spec)
        cons = {c: fs for cs in g.structs.values() for c, fs, _ in cs}
        code = re.sub(r'\$state<[^>]*>\(', '(', g.module()).replace('import { untrack } from "svelte";', 'const untrack = <T>(f: () => T): T => f();')
        wt = TS.__new__(TS); wt.folder, wt.name = d, n + ' world'; wt.m = g.w; wt.w = small.Model(); wt.gen = small.Gen(g.w, g.w); wt.says, wt.opens, wt.structs = {}, {}, g.structs
        used = [f for f in g.w.maps if any(f in u for u in g.used())]
        world = 'import { eq, has, set, union, minus, meet, tagOf } from "./small-runtime.ts";\ntype World = any;\n' + '\n'.join(wt.maps()) if used else 'export {};\n'
        world += '\nexport const world: any = {};\n' + ''.join(f'world.{f} = ' + (f'(...a: any[]) => ({f} as any)(world, ...a)' if isinstance(g.w.maps[f], tuple) and g.w.maps[f][0] == 'fun' else f'{f}(world)') + ';\n' for f in used)
        for proc, vals in re.findall(r'^open (\w+)(?:\((.*)\))?\s*$', open(d+'/faces.txt').read(), re.M):
            t = tempfile.mkdtemp()
            open(t+'/m.mcrl2', 'w').write(sorts + '\n' + spec + f'\ninit {proc}({vals});\n'.replace('()', ''))
            run('mcrl22lps', '-q', t+'/m.mcrl2', t+'/m.lps'); run('lps2lts', '-q', '--cached', f'--max={MAX}', t+'/m.lps', t+'/m.aut')
            lines = open(t+'/m.aut').read().split('\n'); ids, labels, states = {}, [], [[] for _ in range(int(re.findall(r'\d+', lines[0])[2]))]
            for l in lines[1:]:
                m = re.match(r'\((\d+),"?(.*?)"?,(\d+)\)$', l)
                if not m: continue
                if m[2] not in ids:
                    ids[m[2]] = len(labels); a = re.match(r'(\w+)(?:\((.*)\))?$', m[2])
                    labels.append((a[1], [parse(x, cons) for x in args(a[2] or '')], m[2]))
                states[int(m[1])].append([ids[m[2]], int(m[3])])
            ps = g.m.procs[proc][0]; tk = small.Toks(vals + ')'); vs = small.seqto(tk, ')') if vals.strip() else []
            first = '{ ' + ', '.join(f'{p}: {g.ex(v, {})}' for (p, _), v in zip(ps, vs)) + ' }'
            open(t+'/machine.ts', 'w').write(code); open(t+'/small-runtime.ts', 'w').write(RUNTIME); open(t+'/world.ts', 'w').write(world); open(t+'/walk.ts', 'w').write(DRIVER)
            open(t+'/package.json', 'w').write('{"type":"module"}')
            open(t+'/lts.ts', 'w').write('import { set } from "./small-runtime.ts";\n' + f'export const lts: any[][] = {json.dumps(states)};\nexport const labels: any[] = [{", ".join("{ act: " + json.dumps(a) + ", args: " + js(b) + ", text: " + json.dumps(c) + " }" for a, b, c in labels)}];\nexport const outs: string[] = {json.dumps(g.says.get(proc, []))};\nexport const proc = {json.dumps(proc)};\nexport const cut = {json.dumps(len(states) >= MAX)};\nexport const first: any = {first};\n')
            if re.search(r'\bw\b', first): open(t+'/lts.ts', 'a').write('import { world as w } from "./world.ts";\n')
            p = S.run(['node', '--no-warnings', t+'/walk.ts'], capture_output=True, text=True); o = (p.stdout + p.stderr[:600]).strip(); ok = p.returncode == 0 and o.startswith('ok'); bad += not ok
            print(f'{"ok  " if ok else "BAD "} {n} {proc}: {o[4:].strip() if ok else o} {"" if ok else t}', flush=True)
    return bad
if __name__ == '__main__': sys.exit(bool(main(sys.argv[1:])))
