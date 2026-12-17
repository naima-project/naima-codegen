#!/usr/bin/env python3
"""Swift and Kotlin from a small model: mobile_small.py swift|kotlin <folder> <out file> [package=<p>] [<Sort>=<type>]...

Each process of <folder>/faces.txt becomes a class with one method for each input. A method answers whether the machine
took it (no summand allows it: false, nothing changed) and, taken, hands `does` all the machine says of it, in order,
once the state is already the new one: one thread owns an object. Data: Bool, FSet (a set), and the sorts named on the
command line, or by <folder>/world.mcrl2 when plain names. Anything else is refused."""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tsback_small as ts, small
from small import Toks

class Mobile:
    def __init__(g, lang, folder, sorts):
        g.kt = lang == 'kotlin'; g.folder = folder; g.sorts = sorts
        g.w = ts.read(folder + '/world.mcrl2'); g.m = ts.read(folder + '/spec.mcrl2')
        g.gen = small.Gen(g.m, g.w); g.says, g.opens = ts.faces(folder)
    def no(g, what): raise SyntaxError(f'{g.folder}: not written in Swift or Kotlin yet: {what}')
    def ty(g, t):
        if t == 'Bool': return 'Boolean' if g.kt else 'Bool'
        if isinstance(t, str) and t in g.sorts: return g.sorts[t]
        if isinstance(t, tuple) and t[0] == 'FSet': return f'Set<{g.ty(t[1])}>'
        g.no(t)
    def ex(g, e, env):
        k = e[0]
        if k == 'id' and e[1] in env: return env[e[1]]
        if k == 'id' and e[1] in ('true', 'false'): return e[1]
        if k in ('set', 'list'):
            x = ', '.join(g.ex(a, env) for a in e[1]); return (f'setOf({x})' if x else 'emptySet()') if g.kt else f'[{x}]'
        if k == 'un' and e[1] == '!': return f'!{g.ex(e[2], env)}'
        if k == 'op':
            o, a, b = e[1:]; sets = 'set' in (a[0], b[0]); A, B = g.ex(a, env), g.ex(b, env)
            if o == 'in': return f'({A} in {B})' if g.kt else f'{B}.contains({A})'
            if o in ('==', '!=') and b == ('set', []): return f'{"" if o == "==" else "!"}{A}.isEmpty' + ('()' if g.kt else '')
            if o in ('&&', '||', '==', '!='): return f'({A} {o} {B})'
            if o in '+-' and sets: return f'({A} {o} {B})' if g.kt else f'{A}.{"union" if o == "+" else "subtracting"}({B})'
        g.no(e)
    def proc(g, P):
        kt = g.kt; ps, ss = g.m.procs[P]; said = g.says[P]; env = {n: n for n, _ in ps}; L = []
        sig = lambda a: [g.ty(t) for t in (g.gen.args(g.m.acts[a]) if g.m.acts.get(a) else [])]
        fun, let = ('fun', 'val') if kt else ('func', 'let')
        L.append(('sealed class' if kt else 'enum') + f' {P}Says{"" if kt else ": Equatable"} {{')
        for a in said:
            s = sig(a)
            if kt: L.append(f'  data class {a}({", ".join(f"val a{i}: {t}" for i, t in enumerate(s))}) : {P}Says()' if s else f'  object {a} : {P}Says()')
            else: L.append(f'  case {a}' + (f'({", ".join(s)})' if s else ''))
        L.append('}\n')
        t = Toks(g.opens[P]); t.next(); vals = small.seqto(t, ')') if t.got('(') else []
        params = ', '.join(f'{"private var " if kt else ""}{n}: {g.ty(ty)} = {g.ex(v, {})}' for (n, ty), v in zip(ps, vals))
        does = f'{"private val " if kt else ""}does: {"" if kt else "@escaping "}({P}Says) -> {"Unit" if kt else "Void"}'
        if kt: L.append(f'class {P}({does}, {params}) {{')
        else:
            L.append(f'final class {P} {{\n  private let does: ({P}Says) -> Void')
            L += [f'  private(set) var {n}: {g.ty(ty)}' for n, ty in ps]
            L.append(f'  init(does: @escaping ({P}Says) -> Void, {params}) {{'); L.append('    self.does = does')
            L += [f'    self.{n} = {n}' for n, _ in ps]; L.append('  }')
        brs = [b for s in ss for b in ts.expand(s, [], [], [])]; ins, outs = {}, []
        for b in brs:
            if b[2] is None: g.no('a step with no action')
            outs.append(b) if b[2][1] in said else ins.setdefault(b[2][1], []).append(b)
        def move(cont, env, first):                             # the state after: all read before any is written
            if len(cont) != 1 or cont[0][0] != 'call' or cont[0][1] != P: g.no('what follows an action')
            a = cont[0][2]; named = a if not a or a[0][0] else [(n, x) for (n, _), (_, x) in zip(ps, a)]
            ch = [(n, g.ex(x, env)) for n, x in named if x != ('id', n)]; th = '' if kt else 'self.'
            return first + [f'{let} {n}_ = {v}' for n, v in ch] + [f'{th}{n} = {n}_' for n, _ in ch]
        for a, bs in ins.items():
            s = sig(a); rows = []
            for guards, sums, act, cont in bs:
                e = dict(env); conds = []; free = [n for n, _ in sums]
                for i, x in enumerate(act[2]):
                    if x[0] == 'id' and x[1] in free and x[1] not in [y for y in e if e[y].startswith('a_')]: e[x[1]] = f'a_{i}'
                    else: conds.append(f'a_{i} == {g.ex(x, e)}')
                conds += [g.ex(c, e) for c in guards]; c = ' && '.join(conds) or 'true'
                rows.append(f'    if {"(" if kt else ""}{c}{")" if kt else ""} {{ {"; ".join(move(cont, e, []) + ["say()", "return true"])} }}')
            L.append(f'  {fun} {a}({", ".join(f"{"" if kt else "_ "}a_{i}: {t}" for i, t in enumerate(s))}){":" if kt else " ->"} {g.ty("Bool")} {{')
            if not kt: L[-1] = '  @discardableResult\n' + L[-1]
            L += rows + ['    return false', '  }']
        L.append(f'  private {fun} say() {{'); L.append(f'    {"val said = mutableListOf" if kt else "var said = ["}{"<" if kt else ""}{P}Says{">()" if kt else "]()"}'); L.append('    while (true) {' if kt else '    while true {')
        for guards, sums, act, cont in outs:
            e = dict(env); pre = []; add = 'add' if kt else 'append'
            if sums:                                            # one value at a time, from the set that a condition says it is of
                (n, _), = sums; c = next((c for c in guards if c[0] == 'op' and c[1] == 'in' and c[2] == ('id', n)), None) or g.no('a sum not over a set')
                guards = [x for x in guards if x is not c]; S = g.ex(c[3], env); e[n] = n
                pre = [f'if let {n} = {S}.first'] if not kt else [f'{S}.firstOrNull()?.let {{ {n} ->']
            c = [g.ex(x, e) for x in guards]; s = f'{P}Says.' if kt else '.'
            what = f'{s}{act[1]}' + (f'({", ".join(g.ex(x, e) for x in act[2])})' if act[2] else '')
            do = '; '.join([f'said.{add}({what})'] + move(cont, e, []) + ['continue'])
            if not sums: L.append(f'      if {"(" if kt else ""}{" && ".join(c) or "true"}{")" if kt else ""} {{ {do} }}')
            elif kt: L.append(f'      val {n}__ = {S}.firstOrNull(); if ({" && ".join([f"{n}__ != null"] + c)}) {{ val {n} = {n}__; {do} }}')
            else: L.append(f'      if {", ".join([pre[0][3:]] + c)} {{ {do} }}')
        L += ['      break', '    }', f'    {"for (a in said) does(a)" if kt else "said.forEach(does)"}', '  }', '}']
        return '\n'.join(L)
    def text(g, package):
        head = f'// Generated from {os.path.basename(os.path.abspath(g.folder))}/spec.mcrl2: do not edit.\n'
        return head + (f'package {package}\n\n' if package else '\n') + '\n\n'.join(g.proc(P) for P in g.says) + '\n'

if __name__ == '__main__':
    opt = dict(a.split('=', 1) for a in sys.argv[4:]); package = opt.pop('package', None)
    open(sys.argv[3], 'w').write(Mobile(sys.argv[1], sys.argv[2], opt).text(package))
