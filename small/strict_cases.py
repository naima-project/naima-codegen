"""Cases for strict.py's reading of a type's methods: `python3 strict_cases.py [strict.py]`.

Each case is a small wiring and, for one of its lines, whether strict.py must report it (positive) or not (negative).
A line of an `of T` block is a method, as the generator reads it (wire.py: from `of T` to `of .`, a line
`name(..) [-> T] = body`): `-> T =` there is the answer's type. Outside such a block the same shape is a route, and
`-> x = ..` sets a variable. With another strict.py as argument, the cases are run against it (to compare versions).
"""
import importlib.util, os, sys, tempfile

CASES = [
    # (name, wiring, the line judged, must it be reported)
    ('method, one call, answer typed', 'of T\nlost(me) -> u64 = board_.cuts_so_far()!\nof .', 'lost(me) -> u64 = board_.cuts_so_far()!', False),
    ('method, one call, a reference typed', 'of T\npending(me, t: &M) -> usize = board_.waiting(own t.n)!\nof .', 'pending(me, t: &M) -> usize = board_.waiting(own t.n)!', False),
    ('constructor, one call', 'of T\nnew() -> Self = T(Arc::new(own Mutex::new(own B::new()!)!)!)\nof .', 'new() -> Self = T(Arc::new(own Mutex::new(own B::new()!)!)!)', False),
    ('method of a second type after an object line', 'object A(n: u64)\nof A\nb(me, to: &Address) -> bool = board_.block_path(own n, to)!\nof .', 'b(me, to: &Address) -> bool = board_.block_path(own n, to)!', False),
    ('method with a value worked out (let)', 'of T\nplug(me, on: bool) -> M = let d = board_.plug()! ; M(own d, own on)\nof .', 'plug(me, on: bool) -> M = let d = board_.plug()! ; M(own d, own on)', True),
    ('method with arithmetic', 'of T\nnext(me) -> u64 = me.n + 1\nof .', 'next(me) -> u64 = me.n + 1', True),
    ('method with a comparison', 'of T\nfull(me) -> bool = me.n >= 3\nof .', 'full(me) -> bool = me.n >= 3', True),
    ('route setting a variable', 'hold x: u64 = 0\nev(a) -> x = a', 'ev(a) -> x = a', True),
    ('route setting a variable, its parameter named me', 'hold x: u64 = 0\nev(me) -> x = me', 'ev(me) -> x = me', True),
    ('route setting a variable after a closed block', 'of T\nf(me) -> u64 = g()!\nof .\nhold x: u64 = 0\nev(a) -> x = a', 'ev(a) -> x = a', True),
    ('route telling a machine', 'm = r.Role\nm.said(a) -> out other(a)', 'm.said(a) -> out other(a)', False),
    ('an object line', 'object T(n: u64) [Debug]', 'object T(n: u64) [Debug]', True),
    ('a default line', 'default T = T::new()!', 'default T = T::new()!', True),
    ('a default of numbers', 'default P = P(share(50000), share(250000))', 'default P = P(share(50000), share(250000))', True),
    ('a default of the wiring\'s constants', 'fun cf: Nat = 50000\ndefault P = P(share(cf), share(cf))', 'default P = P(share(cf), share(cf))', True),
    ('a default through a function the wiring writes', 'fun cf(): Nat = 50000\nr = room.Room\ndefault P = P(share(cf()), share(r.part()))', 'default P = P(share(cf()), share(r.part()))', True),
    ('a default asked of no machine', 'default P = P(share(x.floor()), share(x.part()))', 'default P = P(share(x.floor()), share(x.part()))', True),
    ('a default worked out from the model', 'r = room.Room\ndefault P = P(share(r.floor() + 1), share(r.part()))', 'default P = P(share(r.floor() + 1), share(r.part()))', True),
    ('a default the model gives', 'r = room.Room\ndefault P = P(share(r.floor()), share(r.part()))', 'default P = P(share(r.floor()), share(r.part()))', False),
    ('a macro line', 'macro b_ | b.lock()!', 'macro b_ | b.lock()!', True),
    ('a share line: pub names only', 'share S [Debug Clone] | new plug lost', 'share S [Debug Clone] | new plug lost', False),
    ('a view line: pub names only', 'view V n: u64 [Debug] | path | Transport: join', 'view V n: u64 [Debug] | path | Transport: join', False),
    ('a pub a share names, working something out', 'share S | lost\npub lost() -> u64 | give m.n(m.s) + 1', 'pub lost() -> u64 | give m.n(m.s) + 1', True),
]

def load(path):
    spec = importlib.util.spec_from_file_location('strict_under_test', path); mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
    return mod

def main(path):
    s = load(path); bad = 0
    for name, wiring, line, report in CASES:
        d = tempfile.mkdtemp(); p = os.path.join(d, 'wiring.txt'); open(p, 'w').write(wiring + '\n')
        ls = s.lines(p); s.state(ls); assert line in ls, (name, ls)
        why = s.judge(line); ok = bool(why) == report
        bad += not ok
        print(f'{"ok  " if ok else "FAIL"} {"positive" if report else "negative"}  {name}: {why}')
    print(f'{len(CASES) - bad} of {len(CASES)} as expected')
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'strict.py')))
