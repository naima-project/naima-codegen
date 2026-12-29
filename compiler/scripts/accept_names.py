"""Names and shapes of a model that could break the Rust of a whole program: generate, compile with rustc, run. No network."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MODELS = {
    "sortnames": """sort State = struct Some | None | Ok(Action: Nat); Action = struct Done | P0 | Self(Program: State); Program = struct Vec(Place0) | Err;
Place0 = struct Box(Nat) | rt; Option = struct given; Result = struct String; Change = struct Transition; u64 = struct bool; Box = struct Default(Option, Result, Change, u64) | Clone;
act a: State # Action # Program; b: Box; proc P(n: Nat) = a(Ok(n), Self(Some), Vec(rt)) . b(Default(given, String, Transition, bool)) . P(n+1);
init allow({a,b}, P(0));""",
    "primitives": """sort str = struct st(Nat); std = struct sd(str); core = struct co(std); u8 = struct e8(core); i64 = struct i6(u8); char = struct ch(i64); Sized = struct sz(char); PartialEq = struct pe(Sized); Ordering = struct od(PartialEq); AT = struct at_(Ordering);
map f: AT -> AT; var x: AT; eqn f(x) = x; act a: AT; proc P = a(f(at_(od(pe(sz(ch(i6(e8(co(sd(st(1)))))))))))) . P; init allow({a}, P);""",
    "mapnames": """map initial, select, receive, terminated, main, accept, label, input, rt, given, local_0_1, input_0_0, next_0, born_0, index_0, self, Action, State, choose, matches, vec, AT, map_accept, Some, None, Ok, Vec, state, out, found: Nat -> Nat;
var n: Nat;
eqn initial(n)=n; select(n)=n; receive(n)=n; terminated(n)=n; main(n)=n; accept(n)=n; label(n)=n; input(n)=n; rt(n)=n; given(n)=n; local_0_1(n)=n; input_0_0(n)=n; next_0(n)=n; born_0(n)=n; index_0(n)=n; self(n)=n; Action(n)=n; State(n)=n; choose(n)=n; matches(n)=n; vec(n)=n; AT(n)=n; map_accept(n)=n; Some(n)=n; None(n)=n; Ok(n)=n; Vec(n)=n; state(n)=n; out(n)=n; found(n)=n;
act a: Nat;
proc P(n: Nat) = a(initial(select(receive(terminated(main(accept(label(input(rt(given(local_0_1(input_0_0(next_0(born_0(index_0(self(Action(State(choose(matches(vec(AT(map_accept(Some(None(Ok(Vec(state(out(found(n))))))))))))))))))))))))))))))) . P(n+1);
init allow({a}, P(0));""",
    "variables": """map f, g: Nat -> Nat; var n: Nat; eqn f(n)=n+1; g(n)=n; act a: Nat # Nat # Nat; i: Nat # Nat # Nat # Nat # Nat;
proc P(rt, given, accept: Nat) = i(rt, given, accept, 1, 2) . Q(rt, given, accept) + a(f(rt), given, accept) . P(accept, rt, given);
Q(label, input, map_f: Nat) = i(label, input, map_f, 1, 2) . R(label, input, map_f);
R(self, state, Some: Nat) = a(f(self)+g(state), Some, 1) . S(self, state, Some);
S(local_0_1, input_0_0, next_0: Nat) = a(local_0_1, input_0_0, next_0) . T(local_0_1, input_0_0, next_0);
T(born_0, index_0, local_0_2: Nat) = a(born_0, index_0, local_0_2) . P(born_0, index_0, local_0_2); init allow({a, i}, P(0,1,2));""",
    "actionnames": """sort initial = struct k;
act initial: initial; select, receive, Done, Some, None, Ok, Self, State, Action, P0, self, rt, given, input, accept, label, terminated: Nat;
proc Q = initial(k) . select(1) . receive(1) . Done(1) . Some(1) . None(1) . Ok(1) . Self(1) . State(1) . Action(1) . P0(1) . self(1) . rt(1) . given(1) . input(1) . accept(1) . label(1) . terminated(1) . Q;
Program = select(1) . Program; Place0 = rt(1) . Place0; Place1 = given(1) . Place1;
init allow({initial, select, receive, Done, Some, None, Ok, Self, State, Action, P0, self, rt, given, input, accept, label, terminated}, Q || Program || Place0 || Place1);""",
    "fields": """sort R = struct r(clone: Nat, fmt: Nat, cmp: Nat, eq: Nat, at: Nat, same: Nat, less: Nat, put: Nat, get: Nat, make: List(Nat), into: List(Nat), default: List(Nat), to_vec: List(Nat), self: Nat, Self: Nat, new: Nat, partial_cmp: Nat, hash: Nat, borrow: Nat, lt: Nat)?is_r;
T = struct T(T: Nat) | U(U: Bool)?U_; act a: Nat; b: R; c: T;
proc P(x: R) = a(clone(x)+fmt(x)+cmp(x)+eq(x)+at(x)+same(x)+less(x)+put(x)+get(x)+#make(x)+#into(x)+#default(x)+#to_vec(x)+self(x)+Self(x)+new(x)+partial_cmp(x)+hash(x)+borrow(x)+lt(x)) . b(x) . c(T(1)) . c(U(true)) . P(x);
init allow({a,b,c}, P(r(1,1,1,1,1,1,1,1,1,[],[],[],[],1,1,1,1,1,1,1)));""",
    "given": """map initial, rt, given, Some, map_f, f: Nat -> Nat; var n: Nat; eqn f(n) = n; act a: Nat;
proc P(n: Nat) = a(initial(rt(given(Some(map_f(f(n))))))) . P(n+1); init allow({a}, P(0));""",
    "dynamic": """act birth, ack: Nat; proc index_0 = sum index_0:Nat . birth(index_0) . (born_0(index_0) || index_0); born_0(next_0:Nat) = ack(next_0) . delta;
init allow({birth,ack|ack}, index_0);""",
    "equationvars": """map f, g, h: Nat -> Nat; var map_f: Nat; eqn f(map_f) = map_f+1; g(map_f) = f(map_f); h(map_f) = if(map_f < 3, h(map_f+1), f(g(map_f))); act a: Nat;
proc P(n: Nat) = a(h(n)) . P(n+1); init allow({a}, P(0));""",
    "primed": """sort S = struct a'(x': Nat) | aq(xq: Nat) | b; map f': Nat -> Nat; fq: Nat -> Nat; var n', nq: Nat; eqn f'(n') = n'; fq(nq) = nq;
act c', cq: S # S # Nat; proc P'(n: Nat) = c'(a'(f'(n)), aq(fq(n)), n) . Pq(n+1); Pq(n: Nat) = cq(b, b, n) . P'(n); init allow({c', cq}, P'(0));""",
    "boxed": """sort T = struct leaf?is_leaf | node(left: T, value: Nat, right: T) | many(List(T)) | by(at_: Nat -> T) | two(Pair);
Pair = struct pair(one: T, other: Nat); Ask = struct ask_of(Name) | ask_none; Name = struct plain(Nat) | asked(Ask);
map same: T # Nat -> Bool; take: T -> Nat; var t: T; n: Nat; eqn same(t, n) = t == node(leaf, n, leaf) || node(node(leaf, n, leaf), n, t) == t;
take(leaf) = 0; take(node(leaf, n, t)) = n; is_leaf(t) -> take(t) = 0; act says: Name # Ask; a: T # Nat # Bool; b: T; c: T # T;
proc P(t: T, n: Nat) = (n < 4) -> a(node(t, n, t), take(node(leaf, n, t)), same(t, n)) . P(node(t, n, leaf), n+1)
+ (is_leaf(t)) -> b(two(pair(by(lambda k: Nat . leaf), n))) . c(left(node(t,n,t)), by(lambda k: Nat . t)) . P(many([t, t]), n+1);
proc R(w: Name, n: Nat) = (n < 9) -> says(w, ask_of(w)) . R(asked(ask_of(w)), n+1); init allow({a, b, c, says}, P(leaf, 0) || R(plain(0), 0));""",
    "wide": """sort Wide = Nat; map first: List(Nat) # Wide -> Wide; var l: List(Nat); w: Wide; eqn first(l, w) = head(l ++ [w]); act told: Nat;
proc P(n: Nat) = told(first([n], n)) . P(n+1); init allow({told}, P(0));""",
}
# Maps with no equation, which the code around gives.
GIVEN = "mod given { " + "".join(f"pub fn {n}(n: u64) -> u64 {{ n }} " for n in ["initial", "rt_", "given_", "Some_", "map_f"]) + "}\n"
MAIN = "mod program;\nfn main() { let mut s = program::State::initial().unwrap(); for _ in 0..40 { s.select(|_, _| true).unwrap(); } }\n"


def main(tmp):
    for folder in [ROOT, ROOT / "rt"]:
        run(["cargo", "build", "--offline", "--quiet", "--target-dir", folder / "target"], cwd=folder, check=True)
    for name, model in MODELS.items():
        folder = tmp / name
        folder.mkdir()
        (folder / "model.mcrl2").write_text(model)
        flags = ["--input", "birth"] if name == "dynamic" else []
        run([ROOT / "target/debug/compiler", "rust", "--program", *flags, "model.mcrl2", "."], cwd=folder, check=True, capture_output=True)
        main_rs = (GIVEN if name == "given" else "") + MAIN
        if name == "wide":
            main_rs = main_rs.replace("for _", "let _: program::Action = program::Action::told(0u64); for _")
        (folder / "main.rs").write_text(main_rs)
        run(["rustc", "--edition", "2024", "-Awarnings", "main.rs", "--extern", f"rt={ROOT / 'rt/target/debug/librt.rlib'}",
             "-o", "run"], cwd=folder, check=True)
        run([folder / "run"], check=True)
        print("ok", name)


with TemporaryDirectory() as folder:
    main(Path(folder))
