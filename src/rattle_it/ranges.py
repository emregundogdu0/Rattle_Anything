"""Show that no step of the function leaves the naturals or 64 bits.

Python's integers have no bound and a Rattle word does. Rattle makes every `+`, `-`, `/` and
`as` a goal, so a port that could overflow can't be proved. This analysis finds that out
first: it picks the port's word size and the loop's bounds, or refuses and says which line is
at fault. Nothing rests on it. If it were wrong, Rattle would reject the port.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from .ir import (
    U64_MAX, WIDTHS, Assign, Bin, BoolLit, Cmp, Expr, ForEach, Function, If, IfStmt, Len, Lit, Logic, Model,
    Not, Return, Stmt, Unsupported, Var, While, assigned, children, names,
)

Range = tuple[int, int]


@dataclass(frozen=True)
class State:
    env: dict[str, Range]
    facts: frozenset = frozenset()  # (op, a, b) with op one of < <= !=
    alias: dict[str, Expr] = field(default_factory=dict)

    def assign(self, name: str, r: Range, value: Expr | None = None) -> "State":
        facts = frozenset(f for f in self.facts if name not in names(f[1]) | names(f[2]))
        alias = {k: v for k, v in self.alias.items() if k != name and name not in names(v)}
        if value is not None and name not in names(value):
            alias[name] = value
        return State({**self.env, name: r}, facts, alias)


@dataclass
class Bounds:
    word: str  # the port's integer type
    needs_length: bool
    max_len: int
    fixed: dict[str, Range]  # loop accumulators that stay in a range
    growing: dict[str, tuple[int, int]]  # those that grow: (at most this at first, at most this per turn)
    result: Range
    widths: list[tuple[str, int]]  # each `|` and `^` with the bits that it stays within, if below the word's


def _join(a: Range, b: Range) -> Range:
    return min(a[0], b[0]), max(a[1], b[1])


def _joined(a: State | None, b: State | None) -> State | None:
    if a is None or b is None:
        return a or b
    return State({k: _join(a.env[k], b.env[k]) for k in a.env if k in b.env}, a.facts & b.facts,
                 {k: v for k, v in a.alias.items() if b.alias.get(k) == v})


class Analysis:
    def __init__(self, model: Model, max_len: int):
        self.fn: Function = model.function
        self.model = model
        self.max_len = max_len
        self.peak = 1
        self.widths: set[tuple[str, int]] = set()
        self.line: int | None = None
        self.needs_length = False
        self.fixed: dict[str, Range] = {}
        self.growing: dict[str, tuple[int, int]] = {}
        self.result: Range | None = None

    def refuse(self, why: str):
        raise Unsupported(why, self.line)

    # expressions

    def range(self, e: Expr, st: State) -> Range:
        r = self._range(e, st)
        if r[1] > U64_MAX:
            self.refuse(f"`{show(e)}` can reach {r[1]}, which doesn't fit in 64 bits; mask it with `& 0xFFFFFFFF`, "
                        "take a `%`, or give narrower types")
        self.peak = max(self.peak, r[1])
        return r

    def _range(self, e: Expr, st: State) -> Range:
        match e:
            case Lit(v):
                return v, v
            case BoolLit(v):
                return int(v), int(v)
            case Var(name):
                return st.env[name]
            case Len(_):
                self.needs_length = True
                return 0, self.max_len
            case Not(a):
                self.range(a, st)
                return 0, 1
            case Cmp(_, a, b):
                self.range(a, st), self.range(b, st)
                return 0, 1
            case Logic(op, a, b):
                self.range(a, st)
                after = self.assume(a, op == "and", st)
                if after:
                    self.range(b, after)
                return 0, 1
            case If(c, t, f):
                self.range(c, st)
                sides = [self.range(x, s) for x, s in ((t, self.assume(c, True, st)), (f, self.assume(c, False, st))) if s]
                return sides[0] if len(sides) == 1 else _join(*sides)
            case Bin(op, a, b):
                (al, ah), (bl, bh) = self.range(a, st), self.range(b, st)
                match op:
                    case "+":
                        return al + bl, ah + bh
                    case "*":
                        return al * bl, ah * bh
                    case "-":
                        low = al - bh
                        if low < 0 and self.at_most(b, a, st):
                            low = 1 if ("<", b, a) in st.facts else 0
                        if low < 0:
                            self.refuse(f"`{show(e)}` may be negative; compare the two sides first, or state it "
                                        f"with --requires \"{show(b)} <= {show(a)}\"")
                        return low, max(ah - bl, low)
                    case "/" | "%":
                        if bl == 0 and not (("!=", b, Lit(0)) in st.facts or ("<", Lit(0), b) in st.facts):
                            self.refuse(f"`{show(b)}` may be 0 here, where Python raises; check it first, or state it "
                                        f"with --requires \"{show(b)} != 0\"")
                        bl = max(bl, 1)
                        if op == "/":
                            return al // max(bh, 1), ah // bl
                        return (al, ah) if ah < bl else (0, min(ah, bh - 1))
                    case "&":
                        return 0, min(ah, bh)
                    case "|" | "^":
                        bits = max(ah.bit_length(), bh.bit_length())
                        self.widths.add((op, bits))
                        return (max(al, bl) if op == "|" else 0), 2**bits - 1
                    case "min":
                        return min(al, bl), min(ah, bh)
                    case "max":
                        return max(al, bl), max(ah, bh)
        raise AssertionError(e)

    def at_most(self, small: Expr, big: Expr, st: State, depth: int = 4) -> bool:
        """Whether `small <= big` surely holds, by facts on the path or by the shape of the two."""
        if small == big or ("<", small, big) in st.facts or ("<=", small, big) in st.facts:
            return True
        if depth == 0:
            return False
        go = lambda s, b: self.at_most(s, b, st, depth - 1)
        match small:
            case Bin("/" | "%" | "&", a, _) if go(a, big):
                return True
            case Bin("min", a, b) if go(a, big) or go(b, big):
                return True
            case Bin("max", a, b) if go(a, big) and go(b, big):
                return True
            case Var(name) if name in st.alias and go(st.alias[name], big):
                return True
        match big:
            case Bin("+", a, b) | Bin("max", a, b) if go(small, a) or go(small, b):
                return True
            case Bin("min", a, b) if go(small, a) and go(small, b):
                return True
            case Var(name) if name in st.alias and go(small, st.alias[name]):
                return True
        return False

    def assume(self, c: Expr, truth: bool, st: State) -> State | None:
        """The state where `c` came out as `truth`, or None if it can't."""
        match c:
            case BoolLit(v):
                return st if v == truth else None
            case Not(a):
                return self.assume(a, not truth, st)
            case Logic(op, a, b):
                if (op == "and") == truth:
                    first = self.assume(a, truth, st)
                    return first and self.assume(b, truth, first)
                # Either side may have decided it.
                other = self.assume(a, not truth, st)
                return _joined(self.assume(a, truth, st), other and self.assume(b, truth, other))
            case Cmp("<", a, b) if not truth:
                return self.assume(Cmp("<=", b, a), True, st)
            case Cmp("<=", a, b) if not truth:
                return self.assume(Cmp("<", b, a), True, st)
            case Cmp("!=", a, b):
                return self.assume(Cmp("==", a, b), not truth, st)
            case Cmp(op, a, b):
                (al, ah), (bl, bh) = self._range(a, st), self._range(b, st)
                if op == "==" and not truth:
                    if (al, ah) == (bl, bh) and al == ah:
                        return None
                    if bl == bh:
                        al, ah = al + (al == bl), ah - (ah == bl)
                    elif al == ah:
                        bl, bh = bl + (bl == al), bh - (bh == al)
                    new = {("!=", a, b), ("!=", b, a)}
                elif op == "==":
                    al = bl = max(al, bl)
                    ah = bh = min(ah, bh)
                    new = {("<=", a, b), ("<=", b, a)}
                else:
                    gap = int(op == "<")
                    ah, bl = min(ah, bh - gap), max(bl, al + gap)
                    new = {(op, a, b)}
                if al > ah or bl > bh:
                    return None
                env = dict(st.env)
                for side, r in ((a, (al, ah)), (b, (bl, bh))):
                    if isinstance(side, Var):
                        env[side.name] = r
                return replace(st, env=env, facts=st.facts | new)
        return st

    # statements: the state afterwards, or None if every path has returned

    def block(self, stmts: tuple[Stmt, ...], st: State | None) -> State | None:
        for s in stmts:
            if st is None:
                return None
            self.line = s.line
            match s:
                case Assign(_, name, value):
                    st = st.assign(name, self.range(value, st), value)
                case Return(_, value):
                    r = self.range(value, st)
                    self.result = _join(self.result, r) if self.result else r
                    return None
                case IfStmt(_, c, then, orelse):
                    self.range(c, st)
                    st = _joined(self.block(then, self.assume(c, True, st)), self.block(orelse, self.assume(c, False, st)))
                case ForEach() | While():
                    st = self.loop(s, st)
        return st

    def loop(self, s: ForEach | While, st: State) -> State | None:
        model = self.model.loop
        if model is None:
            return st
        entry = st
        for name in assigned(s.body) & st.env.keys():
            entry = entry.assign(name, st.env[name])
        if isinstance(s, ForEach):
            element = next(p.element for p in self.fn.params if p.name == s.items)
            entry = entry.assign(s.var, (0, 2 ** WIDTHS[element] - 1))
        init = {a: st.env[a] for a in model.accs}
        marks = sorted({2**w - 1 for w in WIDTHS.values()} | {m for n in _literals(self.fn) for m in (n, max(n - 1, 0))})

        def turn(now: dict[str, Range]) -> dict[str, Range]:
            start = replace(entry, env={**entry.env, **now})
            if isinstance(s, While):
                self.line = s.line
                self.range(s.c, start)
                start = self.assume(s.c, True, start)
            after = self.block(s.body, start)
            return {a: after.env[a] for a in now} if after else now

        def settle(held: dict[str, Range]) -> dict[str, Range]:
            """A range for each other accumulator that a turn of the loop doesn't leave."""
            now = {**init, **held}
            for i in range(60):
                out = turn(now)
                wider = {a: now[a] if a in held else _join(now[a], out[a]) for a in now}
                if wider == now:
                    break
                if i >= 3:
                    for a in wider:
                        if wider[a] != now[a]:
                            up = next((m for m in marks if m >= wider[a][1]), U64_MAX)
                            wider[a] = (0 if wider[a][0] < now[a][0] else wider[a][0], up)
                now = wider
            else:
                self.refuse("the loop's values don't settle in a range")
            for _ in range(2):  # take back what the jumps gave away
                out = turn(now)
                tight = {a: now[a] if a in held else _join(init[a], out[a]) for a in now}
                again = turn(tight)
                if all(a in held or _join(tight[a], again[a]) == tight[a] for a in tight):
                    now = tight
            return now

        peak, widths, line = self.peak, set(self.widths), s.line
        most_turns = self.max_len if isinstance(s, ForEach) else self.turns(model.measure, st)
        growing: dict[str, int] = {}
        try:
            now = settle({})
        except Unsupported as first:
            steps = {a: e for a, e in zip(model.accs, model.steps) if a in names(e) and _grows(e, a)}
            if not steps:
                raise
            growing = {a: 0 for a in steps}
            for _ in range(8):
                held = {a: (init[a][0], init[a][1] + k * max(most_turns - 1, 0)) for a, k in growing.items()}
                try:
                    now = settle(held)
                    symbolic = replace(entry, env={**entry.env, **now}, facts=frozenset(), alias={})
                    symbolic = self.assume(s.c, True, symbolic) if isinstance(s, While) else symbolic
                    most = {a: max(k, self.growth(steps[a], a, symbolic)) for a, k in growing.items()}
                except Unsupported:
                    raise first from None
                if most == growing:
                    break
                growing = most
            else:
                raise first
            self.needs_length |= isinstance(s, ForEach)
        # Once more in the final state, to record what the port's words have to hold.
        self.peak, self.widths = peak, widths
        turn(now)
        self.line = line
        for a, k in growing.items():
            now[a] = (init[a][0], init[a][1] + k * most_turns)
            if now[a][1] > U64_MAX:
                self.refuse(f"`{a}` can reach {now[a][1]} after {most_turns} "
                            + ("items; pass a smaller --max-len" if isinstance(s, ForEach) else "turns; give narrower types"))
            self.peak = max(self.peak, now[a][1])
            self.growing[a] = (init[a][1], k)
        self.fixed = {a: r for a, r in now.items() if a not in growing and self.fn.kinds[a] == "int"}
        if isinstance(s, While):
            return self.assume(s.c, False, replace(entry, env={**entry.env, **now}))
        return replace(entry, env={**{k: v for k, v in entry.env.items() if k != s.var}, **now})

    def turns(self, measure: Expr, st: State) -> int:
        """The most turns that a `while` can take. The port never computes this, so it may go past its words."""
        match measure:
            case Bin("-", up, down):
                return max(self._range(up, st)[1] - self._range(down, st)[0], 0)
        return self._range(measure, st)[1]

    def growth(self, e: Expr, acc: str, st: State | None) -> int:
        """The most that one turn adds, for a step that `_grows` accepts."""
        if st is None or e == Var(acc):
            return 0
        match e:
            case If(c, t, f):
                return max(self.growth(t, acc, self.assume(c, True, st)), self.growth(f, acc, self.assume(c, False, st)))
            case Bin("+", a, b):
                if acc in names(b):
                    a, b = b, a
                return self.growth(a, acc, st) + self.range(b, st)[1]
        raise AssertionError(e)


def _grows(e: Expr, acc: str) -> bool:
    match e:
        case Var(name):
            return name == acc
        case If(c, t, f):
            return _grows(t, acc) and _grows(f, acc)
        case Bin("+", a, b):
            return (_grows(a, acc) and acc not in names(b)) or (_grows(b, acc) and acc not in names(a))
    return False


def _literals(fn: Function) -> set[int]:
    out: set[int] = set()

    def expr(e: Expr):
        if isinstance(e, Lit):
            out.add(e.value)
        for c in children(e):
            expr(c)

    def stmts(body: tuple[Stmt, ...]):
        for s in body:
            match s:
                case Assign(_, _, v) | Return(_, v):
                    expr(v)
                case IfStmt(_, c, t, f):
                    expr(c), stmts(t), stmts(f)
                case ForEach(_, _, _, b):
                    stmts(b)
                case While(_, c, b):
                    expr(c), stmts(b)

    stmts(fn.body)
    return out


def show(e: Expr) -> str:
    """An expression as the reader of the original would write it."""
    match e:
        case Lit(v) | BoolLit(v):
            return str(v)
        case Var(name):
            return name
        case Len(name):
            return f"len({name})"
        case Bin("min" | "max" as op, a, b):
            return f"{op}({show(a)}, {show(b)})"
        case Bin(op, a, b) | Cmp(op, a, b) | Logic(op, a, b):
            return " ".join([_nested(a), "//" if op == "/" else op, _nested(b)])
        case Not(a):
            return f"not {_nested(a)}"
        case If(c, t, f):
            return f"{_nested(t)} if {show(c)} else {_nested(f)}"
    return "..."


def _nested(e: Expr) -> str:
    text = show(e)
    return text if isinstance(e, (Lit, BoolLit, Var, Len)) or text.startswith(("min(", "max(")) else f"({text})"


def analyse(model: Model, max_len: int = 2**32 - 1) -> Bounds:
    a = Analysis(model, max_len)
    fn = model.function
    env = {p.name: (0, 1 if p.type == "bool" else 2 ** WIDTHS[p.type] - 1) for p in fn.params if not p.is_list}
    st: State | None = State(env)
    if fn.requires:
        a.range(fn.requires, st)
        st = a.assume(fn.requires, True, st)
        if st is None:
            raise Unsupported("no input meets --requires")
    a.block(fn.body, st)
    # Code that can't run is ported too, so its constants also have to fit.
    a.peak = max(a.peak, *_literals(fn), 0)
    if a.peak > U64_MAX:
        raise Unsupported(f"the constant {a.peak} doesn't fit in 64 bits")
    widest = max([WIDTHS[p.element] for p in fn.params if p.type != "bool"], default=8)
    word = next(t for t, w in WIDTHS.items() if w >= widest and a.peak < 2**w)
    widths = sorted((op, k) for op, k in a.widths if k < WIDTHS[word])
    return Bounds(word, a.needs_length, max_len, a.fixed, a.growing, a.result, widths)
