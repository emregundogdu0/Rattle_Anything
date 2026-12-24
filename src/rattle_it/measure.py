"""Find a number that falls in every turn of a `while` loop, which shows that the loop ends.

Rattle wants such a measure, and the model counts its turns by it. It has to fall by what the
loop's condition says alone, for all naturals, since the model's lemmas are about all of them.
Nothing rests on this search. If it were wrong, Rattle would reject the port.
"""

from __future__ import annotations

from .ir import Bin, BoolLit, Cmp, Expr, If, Lit, Logic, Not, Var, children, names, substitute

Facts = frozenset  # of (op, a, b), with op one of < <= !=
PATHS = 256


def find(test: Expr, accs: list[str], steps: list[Expr], ints: set[str]) -> Expr | None:
    """An expression over the loop's variables that is smaller after a turn, or None."""
    turn = dict(zip(accs, steps))
    moved = [a for a in accs if a in ints and turn[a] != Var(a)]
    tries: list[tuple[Expr, Expr | None]] = [(Var(a), None) for a in moved]
    for facts in _facts(test, True):
        for op, a, b in sorted(facts, key=repr):
            if op != "!=" and names(a) & set(moved):
                tries.append((b if op == "<" else Bin("+", b, Lit(1)), a))
    tries += [(Bin("+", Var(a), Var(b)), None) for i, a in enumerate(moved) for b in moved[i + 1:]]
    for up, down in dict.fromkeys(tries):
        paths = _paths(test, turn, up, down)
        if paths is not None and all(_falls(up, down, up_, down_, facts) for facts, (up_, down_) in paths):
            return up if down is None else Bin("-", up, down)
    return None


def _falls(up: Expr, down: Expr | None, up_: Expr, down_: Expr | None, facts: Facts) -> bool:
    """Whether `up_ - down_` is below `up - down`, which is above 0 where there is a `down`."""
    if down is None:
        return _less(up_, up, facts)
    return (_most(up_, up, facts) and _less(down, down_, facts)) or (_less(up_, up, facts) and _most(down, down_, facts))


def _facts(c: Expr, truth: bool) -> list[Facts]:
    """What may hold where `c` came out as `truth`: one set for each way there."""
    match c:
        case BoolLit(v):
            return [frozenset()] if v == truth else []
        case Not(a):
            return _facts(a, not truth)
        case Logic(op, a, b):
            if (op == "and") == truth:
                return [x | y for x in _facts(a, truth) for y in _facts(b, truth)]
            return _facts(a, truth) + _facts(b, truth)
        case Cmp("==", a, b) if truth:
            return [frozenset({("<=", a, b), ("<=", b, a)})]
        case Cmp("==" | "!=", a, b):
            if (c.op == "!=") == truth:
                return [frozenset({("!=", a, b), ("!=", b, a)})]
            return _facts(Cmp("==", a, b), True)
        case Cmp(op, a, b):
            return [frozenset({(op, a, b) if truth else ("<=" if op == "<" else "<", b, a)})]
    return [frozenset()]


def _paths(test: Expr, turn: dict[str, Expr], up: Expr, down: Expr | None) -> list | None:
    """Each way through a turn: what holds on it, and the measure's two parts after it. None if there are too many."""
    after = [substitute(e, turn) if e else None for e in (up, down)]
    todo, out = [(facts, after) for facts in _facts(test, True)], []
    while todo:
        if len(todo) + len(out) > PATHS:
            return None
        facts, parts = todo.pop()
        c = next((c for e in parts if e for c in _tests(e)), None)
        if c is None:
            out.append((facts, parts))
            continue
        for truth in (True, False):
            chosen = [_choose(e, c, truth) if e else None for e in parts]
            todo += [(facts | more, chosen) for more in _facts(c, truth)]
    return out


def _tests(e: Expr):
    if isinstance(e, If):
        yield e.c
    for c in children(e):
        yield from _tests(c)


def _choose(e: Expr, c: Expr, truth: bool) -> Expr:
    match e:
        case If(test, t, f) if test == c:
            return _choose(t if truth else f, c, truth)
        case If(test, t, f):
            return If(_choose(test, c, truth), _choose(t, c, truth), _choose(f, c, truth))
        case Bin(op, a, b):
            return Bin(op, _choose(a, c, truth), _choose(b, c, truth))
        case Cmp(op, a, b):
            return Cmp(op, _choose(a, c, truth), _choose(b, c, truth))
        case Logic(op, a, b):
            return Logic(op, _choose(a, c, truth), _choose(b, c, truth))
        case Not(a):
            return Not(_choose(a, c, truth))
    return e


def _least(e: Expr, facts: Facts) -> int:
    """A number that `e` is never below. Naturals only: `-` stops at 0, and `/ 0` is 0."""
    known = max((a.value + (op == "<") for op, a, b in facts if b == e and op != "!=" and isinstance(a, Lit)), default=0)
    if ("!=", e, Lit(0)) in facts or any(op == "<" and b == e for op, _, b in facts):
        known = max(known, 1)
    match e:
        case Lit(v):
            return v
        case Bin("+", a, b):
            return max(known, _least(a, facts) + _least(b, facts))
        case Bin("*", a, b):
            return max(known, _least(a, facts) * _least(b, facts))
        case Bin("/", a, Lit(k)) if k:
            return max(known, _least(a, facts) // k)
        case Bin("max" | "|", a, b):
            return max(known, _least(a, facts), _least(b, facts))
        case Bin("min", a, b) | If(_, a, b):
            return max(known, min(_least(a, facts), _least(b, facts)))
    return known


def _half(e: Expr) -> tuple[Expr, Expr, int] | None:
    """`(a + b + n) // 2`, the middle of two bounds, as a binary search takes it."""
    def terms(e: Expr) -> list[Expr]:
        return terms(e.a) + terms(e.b) if isinstance(e, Bin) and e.op == "+" else [e]

    found = terms(e.a)
    rest = [t for t in found if not isinstance(t, Lit)]
    return (*rest, sum(t.value for t in found if isinstance(t, Lit))) if len(rest) == 2 else None


def _less(x: Expr, y: Expr, facts: Facts, depth: int = 5) -> bool:
    if ("<", x, y) in facts or (isinstance(x, Lit) and x.value < _least(y, facts)):
        return True
    if depth == 0:
        return False
    less, most = (lambda a, b: _less(a, b, facts, depth - 1)), (lambda a, b: _most(a, b, facts, depth - 1))
    match x:
        case Bin("-", a, b) if _least(b, facts) and _least(y, facts) and most(a, y):
            return True
        case Bin("/", a, b) if _least(b, facts) >= 2 and _least(y, facts) and most(a, y):
            return True
        case Bin("/", _, Lit(2)) if (half := _half(x)):
            # (a + b + n) // 2 < y  where  a + b + n < 2 * y
            a, b, n = half
            if most(a, y) and most(b, y) and less(a, y) + less(b, y) > n:
                return True
        case Bin("%", _, b) if _least(b, facts) and most(b, y):
            return True
        case Bin("-" | "/" | "%", a, _) if less(a, y):
            return True
        case Bin("&" | "min", a, b) if less(a, y) or less(b, y):
            return True
        case Bin("max", a, b) if less(a, y) and less(b, y):
            return True
    match y:
        case Bin("/", _, Lit(2)) if (half := _half(y)):
            a, b, n = half
            return most(x, a) and most(x, b) and less(x, a) + less(x, b) + n >= 2
        case Bin("+", a, b):
            if less(x, a) or less(x, b) or (most(x, a) and _least(b, facts)) or (most(x, b) and _least(a, facts)):
                return True
            if isinstance(x, Bin) and x.op == "+":
                return any((less(p, a) and most(q, b)) or (most(p, a) and less(q, b)) for p, q in ((x.a, x.b), (x.b, x.a)))
        case Bin("*", a, b):
            return any(most(x, p) and _least(q, facts) >= 2 and bool(_least(p, facts)) for p, q in ((a, b), (b, a)))
        case Bin("max", a, b):
            return less(x, a) or less(x, b)
        case Bin("min", a, b):
            return less(x, a) and less(x, b)
    return False


def _most(x: Expr, y: Expr, facts: Facts, depth: int = 5) -> bool:
    if x == y or ("<=", x, y) in facts or (isinstance(x, Lit) and x.value <= _least(y, facts)):
        return True
    if depth == 0:
        return False
    if _less(x, y, facts, depth - 1):
        return True
    most = lambda a, b: _most(a, b, facts, depth - 1)
    match x:
        case Bin("+", a, Lit(1)) if _less(a, y, facts, depth - 1):
            return True
        case Bin("/", _, Lit(2)) if (half := _half(x)):
            a, b, n = half
            if most(a, y) and most(b, y) and _less(a, y, facts, depth - 1) + _less(b, y, facts, depth - 1) + 1 >= n:
                return True
        case Bin("-" | "/" | "%", a, _) if most(a, y):
            return True
        case Bin("&" | "min", a, b) if most(a, y) or most(b, y):
            return True
        case Bin("max", a, b) if most(a, y) and most(b, y):
            return True
    match y:
        case Bin("+", a, b):
            if most(x, a) or most(x, b):
                return True
            if isinstance(x, Bin) and x.op == "+":
                return any(most(p, a) and most(q, b) for p, q in ((x.a, x.b), (x.b, x.a)))
        case Bin("/", _, Lit(2)) if (half := _half(y)):
            return most(x, half[0]) and most(x, half[1])
        case Bin("*", a, b):
            return any(most(x, p) and bool(_least(q, facts)) for p, q in ((a, b), (b, a)))
        case Bin("max" | "|", a, b):
            return most(x, a) or most(x, b)
        case Bin("min", a, b):
            return most(x, a) and most(x, b)
    return False
