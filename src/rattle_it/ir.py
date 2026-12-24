"""The small language that sits between the original source and everything we generate.

One `Function` is read from the original. The AnTT model, the Rattle port and the test
interpreter are all produced from it, so there is one place to get the meaning right.
"""

from __future__ import annotations

from dataclasses import dataclass, field

U64_MAX = 2**64 - 1
WIDTHS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64}


class Unsupported(Exception):
    """The source is outside what we can translate faithfully. We refuse; we never guess."""

    def __init__(self, reason: str, line: int | None = None):
        super().__init__(reason)
        self.reason = reason
        self.line = line

    def __str__(self) -> str:
        return f"line {self.line}: {self.reason}" if self.line else self.reason


# --- expressions -----------------------------------------------------------------------


@dataclass(frozen=True)
class Expr:
    pass


@dataclass(frozen=True)
class Lit(Expr):
    value: int


@dataclass(frozen=True)
class BoolLit(Expr):
    value: bool


@dataclass(frozen=True)
class Var(Expr):
    name: str


@dataclass(frozen=True)
class Len(Expr):
    name: str


@dataclass(frozen=True)
class Bin(Expr):
    """`+ - * / %` (floor, on naturals), `& | ^`, `min`, `max`."""

    op: str
    a: Expr
    b: Expr


@dataclass(frozen=True)
class Cmp(Expr):
    """`< <= == !=` between integers. `>` and `>=` are flipped by the front end."""

    op: str
    a: Expr
    b: Expr


@dataclass(frozen=True)
class Logic(Expr):
    """`and` / `or` between booleans, evaluated left to right."""

    op: str
    a: Expr
    b: Expr


@dataclass(frozen=True)
class Not(Expr):
    a: Expr


@dataclass(frozen=True)
class If(Expr):
    c: Expr
    t: Expr
    e: Expr


@dataclass(frozen=True)
class LoopCall(Expr):
    """The model's call of its loop: `args` for what the loop changes, then the list if it has one."""

    args: tuple[Expr, ...]
    items: str | None


# --- statements ------------------------------------------------------------------------


@dataclass(frozen=True)
class Stmt:
    line: int


@dataclass(frozen=True)
class Assign(Stmt):
    name: str
    value: Expr


@dataclass(frozen=True)
class IfStmt(Stmt):
    c: Expr
    then: tuple[Stmt, ...]
    orelse: tuple[Stmt, ...]


@dataclass(frozen=True)
class Return(Stmt):
    value: Expr


@dataclass(frozen=True)
class ForEach(Stmt):
    var: str
    items: str
    body: tuple[Stmt, ...]


@dataclass(frozen=True)
class While(Stmt):
    c: Expr
    body: tuple[Stmt, ...]


@dataclass(frozen=True)
class Param:
    name: str
    type: str  # u8..u64, bool, or [u8]..[u64]

    @property
    def is_list(self) -> bool:
        return self.type.startswith("[")

    @property
    def element(self) -> str:
        return self.type.strip("[]")


@dataclass
class Function:
    name: str  # as in the original
    params: list[Param]
    body: tuple[Stmt, ...]
    kinds: dict[str, str]  # every scalar variable: "int" or "bool"
    returns: str  # "int" or "bool"
    requires: Expr | None = None
    requires_text: str | None = None


# --- the model -------------------------------------------------------------------------


@dataclass
class Loop:
    """`loop params accs (x :: rest) = loop params steps rest`, and `loop params accs [] = done`.

    The recursion passes the accumulators along just as the original's loop does, so the
    port's invariant is preserved by unfolding one step. No induction is needed.

    A `while` has no list, but a condition and a measure: `loop params accs = loop params steps`
    where the condition holds, and `done` where it doesn't. The measure falls in each turn.
    """

    var: str | None
    items: str | None
    params: list[str]  # parameters of the function that `steps` or `done` mention
    accs: list[str]
    init: list[Expr]
    steps: list[Expr]
    done: Expr
    test: Expr | None = None
    measure: Expr | None = None
    meter: list[int] | None = field(default=None, compare=False)  # turns that a test run may still take


@dataclass
class Model:
    function: Function
    top: Expr
    loop: Loop | None = None


# --- helpers ---------------------------------------------------------------------------


def children(e: Expr) -> tuple[Expr, ...]:
    match e:
        case Bin(_, a, b) | Cmp(_, a, b) | Logic(_, a, b):
            return (a, b)
        case Not(a):
            return (a,)
        case If(c, t, f):
            return (c, t, f)
        case LoopCall(args, _):
            return args
    return ()


def size(e: Expr) -> int:
    return 1 + sum(size(c) for c in children(e))


def names(e: Expr) -> set[str]:
    match e:
        case Var(name) | Len(name):
            return {name}
        case LoopCall(args, items):
            return ({items} if items else set()).union(*(names(a) for a in args))
    return set().union(*(names(c) for c in children(e)))


def substitute(e: Expr, env: dict[str, Expr]) -> Expr:
    match e:
        case Var(name):
            return env.get(name, e)
        case Bin(op, a, b):
            return Bin(op, substitute(a, env), substitute(b, env))
        case Cmp(op, a, b):
            return Cmp(op, substitute(a, env), substitute(b, env))
        case Logic(op, a, b):
            return Logic(op, substitute(a, env), substitute(b, env))
        case Not(a):
            return Not(substitute(a, env))
        case If(c, t, f):
            return If(substitute(c, env), substitute(t, env), substitute(f, env))
    return e


def assigned(stmts: tuple[Stmt, ...]) -> set[str]:
    out: set[str] = set()
    for s in stmts:
        match s:
            case Assign(_, name, _):
                out.add(name)
            case IfStmt(_, _, then, orelse):
                out |= assigned(then) | assigned(orelse)
            case ForEach(_, _, _, body) | While(_, _, body):
                out |= assigned(body)
    return out


def may_return(stmts: tuple[Stmt, ...]) -> bool:
    return any(
        isinstance(s, Return) or (isinstance(s, IfStmt) and (may_return(s.then) or may_return(s.orelse)))
        for s in stmts
    )


def always_returns(stmts: tuple[Stmt, ...]) -> bool:
    return any(
        isinstance(s, Return) or (isinstance(s, IfStmt) and always_returns(s.then) and always_returns(s.orelse))
        for s in stmts
    )
