"""Turn a function's statements into its mathematical model, and run that model."""

from __future__ import annotations

from dataclasses import replace

from .ir import (
    Assign, Bin, BoolLit, Cmp, Expr, ForEach, Function, If, IfStmt, Len, Lit, Logic, Loop, LoopCall, Model,
    Not, Return, Stmt, Unsupported, Var, While, always_returns, assigned, may_return, names, size, substitute,
)
from .measure import find

LIMIT = 4000  # nodes; a longer model is no use to a reader or to a prover


def build(fn: Function) -> Model:
    loops: list[Loop] = []
    order = [p.name for p in fn.params]

    def run(stmts: tuple[Stmt, ...], env: dict[str, Expr]) -> Expr:
        """What the function returns if it goes on with `stmts` in the state `env`."""
        for i, s in enumerate(stmts):
            rest = stmts[i + 1:]
            match s:
                case Assign(_, name, value):
                    env = {**env, name: checked(substitute(value, env))}
                case Return(_, value):
                    return checked(substitute(value, env))
                case IfStmt(_, c, then, orelse):
                    test = substitute(c, env)
                    if may_return(then) or may_return(orelse):
                        t = run(then if always_returns(then) else then + rest, env)
                        f = run(orelse if always_returns(orelse) else orelse + rest, env)
                        return checked(If(test, t, f))
                    env = merge(test, step(then, env), step(orelse, env))
                case ForEach(_, var, items, body):
                    accs = sorted(assigned(body) & env.keys())
                    if not accs:
                        continue  # the loop computes nothing that anyone sees
                    inside = {**env, **{a: Var(a) for a in accs}, var: Var(var)}
                    after = step(body, inside)
                    done = run(rest, {k: v for k, v in inside.items() if k != var})
                    steps = [after[a] for a in accs]
                    used = set().union(names(done), *(names(e) for e in steps))
                    params = [p for p in order if p in used]
                    init = [env[a] for a in accs]
                    loops.append(Loop(var, items, params, accs, init, steps, done))
                    return LoopCall(tuple(init), items)
                case While(line, c, body):
                    accs = sorted(assigned(body) & env.keys())
                    inside = {**env, **{a: Var(a) for a in accs}}
                    test, after = checked(substitute(c, inside)), step(body, inside)
                    steps = [after[a] for a in accs]
                    measure = find(test, accs, steps, {a for a in accs if fn.kinds[a] == "int"})
                    if measure is None:
                        raise Unsupported("can't show that this loop ends; its condition alone has to make a variable fall, or "
                                          "the gap between two numbers that it compares with `<` or `<=`", line)
                    done = run(rest, inside)
                    used = set().union(names(done), names(test), *(names(e) for e in steps))
                    params = [p for p in order if p in used]
                    init = [env[a] for a in accs]
                    loops.append(Loop(None, None, params, accs, init, steps, done, test, measure))
                    return LoopCall(tuple(init), None)
        raise AssertionError("the front end checks that every path returns")

    def step(stmts: tuple[Stmt, ...], env: dict[str, Expr]) -> dict[str, Expr]:
        for s in stmts:
            match s:
                case Assign(_, name, value):
                    env = {**env, name: checked(substitute(value, env))}
                case IfStmt(_, c, then, orelse):
                    env = merge(substitute(c, env), step(then, env), step(orelse, env))
        return env

    def merge(test: Expr, a: dict[str, Expr], b: dict[str, Expr]) -> dict[str, Expr]:
        return {k: a[k] if a[k] == b[k] else checked(If(test, a[k], b[k])) for k in a if k in b}

    def checked(e: Expr) -> Expr:
        if size(e) > LIMIT:
            raise Unsupported("the function has too many paths for a readable model; split it")
        return e

    start: dict[str, Expr] = {p.name: Var(p.name) for p in fn.params if not p.is_list}
    top = run(fn.body, start)
    return Model(fn, top, loops[0] if loops else None)


class TooLong(Exception):
    """The run took more turns than its loop's meter allows."""


def evaluate(e: Expr, env: dict[str, object], loop: Loop | None = None):
    """Run the model on naturals, just as AnTT reads it: `-` stops at 0 and `/ 0` gives 0."""
    match e:
        case Lit(v) | BoolLit(v):
            return v
        case Var(name):
            return env[name]
        case Len(name):
            return len(env[name])
        case Bin(op, a, b):
            x, y = evaluate(a, env, loop), evaluate(b, env, loop)
            match op:
                case "+":
                    return x + y
                case "-":
                    return max(x - y, 0)
                case "*":
                    return x * y
                case "/":
                    return x // y if y else 0
                case "%":
                    return x % y if y else x
                case "&":
                    return x & y
                case "|":
                    return x | y
                case "^":
                    return x ^ y
                case "min":
                    return min(x, y)
                case "max":
                    return max(x, y)
        case Cmp(op, a, b):
            x, y = evaluate(a, env, loop), evaluate(b, env, loop)
            return {"<": x < y, "<=": x <= y, "==": x == y, "!=": x != y}[op]
        case Logic(op, a, b):
            x = evaluate(a, env, loop)
            return (x and evaluate(b, env, loop)) if op == "and" else (x or evaluate(b, env, loop))
        case Not(a):
            return not evaluate(a, env, loop)
        case If(c, t, f):
            return evaluate(t if evaluate(c, env, loop) else f, env, loop)
        case LoopCall(args, items):
            state = {p: env[p] for p in loop.params}
            state.update(zip(loop.accs, [evaluate(a, env, loop) for a in args]))
            if items is None:
                # The model counts its turns, so a wrong measure has to give a wrong answer here too.
                for _ in range(evaluate(loop.measure, state, loop) + 1):
                    if not evaluate(loop.test, state, loop):
                        break
                    if loop.meter is not None:
                        loop.meter[0] -= 1
                        if loop.meter[0] < 0:
                            raise TooLong
                    state.update(zip(loop.accs, [evaluate(s, state, loop) for s in loop.steps]))
                return evaluate(loop.done, state, loop)
            for x in env[items]:
                now = {**state, loop.var: x}
                state.update(zip(loop.accs, [evaluate(s, now, loop) for s in loop.steps]))
            return evaluate(loop.done, state, loop)
    raise AssertionError(e)


def call(model: Model, args: list) -> int | bool:
    env = {p.name: a for p, a in zip(model.function.params, args)}
    return evaluate(model.top, env, model.loop)


def turns(model: Model, args: list, most: int) -> int | None:
    """How many turns a call's `while` takes, or None if they are over `most`."""
    meter = [most]
    try:
        call(replace(model, loop=replace(model.loop, meter=meter)), args)
    except TooLong:
        return None
    return most - meter[0]
