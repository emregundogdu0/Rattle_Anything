"""Turn a function's statements into its mathematical model, and run that model."""

from __future__ import annotations

from .ir import (
    Assign, Bin, BoolLit, Cmp, Expr, ForEach, Function, If, IfStmt, Len, Lit, Logic, Loop, LoopCall, Model,
    Not, Return, Stmt, Unsupported, Var, always_returns, assigned, may_return, names, size, substitute,
)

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
            for x in env[items]:
                now = {**state, loop.var: x}
                state.update(zip(loop.accs, [evaluate(s, now, loop) for s in loop.steps]))
            return evaluate(loop.done, state, loop)
    raise AssertionError(e)


def call(model: Model, args: list) -> int | bool:
    env = {p.name: a for p, a in zip(model.function.params, args)}
    return evaluate(model.top, env, model.loop)
