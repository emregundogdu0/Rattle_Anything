"""Write the model (AnTT), the port (Rattle), its loop invariant, and the test programs."""

from __future__ import annotations

from .ir import (
    Assign, Bin, BoolLit, Cmp, Expr, ForEach, Function, If, IfStmt, Len, Lit, Logic, LoopCall, Model, Not,
    Return, Stmt, Var, While, always_returns, assigned, children,
)
from .ranges import Bounds, show

RATTLE_REV = "3237c1496bb7566637d2bacf51c67d8c984d4e56"

IMPORTS = """from Prim.Native.Nat use bit_and, bit_or, bit_xor, max, min, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌
from native.Bool use eqb, leb, ltb
from native.List use length
from std.Bool use Bool, cond, false, not, true, ◌&&◌, ◌||◌
from std.List use List, [], ◌∷◌
"""


# --- the model, in AnTT ----------------------------------------------------------------


def antt(e: Expr, fn: str, nested: bool = False) -> str:
    def arg(x: Expr) -> str:
        return antt(x, fn, True)

    match e:
        case Lit(v):
            return str(v)
        case BoolLit(v):
            return "true" if v else "false"
        case Var(name):
            return name
        case Len(name):
            text = f"length {name}"
        case Bin("&" | "|" | "^" as op, a, b):
            text = f"{ {'&': 'bit_and', '|': 'bit_or', '^': 'bit_xor'}[op] } {arg(a)} {arg(b)}"
        case Bin("min" | "max" as op, a, b):
            text = f"{op} {arg(a)} {arg(b)}"
        case Bin(op, a, b):
            text = f"{arg(a)} {op} {arg(b)}"
        case Cmp("!=", a, b):
            text = f"not (eqb {arg(a)} {arg(b)})"
        case Cmp(op, a, b):
            text = f"{ {'<': 'ltb', '<=': 'leb', '==': 'eqb'}[op] } {arg(a)} {arg(b)}"
        case Logic(op, a, b):
            text = f"{arg(a)} {'&&' if op == 'and' else '||'} {arg(b)}"
        case Not(a):
            text = f"not {arg(a)}"
        case If(c, t, f):
            text = f"cond {arg(c)} {arg(t)} {arg(f)}"
        case _:
            raise AssertionError(e)
    return f"({text})" if nested else text


def _type(fn: Function, name: str) -> str:
    for p in fn.params:
        if p.name == name:
            return "List ℕ" if p.is_list else "Bool" if p.type == "bool" else "ℕ"
    return "Bool" if fn.kinds[name] == "bool" else "ℕ"


def _loop_call(model: Model, args: list[str], items: str | None) -> str:
    return " ".join([f"{model.function.name}_loop", *args, *([items] if items else [])])


def specs(model: Model, origin: str) -> str:
    fn, loop = model.function, model.loop
    out = "Bool" if fn.returns == "bool" else "ℕ"
    lines = [f"-- The meaning of `{fn.name}` in {origin}, written by rattle-it from its source. Don't edit it:",
             "-- `rattle-it port` compared this text with the original; evidence.json says how far.", "", IMPORTS]
    if loop and loop.items is None:
        lines += _turns(model, out)
    elif loop:
        types = [_type(fn, n) for n in [*loop.params, *loop.accs]]
        name = f"{fn.name}_loop"
        head = " ".join([name, *loop.params, *loop.accs])
        steps = " ".join([name, *loop.params, *(antt(e, fn.name, True) for e in loop.steps), "rest"])
        lines += [f"abbrev pub {name} : {' → '.join([*types, 'List ℕ', out])}",
                  f"{head} [] = {antt(loop.done, fn.name)}",
                  f"{head} ({loop.var} ∷ rest) = {steps}", ""]
    types = [_type(fn, p.name) for p in fn.params]
    lines += [f"abbrev pub {fn.name}_model : {' → '.join([*types, out])}",
              f"{' '.join([fn.name + '_model', *(p.name for p in fn.params)])} = {_top(model)}", ""]
    return "\n".join(lines)


def _turns(model: Model, out: str) -> list[str]:
    """A `while` in the model. AnTT's recursion is structural, so it is on how many turns are left.

    That count is only how the loop is defined. It stays shut, and the two lemmas say all that
    there is to know about it: what a turn does, and what the loop ends with. Our own names have
    a `-` in them, since no variable of the original does.
    """
    fn, loop = model.function, model.loop
    names = [*loop.params, *loop.accs]
    turns, name, state = f"{fn.name}_turns", f"{fn.name}_loop", " ".join(names)
    test, done = antt(loop.test, fn.name, True), antt(loop.done, fn.name)
    measure, count = antt(loop.measure, fn.name), antt(loop.measure, fn.name, True)
    after = " ".join([*loop.params, *(antt(e, fn.name, True) for e in loop.steps)])
    fewer = antt(_after(loop.measure, dict(zip(loop.accs, loop.steps))), fn.name, True)
    values = " ".join(f"({n} : {_type(fn, n)})" for n in names)
    types = " → ".join([*(_type(fn, n) for n in names), out])
    least = ", bit_and-le_left, bit_and-le_right" if any(_has(e, "&") for e in loop.steps) else ""
    return [
        "from Prim.Native.Nat use suc, zero, ◌<◌", "from std.Path use ◌≡◌",
        *(["from native.Bits use bit_and-le_left, bit_and-le_right"] if least else []), "",
        "-- `turns-left` counts down. It starts high enough, since each turn makes this smaller:",
        f"-- {measure}",
        f"abbrev {turns} : ℕ → {types}",
        f"{turns} zero {state} = {done}",
        f"{turns} (suc turns-left) {state} = cond {test} ({turns} turns-left {after}) {antt(loop.done, fn.name, True)}", "",
        f"unfoldable pub {name} : {types}",
        f"{name} {state} = {turns} (suc {count}) {state}", "",
        f"{turns}-agree : (turns-m turns-n : ℕ) {values} → {measure} < turns-m → {measure} < turns-n",
        f"    → {turns} turns-m {state} ≡ {turns} turns-n {state}",
        f"{turns}-agree zero turns-n {state} below-m below-n = grind",
        f"{turns}-agree (suc turns-m) zero {state} below-m below-n = grind",
        f"{turns}-agree (suc turns-m) (suc turns-n) {state} below-m below-n = grind ({turns}-agree turns-m turns-n {after}{least})", "",
        "-- While the condition holds, the loop goes on with what one turn makes of its variables.",
        f"pub {name}-turn : {values} → {test} ≡ true → {name} {state} ≡ {name} {after}",
        f"unfolding {name}",
        f"{name}-turn {state} still-on = grind ({turns}-agree {count} (suc {fewer}) {after}{least})", "",
        "-- Once it doesn't, the function ends with this.",
        f"pub {name}-done : {values} → {test} ≡ false → {name} {state} ≡ {done}",
        f"unfolding {name}",
        f"{name}-done {state} now-off = grind", ""]


def _after(e: Expr, turn: dict[str, Expr]) -> Expr:
    from .ir import substitute

    return substitute(e, turn)


def _has(e: Expr, op: str) -> bool:
    return (isinstance(e, Bin) and e.op == op) or any(_has(c, op) for c in children(e))


def _top(model: Model) -> str:
    fn = model.function

    def go(e: Expr, nested: bool) -> str:
        match e:
            case LoopCall(args, items):
                text = _loop_call(model, [*model.loop.params, *(antt(a, fn.name, True) for a in args)], items)
            case If(c, t, f):
                text = f"cond {antt(c, fn.name, True)} {go(t, True)} {go(f, True)}"
            case _:
                return antt(e, fn.name, nested)
        return f"({text})" if nested else text

    return go(model.top, False)


def requires_clauses(model: Model, bounds: Bounds) -> list[str]:
    fn, out = model.function, []
    if fn.requires:
        out.append(f"requires given {{ {antt(fn.requires, fn.name, True)} ≡ true }}")
    if bounds.needs_length:
        out += [f"requires {p.name}_length {{ length {p.name}.now ≤ {bounds.max_len} }}" for p in fn.params if p.is_list]
    return out


def contract(model: Model, bounds: Bounds) -> list[str]:
    fn = model.function
    args = [f"{p.name}.now" if p.is_list else p.name for p in fn.params]
    return [*requires_clauses(model, bounds), f"ensures {{ result ≡ specs.{fn.name}_model {' '.join(args)} }}"]


# --- the port --------------------------------------------------------------------------


class Port:
    """The body, statement by statement as in the original. Rust and Rattle read it alike."""

    def __init__(self, model: Model, bounds: Bounds):
        self.model, self.fn, self.word = model, model.function, bounds.word
        self.narrow = {p.name for p in self.fn.params if not p.is_list and p.type not in ("bool", self.word)}
        if model.loop and model.loop.items and next(p.element for p in self.fn.params if p.name == model.loop.items) != self.word:
            self.narrow.add(model.loop.var)
        self.temps = 0
        self.typed = False

    def signature(self) -> str:
        params = ", ".join(f"{p.name}: {'&' if p.is_list else ''}{p.type}" for p in self.fn.params)
        return f"pub fn {self.fn.name}({params}) -> {'bool' if self.fn.returns == 'bool' else self.word}"

    def expr(self, e: Expr, nested: bool = False) -> str:
        go = lambda x: self.expr(x, True)
        match e:
            case Lit(v):
                return f"{v}{self.word}" if self.typed else str(v)
            case BoolLit(v):
                return "true" if v else "false"
            case Var(name):
                return (f"({name} as {self.word})" if nested else f"{name} as {self.word}") if name in self.narrow else name
            case Len(name):
                text = f"{name}.len() as {self.word}"
            case Bin("min" | "max" as op, a, b):
                x, y = self.fresh("left"), self.fresh("right")
                pick = (x, y) if op == "min" else (y, x)
                text = (f"{{ let {x}: {self.word} = {self.expr(a)}; let {y}: {self.word} = {self.expr(b)}; "
                        f"if {x} <= {y} {{ {pick[0]} }} else {{ {pick[1]} }} }}")
            case Bin(op, a, b):
                text = f"{go(a)} {op} {go(b)}"
            case Cmp(op, a, b):
                # Between constants alone, both languages would settle on i32.
                before, self.typed = self.typed, not (_has_type(a) or _has_type(b))
                text = f"{go(a)} {op} {go(b)}"
                self.typed = before
            case Logic(op, a, b):
                text = f"{go(a)} {'&&' if op == 'and' else '||'} {go(b)}"
            case Not(a):
                return f"!{go(a)}"
            case If(c, t, f):
                text = f"if {self.expr(c)} {{ {self.expr(t)} }} else {{ {self.expr(f)} }}"
            case _:
                raise AssertionError(e)
        return f"({text})" if nested else text

    def fresh(self, stem: str) -> str:
        while True:
            self.temps += 1
            name = f"{stem}_{self.temps}"
            if name not in self.fn.kinds and all(name != p.name for p in self.fn.params):
                return name

    def body(self) -> list[str]:
        fn = self.fn
        self.mutable = _reassigned(fn.body)
        declared = {p.name for p in fn.params}
        lines, _ = self.block(fn.body, declared, 1, True)
        return lines

    def block(self, stmts, declared: set[str], depth: int, tail: bool) -> tuple[list[str], set[str]]:
        pad, out = "    " * depth, []
        for i, s in enumerate(stmts):
            last = tail and i == len(stmts) - 1
            match s:
                case Assign(_, name, value):
                    if name in declared:
                        out.append(f"{pad}{name} = {self.expr(value)};")
                    else:
                        kind = "bool" if self.fn.kinds[name] == "bool" else self.word
                        mut = "mut " if name in self.mutable else ""
                        out.append(f"{pad}let {mut}{name}: {kind} = {self.expr(value)};")
                        declared = declared | {name}
                case Return(_, value):
                    out.append(f"{pad}{self.expr(value)}" if last else f"{pad}return {self.expr(value)};")
                case IfStmt(_, c, then, orelse):
                    # A variable that both sides define has to live outside them.
                    after = _defined(then, orelse) - declared
                    for name in sorted(after):
                        kind, zero = ("bool", "false") if self.fn.kinds[name] == "bool" else (self.word, "0")
                        out.append(f"{pad}let mut {name}: {kind} = {zero};")
                    declared = declared | after
                    ends = last and always_returns((s,))
                    t, _ = self.block(then, declared, depth + 1, ends)
                    f, _ = self.block(orelse, declared, depth + 1, ends)
                    out += [f"{pad}if {self.expr(c)} {{", *t]
                    if f:
                        out += [f"{pad}}} else {{", *f]
                    out.append(f"{pad}}}")
                case ForEach(_, var, items, body):
                    if self.model.loop is None:
                        continue
                    inner, _ = self.block(body, declared | {var}, depth + 1, False)
                    out += [f"{pad}for &{var} in {items} {{", *inner, f"{pad}}}"]
                case While(_, c, body):
                    inner, _ = self.block(body, declared, depth + 1, False)
                    out += [f"{pad}'turns: while {self.expr(c)} {{", *inner, f"{pad}}}"]
        return out, declared


def _has_type(e: Expr) -> bool:
    match e:
        case Var() | Len() | Bin("min" | "max", _, _):
            return True
        case Bin(_, a, b) | If(_, a, b):
            return _has_type(a) or _has_type(b)
    return False


def _defined(then, orelse) -> set[str]:
    if always_returns(then):
        return assigned(orelse) if not always_returns(orelse) else set()
    return assigned(then) if always_returns(orelse) else assigned(then) & assigned(orelse)


def _reassigned(stmts) -> set[str]:
    seen: list[str] = []
    out: set[str] = set()

    def go(body, looping: bool):
        for s in body:
            match s:
                case Assign(_, name, _):
                    if name in seen:
                        out.add(name)
                    seen.append(name)
                case IfStmt(_, _, t, f):
                    go(t, looping), go(f, looping)
                case ForEach(_, _, _, b) | While(_, _, b):
                    go(b, True)

    go(stmts, False)
    return out


def rattle(model: Model, bounds: Bounds, origin: str) -> str:
    port = Port(model, bounds)
    fn = model.function
    lines = [f"//! `{fn.name}` from {origin}, ported by rattle-it.",
             "//! Its contract is the whole function: `result` equals the model in `specs/Lib.antt`.", "",
             '#![targets("x86_64-linux")]', "", "#[total]", port.signature(),
             *(f"    {c}" for c in contract(model, bounds)), "{", *port.body(), "}", ""]
    return "\n".join(lines)


def rust(model: Model, bounds: Bounds) -> str:
    """The same body without its contract, for rustc. It tests the port and proves nothing."""
    port = Port(model, bounds)
    return "\n".join(["#[allow(unused, unused_parens, unused_braces, clippy::all)]", port.signature(), "{", *port.body(), "}", ""])


def rust_arm(model: Model) -> str:
    """One call of the port, reading its arguments from `words`."""
    reads = []
    for p in model.function.params:
        word = "words.next().unwrap()"
        if p.is_list:
            reads.append(f"&{word}.split(',').filter(|s| *s != \"-\").map(|s| s.parse::<{p.element}>().unwrap()).collect::<Vec<_>>()")
        else:
            reads.append(f"{word}.parse::<{p.type}>().unwrap()")
    return f"{model.function.name}({', '.join(reads)}).to_string()"


# --- proofs and the build --------------------------------------------------------------


def invariants(model: Model, bounds: Bounds) -> str | None:
    fn, loop = model.function, model.loop
    if loop is None:
        return None
    from .ir import LoopCall as Call

    def initial(e: Expr) -> list[Expr]:
        match e:
            case Call(args, _):
                return list(args)
            case If(_, t, f):
                return initial(t) or initial(f)
        return []

    is_list = {p.name for p in fn.params if p.is_list}
    now = {n: f"now.{n}.now" if n in is_list else f"now.{n}" for n in [p.name for p in fn.params]}
    params = [now[p] for p in loop.params]
    items = now.get(loop.items)
    left = _loop_call(model, [*params, *(f"now.{a}" for a in loop.accs)], items and f"now.{loop.var}-iterator")
    start = [antt(e, fn.name, True) if not _params(e) else _with_now(e, fn, now) for e in loop.init]
    right = _loop_call(model, [*params, *start], items)
    parts = [f"{left} ≡ {right}"]
    for a, (low, high) in bounds.fixed.items():
        if high < 2 ** int(bounds.word[1:]) - 1:
            parts.append(f"now.{a} ≤ {high}")
        if low > 0:
            parts.append(f"{low} ≤ now.{a}")
    if items:
        to_go, in_all = f"length now.{loop.var}-iterator", f"length {items}"
    else:
        at_head = {**now, **{a: f"now.{a}" for a in loop.accs}}
        to_go = _with_now(loop.measure, fn, at_head)
        in_all = _with_now(_after(loop.measure, dict(zip(loop.accs, loop.init))), fn, now)
    for a, (first, k) in bounds.growing.items():
        start_at = f"{first} + " if first else ""
        parts.append(f"now.{a} + {k} * {to_go} ≤ {start_at}{k} * {in_all}")
    if bounds.needs_length:
        parts += [f"length {now[p.name]} ≤ {bounds.max_len}" for p in fn.params if p.is_list and items in (None, now[p.name])]
    clause = parts[0] if len(parts) == 1 else " × ".join(f"({p})" for p in parts)
    if items:
        kept, fields = "unfolding it once", f"  loop-{loop.var} = λ now. {clause};"
    else:
        # A measure sees a `&` parameter as the list itself.
        plain = _with_now(loop.measure, fn, {n: f"now.{n}" for n in at_head}).removeprefix("(").removesuffix(")")
        kept, fields = f"`{fn.name}_loop-turn`", f"  turns = λ now. {clause};\n  turns-measure = λ now. {plain};"
    return f"""from RattleGenerated.Prelude use ThisTarget
mod invariants ⦃this_target : ThisTarget⦄ where

-- The loop still has to compute what the model computes from here on. One turn of the loop is
-- one step of `{fn.name}_loop`, so this is kept by {kept}.

from Rattle.{fn.name}.crate.given use {fn.name}-given
from Rattle.{fn.name}.specs use {fn.name}_loop
{IMPORTS.replace("◌/◌", "◌/◌, ◌≤◌", 1)}from std.Path use ◌≡◌

abbrev pub {fn.name} {{𝓁}} : {fn.name}-given {{𝓁, _}}
{fn.name} = record {{
{fields}
}}
"""


def _params(e: Expr) -> bool:
    from .ir import names

    return bool(names(e))


def _with_now(e: Expr, fn: Function, now: dict[str, str]) -> str:
    from .ir import substitute

    renamed = substitute(e, {n: Var(t) for n, t in now.items()})
    return antt(_lens(renamed, now), fn.name, True)


def _lens(e: Expr, now: dict[str, str]) -> Expr:
    match e:
        case Len(name):
            return Len(now[name])
        case Bin(op, a, b):
            return Bin(op, _lens(a, now), _lens(b, now))
        case Cmp(op, a, b):
            return Cmp(op, _lens(a, now), _lens(b, now))
        case Logic(op, a, b):
            return Logic(op, _lens(a, now), _lens(b, now))
        case Not(a):
            return Not(_lens(a, now))
        case If(c, t, f):
            return If(_lens(c, now), _lens(t, now), _lens(f, now))
    return e


def proofs(model: Model, bounds: Bounds) -> str:
    head = "from RattleGenerated.Prelude use ThisTarget\nmod proofs ⦃this_target : ThisTarget⦄ where\n\n"
    note = "-- Rattle tries this on each goal. If the build leaves one open, answer it here by its name.\n"
    if not bounds.widths and not (model.loop and model.loop.items is None):
        return f"{head}{note}pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n"
    imports, notes, rules = "", "", []
    if model.loop and model.loop.items is None:
        name = f"{model.function.name}_loop"
        rules = [f"{name}-turn", f"{name}-done"]
        imports = f"from Rattle.{model.function.name}.specs use {', '.join(rules)}\n"
    needed = [({"|": "bit_or", "^": "bit_xor"}[op], k) for op, k in bounds.widths]
    used = sorted({f for f, _ in needed})
    lemmas = "\n".join(f"""pub {f}-fits-{k} : (a b : ℕ) → a < 2 ^ {k} → b < 2 ^ {k} → {f} a b < 2 ^ {k}
{f}-fits-{k} = {f}-lt-two-pow {k}
""" for f, k in needed)
    if needed:
        imports = f"""from Prim.Native.Nat use {', '.join(used)}, ℕ, ◌<◌, ◌^◌
from Rattle.core.specs.Lemmas.Auto use auto
from native.Bits use {', '.join(f"{f}-lt-two-pow" for f in used)}
{imports}"""
        notes = f"-- `auto` has this for every width, but doesn't try one that the goal never mentions.\n{lemmas}\n"
    else:
        imports = f"from Rattle.core.specs.Lemmas.Auto use auto\n{imports}"
    rules += [f"{f}-fits-{k}" for f, k in needed]
    return f"{head}{imports}\n{notes}{note}pub ruleset default_tactic = (auto, {', '.join(rules)})\n"


def bazel(fn: Function) -> dict[str, str]:
    return {
        "BUILD.bazel": f'load("@rattle//bazel:rules.bzl", "rattle_library")\n\nrattle_library(name = "{fn.name}")\n',
        "MODULE.bazel": '"""Set `path` to the `rattle` folder of a built checkout of anthropics/rattle\n'
                        f'at {RATTLE_REV}."""\n\n'
                        'bazel_dep(name = "rattle")\nlocal_path_override(\n    module_name = "rattle",\n    path = "../rattle/rattle",\n)\n',
        ".bazelversion": "9.3.1\n",
    }


# --- cases for AnTT's kernel -----------------------------------------------------------


def antt_value(v) -> str:
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    return "(" + " ∷ ".join([*map(str, v), "[]"]) + ")" if v else "[]"


def cases(model: Model, rows: list[tuple[list, object]]) -> str:
    """Theorems `model args ≡ answer`, each by computation, with the original's own answers."""
    name = f"{model.function.name}_model"
    shut = f"{model.function.name}_loop" if model.loop and model.loop.items is None else None
    lines = ["-- What the original returned, as theorems about the model. AnTT's kernel computes each one.", "",
             f"from rattle_it.Model use {', '.join(filter(None, [name, shut]))}", "from Prim.Native.Nat use ℕ", "from std.Bool use false, true",
             "from std.List use [], ◌∷◌", "from std.Path use refl, ◌≡◌", ""]
    for i, (args, answer) in enumerate(rows):
        lines += [f"pub case_{i} : {name} {' '.join(map(antt_value, args))} ≡ {antt_value(answer)}",
                  *([f"unfolding {shut}"] if shut else []), f"case_{i} = refl", ""]
    return "\n".join(lines)


__all__ = ["antt", "bazel", "cases", "contract", "invariants", "proofs", "rattle", "rust", "rust_arm", "show", "specs"]
