"""Read one Python function into the IR, or refuse with the line and the reason."""

from __future__ import annotations

import ast
import re

from .ir import (
    WIDTHS, Assign, Bin, BoolLit, Cmp, Expr, ForEach, Function, If, IfStmt, Len, Lit, Logic, Not,
    Param, Return, Stmt, Unsupported, Var, While, always_returns, may_return, names,
)

# Words that mean something in Rattle, in Rust, or in a clause or model that we write.
RESERVED = set(
    """as async await box break const continue crate do dyn else enum extern false final fn for ghost if impl
    in let loop macro match mod move mut override priv pub ref return self Self static struct super trait true
    try type typeof union unsafe unsized use virtual where while yield requires ensures result specs types
    contracts abbrev axiom coe com data deriving elim fcoe from hcom infix infixl infixr instance module mutual
    open package record ruleset syntax tcoe tt unfold unfolding unfoldable absurd
    bit_and bit_or bit_xor cond drop eqb inl inr leb length ltb max min not now pos refl rest suc take zero
    usize u8 u16 u32 u64 bool panic panics partial total terminates""".split()
)
BUILTINS = {"min", "max", "len", "int", "bool"}
BIN = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "/", ast.Mod: "%",
       ast.BitAnd: "&", ast.BitOr: "|", ast.BitXor: "^"}


def functions(tree: ast.Module) -> list[ast.FunctionDef]:
    return [n for n in tree.body if isinstance(n, ast.FunctionDef)]


def _constants(tree: ast.Module) -> dict[str, int]:
    """Module constants: bound once in the whole file, at the top level, to an integer literal."""
    bound: dict[str, int] = {}
    for node in ast.walk(tree):
        found: list[str] = []
        if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
            found = [node.id]
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            found = [node.name]
        elif isinstance(node, (ast.Global, ast.Nonlocal)):
            found = node.names * 2  # someone may rebind it
        elif isinstance(node, ast.alias):
            found = [(node.asname or node.name).split(".")[0]]
        for name in found:
            bound[name] = bound.get(name, 0) + 1
    out = {}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            target, value = node.targets[0], node.value
        elif isinstance(node, ast.AnnAssign) and node.value:
            target, value = node.target, node.value
        else:
            continue
        if (isinstance(target, ast.Name) and bound[target.id] == 1
                and isinstance(value, ast.Constant) and type(value.value) is int and value.value >= 0):
            out[target.id] = value.value
    return out


def _module_names(tree: ast.Module) -> set[str]:
    names = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    names |= {n.name for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.AsyncFunctionDef))}
    names |= {(a.asname or a.name).split(".")[0] for a in ast.walk(tree) if isinstance(a, ast.alias)}
    return names | {a.arg for a in ast.walk(tree) if isinstance(a, ast.arg)}


class Reader:
    def __init__(self, tree: ast.Module, node: ast.FunctionDef, types: dict[str, str], default_int: str):
        self.node = node
        self.types = types
        self.default_int = default_int
        self.constants = _constants(tree)
        self.shadowed = BUILTINS & _module_names(tree)
        self.star_import = any(isinstance(n, ast.ImportFrom) and any(a.name == "*" for a in n.names)
                               for n in ast.walk(tree))
        self.names: dict[str, str] = {}  # original name -> ours
        self.kinds: dict[str, str] = {}
        self.lists: dict[str, Param] = {}

    # names

    def _fresh(self, name: str) -> str:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
            raise Unsupported(f"the name `{name}` isn't plain ASCII")
        out = name.lower() if name.lower() not in self.names.values() else f"{name.lower()}_v"
        if out.startswith("_"):
            out = "v" + out
        while out in RESERVED or out in self.names.values() or out == self.node.name:
            out += "_v"
        return out

    def _bind(self, name: str, kind: str, line: int) -> str:
        if name in self.lists:
            raise Unsupported(f"`{name}` is a list parameter and is assigned", line)
        if name not in self.names:
            self.names[name] = self._fresh(name)
        ours = self.names[name]
        if self.kinds.setdefault(ours, kind) != kind:
            raise Unsupported(f"`{name}` holds a bool in one place and an int in another", line)
        return ours

    # signature

    def _type(self, arg: ast.arg) -> str:
        written = self.types.get(arg.arg)
        if written is None and arg.annotation is not None:
            written = ast.unparse(arg.annotation).strip("'\"")
        if written is None:
            raise Unsupported(f"parameter `{arg.arg}` has no type; annotate it or pass --types {arg.arg}=u32",
                              arg.lineno)
        w = written.replace(" ", "")
        if w == "bytes":
            return "[u8]"
        many = re.fullmatch(r"(?:\[(\w+)\]|(?:typing\.)?(?:list|List|Sequence)\[(\w+)\])", w)
        inner = (many[1] or many[2]) if many else w
        inner = self.default_int if inner == "int" else inner
        if inner in WIDTHS:
            return f"[{inner}]" if many else inner
        if inner == "bool" and not many:
            return "bool"
        raise Unsupported(f"parameter `{arg.arg}` has type `{written}`; use u8, u16, u32, u64, bool, bytes "
                          "or a list of those integers", arg.lineno)

    def read(self) -> Function:
        node, a = self.node, self.node.args
        if node.decorator_list:
            raise Unsupported("decorators can change what the function does", node.lineno)
        if a.vararg or a.kwarg or a.kwonlyargs or a.defaults or a.posonlyargs:
            raise Unsupported("only plain positional parameters without defaults", node.lineno)
        if not a.args:
            raise Unsupported("the function takes no parameters", node.lineno)
        if self.star_import:
            raise Unsupported("the module has a star import, which may hide a builtin", node.lineno)
        for n in ast.walk(node):
            if isinstance(n, (ast.Global, ast.Nonlocal, ast.Yield, ast.YieldFrom, ast.Await, ast.Lambda,
                              ast.NamedExpr)) or (n is not node and isinstance(n, (ast.FunctionDef, ast.ClassDef))):
                raise Unsupported(f"`{type(n).__name__}` isn't supported", getattr(n, "lineno", node.lineno))
        for arg in a.args:
            unknown = set(self.types) - {p.arg for p in a.args}
            if unknown:
                raise Unsupported(f"--types names {sorted(unknown)}, which aren't parameters")
        params, prologue = [], []
        stored = {n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
        self.local = stored | {p.arg for p in a.args}
        for arg in a.args:
            t = self._type(arg)
            ours = self._fresh(arg.arg)
            self.names[arg.arg] = ours
            p = Param(ours, t)
            params.append(p)
            if p.is_list:
                self.lists[arg.arg] = p
                continue
            kind = "bool" if t == "bool" else "int"
            self.kinds[ours] = kind
            if arg.arg in stored:
                # The contract speaks of the argument, so work on a copy.
                self.names[arg.arg + "\0argument"] = ours
                self.names[arg.arg] = self._fresh(ours + "_now")
                self.kinds[self.names[arg.arg]] = kind
                prologue.append(Assign(arg.lineno, self.names[arg.arg], Var(ours)))
        body = node.body
        if isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant) \
                and isinstance(body[0].value.value, str):
            body = body[1:]
        defined = {self.names[p.arg] for p in a.args if p.arg not in self.lists}
        self.returns: str | None = None
        self.loops = 0
        stmts, _ = self.block(body, defined, depth=0, in_loop=False)
        stmts = tuple(prologue) + stmts
        if not always_returns(stmts):
            raise Unsupported("the function can end without a `return`, and then it gives None", node.lineno)
        return Function(node.name, params, stmts, self.kinds, self.returns or "int")

    # statements. `defined` holds what is surely assigned here.

    def block(self, body, defined: set[str], depth: int, in_loop: bool) -> tuple[tuple[Stmt, ...], set[str]]:
        out: list[Stmt] = []
        for i, s in enumerate(body):
            if out and always_returns(tuple(out)):
                break  # unreachable
            match s:
                case ast.Pass():
                    pass
                case ast.Assign(targets=[ast.Name(id=name)], value=value):
                    e, kind = self.expr(value, defined)
                    ours = self._bind(name, kind, s.lineno)
                    out.append(Assign(s.lineno, ours, e))
                    defined = defined | {ours}
                case ast.AnnAssign(target=ast.Name(id=name), value=value) if value is not None:
                    e, kind = self.expr(value, defined)
                    ours = self._bind(name, kind, s.lineno)
                    out.append(Assign(s.lineno, ours, e))
                    defined = defined | {ours}
                case ast.Assign(targets=[ast.Tuple(elts=targets)], value=ast.Tuple(elts=values)) \
                        if len(targets) == len(values) and all(isinstance(t, ast.Name) for t in targets):
                    stmts, defined = self.together([t.id for t in targets], values, defined, s.lineno)
                    out += stmts
                case ast.AugAssign(target=ast.Name(id=name)):
                    whole = ast.copy_location(ast.BinOp(ast.copy_location(ast.Name(name, ast.Load()), s), s.op, s.value), s)
                    e, kind = self.expr(whole, defined)
                    out.append(Assign(s.lineno, self._bind(name, kind, s.lineno), e))
                case ast.Return(value=value):
                    if in_loop:
                        raise Unsupported("`return` inside a loop isn't supported yet", s.lineno)
                    if value is None:
                        raise Unsupported("`return` without a value", s.lineno)
                    e, kind = self.expr(value, defined)
                    if self.returns not in (None, kind):
                        raise Unsupported("returns a bool in one place and an int in another", s.lineno)
                    self.returns = kind
                    out.append(Return(s.lineno, e))
                case ast.If(test=test, body=then, orelse=orelse):
                    c = self.boolean(test, defined)
                    t, after_t = self.block(then, defined, depth + 1, in_loop)
                    f, after_f = self.block(orelse, defined, depth + 1, in_loop)
                    out.append(IfStmt(s.lineno, c, t, f))
                    if always_returns(t):
                        defined = after_f
                    elif always_returns(f):
                        defined = after_t
                    else:
                        defined = after_t & after_f
                case ast.For(target=ast.Name(id=name), iter=ast.Name(id=items), body=loop_body, orelse=[]):
                    if items not in self.lists:
                        raise Unsupported(f"`for` over `{items}`, which isn't a list parameter", s.lineno)
                    self.one_loop(depth, in_loop, s.lineno)
                    if name in self.names:
                        raise Unsupported(f"the loop variable `{name}` is also used outside the loop", s.lineno)
                    ours = self._bind(name, "int", s.lineno)
                    inner, _ = self.block(loop_body, defined | {ours}, depth + 1, True)
                    if ours in {n for st in inner for n in _assigned_in(st)}:
                        raise Unsupported(f"the loop assigns its own variable `{name}`", s.lineno)
                    # What the loop defines for the first time may be missing after an empty list.
                    out.append(ForEach(s.lineno, ours, self.lists[items].name, inner))
                case ast.While(test=test, body=loop_body, orelse=[]):
                    self.one_loop(depth, in_loop, s.lineno)
                    c = self.truth(test, defined)
                    inner, _ = self.block(loop_body, defined, depth + 1, True)
                    # What the loop defines for the first time may be missing if it takes no turn.
                    out.append(While(s.lineno, c, inner))
                case _:
                    what = {"While": "`else` after a `while` loop", "For": "this kind of `for` loop (use `for x in xs`)",
                            "Raise": "`raise`", "Assert": "`assert`", "Try": "`try`", "Break": "`break`",
                            "Continue": "`continue`", "Expr": "a call for its side effect"}
                    raise Unsupported(f"{what.get(type(s).__name__, type(s).__name__)} isn't supported yet", s.lineno)
        return tuple(out), defined

    def one_loop(self, depth: int, in_loop: bool, line: int):
        if depth or in_loop:
            raise Unsupported("a loop inside an `if` or another loop isn't supported yet", line)
        self.loops += 1
        if self.loops > 1:
            raise Unsupported("more than one loop isn't supported yet", line)

    def together(self, targets: list[str], values: list[ast.expr], defined: set[str],
                 line: int) -> tuple[list[Stmt], set[str]]:
        """`a, b = b, a % b`: each value is read before any name changes."""
        if len(set(targets)) != len(targets):
            raise Unsupported("the same name is assigned twice at once", line)
        read = [self.expr(v, defined) for v in values]
        ours = [self._bind(t, kind, line) for t, (_, kind) in zip(targets, read)]
        out, last = [], []
        for i, (name, (e, kind)) in enumerate(zip(ours, read)):
            if any(name in names(later) for later, _ in read[i + 1:]):
                # A later value still reads the old one, so the new one waits.
                key = name + "\0next"
                if key not in self.names:
                    self.names[key] = self._fresh(f"next_{name}")
                    self.kinds[self.names[key]] = kind
                out.append(Assign(line, self.names[key], e))
                last.append(Assign(line, name, Var(self.names[key])))
            else:
                out.append(Assign(line, name, e))
        return out + last, defined | set(ours)

    # expressions

    def truth(self, e: ast.expr, defined: set[str]) -> Expr:
        """A `while`'s condition, where an int stands for "it isn't 0"."""
        match e:
            case ast.UnaryOp(op=ast.Not(), operand=operand):
                return Not(self.truth(operand, defined))
            case ast.BoolOp(op=op, values=values):
                parts = [self.truth(v, defined) for v in values]
                out = parts[-1]
                for p in reversed(parts[:-1]):
                    out = Logic("and" if isinstance(op, ast.And) else "or", p, out)
                return out
        ours, kind = self.expr(e, defined)
        return ours if kind == "bool" else Cmp("!=", ours, Lit(0))

    def boolean(self, e: ast.expr, defined: set[str]) -> Expr:
        ours, kind = self.expr(e, defined)
        if kind != "bool":
            raise Unsupported("an int is used as a truth value; compare it with 0", e.lineno)
        return ours

    def integer(self, e: ast.expr, defined: set[str]) -> Expr:
        ours, kind = self.expr(e, defined)
        if kind != "int":
            raise Unsupported("a bool is used as a number", e.lineno)
        return ours

    def expr(self, e: ast.expr, defined: set[str]) -> tuple[Expr, str]:
        match e:
            case ast.Constant(value=value) if type(value) is bool:
                return BoolLit(value), "bool"
            case ast.Constant(value=value) if type(value) is int:
                return Lit(value), "int"
            case ast.Name(id=name):
                if name in self.lists:
                    raise Unsupported(f"the list `{name}` is used as a value", e.lineno)
                if name not in self.local:
                    if name in self.constants:
                        return Lit(self.constants[name]), "int"
                    raise Unsupported(f"`{name}` isn't a parameter, a local or a constant integer", e.lineno)
                ours = self.names.get(name)
                if ours is None or ours not in defined:
                    raise Unsupported(f"`{name}` may be unassigned here", e.lineno)
                return Var(ours), self.kinds[ours]
            case ast.BinOp(left=left, op=op, right=right):
                a, b = self.integer(left, defined), self.integer(right, defined)
                if isinstance(op, (ast.LShift, ast.RShift)):
                    if not isinstance(b, Lit) or b.value > 63:
                        raise Unsupported("a shift has to be by a constant below 64", e.lineno)
                    return Bin("*" if isinstance(op, ast.LShift) else "/", a, Lit(2**b.value)), "int"
                if type(op) not in BIN:
                    raise Unsupported(f"the operator in `{ast.unparse(e)}` isn't supported", e.lineno)
                return Bin(BIN[type(op)], a, b), "int"
            case ast.UnaryOp(op=ast.Not(), operand=operand):
                return Not(self.boolean(operand, defined)), "bool"
            case ast.BoolOp(op=op, values=values):
                word = "and" if isinstance(op, ast.And) else "or"
                parts = [self.boolean(v, defined) for v in values]
                out = parts[-1]
                for p in reversed(parts[:-1]):
                    out = Logic(word, p, out)
                return out, "bool"
            case ast.Compare(left=left, ops=ops, comparators=rights):
                terms = [self.integer(t, defined) for t in [left, *rights]]
                parts = []
                for op, a, b in zip(ops, terms, terms[1:]):
                    match op:
                        case ast.Lt():
                            parts.append(Cmp("<", a, b))
                        case ast.LtE():
                            parts.append(Cmp("<=", a, b))
                        case ast.Gt():
                            parts.append(Cmp("<", b, a))
                        case ast.GtE():
                            parts.append(Cmp("<=", b, a))
                        case ast.Eq():
                            parts.append(Cmp("==", a, b))
                        case ast.NotEq():
                            parts.append(Cmp("!=", a, b))
                        case _:
                            raise Unsupported(f"the comparison `{ast.unparse(e)}` isn't supported", e.lineno)
                out = parts[-1]
                for p in reversed(parts[:-1]):
                    out = Logic("and", p, out)
                return out, "bool"
            case ast.IfExp(test=test, body=body, orelse=orelse):
                c = self.boolean(test, defined)
                (t, kt), (f, kf) = self.expr(body, defined), self.expr(orelse, defined)
                if kt != kf:
                    raise Unsupported("the two sides are a bool and an int", e.lineno)
                return If(c, t, f), kt
            case ast.Call(func=ast.Name(id=name), args=args, keywords=[]) if name in BUILTINS:
                if name in self.shadowed:
                    raise Unsupported(f"the file rebinds `{name}`", e.lineno)
                if name in ("min", "max") and len(args) >= 2 and not any(isinstance(x, ast.Starred) for x in args):
                    parts = [self.integer(x, defined) for x in args]
                    out = parts[0]
                    for p in parts[1:]:
                        out = Bin(name, out, p)
                    return out, "int"
                if name == "len" and len(args) == 1 and isinstance(args[0], ast.Name) and args[0].id in self.lists:
                    return Len(self.lists[args[0].id].name), "int"
                if name == "int" and len(args) == 1:
                    inner, kind = self.expr(args[0], defined)
                    return (inner if kind == "int" else If(inner, Lit(1), Lit(0))), "int"
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
            raise Unsupported("negative numbers aren't supported yet", e.lineno)
        raise Unsupported(f"`{ast.unparse(e)}` isn't supported", getattr(e, "lineno", None))


def _assigned_in(s: Stmt) -> set[str]:
    from .ir import assigned

    return assigned((s,))


def read_function(source: str, name: str, types: dict[str, str] | None = None, default_int: str = "u32",
                  requires: str | None = None) -> Function:
    tree = ast.parse(source)
    found = [f for f in functions(tree) if f.name == name]
    if len(found) != 1:
        raise Unsupported(f"the file defines `{name}` {len(found)} times at its top level")
    if name in RESERVED or not re.fullmatch(r"[a-z][a-z0-9_]*", name):
        raise Unsupported(f"`{name}` can't be a crate's name; it has to be lower case and no Rattle word")
    reader = Reader(tree, found[0], types or {}, default_int)
    fn = reader.read()
    if requires:
        clause = ast.parse(requires, mode="eval").body
        # A `requires` speaks of the arguments, also where the body reassigns them.
        for key in [k for k in reader.names if k.endswith("\0argument")]:
            reader.names[key.split("\0")[0]] = reader.names[key]
        scalars = {p.name for p in fn.params if not p.is_list}
        fn.requires = reader.boolean(clause, scalars)
        fn.requires_text = ast.unparse(clause)
    return fn


__all__ = ["functions", "read_function", "may_return"]
