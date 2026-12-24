"""Random Python functions in the subset, to compare the original with everything made from it."""

from __future__ import annotations

import random

TYPES = ["u8", "u8", "u16", "u32", "bool"]
FIXED = ("x", "len(xs)", "i", "j")  # what a loop's body may read and not change


class Generator:
    def __init__(self, seed: int):
        self.rng = random.Random(seed)

    def pick(self, *options):
        return self.rng.choice(options)

    def number(self) -> str:
        return str(self.pick(0, 1, 2, 3, 7, 10, 31, 48, 100, 255, 256, 997, 65521, self.rng.randint(0, 300)))

    def integer(self, ints: list[str], bools: list[str], depth: int) -> str:
        if depth == 0 or self.rng.random() < 0.15:
            return self.pick(*ints) if ints and self.rng.random() < 0.8 else self.number()
        a, b = self.integer(ints, bools, depth - 1), self.integer(ints, bools, depth - 1)
        kind = self.rng.randrange(12)
        if kind == 0:
            return f"({a} - {b} if {b} <= {a} else {b} - {a})"
        if kind == 1:
            return f"(max({a}, {b}) - min({a}, {b}))"
        if kind == 2:
            return f"({a} // {self.pick(1, 2, 3, 10, 256)})"
        if kind == 3:
            return f"({a} // {b} if {b} != 0 else {self.number()})"
        if kind == 4:
            return f"({a} {self.pick('&', '|', '^')} {b})"
        if kind == 5:
            return f"(({a} * {self.pick(3, 31, 33, 257, 65599)}) & {self.pick('0xFF', '0xFFFF', '0xFFFFFFFF')})"
        if kind == 6:
            return f"(({a} {self.pick('<<', '>>')} {self.pick(1, 3, 8)}) % {self.pick(97, 65521)})"
        if kind == 7:
            return f"{self.pick('min', 'max')}({a}, {b}, {self.number()})"
        if kind == 8:
            return f"({a} if {self.boolean(ints, bools, depth - 1)} else {b})"
        if kind == 9:
            return f"int({self.boolean(ints, bools, depth - 1)})"
        if kind == 10:
            return f"(({a} * {b}) % {self.pick(2, 10, 1000)})"
        return f"({a} + {b})"

    def boolean(self, ints: list[str], bools: list[str], depth: int) -> str:
        kind = self.rng.randrange(6)
        if depth <= 0 or kind < 3:
            if bools and self.rng.random() < 0.3:
                return self.pick(*bools)
            a, b = self.integer(ints, bools, max(depth - 1, 0)), self.integer(ints, bools, 0)
            if self.rng.random() < 0.15:
                return f"({self.number()} <= {a} < {self.number()})"
            return f"({a} {self.pick('<', '<=', '>', '>=', '==', '!=')} {b})"
        if kind == 3:
            return f"(not {self.boolean(ints, bools, depth - 1)})"
        return f"({self.boolean(ints, bools, depth - 1)} {self.pick('and', 'or')} {self.boolean(ints, bools, depth - 1)})"

    def statements(self, ints: list[str], bools: list[str], indent: str, returns: str | None) -> tuple[list[str], list[str]]:
        """Some statements, and the integers that are defined after them."""
        out, ints = [], list(ints)
        value = lambda i, d=2: self.integer(i, bools, d) if returns != "bool" else self.boolean(i, bools, d)
        for _ in range(self.rng.randint(1, 3)):
            kind = self.rng.randrange(6)
            if kind <= 1:
                name = self.pick("p", "q", "r", *[i for i in ints if i not in FIXED])
                out.append(f"{indent}{name} = {self.integer(ints, bools, 2)}")
                ints += [name] * (name not in ints)
            elif kind == 2 and ints:
                name = self.pick(*[i for i in ints if i not in FIXED] or ["p"])
                if name in ints:
                    out.append(f"{indent}{name} {self.pick('+=', '^=', '|=', '&=')} {self.integer(ints, bools, 1)}")
            elif kind == 3 and returns:
                out += [f"{indent}if {self.boolean(ints, bools, 1)}:", f"{indent}    return {value(ints)}"]
            else:
                name, other = self.pick("p", "q", "r"), self.pick("p", "q", "r")
                out += [f"{indent}if {self.boolean(ints, bools, 1)}:", f"{indent}    {name} = {self.integer(ints, bools, 2)}",
                        f"{indent}else:", f"{indent}    {other} = {self.integer(ints, bools, 1)}"]
                ints += [name] * (name == other and name not in ints)
        return out, ints

    def repeat(self, ints: list[str], bools: list[str], returns: str) -> tuple[list[str], list[str]]:
        """A `while` loop that ends, by one of the ways that programs use, with something random beside it."""
        start = lambda: f"{self.integer(ints, bools, 1)} % {self.pick(2, 40, 200)}"
        few, step = self.pick(0, 1, 5), self.pick(1, 2, 7)
        i, j, test, turn = self.pick(
            (start(), "0", f"i > {few}", [f"i //= {self.pick(2, 3, 10)}"]),
            (start(), "0", "i", ["i -= 1"]),
            (start(), "0", "i", ["i &= i - 1"]),
            (start(), "0", "i > 0", [f"i -= min(i, {step})"]),
            (start(), start(), "j", ["i, j = j, i % j"]),
            (start(), start(), "i or j", ["i //= 2", "j >>= 1"]),
            (start(), start(), "i < j", [f"i += {step}"]),
            (start(), start(), "i <= j", ["if (i ^ j) & 1:", f"    i += {step}", "else:", "    j -= j - i", "    i += 1"]),
            (start(), start(), "i < j", ["m = (i + j) // 2", f"if m < {self.number()}:", "    i = m + 1", "else:", "    j = m"]),
        )
        out = [f"    i = {i}", f"    j = {j}"]
        for acc in ("p", "q"):
            if acc not in ints:
                out.append(f"    {acc} = {self.number()}")
        ints = [*ints, *(n for n in ("i", "j", "p", "q") if n not in ints)]
        if bools and self.rng.random() < 0.3:
            test = f"({test}) and {self.pick(*bools)}"
        out.append(f"    while {test}:")
        body, _ = self.statements(ints, bools, "        ", None)
        count = [f"        p = {self.pick('p + 1', 'p + i', '(p * 31 + i) % 65521', 'p ^ i')}"] * (self.rng.random() < 0.7)
        parts = [body, [f"        {t}" for t in turn], count]
        self.rng.shuffle(parts)
        after, ints = self.statements(ints, bools, "    ", returns)
        return [*out, *sum(parts, []), *after], ints

    def function(self, name: str) -> str:
        params = [(n, self.pick(*TYPES)) for n in ["a", "b", "c"][: self.rng.randint(1, 3)]]
        ints, bools = [n for n, t in params if t != "bool"], [n for n, t in params if t == "bool"]
        returns = self.pick("int", "int", "bool")
        items = self.rng.random() < 0.5
        turns = not items and self.rng.random() < 0.5
        if items:
            params.append(("xs", self.pick("bytes", "list[u8]", "list[u16]", "list[u32]")))
        lines = [f"def {name}({', '.join(f'{n}: {chr(34)}{t}{chr(34)}' for n, t in params)}):"]
        body, ints = self.statements(ints, bools, "    ", returns)
        lines += body
        if items:
            for acc in ("p", "q")[: self.rng.randint(1, 2)]:
                if acc not in ints:
                    lines.append(f"    {acc} = {self.number()}")
                    ints.append(acc)
            lines.append("    for x in xs:")
            inside, _ = self.statements([*ints, "x"], bools, "        ", None)
            lines += inside
            for acc in ("p", "q"):
                if acc in ints and self.rng.random() < 0.7:
                    lines.append(f"        {acc} = " + self.pick(
                        f"({acc} * 31 + x) & 0xFFFFFFFF", f"({acc} + x) % 65521", f"{acc} + 1", f"max({acc}, x)", f"{acc} ^ x"))
            if self.rng.random() < 0.3:
                ints.append("len(xs)")
            body, ints = self.statements(ints, bools, "    ", returns)
            lines += body
        if turns:
            body, ints = self.repeat(ints, bools, returns)
            lines += body
        value = self.integer(ints, bools, 2) if returns == "int" else self.boolean(ints, bools, 2)
        return "\n".join([*lines, f"    return {value}", ""])
