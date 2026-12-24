"""Have Rattle's compiler check a port's proof, and see that it refuses the port with one wrong answer in it."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

from .evidence import Check, _call_text
from .ir import WIDTHS, Function

NAME = "port = model (Rattle's proof)"
GOAL = re.compile(r"^ +goal (\S+), line (\d+)", re.MULTILINE)


def spoil(port: str, fn: Function, word: str, args: list, answer) -> tuple[str, object]:
    """The port with another answer for one input, and that answer."""
    tests = []
    for p, a in zip(fn.params, args):
        if p.is_list:
            tests += [f"{p.name}.len() == {len(a)}", *(f"{p.name}[{i}] == {v}" for i, v in enumerate(a))]
        elif p.type == "bool":
            tests.append(p.name if a else f"!{p.name}")
        else:
            tests.append(f"{p.name} == {a}")
    wrong = not answer if isinstance(answer, bool) else answer + 1 if answer < 2 ** WIDTHS[word] - 1 else answer - 1
    # One `if` in another, so that a list's length is known where its items are read.
    planted = "".join(f"if {t} {{ " for t in tests) + f"return {str(wrong).lower()};" + " }" * len(tests)
    head, brace, body = port.partition("\n{\n")
    assert brace, "the port has no body"
    return f"{head}{brace}    {planted}\n{body}", wrong


def _run(command: list[str], folder: Path) -> tuple[int, str]:
    """Run it in `folder` and show what it prints, on stderr, as it comes."""
    print("$ " + " ".join(command), file=sys.stderr, flush=True)
    kept = []
    with subprocess.Popen(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                          encoding="utf-8", errors="replace") as process:
        for line in process.stdout:
            print(line, end="", file=sys.stderr, flush=True)
            kept.append(line)
    return process.returncode, "".join(kept)


def check(folder: Path, fn: Function, word: str, rows: list[list], want: list, bazel: list[str], flags: list[str]) -> Check:
    target, source = f"//:{fn.name}", folder / "src" / "lib.rt"
    no = lambda why: Check(NAME, "fail", why)
    try:
        code, out = _run([*bazel, "build", *flags, target], folder)
        if code:
            goals = GOAL.findall(out)
            if goals:
                return no("Rattle left open " + ", ".join(f"`{g}` (src/lib.rt, line {n})" for g, n in goals))
            return no("the build broke before Rattle could decide: "
                      + next((s for word in ("error", "ERROR") for s in out.splitlines() if s.startswith(word)), f"exit code {code}"))
        # What was built has to include the theorem, not only code.
        code, out = _run([*bazel, "aquery", *flags, "--output=summary", f"mnemonic('RattleTheorem', {target})"], folder)
        if code or "RattleTheorem: 1" not in out:
            return no("the build has no theorem in it")
        # A compiler that accepts everything would pass too, so it also has to refuse a wrong answer.
        size = lambda row: sum(len(a) for a in row[0] if isinstance(a, list))
        args, answer = min(zip(rows, want), key=size)
        right = source.read_text(encoding="utf-8")
        spoiled, wrong = spoil(right, fn, word, args, answer)
        try:
            source.write_text(spoiled, encoding="utf-8", newline="\n")
            code, out = _run([*bazel, "build", *flags, target], folder)
        finally:
            source.write_text(right, encoding="utf-8", newline="\n")
    except OSError as e:
        return no(f"{bazel[0]} didn't run: {e}")
    wrong = f"{_call_text(fn, args)} = {wrong}"
    if code == 0:
        return no(f"Rattle also accepted {wrong}, which is wrong, so its yes means nothing")
    if not any(goal.startswith("returns") for goal, _ in GOAL.findall(out)):
        return no(f"Rattle refused {wrong} for another reason than its answer")
    return Check(NAME, "pass", f"accepted for every input that the contract allows; refused with the wrong {wrong}")
