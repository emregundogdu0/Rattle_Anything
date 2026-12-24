"""`prove` against a stand-in for Bazel. Only the real compiler, in the workflow, can say that a port is proved."""

import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

from rattle_it import evidence, proof
from rattle_it.cli import files
from test_rattle_it import CHECKSUMS, EXAMPLES, PORTABLE, port, run

GOAL = "error: `f` has goals that its tactic doesn't prove\n    goal {}, line 10 : what it says\n"
# How a compiler could answer: what `build` prints for the port and for the spoiled one, "" being a yes.
RETURNS = GOAL.format("returns-then-x-eq0")
HONEST = {"right": "", "wrong": RETURNS, "aquery": "Mnemonics:\n  RattleTheorem: 1\n"}


def bazel(folder: Path, answers: dict) -> str:
    """A program that answers like `answers`, and knows the spoiled port by its text."""
    script = folder / "fake.py"
    script.write_text(f"""import pathlib, sys
if "shutdown" in sys.argv:
    sys.exit(0)
answers, right = {answers!r}, pathlib.Path(__file__).with_name(pathlib.Path.cwd().name + ".rt")
text = pathlib.Path("src/lib.rt").read_text(encoding="utf-8")
if not right.exists():
    right.write_text(text, encoding="utf-8")
if "aquery" in sys.argv:
    print(answers["aquery"])
    sys.exit(0)
out = answers["right" if text == right.read_text(encoding="utf-8") else "wrong"]
print(out)
sys.exit(bool(out))
""", encoding="utf-8")
    name = folder / ("bazel.cmd" if os.name == "nt" else "bazel")
    name.write_text(f'@"{sys.executable}" "{script}" %*\n' if os.name == "nt" else f'#!/bin/sh\nexec "{sys.executable}" "{script}" "$@"\n')
    name.chmod(0o755)
    return str(name)


class Prove(unittest.TestCase):
    def prove(self, target: str = f"{EXAMPLES}::clamp", **answers) -> tuple[int, dict, str]:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp, "out")
            code, _, _ = run("prove", target, "-o", str(out), "--bazel", bazel(Path(tmp), {**HONEST, **answers}))
            report = json.loads((out / "evidence.json").read_text(encoding="utf-8"))
            source = (out / "src/lib.rt").read_text(encoding="utf-8")
            self.assertEqual(Path(tmp, "out.rt").read_text(encoding="utf-8"), source)
            return code, report, report["rattle_proof"]

    def test_proved(self):
        code, report, state = self.prove()
        self.assertEqual(0, code)
        self.assertTrue(state.startswith("PROVED: accepted for every input that the contract allows; refused with the wrong clamp("), state)
        self.assertEqual("pass", report["checks"][-1]["status"])

    def test_an_open_goal_is_named(self):
        code, _, state = self.prove(right=GOAL.format("overflow_add-total"))
        self.assertEqual((1, "NOT PROVED: Rattle left open `overflow_add-total` (src/lib.rt, line 10)"), (code, state))

    def test_a_broken_build_isnt_a_verdict(self):
        code, _, state = self.prove(right="INFO: hello\nERROR: no such package '@@rattle+'")
        self.assertEqual((1, "NOT PROVED: the build broke before Rattle could decide: ERROR: no such package '@@rattle+'"), (code, state))

    def test_a_build_without_a_theorem_proves_nothing(self):
        code, _, state = self.prove(aquery="0 total actions")
        self.assertEqual((1, "NOT PROVED: the build has no theorem in it"), (code, state))

    def test_a_compiler_that_accepts_everything_proves_nothing(self):
        code, _, state = self.prove(wrong="")
        self.assertEqual(1, code)
        self.assertIn("so its yes means nothing", state)

    def test_the_wrong_port_has_to_fail_for_its_answer(self):
        for why in ("ERROR: out of disk", GOAL.format("in_bounds-xs")):
            code, _, state = self.prove(wrong=why)
            self.assertEqual(1, code)
            self.assertIn("for another reason than its answer", state)

    def test_no_bazel(self):
        with tempfile.TemporaryDirectory() as tmp:
            code, text, _ = run("prove", f"{EXAMPLES}::clamp", "-o", str(Path(tmp, "out")), "--bazel", str(Path(tmp, "none")))
        self.assertEqual(1, code)
        self.assertIn("didn't run", text)


class Spoil(unittest.TestCase):
    def test_the_planted_answer_is_wrong_and_the_rest_right(self):
        """rustc runs each spoiled port: it has to differ from the original on the chosen input, and nowhere else."""
        units, wants = [], []
        for path, name in [*((EXAMPLES, n) for n in PORTABLE), (CHECKSUMS, "bsd_checksum")]:
            source = path.read_text(encoding="utf-8")
            model, bounds = port(source, name)
            rows, _ = evidence.inputs(model.function, 0, 200)
            want = evidence.answers(evidence.load(source, path, name), model.function, rows)
            units.append((model, bounds, rows))
            wants.append(want)
        # The row with the longest list, to try its items too.
        size = lambda i, rows: sum(len(a) for a in rows[i] if isinstance(a, list))
        picked = [max(range(len(rows)), key=lambda i: size(i, rows)) for _, _, rows in units]
        plain = evidence.emit.rust

        def spoiled(model, bounds):
            i = next(i for i, u in enumerate(units) if u[0] is model)
            return proof.spoil(plain(model, bounds), model.function, bounds.word, units[i][2][picked[i]], wants[i][picked[i]])[0]

        evidence.emit.rust = spoiled
        try:
            got = evidence.run_rust(units)
        except evidence.NoRust as e:
            self.skipTest(str(e))
        finally:
            evidence.emit.rust = plain
        for (model, _, rows), want, out, i in zip(units, wants, got, picked):
            for row, w, g in zip(rows, want, map(evidence.parse, out)):
                self.assertEqual(row != rows[i], w == g, (model.function.name, row, w, g))

    def test_a_wrong_answer_fits_the_word(self):
        model, bounds = port("def f(x: 'u8', y: bool):\n    return 255 if y else x\n")
        text, wrong = proof.spoil(files(model, bounds, "t.py")["src/lib.rt"], model.function, bounds.word, [7, True], 255)
        self.assertEqual(254, wrong)
        self.assertIn("\n{\n    if x == 7 { if y { return 254; } }\n", text)


if __name__ == "__main__":
    unittest.main()
