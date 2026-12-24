"""The action's `Prove` step, as GitHub would run it, with a stand-in for Bazel."""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from test_proof import HONEST, bazel
from test_rattle_it import EXAMPLES

REPO = EXAMPLES.parent.parent


class Action(unittest.TestCase):
    def step(self, functions: str, **answers) -> tuple[int, str, str, dict, dict[str, list[str]]]:
        """Its exit code, what it printed, the job's summary, its outputs, and the files of each port."""
        with tempfile.TemporaryDirectory() as tmp:
            work, theirs = Path(tmp, "work"), Path(tmp, "theirs")
            work.mkdir(), theirs.mkdir()
            bazel(work, {**HONEST, **answers})
            (theirs / "everyday.py").write_bytes(EXAMPLES.read_bytes())
            # Their files mustn't stand in for Python's own.
            (theirs / "random.py").write_text("raise SystemExit('theirs')\n", encoding="utf-8")
            files = {"GITHUB_STEP_SUMMARY": Path(tmp, "summary.md"), "GITHUB_OUTPUT": Path(tmp, "output")}
            ran = subprocess.run([sys.executable, "-P", str(REPO / "ci" / "action.py")], cwd=theirs, capture_output=True, text=True,
                                 encoding="utf-8", env={**os.environ, **{k: str(v) for k, v in files.items()}, "PYTHONUTF8": "1",
                                                        "FUNCTIONS": functions, "RATTLE_IT_WORK": str(work), "PYTHONPATH": str(REPO / "src")})
            read = lambda p: p.read_text(encoding="utf-8") if p.exists() else ""
            outputs = dict(s.split("=", 1) for s in read(files["GITHUB_OUTPUT"]).splitlines())
            ports = {p.name: sorted(f.relative_to(p).as_posix() for f in p.rglob("*") if f.is_file()) for p in (work / "ports").glob("*")}
            return ran.returncode, ran.stdout + ran.stderr, read(files["GITHUB_STEP_SUMMARY"]), outputs, ports

    def test_all_proved(self):
        code, log, summary, outputs, ports = self.step("everyday.py::clamp\n\n# a limit\neveryday.py::div --requires \"y != 0\"\n")
        self.assertEqual(0, code, log)
        self.assertIn("Rattle proved 2 of 2 functions", summary)
        self.assertIn("`requires given { (not (eqb y 0)) ≡ true }`<br>`ensures { result ≡ specs.div_model x y }`", summary)
        self.assertIn("not proved.", summary)  # what the proof doesn't cover
        self.assertEqual("true", outputs["decided"])
        self.assertEqual({"clamp_rt", "div_rt"}, set(ports))
        self.assertEqual([".bazelversion", "BUILD.bazel", "MODULE.bazel", "evidence.json", "proofs/Lib.antt", "specs/Lib.antt",
                          "src/lib.rt"], ports["clamp_rt"])

    def test_one_that_fails_fails_the_step_and_not_the_others(self):
        code, log, summary, outputs, ports = self.step("everyday.py::greet\neveryday.py\neveryday.py::none\neveryday.py::clamp")
        self.assertEqual(1, code, log)
        self.assertIn("Rattle proved 1 of 4 functions", summary)
        line = EXAMPLES.read_text(encoding="utf-8").splitlines().index("def greet(name: str) -> str:") + 1
        self.assertIn(f"::error file=everyday.py,line={line},title=rattle-it::greet: can't port this: line {line}: ", log)
        self.assertEqual("true", outputs["decided"])
        self.assertEqual({"clamp_rt"}, set(ports))

    def test_what_rattle_leaves_open_is_named(self):
        code, log, summary, outputs, _ = self.step("everyday.py::clamp", right="    goal overflow_add-x, line 9 : it fits\n")
        self.assertEqual((1, "true"), (code, outputs["decided"]), log)
        self.assertIn("Rattle left open `overflow_add-x` (src/lib.rt, line 9)", summary)

    def test_a_broken_build_isnt_kept(self):
        code, log, _, outputs, _ = self.step("everyday.py::clamp", right="ERROR: no network")
        self.assertEqual((1, "false"), (code, outputs["decided"]), log)

    def test_nothing_to_prove_is_an_error(self):
        for functions in ("", "\n# none\n", "everyday.py::div --requires \"y"):
            code, log, *_ = self.step(functions)
            self.assertEqual(1, code)
            self.assertIn("::error", log)


if __name__ == "__main__":
    unittest.main()
