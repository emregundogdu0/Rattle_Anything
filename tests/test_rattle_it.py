import contextlib
import hashlib
import io
import json
import re
import tempfile
import unittest
from pathlib import Path

from rattle_it import emit, evidence
from rattle_it.cli import main, translate
from rattle_it.ir import Lit, Unsupported
from rattle_it.model import call

EXAMPLES = Path(__file__).parent.parent / "examples" / "everyday.py"
PORTABLE = ["clamp", "is_leap", "days_in_month", "distance", "fnv1a", "adler32", "luhn_valid", "count_above", "average",
            "gcd"]
CHECKSUMS, LOOPS = EXAMPLES.with_name("checksums.py"), EXAMPLES.with_name("loops.py")
WHILES = ["digit_sum", "count_ones", "mod_pow", "square_root"]


def port(source: str, name: str = "f", requires: str | None = None, max_len: int = 2**32 - 1, **types):
    return translate(source, name, types, "u32", requires, max_len)


def run(*argv: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = main(list(argv))
    return code, out.getvalue(), err.getvalue()


class Refusals(unittest.TestCase):
    """What we can't translate faithfully is refused, with the reason."""

    CASES = [
        ("def f(x: 'u8'):\n    if x > 1:\n        return 1\n", "without a `return`"),
        ("def f(x: 'u8', y: 'u8'):\n    return x - y\n", "may be negative"),
        ("def f(x: 'u8', y: 'u8'):\n    return x // y\n", "may be 0"),
        ("def f(x: 'u8', y: 'u8'):\n    return x % y\n", "may be 0"),
        ("def f(x: 'u8'):\n    return x / 2\n", "isn't supported"),
        ("def f(x: 'u8'):\n    return x ** 2\n", "isn't supported"),
        ("def f(x: 'u8'):\n    return -x\n", "negative numbers"),
        ("def f(x: 'u64'):\n    return x + 1\n", "64 bits"),
        ("def f(x: 'u8'):\n    return 1 if x else 0\n", "truth value"),
        ("def f(x: 'u8'):\n    return (x > 1) + 1\n", "bool is used as a number"),
        ("def f(x: 'u8'):\n    if x > 1:\n        return True\n    return 1\n", "bool in one place"),
        ("def f(x: 'u8'):\n    if x > 1:\n        y = 1\n    return y\n", "may be unassigned"),
        ("def f(x: 'u8'):\n    return y\n", "isn't a parameter"),
        ("def f(x: 'u8' = 3):\n    return x\n", "without defaults"),
        ("@cache\ndef f(x: 'u8'):\n    return x\n", "decorators"),
        ("def min(a, b):\n    return 0\n\ndef f(x: 'u8'):\n    return min(x, 1)\n", "rebinds `min`"),
        ("from m import *\n\ndef f(x: 'u8'):\n    return min(x, 1)\n", "star import"),
        ("K = 3\nK = 4\n\ndef f(x: 'u8'):\n    return K\n", "isn't a parameter"),
        ("K = 3\n\ndef g():\n    global K\n    K += 1\n\ndef f(x: 'u8'):\n    return K\n", "isn't a parameter"),
        ("def f(xs: bytes):\n    for x in xs:\n        if x > 3:\n            return 1\n    return 0\n", "inside a loop"),
        ("def f(xs: bytes):\n    for x in xs:\n        y = x\n    return y\n", "may be unassigned"),
        ("def f(xs: bytes):\n    for x in xs:\n        pass\n    return x\n", "may be unassigned"),
        ("def f(xs: 'list[u64]'):\n    t = 0\n    for x in xs:\n        t += x\n    return t\n", "64 bits"),
        ("def f(xs: bytes):\n    p = 1\n    for x in xs:\n        p = p * 2\n    return p\n", "64 bits"),
        ("def f(xs: bytes):\n    n = 9\n    for x in xs:\n        n = n - 1\n    return n\n", "may be negative"),
        ("def f(x: 'u8'):\n    while x > 5:\n        y = x\n    return x\n", "this loop ends"),
        ("def f(x: 'u8'):\n    while x > 1:\n        x = x // 2 if x % 2 == 0 else (3 * x + 1) & 255\n    return x\n", "this loop ends"),
        ("def f(x: 'u8'):\n    i = 0\n    while i != x:\n        i += 1\n    return i\n", "this loop ends"),
        ("def f(x: 'u8'):\n    i = 1\n    while i < x:\n        i *= 2\n    return i\n", "this loop ends"),
        ("def f(x: 'u8'):\n    while x:\n        x -= 2\n    return x\n", "may be negative"),
        ("def f(x: 'u8'):\n    while x:\n        x -= 1\n        y = x\n    return y\n", "may be unassigned"),
        ("def f(x: 'u8'):\n    while x:\n        x -= 1\n    else:\n        x = 1\n    return x\n", "`else` after"),
        ("def f(x: 'u8'):\n    while x:\n        x -= 1\n        if x == 3:\n            break\n    return x\n", "`break`"),
        ("def f(x: 'u8'):\n    if x > 3:\n        while x:\n            x -= 1\n    return x\n", "inside an `if`"),
        ("def f(x: 'u8', y: 'u8'):\n    x, x = y, x\n    return x\n", "assigned twice"),
        ("def f(x: str):\n    return x\n", "has type `str`"),
        ("def f(x):\n    return x\n", "has no type"),
        ("def f(x: 'u8'):\n    return x\n\ndef f(x: 'u8'):\n    return 1\n", "2 times"),
    ]

    def test_each_is_refused_for_its_reason(self):
        for source, reason in self.CASES:
            with self.subTest(source=source):
                with self.assertRaises(Unsupported) as caught:
                    port(source)
                self.assertIn(reason, str(caught.exception))

    def test_requires_that_nothing_meets(self):
        with self.assertRaises(Unsupported):
            port("def f(x: 'u8'):\n    return x\n", requires="x > 300")


class Contracts(unittest.TestCase):
    def setUp(self):
        self.source = EXAMPLES.read_text(encoding="utf-8")

    def test_a_contract_is_always_the_whole_function(self):
        for name in PORTABLE:
            model, bounds = port(self.source, name)
            self.assertRegex(emit.contract(model, bounds)[-1], rf"^ensures {{ result ≡ specs\.{name}_model [^}}]+ }}$")

    def test_reassigned_parameter_keeps_its_first_value_in_the_contract(self):
        model, bounds = port("def f(x: 'u8'):\n    x = x // 2\n    return x\n")
        self.assertIn("specs.f_model x }", emit.contract(model, bounds)[-1])
        self.assertIn("f_model x = x / 2", emit.specs(model, "t.py"))
        self.assertIn("let mut x_now: u8 = x;", emit.rust(model, bounds))

    def test_guards_make_subtraction_and_division_safe(self):
        port("def f(x: 'u8', y: 'u8'):\n    return x - y if y <= x else 0\n")
        port("def f(x: 'u8', y: 'u8'):\n    if x < y:\n        return y - x\n    return x - y\n")
        port("def f(x: 'u8', y: 'u8'):\n    return 0 if y == 0 else x % y\n")
        port("def f(x: 'u8', y: 'u8'):\n    return x // y\n", requires="y != 0")
        with self.assertRaises(Unsupported):  # the guard was about the old x
            port("def f(x: 'u8', y: 'u8'):\n    if y <= x:\n        x = x // 2\n        return x - y\n    return 0\n")

    def test_a_growing_total_gets_its_bound_from_the_length(self):
        model, bounds = port(self.source, "average")
        self.assertTrue(bounds.needs_length)
        self.assertEqual((0, 2**32 - 1), bounds.growing["total_v"])
        self.assertIn("requires values_length", emit.rattle(model, bounds, "t.py"))
        with self.assertRaises(Unsupported):
            port("def f(xs: 'list[u32]'):\n    t = 0\n    for x in xs:\n        t += x * 9\n    return t\n")
        port("def f(xs: 'list[u32]'):\n    t = 0\n    for x in xs:\n        t += x * 9\n    return t\n", max_len=1000)

    def test_a_masked_hash_needs_no_limit(self):
        for name in ("fnv1a", "adler32"):
            model, bounds = port(self.source, name)
            self.assertEqual([], emit.requires_clauses(model, bounds))

    def test_the_width_of_an_or_or_xor_is_that_of_the_final_ranges(self):
        for name in PORTABLE:
            self.assertEqual([("^", 32)] if name == "fnv1a" else [], port(self.source, name)[1].widths, name)
        self.assertEqual([("|", 16)], port(CHECKSUMS.read_text(encoding="utf-8"), "bsd_checksum")[1].widths)
        # The type of the port already says that this one fits.
        self.assertEqual([], port("def f(x: 'u8', y: 'u8'):\n    return x ^ y\n")[1].widths)
        mixed = "def f(x: 'u8', y: 'u16'):\n    return ((x ^ 1) + (x | y)) * 9\n"
        self.assertEqual([("^", 8), ("|", 16)], port(mixed)[1].widths)
        self.assertIn("(auto, bit_xor-fits-8, bit_or-fits-16)", emit.proofs(*port(mixed)))

    def test_only_an_or_or_xor_adds_a_lemma_to_the_tactic(self):
        for name in PORTABLE:
            text = emit.proofs(*port(self.source, name))
            if name == "gcd":
                self.assertIn("pub ruleset default_tactic = (auto, gcd_loop-turn, gcd_loop-done)\n", text)
                continue
            if name != "fnv1a":
                self.assertIn("use auto as default_tactic", text, name)
                self.assertNotIn("bit_", text, name)
                continue
            self.assertIn("pub bit_xor-fits-32 : (a b : ℕ) → a < 2 ^ 32 → b < 2 ^ 32 → bit_xor a b < 2 ^ 32\n"
                          "bit_xor-fits-32 = bit_xor-lt-two-pow 32\n", text)
            self.assertIn("pub ruleset default_tactic = (auto, bit_xor-fits-32)\n", text)

    def test_a_while_gets_a_measure_that_falls(self):
        measure = lambda model: emit.antt(model.loop.measure, "f")
        self.assertEqual("b_now", measure(port(self.source, "gcd")[0]))
        source = LOOPS.read_text(encoding="utf-8")
        found = {name: measure(port(source, name)[0]) for name in WHILES}
        self.assertEqual({"digit_sum": "n_now", "count_ones": "n_now", "mod_pow": "exponent_now", "square_root": "high - low"}, found)
        up_to = "def f(x: 'u8'):\n    i = 0\n    while i <= x:\n        i += 2\n    return i\n"
        self.assertEqual("(x + 1) - i", measure(port(up_to)[0]))
        both = "def f(x: 'u8', y: 'u8'):\n    while x or y:\n        x //= 2\n        y >>= 1\n    return x\n"
        self.assertEqual("x_now + y_now", measure(port(both)[0]))

    def test_a_while_becomes_two_equations_and_an_invariant(self):
        model, bounds = port(self.source, "gcd")
        specs, kept = emit.specs(model, "t.py"), emit.invariants(model, bounds)
        state = "(a_now : ℕ) (b_now : ℕ)"
        self.assertIn(f"pub gcd_loop-turn : {state} → (not (eqb b_now 0)) ≡ true "
                      "→ gcd_loop a_now b_now ≡ gcd_loop b_now (a_now % b_now)\n", specs)
        self.assertIn(f"pub gcd_loop-done : {state} → (not (eqb b_now 0)) ≡ false → gcd_loop a_now b_now ≡ a_now\n", specs)
        self.assertIn("  turns = λ now. gcd_loop now.a_now now.b_now ≡ gcd_loop now.a now.b;\n"
                      "  turns-measure = λ now. now.b_now;\n", kept)
        self.assertIn("    'turns: while b_now != 0 {", emit.rattle(model, bounds, "t.py"))

    def test_no_variable_meets_a_name_of_the_lemmas(self):
        for a, b in (("m", "n"), ("p", "q"), ("on", "off"), ("turns", "left")):
            model, _ = port(f"def f({a}: 'u8', {b}: 'u8'):\n    while {a} < {b}:\n        {a} += 1\n    return {a}\n")
            for line in emit.specs(model, "t.py").splitlines():
                bound = re.findall(r"[\w-]+", " ".join(re.findall(r"\(([^():]+) : (?:ℕ|Bool|List ℕ)\)", line)))
                self.assertEqual(sorted(set(bound)), sorted(bound), line)

    def test_a_total_that_grows_with_the_turns_is_bounded_by_the_measure(self):
        model, bounds = port(LOOPS.read_text(encoding="utf-8"), "digit_sum")
        self.assertEqual({"total_v": (0, 9)}, bounds.growing)
        self.assertEqual([], emit.requires_clauses(model, bounds))
        self.assertIn("(now.total_v + 9 * now.n_now ≤ 9 * now.n)", emit.invariants(model, bounds))

    def test_names_that_change_together_read_the_old_values(self):
        model, _ = port("def f(x: 'u8', y: 'u8', z: 'u8'):\n    x, y, z = y, z, x\n    return x * 65536 + y * 256 + z\n")
        self.assertEqual(2 * 65536 + 3 * 256 + 1, call(model, [1, 2, 3]))

    def test_a_model_that_runs_out_of_turns_gives_a_wrong_answer(self):
        model, _ = port(self.source, "gcd")
        self.assertEqual(6, call(model, [48, 18]))
        model.loop.measure = Lit(0)
        self.assertNotEqual(6, call(model, [48, 18]))

    def test_constants_alone_are_typed(self):
        model, bounds = port("def f(x: 'u32'):\n    return x if (2 * 31) & 0xFFFFFFFF < 7 else 1\n")
        self.assertIn("2u32", emit.rust(model, bounds))


class Evidence(unittest.TestCase):
    def test_every_example_agrees_with_its_original(self):
        units = []
        for path, name in [*((EXAMPLES, n) for n in PORTABLE), (CHECKSUMS, "bsd_checksum"),
                           *((LOOPS, n) for n in WHILES)]:
            source = path.read_text(encoding="utf-8")
            model, bounds = port(source, name)
            rows, every = evidence.inputs(model, 0, 500)
            want = evidence.answers(evidence.load(source, path, name), model.function, rows)
            self.assertEqual("pass", evidence.check_model(model, rows, want, every).status, name)
            units.append((model, bounds, rows, want))
        try:
            got = evidence.run_rust([u[:3] for u in units])
        except evidence.NoRust as e:
            self.skipTest(str(e))
        for (model, _, rows, want), out in zip(units, got):
            self.assertEqual(want, [evidence.parse(g) for g in out], model.function.name)

    def test_a_loop_of_billions_of_turns_is_tested_on_shorter_calls(self):
        model, _ = port("def f(x: 'u32'):\n    i = 0\n    while i < x:\n        i += 1\n    return i\n")
        rows, every = evidence.inputs(model, 0, 200)
        self.assertEqual((200, False), (len(rows), every))
        self.assertLessEqual(max(x for x, in rows), evidence.TURNS)
        self.assertIn("at most 500 turns", evidence.check_model(model, rows, [x for x, in rows], every).detail)
        rows, every = evidence.inputs(port("def f(x: 'u8'):\n    while x:\n        x -= 1\n    return x\n")[0], 0, 9)
        self.assertEqual((256, True), (len(rows), every))

    def test_the_evidence_here_is_of_the_present_files(self):
        folder = EXAMPLES.parent / "adler32_rt"
        report = json.loads((folder / "evidence.json").read_text(encoding="utf-8"))
        digest = lambda p: hashlib.sha256(p.read_text(encoding="utf-8").encode()).hexdigest()
        self.assertEqual(digest(EXAMPLES), report["source_sha256"])
        self.assertEqual({name: digest(folder / name) for name in report["files"]}, report["files"])

    def test_another_behaviour_is_caught(self):
        right = "def f(x: 'u8', y: 'u8'):\n    return x // y\n"
        model, bounds = port(right, requires="y != 0")
        rows, every = evidence.inputs(model, 0, 100)
        self.assertTrue(every)
        self.assertEqual(255 * 256, len(rows))
        # `result <= x` alone would accept this one.
        zero = evidence.answers(lambda x, y: 0, model.function, rows)
        self.assertEqual("fail", evidence.check_model(model, rows, zero, every).status)
        raises = evidence.answers(lambda x, y: 1 // 0, model.function, rows)
        self.assertEqual("fail", evidence.check_model(model, rows, raises, every).status)
        true = evidence.answers(lambda x, y: True, model.function, rows)
        self.assertEqual("fail", evidence.check_model(model, rows, true, every).status)

    def test_antt_accepts_the_examples_and_refuses_a_wrong_answer(self):
        antt = evidence.Antt.find(None, None)
        if antt is None:
            self.skipTest("no AnTT")
        from concurrent.futures import ThreadPoolExecutor

        def one(example: tuple[Path, str]):
            path, name = example
            source = path.read_text(encoding="utf-8")
            model, _ = port(source, name)
            rows, _ = evidence.inputs(model, 0, 40)
            want = evidence.answers(evidence.load(source, path, name), model.function, rows)
            return evidence.check_antt(antt, model, path.name, rows, want, 20)

        examples = [*((EXAMPLES, n) for n in PORTABLE), *((LOOPS, n) for n in WHILES)]
        with ThreadPoolExecutor(2) as pool:
            for (_, name), check in zip(examples, pool.map(one, examples)):
                self.assertEqual("pass", check.status, f"{name}: {check.detail}")


class CommandLine(unittest.TestCase):
    def test_scan(self):
        code, out, _ = run("scan", str(EXAMPLES), "--json")
        rows = {r["function"]: r["portable"] for r in json.loads(out)}
        self.assertEqual(0, code)
        self.assertEqual(sorted(PORTABLE), sorted(n for n, ok in rows.items() if ok))

    def test_port_says_that_nothing_is_proved(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp, "div")
            code, text, _ = run("port", f"{EXAMPLES}::div", "--requires", "y != 0", "-o", str(out))
            self.assertEqual(0, code, text)
            report = json.loads((out / "evidence.json").read_text(encoding="utf-8"))
            self.assertIn("NOT RUN", report["rattle_proof"])
            self.assertEqual(["requires given { (not (eqb y 0)) ≡ true }"], report["limits"])
            self.assertTrue((out / "src/lib.rt").exists())
            with self.assertRaises(SystemExit):
                run("port", f"{EXAMPLES}::clamp", "-o", str(out))

    def test_port_refuses(self):
        code, _, err = run("port", f"{EXAMPLES}::greet")
        self.assertEqual(2, code)
        self.assertIn("parameter `name` has type `str`", err)


if __name__ == "__main__":
    unittest.main()
