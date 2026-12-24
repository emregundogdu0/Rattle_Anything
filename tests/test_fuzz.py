"""Random functions: the original, the model, the port and AnTT's kernel have to agree."""

import os
import unittest

from generate import Generator

from rattle_it import emit, evidence
from rattle_it.cli import files, translate
from rattle_it.ir import Unsupported
from rattle_it.model import call

COUNT = int(os.environ.get("RATTLE_IT_FUZZ", "400"))
SEED = int(os.environ.get("RATTLE_IT_SEED", "0"))


def corpus():
    out = []
    for i in range(COUNT):
        source = Generator(SEED * 1_000_000 + i).function(f"f{i}")
        try:
            model, bounds = translate(source, f"f{i}", {}, "u32", None, 2**32 - 1)
        except Unsupported:
            continue
        rows, _ = evidence.inputs(model, i, 40, most=300)
        want = evidence.answers(evidence.load(source, None, f"f{i}"), model.function, rows)
        out.append((source, model, bounds, rows, want))
    return out


class Fuzz(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = corpus()

    def test_enough_functions_are_accepted(self):
        self.assertGreater(len(self.corpus), COUNT // 4)
        for kind in ("for", "while"):
            found = sum(m.loop is not None and (m.loop.items is None) == (kind == "while") for _, m, *_ in self.corpus)
            self.assertGreater(found, COUNT // 40, kind)

    def test_model_and_port_agree_with_the_original(self):
        for source, model, bounds, rows, want in self.corpus:
            for args, w in zip(rows, want):
                self.assertEqual((type(w), w), (type(call(model, args)), call(model, args)), f"{source}\n{args}")
            files(model, bounds, "fuzz.py")
        try:
            got = evidence.run_rust([(m, b, r) for _, m, b, r, _ in self.corpus])
        except evidence.NoRust as e:
            self.skipTest(str(e))
        for (source, model, bounds, rows, want), out in zip(self.corpus, got):
            for args, w, g in zip(rows, want, out):
                self.assertEqual(str(w).lower(), g, f"{source}\n{emit.rust(model, bounds)}\n{args}")

    def test_antt_computes_the_same(self):
        antt = evidence.Antt.find(None, None)
        if antt is None:
            self.skipTest("no AnTT")
        project = {"Lib.antt": ""}
        for i, (_, model, _, rows, want) in enumerate(self.corpus[:60]):
            picked = list(zip(rows, want))[:: max(1, len(rows) // 8)][:8]
            project["Lib.antt"] += f"pub mod M{i}\npub mod C{i}\n"
            project[f"M{i}.antt"] = emit.specs(model, "fuzz.py")
            project[f"C{i}.antt"] = emit.cases(model, picked).replace("rattle_it.Model", f"rattle_it.M{i}")
        ok, out = antt.check(project)
        self.assertTrue(ok, out[-3000:])


if __name__ == "__main__":
    unittest.main()
