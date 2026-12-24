"""rattle-it: port a Python function to Rattle, with a contract that is the whole function."""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import __version__, emit, evidence, proof
from .ir import Unsupported
from .model import build
from .python_source import functions, read_function
from .ranges import analyse

PROOF = "NOT RUN: Rattle has not checked this port yet"


def translate(source: str, name: str, types: dict[str, str], default_int: str, requires: str | None, max_len: int):
    fn = read_function(source, name, types, default_int, requires)
    model = build(fn)
    return model, analyse(model, max_len)


def files(model, bounds, origin: str) -> dict[str, str]:
    out = {"src/lib.rt": emit.rattle(model, bounds, origin), "specs/Lib.antt": emit.specs(model, origin),
           "proofs/Lib.antt": emit.proofs(model, bounds), **emit.bazel(model.function)}
    loop = emit.invariants(model, bounds)
    if loop:
        out["proofs/Invariants.antt"] = loop
    return out


def _target(text: str) -> tuple[Path, str]:
    path, sep, name = text.rpartition("::")
    if not sep:
        raise SystemExit("name the function too, as in `file.py::function`")
    return Path(path), name


def _types(items: list[str]) -> dict[str, str]:
    out = {}
    for item in items:
        for pair in item.split(","):
            name, sep, t = pair.partition("=")
            if not sep:
                raise SystemExit(f"--types takes NAME=TYPE, not `{pair}`")
            out[name.strip()] = t.strip()
    return out


def scan(a) -> int:
    source = Path(a.file).read_text(encoding="utf-8")
    rows = []
    for f in functions(ast.parse(source)):
        try:
            model, bounds = translate(source, f.name, {}, a.int, None, a.max_len)
            rows.append((f.name, f.lineno, True, f"{len(model.function.params)} parameters, {bounds.word}"
                         + (", one loop" if model.loop else "")))
        except Unsupported as e:
            rows.append((f.name, f.lineno, False, str(e)))
    if a.json:
        print(json.dumps([dict(zip(("function", "line", "portable", "detail"), r)) for r in rows], indent=2))
        return 0
    for name, _, ok, detail in rows:
        print(f"  {'yes' if ok else 'no ':3}  {name:24} {detail}")
    print(f"{sum(r[2] for r in rows)} of {len(rows)} functions can be ported today")
    return 0


def port(a) -> int:
    path, name = _target(a.target)
    source = path.read_text(encoding="utf-8")
    model, bounds = translate(source, name, _types(a.types), a.int, a.requires, a.max_len)
    fn = model.function
    out = Path(a.out or f"{name}_rt")
    generated = files(model, bounds, path.name)
    mine = out / "evidence.json"
    if out.exists() and any(out.iterdir()) and not (mine.exists() and a.force):
        raise SystemExit(f"{out} isn't empty; pass --force to replace an earlier port there")

    rows, exhaustive = evidence.inputs(model, a.seed, a.cases)
    want = evidence.answers(evidence.load(source, path.resolve(), name), fn, rows)
    antt = evidence.Antt.find(a.antt, a.antt_volume)
    with ThreadPoolExecutor() as pool:
        ran = [pool.submit(evidence.check_model, model, rows, want, exhaustive),
               pool.submit(evidence.check_antt, antt, model, path.name, rows, want),
               pool.submit(evidence.check_port, model, bounds, rows, want, exhaustive)]
        checks = [r.result() for r in ran]
    for rel, text in generated.items():
        file = out / rel
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text, encoding="utf-8", newline="\n")
    state = PROOF
    if a.command == "prove" and not any(c.status == "fail" for c in checks):
        proved = proof.check(out, fn, bounds.word, rows, want, [a.bazel], a.bazel_flag)
        checks.append(proved)
        state = f"{'PROVED' if proved.status == 'pass' else 'NOT PROVED'}: {proved.detail}"
    failed = any(c.status == "fail" for c in checks)
    limits = emit.requires_clauses(model, bounds)
    report = {"rattle_it": __version__, "function": f"{path.name}::{name}", "rattle_revision": emit.RATTLE_REV,
              "source_sha256": hashlib.sha256(source.encode()).hexdigest(), "seed": a.seed,
              "contract": emit.contract(model, bounds), "limits": limits,
              "checks": evidence.as_json(checks), "rattle_proof": state,
              "files": {k: hashlib.sha256(v.encode()).hexdigest() for k, v in sorted(generated.items())}}
    mine.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    if a.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
        return int(failed)
    print(f"{path.name}::{name} -> {out}")
    for c in checks:
        print(f"  {c.status:8} {c.name}: {c.detail}")
    if state == PROOF:
        print(f"  {'not run':8} {proof.NAME}: `rattle-it prove` runs it")
    for limit in limits:
        print(f"  limit    {limit}")
    print("  contract " + emit.contract(model, bounds)[-1])
    return int(failed)


def main(argv: list[str] | None = None) -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")  # contracts need it, and Windows consoles default to less
    p = argparse.ArgumentParser(prog="rattle-it", description=__doc__)
    p.add_argument("--version", action="version", version=__version__)
    sub = p.add_subparsers(dest="command", required=True)
    s = sub.add_parser("scan", help="list which functions of a file can be ported, and why the others can't")
    s.add_argument("file")
    t = sub.add_parser("port", help="write a function's model, port and proofs, and compare them with the original")
    r = sub.add_parser("prove", help="port a function, then have Rattle check the proof. This needs Rattle's compiler: "
                                     "the port's MODULE.bazel says where")
    r.add_argument("--bazel", default="bazel", help="Bazel's binary")
    r.add_argument("--bazel-flag", action="append", default=[], metavar="FLAG", help="such as --bazel-flag=--disk_cache=DIR")
    for q in (t, r):
        q.add_argument("target", help="file.py::function")
        q.add_argument("-o", "--out")
        q.add_argument("--types", action="append", default=[], metavar="NAME=TYPE", help="a parameter's type, such as x=u8")
        q.add_argument("--requires", help='a limit on the inputs, in Python, such as "y != 0"')
        q.add_argument("--cases", type=int, default=2000)
        q.add_argument("--seed", type=int, default=0)
        q.add_argument("--force", action="store_true")
        q.add_argument("--antt", help="AnTT's binary, at target/release/antt in its folder")
        q.add_argument("--antt-volume", help="a Docker volume with a built rattle/antt")
    for q in (s, t, r):
        q.add_argument("--int", default="u32", choices=["u8", "u16", "u32", "u64"], help="what a plain `int` is")
        q.add_argument("--max-len", type=int, default=2**32 - 1, help="the longest list, where that matters")
        q.add_argument("--json", action="store_true")
    a = p.parse_args(argv)
    try:
        return {"scan": scan, "port": port, "prove": port}[a.command](a)
    except Unsupported as e:
        print(f"rattle-it: can't port this: {e}", file=sys.stderr)
        return 2
    except (OSError, SyntaxError) as e:
        print(f"rattle-it: {e}", file=sys.stderr)
        return 2
