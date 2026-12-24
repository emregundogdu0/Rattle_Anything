"""Compare the original with the model and with the port. Each check says what it covered."""

from __future__ import annotations

import functools
import io
import itertools
import json
import os
import random
import shutil
import subprocess
import sys
import tarfile
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
from pathlib import Path

from . import emit
from .ir import WIDTHS, Bin, Function, Lit, Model, Unsupported, children
from .model import call, evaluate, turns
from .ranges import Bounds, _literals

EXHAUSTIVE = 2**16
TURNS = 500  # A `while` may take billions of turns on one input. Tests run those that take at most so many,
ALL_TURNS = 10**6  # and at most so many in all.


@dataclass
class Check:
    name: str
    status: str  # pass, fail, skipped
    detail: str
    cases: int = 0
    exhaustive: bool = False


# --- inputs ----------------------------------------------------------------------------


def _domain(t: str) -> int:
    return 2 if t == "bool" else 2 ** WIDTHS[t]


def allowed(fn: Function, args: list) -> bool:
    return fn.requires is None or bool(evaluate(fn.requires, {p.name: a for p, a in zip(fn.params, args)}))


def is_while(model: Model) -> bool:
    return model.loop is not None and model.loop.items is None


def inputs(model: Model, seed: int, count: int, most: int = EXHAUSTIVE) -> tuple[list[list], bool]:
    """Every input if there are at most 2^16, or some `most` spread over them; else edges, the source's constants,
    and random ones."""
    fn, left = model.function, ALL_TURNS

    def short(args: list) -> bool:
        nonlocal left
        if not is_while(model):
            return True
        took = turns(model, args, TURNS)
        left -= TURNS if took is None else took
        return took is not None

    total = 1
    for p in fn.params:
        total = total * _domain(p.type) if not p.is_list and total <= EXHAUSTIVE else EXHAUSTIVE + 1
    if total <= EXHAUSTIVE:
        axes = [[False, True] if p.type == "bool" else range(_domain(p.type)) for p in fn.params]
        every = [list(a) for a in itertools.product(*axes) if allowed(fn, list(a))]
        some = every[:: max(1, len(every) // most)]
        if all(left > 0 and short(a) for a in some):
            return some, len(some) == len(every)
        left = ALL_TURNS

    rng = random.Random(seed)
    marks = {m for v in _literals(fn) | (_literals_of(fn.requires) if fn.requires else set()) for m in (v - 1, v, v + 1)}

    def scalar(t: str):
        if t == "bool":
            return rng.random() < 0.5
        top = _domain(t) - 1
        edges = [m for m in marks | {0, 1, top - 1, top} if 0 <= m <= top]
        return rng.choice([rng.choice(edges), rng.randint(0, top), rng.randint(0, min(top, 100)),
                           rng.getrandbits(rng.randint(1, WIDTHS[t]))])

    def value(p, given: list):
        if p.is_list:
            return [scalar(p.element) for _ in range(rng.choice([0, 1, 2, 3, 5, 8, 21]))]
        same = [g for g, q in zip(given, fn.params) if q.type == p.type]
        if same and rng.random() < 0.2:
            return rng.choice(same)  # equal arguments are rare by chance and matter to comparisons
        return scalar(p.type)

    out: list[list] = []
    for _ in range(count * 50):
        args: list = []
        for p in fn.params:
            args.append(value(p, args))
        if allowed(fn, args) and short(args):
            out.append(args)
        if len(out) == count or left <= 0:
            break
    if not out:
        raise Unsupported("found no input that meets --requires" + (f" and takes at most {TURNS} turns" if is_while(model) else ""))
    return out, False


def _literals_of(e) -> set[int]:
    return ({e.value} if isinstance(e, Lit) else set()).union(*(_literals_of(c) for c in children(e)))


# --- the original ----------------------------------------------------------------------


def load(source: str, path: Path | None, name: str):
    """The original function. This runs the file, as importing it would."""
    space: dict = {"__name__": "rattle_it_original", "__file__": str(path)}
    if path:
        sys.path.insert(0, str(path.parent))
    try:
        exec(compile(source, str(path or "<source>"), "exec", dont_inherit=True), space)
    finally:
        if path:
            sys.path.pop(0)
    return space[name]


def answers(original, fn: Function, rows: list[list]) -> list:
    want = bool if fn.returns == "bool" else int
    out = []
    for args in rows:
        try:
            r = original(*[bytes(a) if p.type == "[u8]" else list(a) if p.is_list else a for p, a in zip(fn.params, args)])
        except Exception as e:  # the port has no such answer, so this is a mismatch
            r = f"{type(e).__name__}: {e}"
        out.append(r if type(r) is want else f"unexpected {r!r}")
    return out


def _call_text(fn: Function, args: list) -> str:
    return f"{fn.name}({', '.join(map(repr, args))})"


def compare(name: str, model: Model, rows: list[list], want: list, got: list, exhaustive: bool) -> Check:
    fn = model.function
    for args, w, g in zip(rows, want, got):
        if type(w) is not type(g) or w != g:
            return Check(name, "fail", f"{_call_text(fn, args)}: the original gives {w}, this gives {g}", len(rows))
    kind = "every input" if exhaustive else f"a sample, of calls with at most {TURNS} turns" if is_while(model) else "a sample"
    return Check(name, "pass", f"{len(rows)} inputs agree ({kind})", len(rows), exhaustive)


def check_model(model: Model, rows: list[list], want: list, exhaustive: bool) -> Check:
    return compare("model = original", model, rows, want, [call(model, r) for r in rows], exhaustive)


# --- the port, compiled by rustc -------------------------------------------------------


class NoRust(Exception):
    pass


@functools.cache
def _compilers() -> list[list[str]]:
    """rustc, then on Windows the GNU toolchain with the linker that it ships, which needs no Visual Studio."""
    out = [[os.environ.get("RATTLE_IT_RUSTC", "rustc")]]
    if os.name == "nt" and shutil.which("rustup"):
        gnu = ["rustup", "run", "stable-x86_64-pc-windows-gnu", "rustc"]
        root = subprocess.run([*gnu, "--print", "sysroot"], capture_output=True, text=True)
        if root.returncode == 0:
            linker = Path(root.stdout.strip(), "lib/rustlib/x86_64-pc-windows-gnu/bin/self-contained/x86_64-w64-mingw32-gcc.exe")
            out.append([*gnu, f"-Clinker={linker}"] if linker.exists() else gnu)
    return out


# Code that can't run may hold arithmetic that would overflow, which rustc denies by default.
_LINTS = ["-Awarnings", "-Aarithmetic_overflow", "-Aunconditional_panic"]


def run_rust(units: list[tuple[Model, Bounds, list[list]]], timeout: int = 120) -> list[list[str]]:
    """Compile the ports' bodies into one program with overflow checks, and run each on its rows."""
    if shutil.which("rustc") is None:
        raise NoRust("rustc isn't installed")
    arms, mods = [], []
    for i, (m, b, _) in enumerate(units):
        mods.append(f"mod u{i} {{\n{emit.rust(m, b)}}}\n")
        arms.append(f"            {i} => u{i}::{emit.rust_arm(m)},\n")
    program = ("#![allow(unused)]\n" + "".join(mods) + "fn main() {\n    use std::io::BufRead;\n"
               "    std::panic::set_hook(Box::new(|_| {}));\n"
               "    for line in std::io::stdin().lock().lines() {\n        let line = line.unwrap();\n"
               "        let mut words = line.split(' ');\n"
               "        let unit = words.next().unwrap().parse::<usize>().unwrap();\n"
               "        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match unit {\n" + "".join(arms)
               + "            _ => unreachable!(),\n        }));\n"
               "        println!(\"{}\", out.unwrap_or(\"panic\".to_string()));\n    }\n}\n")
    word = lambda v: str(v).lower() if isinstance(v, bool) else str(v) if isinstance(v, int) else ",".join(map(str, v)) or "-"
    stdin = "".join(" ".join([str(i), *map(word, r)]) + "\n" for i, (_, _, rows) in enumerate(units) for r in rows)
    with tempfile.TemporaryDirectory(prefix="rattle-it-") as tmp:
        src, exe = Path(tmp, "port.rs"), Path(tmp, "port.exe" if os.name == "nt" else "port")
        src.write_text(program, encoding="utf-8")
        for rustc in _compilers():
            built = subprocess.run([*rustc, "--edition=2021", "-Copt-level=1", "-Coverflow-checks=on", *_LINTS, "-o", str(exe), str(src)],
                                   capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
            if built.returncode == 0:
                break
            if "error: link" not in built.stderr:
                raise RuntimeError("rustc refused the port:\n" + built.stderr[:3000])
        else:
            raise NoRust("rustc has no working linker here; install one, or name another compiler in RATTLE_IT_RUSTC")
        ran = subprocess.run([str(exe)], input=stdin, capture_output=True, text=True, timeout=timeout)
    lines = iter(ran.stdout.split("\n"))
    return [[next(lines, "missing") for _ in rows] for _, _, rows in units]


def parse(text: str):
    return {"true": True, "false": False}.get(text, int(text) if text.isdigit() else text)


def check_port(model: Model, bounds: Bounds, rows: list[list], want: list, exhaustive: bool) -> Check:
    name = "port = original (rustc stand-in)"
    try:
        got = run_rust([(model, bounds, rows)])[0]
    except NoRust as e:
        return Check(name, "skipped", str(e))
    except (RuntimeError, subprocess.TimeoutExpired) as e:
        return Check(name, "fail", str(e))
    return compare(name, model, rows, want, [parse(g) for g in got], exhaustive)


# --- AnTT ------------------------------------------------------------------------------


@dataclass
class Antt:
    """AnTT's checker: a binary with its `lib` folder, or a Docker volume that holds both."""

    binary: str
    lib: str
    volume: str | None = None
    image: str = "rust:1-slim-bookworm"

    @staticmethod
    def find(binary: str | None, volume: str | None) -> "Antt | None":
        binary, volume = binary or os.environ.get("RATTLE_IT_ANTT"), volume or os.environ.get("RATTLE_IT_ANTT_VOLUME")
        if volume:
            return Antt("/work/rattle/antt/target/release/antt", "/work/rattle/antt/lib", volume)
        if binary:
            # target/release/antt, in AnTT's own folder
            return Antt(binary, str(Path(binary).resolve().parents[2] / "lib"))
        return None

    def check(self, files: dict[str, str], timeout: int = 300) -> tuple[bool, str]:
        project = {"name": "rattle_it", "mounts": {"std": self.lib, "native": self.lib + "/native"},
                   "native-extensions": ["nat"]}
        files = {**{f"src/{k}": v for k, v in files.items()}, "antt-project.json": json.dumps(project)}
        if self.volume:
            blob = io.BytesIO()
            with tarfile.open(fileobj=blob, mode="w") as tar:
                for name, text in files.items():
                    info = tarfile.TarInfo(name)
                    info.size = len(text.encode())
                    tar.addfile(info, io.BytesIO(text.encode()))
            run = subprocess.run(["docker", "run", "--rm", "-i", "--network", "none", "--memory", "4g",
                                  "-v", f"{self.volume}:/work:ro", "-e", "ANTT_CACHE_DIR=/tmp/cache", self.image, "sh", "-c",
                                  f"mkdir /tmp/p && cd /tmp/p && tar xf - && {self.binary} check . 2>&1"],
                                 input=blob.getvalue(), capture_output=True, timeout=timeout)
        else:
            with tempfile.TemporaryDirectory(prefix="rattle-it-") as tmp:
                for name, text in files.items():
                    path = Path(tmp, name)
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(text, encoding="utf-8", newline="\n")
                run = subprocess.run([self.binary, "check", tmp], stderr=subprocess.STDOUT, stdout=subprocess.PIPE,
                                     timeout=timeout, env={**os.environ, "ANTT_CACHE_DIR": str(Path(tmp, "cache"))})
        return run.returncode == 0, (run.stdout + (run.stderr or b"")).decode("utf-8", "replace")


def check_antt(antt: Antt | None, model: Model, origin: str, rows: list[list], want: list, count: int = 60) -> Check:
    """AnTT's kernel computes the model's text on some inputs and has to get the original's answers."""
    name = "model text = original (AnTT's kernel)"
    if antt is None:
        return Check(name, "skipped", "no AnTT; set --antt or --antt-volume")
    if any(isinstance(w, str) for w in want):
        return Check(name, "skipped", "the original has no answer for some input")
    step = max(1, len(rows) // count)
    picked = list(zip(rows, want))[::step][:count]
    files = {"Lib.antt": "pub mod Model\npub mod Cases\n", "Model.antt": emit.specs(model, origin)}
    # A checker that accepts everything would pass too, so it also has to refuse a wrong answer.
    args, answer = picked[0]
    wrong = [(args, (not answer) if isinstance(answer, bool) else answer + 1)]
    try:
        with ThreadPoolExecutor() as pool:
            runs = [pool.submit(antt.check, {**files, "Cases.antt": emit.cases(model, r)}) for r in (picked, wrong)]
            (ok, out), (fooled, why) = [r.result() for r in runs]
        if not ok:
            return Check(name, "fail", out.strip()[-1500:], len(picked))
        if not fooled and "case_0" not in why:
            return Check(name, "fail", "AnTT refused the wrong answer for another reason:\n" + why.strip()[-1500:], len(picked))
        if fooled:
            return Check(name, "fail", "AnTT also accepted a wrong answer, so its yes means nothing", len(picked))
    except (OSError, subprocess.TimeoutExpired) as e:
        return Check(name, "skipped", f"AnTT didn't run: {e}")
    return Check(name, "pass", f"{len(picked)} answers computed by the kernel, and a wrong one refused", len(picked))


def as_json(checks: list[Check]) -> list[dict]:
    return [asdict(c) for c in checks]
