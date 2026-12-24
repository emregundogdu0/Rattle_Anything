"""The `Prove` step of action.yml: runs `rattle-it prove` on each line of $FUNCTIONS and reports on the job's page."""

from __future__ import annotations

import json
import os
import re
import shlex
import shutil
import subprocess
import sys
from pathlib import Path

NOTE = ("Rattle proves that the port equals the model, for every input that the contract allows. That the model means what "
        "the Python does is tested on inputs, not proved. The Rattle compiler is an unofficial build, pinned by its hash.")


def prove(words: list[str], folder: Path, work: Path, bazel: str) -> tuple[bool, str, dict]:
    """Whether Rattle proved it, what to say about it, and the port's evidence.json if there is a port."""
    # -P: a file of the caller's repository, such as `random.py`, mustn't stand in for Python's own.
    command = [sys.executable, "-P", "-m", "rattle_it", "prove", *words, "-o", str(folder), "--force",
               "--bazel", bazel, f"--bazel-flag=--disk_cache={work / 'cache'}"]
    said = ""
    with subprocess.Popen(command, stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace") as process:
        for line in process.stderr:
            print(line, end="", flush=True)
            said = line.strip() or said
    evidence = folder / "evidence.json"
    report = json.loads(evidence.read_text(encoding="utf-8")) if evidence.exists() else {}
    if not report:
        return False, said.removeprefix("rattle-it: ") or f"exit code {process.returncode}", {}
    failed = [f"{c['name']}: {c['detail']}" for c in report["checks"] if c["status"] == "fail"]
    return process.returncode == 0, "; ".join(failed) or report["rattle_proof"], report


def cell(text: str) -> str:
    return text.replace("&", "&amp;").replace("<", "&lt;").replace("|", "\\|").replace("\n", "<br>")


def code(text: str) -> str:
    return "`" + text.replace("|", "\\|").replace("`", "'") + "`"


def annotation(target: str, why: str) -> str:
    """The failure as GitHub shows it beside the code."""
    escape = lambda s: s.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    file, _, name = target.rpartition("::")
    line = re.search(r"\bline (\d+): ", why) if "can't port this" in why else None
    where = escape(file).replace(":", "%3A").replace(",", "%2C") + (f",line={line[1]}" if line else "")
    return f"::error file={where},title=rattle-it::{escape(f'{name}: {why}')}"


def main() -> int:
    work = Path(os.environ["RATTLE_IT_WORK"])
    try:
        lines = [words for s in os.environ["FUNCTIONS"].splitlines() if (words := shlex.split(s, comments=True))]
    except ValueError as e:
        print(f"::error title=rattle-it::`functions` has a line that can't be read: {e}")
        return 1
    if not lines:
        print("::error title=rattle-it::`functions` is empty; write lines such as `src/price.py::discount`")
        return 1
    bazel = shutil.which("bazel", path=str(work))
    ports, rows, proved, decided = work / "ports", [], 0, False
    for words in lines:
        name = words[0].rpartition("::")[2]
        if not name.isidentifier():
            ok, why, report = False, "write it as `file.py::function`, and its options after it", {}
        else:
            print(f"::group::{words[0]}", flush=True)
            folder = work / f"{name}_rt"
            shutil.rmtree(folder, ignore_errors=True)
            ok, why, report = prove(words, folder, work, bazel)
            print("::endgroup::", flush=True)
            if report:
                if len(report["checks"]) > 3:  # Bazel ran, and its server would keep its memory
                    subprocess.run([bazel, "shutdown"], cwd=folder)
                decided |= ok or "Rattle left open" in why
                kept, n = ports / folder.name, 2
                while kept.exists():
                    kept, n = ports / f"{name}_{n}_rt", n + 1
                for file in [*report["files"], "evidence.json"]:
                    (kept / file).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(folder / file, kept / file)
        proved += ok
        print(f"{'proved' if ok else 'NOT PROVED'}  {words[0]}: {why}", flush=True)
        if not ok:
            print(annotation(words[0], why), flush=True)
        says = "<br>".join(map(code, [*report.get("limits", []), report["contract"][-1]])) if report else ""
        tested = "<br>".join(cell(f"{c['name']}: {c['status']}, {c['detail']}") for c in report.get("checks", [])[:3])
        rows.append(f"| {code(words[0])} | {'✅ proved' if ok else '❌ ' + cell(why)} | {says} | {tested} |")
    summary = "\n".join([f"### Rattle proved {proved} of {len(lines)} functions", "",
                         "| Function | Rattle | Contract | Tested |", "|---|---|---|---|", *rows, "", NOTE, ""])
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as out:
        out.write(summary)
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
        out.write(f"ports={ports}\ndecided={str(decided).lower()}\n")
    return int(proved < len(lines))


if __name__ == "__main__":
    sys.exit(main())
