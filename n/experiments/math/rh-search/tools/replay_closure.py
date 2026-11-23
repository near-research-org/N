#!/usr/bin/env python3
"""Kernel-replay audit of a prebuilt library closure.

Importing a compiled .olean trusts whoever compiled it: `#print axioms` on an
imported theorem cannot detect a declaration that was admitted without kernel
checking.  This script computes the transitive import closure of ROOT_MODULE
restricted to modules whose sources live in the prebuilt workspace (not Mathlib
and its standard dependencies) and replays each of those modules through the
Lean kernel with the toolchain's `leanchecker`.

    python3 replay_closure.py list   ROOT_MODULE          # print closure + sizes
    python3 replay_closure.py replay ROOT_MODULE [JOBS]   # replay, resumable

Results accumulate in n/experiments/math/rh-search/ledger/replay-<ROOT_MODULE>.jsonl
(one line per module: ok / failed + output).  Mathlib itself is NOT replayed
here (`leanchecker --fresh` would do that and takes hours).
"""
import json
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent
ROOT = SEARCH.parents[1]
TRUSTED_PREFIXES = ("Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
                    "ImportGraph", "LeanSearchClient", "Lean", "Init", "Std", "Lake")


def workspace():
    env = json.loads((ROOT / ".build" / "environment.json").read_text())
    mathlib = Path(env["mathlib"])
    packages = mathlib.parent
    return packages.parent.parent, packages, mathlib


def source_of(module, slice_root, packages):
    rel = Path(*module.split(".")).with_suffix(".lean")
    for base in [slice_root] + sorted(p for p in packages.iterdir() if p.is_dir()):
        if (base / rel).is_file():
            return base / rel
    return None


def closure(root_module):
    slice_root, packages, _ = workspace()
    seen, order, stack = {}, [], [root_module]
    while stack:
        module = stack.pop()
        if module in seen or module.split(".")[0] in TRUSTED_PREFIXES:
            continue
        source = source_of(module, slice_root, packages)
        seen[module] = source
        if source is None:
            continue
        order.append(module)
        text = source.read_text(errors="replace")
        for match in re.finditer(r"(?m)^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.«»']+)", text):
            stack.append(match.group(1))
    missing = sorted(m for m, s in seen.items() if s is None)
    return order, seen, missing


def lean_path():
    slice_root, packages, mathlib = workspace()
    paths = [mathlib / ".lake/build/lib/lean"]
    for package in sorted(packages.iterdir()):
        lib = package / ".lake/build/lib/lean"
        if package.name != "mathlib" and lib.is_dir():
            paths.append(lib)
    paths.append(slice_root / ".lake/build/lib/lean")
    return os.pathsep.join(map(str, paths))


def main():
    mode, root_module = sys.argv[1], sys.argv[2]
    order, seen, missing = closure(root_module)
    lines = sum(len(seen[m].read_text(errors="replace").splitlines()) for m in order)
    print(f"closure of {root_module}: {len(order)} workspace modules, {lines} source lines; "
          f"unresolved imports: {missing[:10]}")
    if mode == "list":
        tops = {}
        for m in order:
            key = ".".join(m.split(".")[:4])
            tops[key] = tops.get(key, 0) + 1
        for key, count in sorted(tops.items(), key=lambda kv: -kv[1])[:40]:
            print(f"  {count:5d}  {key}")
        return 0
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    checker = shutil.which("leanchecker")
    if not checker:
        lean = shutil.which("lean")
        real = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
        checker = str(real / "bin" / "leanchecker")
    ledger = SEARCH / "ledger" / f"replay-{root_module}.jsonl"
    done = set()
    if ledger.exists():
        for line in ledger.read_text().splitlines():
            record = json.loads(line)
            if record["status"] == "ok":
                done.add(record["module"])
    todo = [m for m in order if m not in done]
    if mode == "one":
        todo = [root_module]
    print(f"already ok: {len(done)}; to replay: {len(todo)}; jobs: {jobs}", flush=True)
    env = dict(os.environ, LEAN_PATH=lean_path())
    started = time.time()

    def replay(module):
        t0 = time.time()
        try:
            proc = subprocess.run(["nice", "-n", "10", checker, module], env=env, text=True,
                                  capture_output=True, timeout=7200)
            status = "ok" if proc.returncode == 0 else "failed"
            output = (proc.stdout + proc.stderr)[-3000:]
        except subprocess.TimeoutExpired:
            status, output = "timeout", ""
        record = {"module": module, "status": status, "seconds": round(time.time() - t0, 1),
                  "output": output}
        with open(ledger, "a") as handle:
            handle.write(json.dumps(record) + "\n")
        return record

    failed = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for i, record in enumerate(pool.map(replay, todo), 1):
            if record["status"] != "ok":
                failed += 1
                print(f"FAILED {record['module']}: {record['output'][-400:]}", flush=True)
            if i % 25 == 0 or i == len(todo):
                print(f"{i}/{len(todo)} replayed, failed={failed}, "
                      f"elapsed={round(time.time() - started)}s", flush=True)
    print(f"DONE: {len(todo) - failed} ok, {failed} not ok")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
