#!/usr/bin/env python3
"""Compile ONE Lean file against the pinned toolchain and audit it.

    python3 n/experiments/math/rh-search/tools/leancheck.py FILE.lean [--keep] [--json]

* Uses the Lean, Mathlib and package build recorded by the repo gate
  (.build/environment.json), plus this worktree's FTN.olean and the search core.
* At most SLOTS compilations run at once across every agent on this machine
  (each Lean process maps several GB of Mathlib); the rest wait their turn.
* --keep stores FILE's .olean in n/experiments/math/rh-search/lean/.build so other search
  modules can import it by module name (the file's base name).  Without --keep
  nothing is stored.
* Exit 0: no errors, no `sorry`, and every `#print axioms` audit uses only
  propext / Classical.choice / Quot.sound.  Exit 1: anything else.  Exit 2: setup.

The verdict printed here is the only accepted evidence that a lemma is proved.
"""
import argparse
import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent
ROOT = SEARCH.parents[1]
CORE_BUILD = SEARCH / "lean" / ".build"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SLOTS = int(os.environ.get("RH_SEARCH_LEAN_SLOTS", "3"))
TIMEOUT = int(os.environ.get("RH_SEARCH_LEAN_TIMEOUT", "1500"))
LOCK_DIR = Path(tempfile.gettempdir()) / "rh-search-lean-slots"


def lean_path():
    env = json.loads((ROOT / ".build" / "environment.json").read_text())
    mathlib = Path(env["mathlib"])
    packages = mathlib.parent
    paths = [CORE_BUILD, ROOT / ".build", mathlib / ".lake/build/lib/lean"]
    for package in sorted(packages.iterdir()):
        lib = package / ".lake/build/lib/lean"
        if package.name != "mathlib" and lib.is_dir():
            paths.append(lib)
    # The workspace that owns the pinned Mathlib also holds prebuilt libraries
    # (e.g. `OAI.*`); they are importable but every use must pass the axiom audit.
    workspace = packages.parent / "build/lib/lean"
    if workspace.is_dir():
        paths.append(workspace)
    return paths


def acquire_slot():
    LOCK_DIR.mkdir(exist_ok=True)
    handles = [open(LOCK_DIR / f"slot-{i}.lock", "w") for i in range(SLOTS)]
    while True:
        for handle in handles:
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return handle
            except BlockingIOError:
                continue
        time.sleep(2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file")
    parser.add_argument("--keep", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--info", action="store_true",
                        help="also print #check / #eval / #print output (not axiom audits)")
    args = parser.parse_args()
    source = Path(args.file).resolve()
    if not source.is_file():
        print(f"SETUP ERROR: no such file {source}", file=sys.stderr)
        return 2
    lean = os.environ.get("FTN_LEAN") or shutil.which("lean")
    if not lean or not (ROOT / ".build" / "FTN.olean").is_file():
        print("SETUP ERROR: Lean or .build/FTN.olean missing; run the repo gate once", file=sys.stderr)
        return 2
    CORE_BUILD.mkdir(parents=True, exist_ok=True)
    module = source.stem
    if args.keep:
        artifact = CORE_BUILD / f"{module}.olean"
        for suffix in (".olean", ".olean.server", ".olean.private", ".ilean"):
            (CORE_BUILD / f"{module}{suffix}").unlink(missing_ok=True)
        scratch = None
    else:
        scratch = tempfile.mkdtemp(prefix="rh-search-olean-")
        artifact = Path(scratch) / f"{module}.olean"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, lean_path())))
    waited = time.time()
    slot = acquire_slot()
    started = time.time()
    try:
        process = subprocess.run([lean, "--json", "-o", str(artifact), str(source)],
                                 cwd=source.parent, env=env, text=True,
                                 capture_output=True, timeout=TIMEOUT)
        timed_out = False
    except subprocess.TimeoutExpired as exc:
        process = subprocess.CompletedProcess(exc.cmd, 124, exc.stdout or "", exc.stderr or "")
        timed_out = True
    finally:
        fcntl.flock(slot, fcntl.LOCK_UN)
    seconds = time.time() - started
    messages, other = [], []
    stdout = process.stdout if isinstance(process.stdout, str) else (process.stdout or b"").decode()
    for line in stdout.splitlines():
        try:
            messages.append(json.loads(line))
        except json.JSONDecodeError:
            if line.strip():
                other.append(line)
    errors = [m for m in messages if m.get("severity") == "error"]
    sorries = [m for m in messages if m.get("severity") == "warning" and "sorry" in m.get("data", "")]
    audits = {}
    for m in messages:
        data = m.get("data", "")
        for name, block in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", data, re.S):
            audits[name] = [a.strip() for a in block.split(",") if a.strip()]
        for name in re.findall(r"'([^']+)' does not depend on any axioms", data):
            audits[name] = []
    bad = {name: sorted(set(axioms) - ALLOWED) for name, axioms in audits.items()
           if set(axioms) - ALLOWED}
    source_text = source.read_text()
    # Scan code only: drop block/doc comments and line comments before looking for
    # proof escapes. Lean's own `sorry` warning and the axiom audit remain the
    # authoritative checks; this catches `axiom` declarations and `native_decide`.
    code = re.sub(r"/-.*?-/", " ", source_text, flags=re.S)
    code = re.sub(r"--[^\n]*", " ", code)
    forbidden = [word for word in ("sorry", "admit", "axiom", "native_decide", "unsafe", "opaque")
                 if re.search(r"\b" + re.escape(word) + r"\b", code)]
    clean = (not timed_out and process.returncode == 0 and not errors and not sorries
             and not bad and not other and not forbidden)
    if not clean and args.keep:
        for suffix in (".olean", ".olean.server", ".olean.private", ".ilean"):
            (CORE_BUILD / f"{module}{suffix}").unlink(missing_ok=True)
    if scratch:
        shutil.rmtree(scratch, ignore_errors=True)
    result = {
        "file": str(source), "module": module, "clean": clean,
        "sha256": hashlib.sha256(source_text.encode()).hexdigest(),
        "exit_code": process.returncode, "timed_out": timed_out,
        "seconds": round(seconds, 1), "waited_seconds": round(started - waited, 1),
        "errors": [{"line": m.get("pos", {}).get("line"), "data": m.get("data", "")} for m in errors],
        "sorry_warnings": len(sorries), "forbidden_tokens": forbidden,
        "axiom_audits": audits, "nonstandard_axioms": bad,
        "other_output": other[:20], "stderr": (process.stderr or "")[-2000:],
        "kept_olean": str(artifact) if (args.keep and clean) else None,
    }
    if args.json:
        print(json.dumps(result, indent=1))
    else:
        verdict = "CLEAN" if clean else ("TIMEOUT" if timed_out else "NOT CLEAN")
        print(f"{verdict}: {source.name}  ({result['seconds']}s, waited {result['waited_seconds']}s)")
        print(f"  errors={len(errors)} sorry={len(sorries)} forbidden={forbidden} "
              f"audited={len(audits)} nonstandard_axioms={bad or 'none'}")
        for e in result["errors"][:25]:
            print(f"  line {e['line']}: {e['data'][:1200]}")
        if len(errors) > 25:
            print(f"  ... {len(errors) - 25} more errors")
        for line in other[:10]:
            print("  other:", line[:300])
        for name, axioms in audits.items():
            print(f"  axioms {name}: {axioms}")
        if args.info:
            for m in messages:
                if m.get("severity") == "information" and "axioms" not in m.get("data", ""):
                    print(f"  info line {m.get('pos', {}).get('line')}: {m.get('data', '')[:1500]}")
    return 0 if clean else 1


if __name__ == "__main__":
    raise SystemExit(main())
