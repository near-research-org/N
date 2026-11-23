#!/usr/bin/env python3
"""Rebuild every Lean result of this search from source and print one audit table.

    python3 n/experiments/math/rh-search/tools/verify_all.py

Order: RHCore, the repo's iteration 041-048 chain (unchanged sources), then every
module listed in n/experiments/math/rh-search/lean/MODULES (one file name per line, in
dependency order; lines starting with # are comments).  Each file goes through
leancheck.py --keep; the table shows, per headline declaration, the axioms it
depends on and whether the OAI library is in its import closure.

Exit 0 only if every file is CLEAN.  Nothing here touches the benchmark registry;
`nix run .#check -- --only rh` remains the repo's own gate for n/experiments/math/GRH/RH.lean.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent
ROOT = SEARCH.parents[1]
LEAN = SEARCH / "lean"


def imports_of(path):
    return re.findall(r"(?m)^import\s+([A-Za-z0-9_.']+)", path.read_text())


def local_source(module):
    candidate = LEAN / f"{module}.lean"
    if candidate.is_file():
        return candidate
    hits = list((ROOT / "n/experiments/math/GRH/src").rglob(f"{module}.lean"))
    return hits[0] if len(hits) == 1 else None


def uses_oai(path, seen=None):
    seen = seen if seen is not None else set()
    for module in imports_of(path):
        if module.startswith("OAI."):
            return True
        if module in seen:
            continue
        seen.add(module)
        source = local_source(module)
        if source is not None and uses_oai(source, seen):
            return True
    return False


def check(path):
    proc = subprocess.run([sys.executable, str(HERE / "leancheck.py"), str(path), "--keep", "--json"],
                          text=True, capture_output=True)
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError:
        return {"clean": False, "errors": [{"line": None, "data": proc.stdout[-500:] + proc.stderr[-500:]}],
                "axiom_audits": {}, "seconds": 0}


def main():
    ok = True
    rows = []
    core = check(LEAN / "RHCore.lean")
    ok &= core["clean"]
    rows.append(("RHCore.lean", core, False))
    chain = subprocess.run([sys.executable, str(HERE / "build_chain.py")], text=True, capture_output=True)
    chain_ok = chain.returncode == 0
    ok &= chain_ok
    print(f"{'CLEAN' if chain_ok else 'NOT CLEAN'}  iteration 041-048 chain (20 files, unchanged sources)")
    listing = LEAN / "MODULES"
    names = [l.strip() for l in listing.read_text().splitlines()
             if l.strip() and not l.startswith("#")] if listing.is_file() else []
    for name in names:
        path = LEAN / name
        result = check(path)
        ok &= result["clean"]
        rows.append((name, result, uses_oai(path)))
    for name, result, oai in rows:
        verdict = "CLEAN" if result["clean"] else "NOT CLEAN"
        print(f"{verdict:9}  {name}  ({result.get('seconds', 0)}s)  imports OAI: {'yes' if oai else 'no'}")
        for error in result.get("errors", [])[:5]:
            print(f"    line {error['line']}: {error['data'][:300]}")
        for declaration, axioms in result.get("axiom_audits", {}).items():
            extra = sorted(set(axioms) - {"propext", "Classical.choice", "Quot.sound"})
            print(f"    {declaration}: {'standard axioms' if not extra else 'NONSTANDARD ' + str(extra)}")
    print("ALL CLEAN" if ok else "SOMETHING IS NOT CLEAN")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
