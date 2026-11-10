#!/usr/bin/env python3
"""Compile FTN and independent, unconditional benchmarks. Open proofs exit 1.

Configure a built, pinned Mathlib with --mathlib PATH, or run `lake update`
and `lake exe cache get` first. No N/Bend runtime or GRH build cache is used.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".build"
PIN = "d13f23b723b8a846827a245b89c10fc7d3f11612"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def environment(mathlib=None):
    BUILD.mkdir(exist_ok=True)
    saved = BUILD / "environment.json"
    selected = mathlib or os.environ.get("FTN_MATHLIB")
    if not selected and (ROOT / ".lake/packages/mathlib").is_dir():
        selected = ROOT / ".lake/packages/mathlib"
    if not selected and saved.exists():
        selected = json.loads(saved.read_text())["mathlib"]
    if not selected:
        raise RuntimeError("Provide --mathlib PATH to the built pinned Mathlib, or fetch the Lake dependencies.")
    lib = Path(selected).expanduser().resolve()
    rev = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"], text=True).strip()
    if rev != PIN:
        raise RuntimeError(f"Mathlib revision {rev} differs from pinned {PIN}")
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if (lib / "lean-toolchain").read_text().strip() != toolchain:
        raise RuntimeError("Mathlib and FTN toolchains differ")
    lean = os.environ.get("FTN_LEAN") or shutil.which("lean")
    if not lean:
        raise RuntimeError("Lean is not on PATH; set FTN_LEAN to the pinned Lean executable")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    if toolchain.rsplit(":v", 1)[-1] not in version:
        raise RuntimeError(f"Wrong Lean version: {version}")
    paths = [lib / ".lake/build/lib/lean"]
    manifest = json.loads((lib / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        name = package["name"]
        choices = [lib / ".lake/packages" / name, lib.parent / name]
        dependency = next((p / ".lake/build/lib/lean" for p in choices
                           if (p / ".lake/build/lib/lean").is_dir()), None)
        # The manifest also lists build-tool dependencies (e.g. Cli) which
        # need not supply an imported proof library. Lean checks actual imports.
        if dependency is not None:
            paths.append(dependency)
    if not (paths[0] / "Mathlib.olean").exists():
        raise RuntimeError("Mathlib.olean is missing; fetch or build the Mathlib cache")
    saved.write_text(json.dumps({"mathlib": str(lib), "revision": rev}, indent=2) + "\n")
    return lean, version, paths


def compile_file(lean, paths, repo, module, target=False):
    source = repo / (module + ".lean")
    outdir = repo / ".build"
    outdir.mkdir(exist_ok=True)
    artifact = outdir / (module + ".olean")
    # No stale proof artifact may stand in for an unsuccessful compilation.
    for suffix in (".olean", ".olean.server", ".olean.private", ".ilean"):
        (outdir / (module + suffix)).unlink(missing_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    process = subprocess.run([lean, "--json", "-o", str(artifact), str(source)],
                             cwd=repo, env=env, text=True, capture_output=True)
    log = BUILD / "logs" / f"{repo.name}-{module}.jsonl"
    log.parent.mkdir(exist_ok=True)
    log.write_text(process.stdout + process.stderr)
    messages = []
    other_output = []
    for line in process.stdout.splitlines():
        try:
            messages.append(json.loads(line))
        except json.JSONDecodeError:
            if line.strip():
                other_output.append(line)
    errors = [m for m in messages if m.get("severity") == "error"]
    warnings = [m for m in messages if m.get("severity") == "warning"]
    admissions = [m for m in warnings if "sorry" in m.get("data", "")]
    bad_axioms = []
    import re
    for m in messages:
        data = m.get("data", "")
        for block in re.findall(r"depends on axioms:.*?\[([^]]*)\]", data, re.S):
            bad_axioms.extend(a.strip() for a in block.split(",")
                              if a.strip() and a.strip() not in ALLOWED_AXIOMS)
    mathematical = errors and all(
        "Tactic `done` failed" in m.get("data", "") or
        m.get("data", "").startswith("unsolved goals") for m in errors)
    # After an elaboration error Lean inserts sorryAx only for error recovery,
    # so later #print commands can describe the failed declaration. Such a
    # declaration is still rejected, and we never retain its artifact.
    recovery_axioms = [a for a in bad_axioms if a == "sorryAx"] if mathematical else []
    if mathematical:
        bad_axioms = [a for a in bad_axioms if a != "sorryAx"]
    if not process.returncode and not errors and not admissions and not bad_axioms and not other_output:
        status = "proved" if target else "checked"
    elif target and mathematical and not admissions and not bad_axioms and not other_output:
        status = "open"
    else:
        status = "build_error"
    if status not in ("checked", "proved"):
        for suffix in (".olean", ".olean.server", ".olean.private", ".ilean"):
            (outdir / (module + suffix)).unlink(missing_ok=True)
    return {"module": module, "source": str(source), "status": status,
            "exit_code": process.returncode, "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "errors": errors, "admissions": admissions, "unexpected_axioms": bad_axioms,
            "error_recovery_axioms": recovery_axioms,
            "other_output": other_output, "stderr": process.stderr, "log": str(log)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib")
    parser.add_argument("--foundation-only", action="store_true")
    parser.add_argument("--only", choices=["rh", "grh", "grh-suite", "pvsnp", "cook-levin", "complexity"])
    args = parser.parse_args()
    try:
        lean, version, dependencies = environment(args.mathlib)
    except (RuntimeError, OSError, subprocess.CalledProcessError) as exc:
        print(f"SETUP ERROR: {exc}", file=sys.stderr)
        return 2
    report = {"lean": version, "mathlib_revision": PIN,
              "foundation_sha256": hashlib.sha256((ROOT / "FTN.lean").read_bytes()).hexdigest(),
              "results": []}

    def run(repo, module, target=False, extra=()):
        result = compile_file(lean, [BUILD, *extra, *dependencies], repo, module, target)
        report["results"].append(result)
        print(f"{repo.name}/{module}: {result['status'].upper()}", flush=True)
        for message in result["errors"]:
            print(message.get("data", message), flush=True)
        return result["status"] in ("checked", "proved")

    core_ok = run(ROOT, "FTN")
    if core_ok:
        core_ok = run(ROOT, "Checks")
    if core_ok and not args.foundation_only:
        grh = ROOT / "math/GRH"
        pnp = ROOT / "math/PvsNP"
        if args.only in (None, "rh", "grh", "grh-suite"):
            if run(grh, "RHBridge") and run(grh, "Statements", extra=[grh / ".build"]):
                if args.only in (None, "rh", "grh-suite"):
                    run(grh, "RH", target=True, extra=[grh / ".build"])
                if args.only in (None, "grh", "grh-suite"):
                    run(grh, "GRH", target=True, extra=[grh / ".build"])
        if args.only in (None, "pvsnp", "cook-levin", "complexity") and run(pnp, "Definitions"):
            if args.only in (None, "cook-levin", "complexity") and run(pnp, "SAT", extra=[pnp / ".build"]):
                run(pnp, "CookLevin", target=True, extra=[pnp / ".build"])
            if args.only in (None, "pvsnp", "complexity"):
                run(pnp, "PvsNP", target=True, extra=[pnp / ".build"])
    report["status"] = ("build_error" if any(r["status"] == "build_error" for r in report["results"])
                        else "open" if any(r["status"] == "open" for r in report["results"])
                        else "checked")
    (BUILD / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return {"checked": 0, "open": 1, "build_error": 2}[report["status"]]


if __name__ == "__main__":
    raise SystemExit(main())
