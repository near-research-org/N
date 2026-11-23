#!/usr/bin/env python3
"""Compile FTN and independent, unconditional benchmarks. Open proofs exit 1.

Run with `nix run .#check -- [options]`. Configure a built, pinned Mathlib with --mathlib PATH, or run `lake update`
and `lake exe cache get` in n/lean first. `FTN.n` is checked and verified in sync with
`FTN.lean` via Bend 2 before Lean compilation; no GRH build cache is used.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
LAKE = ROOT / "n/lean"
BUILD = LAKE / ".build"
PIN = "d13f23b723b8a846827a245b89c10fc7d3f11612"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def environment(mathlib=None):
    BUILD.mkdir(exist_ok=True)
    saved = BUILD / "environment.json"
    selected = mathlib or os.environ.get("FTN_MATHLIB")
    if not selected and (LAKE / ".lake/packages/mathlib").is_dir():
        selected = LAKE / ".lake/packages/mathlib"
    if not selected and saved.exists():
        selected = json.loads(saved.read_text())["mathlib"]
    if not selected:
        raise RuntimeError("Provide --mathlib PATH to the built pinned Mathlib, or fetch the Lake dependencies.")
    lib = Path(selected).expanduser().resolve()
    rev = subprocess.check_output(["git", "-C", str(lib), "rev-parse", "HEAD"], text=True).strip()
    if rev != PIN:
        raise RuntimeError(f"Mathlib revision {rev} differs from pinned {PIN}")
    toolchain = (LAKE / "lean-toolchain").read_text().strip()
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


def compile_file(lean, paths, repo, module, target=False, declaration=None):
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
    audits = {}
    for m in messages:
        data = m.get("data", "")
        for name, block in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", data, re.S):
            audits[name] = [a.strip() for a in block.split(",") if a.strip()]
        for name in re.findall(r"'([^']+)' does not depend on any axioms", data):
            audits[name] = []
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
    if declaration and declaration not in audits:
        status = "build_error"
        other_output.append(f"Missing axiom audit for target {declaration}")
    if status not in ("checked", "proved"):
        for suffix in (".olean", ".olean.server", ".olean.private", ".ilean"):
            (outdir / (module + suffix)).unlink(missing_ok=True)
    return {"module": module, "source": str(source), "status": status,
            "exit_code": process.returncode, "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "errors": errors, "admissions": admissions, "unexpected_axioms": bad_axioms,
            "axiom_audits": audits,
            "information": [m for m in messages if m.get("severity") == "information"
                            and "axioms" not in m.get("data", "")],
            "error_recovery_axioms": recovery_axioms,
            "other_output": other_output, "stderr": process.stderr, "log": str(log)}


def find_bend_binary():
    selected = os.environ.get("FTN_BEND") or shutil.which("bend")
    if not selected:
        candidate = Path.home() / ".bend/bin/bend"
        if candidate.is_file() and os.access(candidate, os.X_OK):
            selected = str(candidate)
    if not selected:
        raise RuntimeError("Bend 2 is not installed; set FTN_BEND or install ~/.bend/bin/bend")
    return selected


def verify_ftn_transpile(root=ROOT, bend=None):
    """Check the retained binary proof model through its explicit legacy path."""
    ftn_n = root / "n/lean/FTN.n"
    ftn_lean = root / "n/lean/FTN.lean"
    main_bend = root / "n/bend/main.bend"
    for required in (ftn_n, ftn_lean, main_bend):
        if not required.is_file():
            return {"status": "build_error", "error": f"Missing required file: {required}"}
    try:
        bend_bin = bend or find_bend_binary()
    except RuntimeError as exc:
        return {"status": "build_error", "error": str(exc)}
    with tempfile.TemporaryDirectory(prefix="bend-sync-") as tmp_dir:
        tmp_out = Path(tmp_dir) / "FTN.lean"
        proc = subprocess.run(
            [bend_bin, str(main_bend), "legacy-transpile", str(ftn_n), str(tmp_out)],
            cwd=root,
            text=True,
            capture_output=True,
        )
        if proc.returncode != 0 or not tmp_out.is_file():
            return {
                "status": "build_error",
                "exit_code": proc.returncode,
                "stdout": proc.stdout,
                "stderr": proc.stderr,
                "error": "Legacy Bend 2 FTN.n transpilation failed",
            }
        expected = tmp_out.read_bytes()
    actual = ftn_lean.read_bytes()
    if expected != actual:
        return {
            "status": "build_error",
            "exit_code": 0,
            "expected_sha256": hashlib.sha256(expected).hexdigest(),
            "actual_sha256": hashlib.sha256(actual).hexdigest(),
            "error": "FTN.lean is out of sync with FTN.n; regenerate via bend n/bend/main.bend legacy-transpile n/lean/FTN.n n/lean/FTN.lean",
        }
    return {
        "status": "checked",
        "ftn_n_sha256": hashlib.sha256(ftn_n.read_bytes()).hexdigest(),
        "foundation_sha256": hashlib.sha256(actual).hexdigest(),
    }


def statement_sha256(target):
    """Hash of a target's frozen statement: the text between its name and `:=`."""
    source = (ROOT / target["repo"] / (target["module"] + ".lean")).read_text()
    name = target["declaration"].split(".")[-1]
    match = re.search(r"\b(?:theorem|lemma)\s+(?:[\w.]*\.)?" + re.escape(name) + r"\b(.*?):=", source, re.S)
    return hashlib.sha256(" ".join(match.group(1).split()).encode()).hexdigest() if match else None


def main():
    registry = json.loads((ROOT / "n/benchmarks/math.json").read_text())["targets"]
    groups = {
        "grh-suite": {"rh", "grh"}, "complexity": {"pvsnp", "cook-levin"},
        "navier-stokes": {"navier-stokes-r3", "navier-stokes-torus"},
        "number-theory": {"collatz", "goldbach", "twin-primes", "legendre"},
        "millennium": {t["id"] for t in registry if t.get("family")},
        "diagnostics": set(), "derivations": set(),
    }
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib")
    parser.add_argument("--foundation-only", action="store_true")
    parser.add_argument("--only", choices=sorted({t["id"] for t in registry} | groups.keys()))
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--with-observations", action="store_true",
                       help="Also evaluate the strict full-system n/benchmarks/physics/economics gate")
    scope.add_argument("--math-only", action="store_true", help="Omit the empirical gate from the default full run")
    args = parser.parse_args()
    try:
        lean, version, dependencies = environment(args.mathlib)
    except (RuntimeError, OSError, subprocess.CalledProcessError) as exc:
        print(f"SETUP ERROR: {exc}", file=sys.stderr)
        return 2
    bend_sync = verify_ftn_transpile(ROOT)
    report = {"lean": version, "mathlib_revision": PIN,
              "started_at_utc": datetime.now(timezone.utc).isoformat(),
              "runner_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "registry_sha256": hashlib.sha256((ROOT / "n/benchmarks/math.json").read_bytes()).hexdigest(),
              "ftn_n_sha256": (hashlib.sha256((ROOT / "n/lean/FTN.n").read_bytes()).hexdigest()
                               if (ROOT / "n/lean/FTN.n").is_file() else None),
              "foundation_sha256": hashlib.sha256((ROOT / "n/lean/FTN.lean").read_bytes()).hexdigest(),
              "bend_sync": bend_sync,
              "results": [], "targets": []}
    print(f"FTN/FTN.n: {bend_sync['status'].upper()}", flush=True)
    if bend_sync["status"] != "checked":
        print(bend_sync.get("error", "Bend 2 sync error"), flush=True)
        if bend_sync.get("stderr"):
            print(bend_sync["stderr"].strip(), flush=True)
        for suffix in (".olean", ".olean.server", ".olean.private", ".ilean"):
            (BUILD / ("FTN" + suffix)).unlink(missing_ok=True)

    def run(repo, module, target=False, extra=(), declaration=None):
        shared = [ROOT / p / ".build" for p in ("n/benchmarks/math/Progress", "n/benchmarks/math/GRH", "n/benchmarks/math/PvsNP",
                                                "n/benchmarks/math/Millennium", "n/benchmarks/math/NumberTheory", "n/benchmarks/math/Diagnostics", "n/lean")]
        result = compile_file(lean, [BUILD, *extra, *shared, *dependencies], repo, module, target, declaration)
        report["results"].append(result)
        print(f"{repo.name}/{module}: {result['status'].upper()}", flush=True)
        for message in result["errors"]:
            print(message.get("data", message), flush=True)
        return result["status"] in ("checked", "proved")

    core_ok = bend_sync["status"] == "checked" and run(ROOT / "n/lean", "FTN")
    if core_ok:
        core_ok = run(ROOT / "n/lean", "Checks")
    if core_ok and not args.foundation_only:
        if args.only in (None, "diagnostics"):
            for module in ("FeedbackLedger", "StructuralDiagnostics"):
                run(ROOT / "n/benchmarks/math/Diagnostics", module)
        selected = groups.get(args.only, {args.only}) if args.only else {t["id"] for t in registry}
        checked = {}
        external_paths = []
        hodge_ready = None
        for target in registry:
            if target["id"] not in selected:
                continue
            result = dict(target)
            if target["statement_status"] == "incomplete":
                result["status"] = "statement_incomplete"
                print(f"{target['id']}: STATEMENT_INCOMPLETE — {target['frontier']}", flush=True)
            elif target.get("statement_sha256") and statement_sha256(target) != target["statement_sha256"]:
                result["status"] = "build_error"
                result["reason"] = "The frozen target statement changed; its statement_sha256 no longer matches"
                print(f"{target['id']}: STATEMENT CHANGED", flush=True)
            else:
                repo = ROOT / target["repo"]
                ready = True
                if target.get("external_library") == "hodge":
                    from n.checker.suite.hodge_library import build_library
                    if hodge_ready is None:
                        library, path = build_library(lean, version, dependencies, ROOT, BUILD, PIN)
                        report["hodge_library"] = library
                        hodge_ready = library["status"] == "checked"
                        external_paths.append(path)
                    ready = hodge_ready
                for dependency in target["dependencies"]:
                    if not ready:
                        break
                    dependency_repo = ROOT / dependency["repo"] if isinstance(dependency, dict) else repo
                    module = dependency["module"] if isinstance(dependency, dict) else dependency
                    key = (str(dependency_repo), module)
                    if key not in checked:
                        checked[key] = run(dependency_repo, module, extra=[repo / ".build", *external_paths])
                    if not checked[key]:
                        ready = False
                        break
                if ready:
                    run(repo, target["module"], target=True, extra=[repo / ".build", *external_paths],
                        declaration=target["declaration"])
                    result.update({k: report["results"][-1][k] for k in
                                   ("status", "errors", "axiom_audits", "sha256", "log")})
                else:
                    result["status"] = "build_error"
                    result["reason"] = "A required definition/bridge failed to compile"
            report["targets"].append(result)
    if core_ok and ((not args.foundation_only and args.only in (None, "derivations"))
                    or args.with_observations):
        from n.checker.suite.derivations import evaluate as derive
        report["derivations"] = derive(ROOT, BUILD, lean, version, dependencies,
                                       compile_file, report["results"])
    include_observations = args.with_observations or (
        not args.math_only and not args.only and not args.foundation_only)
    if include_observations and core_ok:
        from n.checker.suite.observations import evaluate
        report["observations"] = evaluate(ROOT, BUILD, report.get("derivations"))
        for domain, result in report["observations"].items():
            print(f"{domain}: {result['summary']}", flush=True)
    report["coverage"] = {
        "selected_targets": len(report["targets"]),
        "millennium_families": sorted({t["family"] for t in report["targets"] if t.get("family")}),
        "statement_incomplete": [t["id"] for t in report["targets"] if t["status"] == "statement_incomplete"],
    }
    report["status"] = ("build_error" if bend_sync["status"] != "checked"
                        or any(r["status"] == "build_error" for r in report["results"])
                        or any(r["status"] == "build_error" for r in report["targets"])
                        or report.get("derivations", {}).get("status") == "build_error"
                        or any(r["status"] == "build_error" for r in report.get("observations", {}).values())
                        else "open" if any(r["status"] in ("open", "statement_incomplete") for r in report["targets"])
                        or report.get("derivations", {}).get("status") == "open"
                        or any(r["status"] != "proved" for r in report.get("observations", {}).values())
                        else "checked")
    report["finished_at_utc"] = datetime.now(timezone.utc).isoformat()
    (BUILD / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return {"checked": 0, "open": 1, "build_error": 2}[report["status"]]


if __name__ == "__main__":
    raise SystemExit(main())
