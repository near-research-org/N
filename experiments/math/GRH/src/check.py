#!/usr/bin/env python3
"""Check retained RH sources without rebuilding external libraries or hiding failures."""

import argparse
import ast
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[1]
# N's flake (its pinned Lean); override with N_FLAKE, e.g. git+file:///path/to/N?dir=src/nix
N_FLAKE = os.environ.get("N_FLAKE", "git+https://github.com/near-research-org/fundamental-theory-of-n?dir=src/nix&shallow=1")
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", re.M)
CHECKS = [
    ("runner-tests", "src", ["test_check.py"],
     "negative controls for failed compilers, missing dependencies, sorry and stale outputs"),
    ("checker-tests", "src/iterations/067-n1-checker", ["test_checker.py"],
     "11 checks including forged proofs and preservation of named holes"),
    ("placement-records", "src/iterations/067-n1-checker", ["checker.py", "records.json"],
     "six closed placement records and three conditional records; not nine proofs"),
    ("historical-notch-records", "src/iterations/025-mertens-in-n1", ["serialize.py", "check"],
     "46 notches and 32 controls through N=12; floating-point evidence, not a proof"),
]


# Iterations that reuse module names of older ones (PiSeeThrough, Mirror, Freq, Reflect, Mellin,
# Energy). Each builds in its own scope; their imports resolve inside the folder first, then main.
SEPARATE_SCOPES = ("095-riemann-roch", "125-split", "127-boom-bust")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tracked(*paths):
    return subprocess.check_output(
        ["git", "ls-files", "-z", "--", *paths], cwd=ROOT).decode().split("\0")[:-1]


def without_comments(text):
    # Retain newlines so import declarations cannot be invented by joining lines.
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif not depth and text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i] if not depth or text[i] == "\n" else " ")
            i += 1
    return "".join(out)


def source_info(name):
    path = ROOT / name
    scope = "main"
    for marker in ("compatibility-overlay", "pnt-overlay"):
        if f"/{marker}/" in name:
            base = Path(name.split(f"/{marker}/")[0]) / marker
            scope = "historical-overlays"
            break
    else:
        base = (Path("src/iterations/019-generating-notches/formal")
                if name.startswith("src/iterations/019-generating-notches/formal/")
                else Path(name).parent)
    if "/liu-import/chain/" in name:
        scope = "liu-chain"
    for folder in SEPARATE_SCOPES:
        if name.startswith(f"src/iterations/{folder}/"):
            scope = folder
    module = str(Path(name).relative_to(base).with_suffix("")).replace("/", ".")
    imports = [word for line in IMPORT.findall(without_comments(path.read_text()))
               for word in line.split()]
    return dict(source=name, module=module, scope=scope, root=str(base),
                sha256=digest(path), imports=imports, status="pending")


def dependency_order(sources):
    modules = {}
    for source in sources:
        key = (source["scope"], source["module"])
        if key in modules:
            raise ValueError(f"Duplicate module in one scope: {key}")
        modules[key] = source
    ordered, active, done = [], set(), set()

    def visit(source):
        name = source["source"]
        if name in active:
            raise ValueError(f"Circular local import: {name}")
        if name in done:
            return
        active.add(name)
        dependencies = []
        external = []
        for module in source["imports"]:
            dependency = modules.get((source["scope"], module)) or modules.get(("main", module))
            if dependency:
                dependencies.append(dependency["source"])
                visit(dependency)
            else:
                external.append(module)
        source.update(dependencies=dependencies, external_imports=external)
        active.remove(name)
        done.add(name)
        ordered.append(source)

    for source in sources:
        visit(source)
    return ordered


def resolve_artifact(module, paths):
    relative = Path(*module.split(".")).with_suffix(".olean")
    # Lean chooses a directory by its first module component, not by the leaf file.
    for base in paths:
        if (base / module.split(".")[0]).is_dir() or (base / relative).is_file():
            candidate = base / relative
            return str(candidate) if candidate.is_file() else None
    return None


def configuration(args):
    if args.environment:
        cfg = json.loads(args.environment.read_text())
        mode = "explicit-environment"
    elif args.slice:
        root = args.slice.resolve()
        paths = [root / ".lake/build/lib/lean"]
        paths += sorted((root / ".lake/packages").glob("*/.lake/build/lib/lean"))
        cfg = {"LEAN_PATH": os.pathsep.join(str(p) for p in paths if p.is_dir())}
        mode = "explicit-slice"
    else:
        cfg = json.loads((ROOT / "src/provenance/original-compiler-env.json").read_text())
        mode = "historical-dependencies; not yet independent of the old Codex workspace"
    lean = args.lean or os.environ.get("N_LEAN") or shutil.which("lean") or cfg.get("lean")
    paths = []
    removed = []
    for item in cfg.get("LEAN_PATH", "").split(os.pathsep):
        if not item:
            continue
        path = Path(item).expanduser().resolve()
        if not path.is_dir() or path.is_relative_to(ROOT / "inventions/n") or "/FTM/.build" in str(path):
            removed.append(str(path))
        else:
            paths.append(path)
    # 2026-11-06: the preserved environment predates the LeanCert dependency of
    # the 056-certified-weil cluster. Append its olean tree as recorded in the
    # provenance lock — the exact .lake/build/lib/lean directory (adding its
    # parent breaks module resolution). A no-op wherever that build is absent,
    # e.g. on workers whose --environment already supplies LeanCert.
    lock = ROOT / "src/provenance/dependency-lock.json"
    if lock.is_file():
        for package in json.loads(lock.read_text()).get("packages", []):
            if package.get("name") == "leancert" and package.get("source_path"):
                leancert = Path(package["source_path"]) / ".lake/build/lib/lean"
                if leancert.is_dir() and leancert not in paths:
                    paths.append(leancert)
    return lean, paths, dict(mode=mode, lean=lean, LEAN_PATH=[str(p) for p in paths],
                            omitted_paths=removed,
                            all_external_targets_passed=cfg.get("all_requested_targets_passed"))


def overlay_links(destination, external, overrides):
    """Overlay selected source modules without hiding unchanged package siblings."""
    prefixes = {m.split(".")[0] for m in overrides if "." in m}
    excluded = {str(Path(*m.split("."))) for m in overrides}

    def copy_tree(source, target, relative):
        target.mkdir(parents=True, exist_ok=True)
        for child in source.iterdir():
            rel = f"{relative}/{child.name}"
            if child.is_dir():
                if any(p.startswith(rel + "/") for p in excluded):
                    copy_tree(child, target / child.name, rel)
                else:
                    (target / child.name).symlink_to(child, target_is_directory=True)
            elif not any(rel == p + suffix for p in excluded
                         for suffix in (".olean", ".olean.private", ".olean.server", ".ilean")):
                (target / child.name).symlink_to(child)

    for prefix in prefixes:
        original = next((p / prefix for p in external if (p / prefix).is_dir()), None)
        if original:
            copy_tree(original, destination / prefix, prefix)


def run(command, cwd, env, log, timeout):
    started = time.monotonic()
    with log.open("w") as stream:
        try:
            child = subprocess.Popen(command, cwd=cwd, env=env, stdout=stream,
                                     stderr=subprocess.STDOUT, start_new_session=True)
        except OSError as error:
            stream.write(str(error))
            return dict(status="launch-failed", exit_code=None, elapsed_seconds=0)
        try:
            code = child.wait(timeout=timeout)
            status = "passed" if code == 0 else "failed"
        except (subprocess.TimeoutExpired, KeyboardInterrupt) as error:
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
            if isinstance(error, KeyboardInterrupt):
                raise
            code, status = child.returncode, "timeout"
    return dict(status=status, exit_code=code,
                elapsed_seconds=round(time.monotonic() - started, 2))


def save(report, output):
    report["lean_counts"] = dict(Counter(r["status"] for r in report["lean"]))
    target = output / "report.json"
    temporary = target.with_suffix(".tmp")
    temporary.write_text(json.dumps(report, indent=2) + "\n")
    temporary.replace(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--environment", type=Path, help="N1 environment.json")
    group.add_argument("--slice", type=Path, help="Prebuilt Lean 4.34.1 Lake workspace")
    parser.add_argument("--lean", help="Lean binary; normally supplied by the Nix shell")
    parser.add_argument("--output", type=Path, help="New output directory (must not exist)")
    parser.add_argument("--timeout", type=int, default=300, help="Seconds per Lean source")
    parser.add_argument("--memory-mb", type=int, default=4096)
    parser.add_argument("--allow-local", action="store_true", help="Explicitly permit local Lean builds instead of the AWS worker")
    parser.add_argument("--only", action="append", default=[], help="Source path substring; includes prerequisites")
    parser.add_argument("--plan", action="store_true", help="Inventory only; never a passed check")
    args = parser.parse_args()
    if not args.plan and not args.allow_local and os.environ.get("N1_CLOUD_BUILD") != "1":
        parser.error("Run Lean checks on the AWS worker (N1_CLOUD_BUILD=1); use --plan locally, or explicitly --allow-local")
    if args.timeout < 1 or args.memory_mb < 1:
        parser.error("Time and memory limits must be positive")
    output = (args.output or ROOT / ".build/checks" / datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")).resolve()
    output.mkdir(parents=True, exist_ok=False)
    (output / "logs").mkdir()
    names = tracked("src/iterations", "src/foundations")
    sources = dependency_order([source_info(n) for n in names if n.endswith(".lean")])
    by_name = {s["source"]: s for s in sources}
    selected = set(by_name) if not args.only else {n for n in by_name if any(p in n for p in args.only)}
    if args.only and not selected:
        parser.error("--only matched no tracked Lean source")

    def include(name):
        selected.add(name)
        for dep in by_name[name]["dependencies"]:
            if dep not in selected:
                include(dep)

    for name in list(selected):
        include(name)
    lean, external, cfg = configuration(args)
    report = dict(schema=1, status="running", source_head=subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(), environment=cfg,
        scope="all tracked src/iterations and src/foundations Lean sources; tracked iteration Python",
        external_sources="N's src/environment/upstream is prebuilt infrastructure, not rebuilt by this command",
        lean=sources, python=[], checks=[], selected_only=args.only, fresh_local_outputs=True,
        full_axiom_audit=False, timeout_seconds=args.timeout, memory_mb=args.memory_mb)
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "LEAN_NUM_THREADS": "1"}
    print(f"Report: {output / 'report.json'}", flush=True)
    save(report, output)
    if not args.plan and not args.lean and not args.environment:
        log = output / "logs/toolchain.log"
        try:
            pin = run(["nix", "build", f"{N_FLAKE}#lean", "--out-link", str(output / "toolchain")],
                      ROOT, env, log, 600)
        except KeyboardInterrupt:
            report["status"] = "interrupted"
            save(report, output)
            raise
        cfg["nix_toolchain"] = {**pin, "log": str(log.relative_to(output))}
        if pin["status"] == "passed":
            lean = str(output / "toolchain/bin/lean")
            cfg["lean"] = lean
        else:
            cfg["error"] = "Nix could not realize the pinned Lean toolchain; see toolchain.log"
    if not args.plan:
        try:
            version = subprocess.run([lean, "--version"], text=True, capture_output=True, timeout=15) if lean else None
        except (OSError, subprocess.TimeoutExpired) as error:
            version = None
            cfg["launch_error"] = str(error)
        cfg["version"] = version.stdout.strip() if version else "unavailable"
        if not version or version.returncode or not re.search(r"\bversion 4\.34\.1(?:,|\s|$)", version.stdout):
            cfg["error"] = f"Lean 4.34.1 unavailable; use nix shell {N_FLAKE}#lean --command python3 -B inventions/checker/check.py"
        else:
            try:
                prefix = subprocess.run([lean, "--print-prefix"], text=True, capture_output=True, timeout=15)
                stdlib = Path(prefix.stdout.strip()) / "lib/lean"
            except (OSError, subprocess.TimeoutExpired) as error:
                prefix = None
                cfg["launch_error"] = str(error)
            if prefix and prefix.returncode == 0 and stdlib.is_dir():
                external.append(stdlib)
                cfg["standard_library"] = str(stdlib)
            else:
                cfg["error"] = "Cannot locate the selected compiler's standard library"
    outputs = {scope: output / "lean" / scope for scope in {s["scope"] for s in sources}}
    for scope, directory in outputs.items():
        directory.mkdir(parents=True)
        if scope == "historical-overlays" and not args.plan:
            overlay_links(directory, external, [s["module"] for s in sources if s["scope"] == scope])
    save(report, output)
    try:
        for source in sources:
            if source["source"] not in selected:
                source["status"] = "not-selected"
            elif args.plan:
                source["status"] = "not-run"
            elif cfg.get("error"):
                source["status"] = "toolchain-missing"
            elif any(by_name[d]["status"] != "passed" for d in source["dependencies"]):
                source.update(status="dependency-failed", blocked_by=[d for d in source["dependencies"]
                              if by_name[d]["status"] != "passed"])
            else:
                imported = {m: resolve_artifact(m, external) for m in source["external_imports"]}
                source["external_artifacts"] = imported
                missing = [m for m, artifact in imported.items() if artifact is None]
                if missing:
                    source.update(status="dependency-missing", missing=missing)
                else:
                    own = outputs[source["scope"]]
                    target = own.joinpath(*source["module"].split(".")).with_suffix(".olean")
                    target.parent.mkdir(parents=True, exist_ok=True)
                    paths = [own] + ([outputs["main"]] if source["scope"] != "main" else []) + external
                    command = [lean, "-j", "1", "-M", str(args.memory_mb),
                               f"--root={ROOT / source['root']}", "-o", str(target),
                               str(ROOT / source["source"])]
                    log = output / "logs" / (source["source"].replace("/", "__") + ".log")
                    source.update(command=command, log=str(log.relative_to(output)))
                    source.update(run(command, ROOT, {**env, "LEAN_PATH": os.pathsep.join(map(str, paths))}, log, args.timeout))
                    text = log.read_text(errors="replace")
                    if "excessive memory consumption" in text:
                        source["status"] = "memory-limit"
                    source["reported_axioms"] = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text)
                    if source["status"] == "passed" and ("declaration uses 'sorry'" in text or "sorryAx" in text):
                        source["status"] = "untrusted-sorry"
                    if source["status"] == "passed" and digest(ROOT / source["source"]) != source["sha256"]:
                        source["status"] = "source-changed"
                    if source["status"] == "passed" and not target.is_file():
                        source["status"] = "output-missing"
                    if source["status"] != "passed":
                        target.unlink(missing_ok=True)
                    source["log_sha256"] = digest(log)
            print(f"{source['status']}: {source['source']}", flush=True)
            save(report, output)
        for name in names:
            if not name.startswith("src/iterations/") or not name.endswith(".py"):
                continue
            row = dict(source=name, sha256=digest(ROOT / name), status="syntax-only/runtime-not-run")
            try:
                ast.parse((ROOT / name).read_text(), filename=name)
            except (SyntaxError, UnicodeError) as error:
                row.update(status="syntax-failed", error=str(error))
            report["python"].append(row)
        if not args.plan:
            for name, cwd, arguments, scope in CHECKS:
                command = [sys.executable, "-B", *arguments]
                log = output / "logs" / (name + ".log")
                row = dict(name=name, command=command, cwd=cwd, scope=scope, log=str(log.relative_to(output)))
                row.update(run(command, ROOT / cwd, env, log, min(args.timeout, 60)))
                row["log_sha256"] = digest(log)
                report["checks"].append(row)
                print(f"{row['status']}: {name}", flush=True)
        success = (all(s["status"] == "passed" for s in sources if s["source"] in selected)
                   and all(p["status"] != "syntax-failed" for p in report["python"])
                   and len(report["checks"]) == len(CHECKS)
                   and all(c["status"] == "passed" for c in report["checks"]))
        report["status"] = "planned" if args.plan else ("passed-selected" if args.only else "passed") if success else "failed"
    except KeyboardInterrupt:
        report["status"] = "interrupted"
        raise
    finally:
        save(report, output)
    print(json.dumps({"status": report["status"], "lean": report["lean_counts"],
                      "python_syntax": len(report["python"]), "bounded_checks": len(report["checks"])}, sort_keys=True))
    return 0 if report["status"] in ("passed", "passed-selected", "planned") else 1


if __name__ == "__main__":
    raise SystemExit(main())
