#!/usr/bin/env python3
"""Build explicit Lean library targets and report every result, including failures."""

import argparse
import json
import os
import platform
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

from restore import LOCK, MANIFEST, OAI_MANIFEST, digest, verify_inputs, verify_restored


def capture(command, cwd, env):
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()


def save(path, value):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def build_environment(output, jobs):
    """Use a fresh cache and configuration even when the caller has Lake caches configured.

    `--no-cache` only disables Lake's package archives. The local artifact cache is a
    separate mechanism, and an explicit package setting can override its environment
    default. Keep the new directory: a package may store this run's outputs there.
    """
    env = {key: value for key, value in os.environ.items()
           if not key.startswith(("LEAN_", "LAKE_", "ELAN_"))}
    state = Path(tempfile.mkdtemp(prefix=".lake-state-", dir=output))
    cache, config = state / "cache", state / "config.toml"
    cache.mkdir()
    config.write_text("")
    controls = {"LAKE_ARTIFACT_CACHE": "false", "LAKE_CACHE_DIR": str(cache),
                "LAKE_CONFIG": str(config), "MATHLIB_NO_CACHE_ON_UPDATE": "1"}
    env.update(controls, LEAN_NUM_THREADS=str(jobs))
    return env, {"environment": controls, "package_cache_downloads": False,
                 "artifact_cache_initially_empty": True, "config_sha256": digest(config),
                 "note": "An isolated cache and empty user configuration; explicit package cache settings "
                         "can override the disabled default. Existing workspace outputs and traces remain incremental."}


def initial_build_state(destination):
    """Count prior build products and traces, including state without an OLean file."""
    counts = {"initial_olean_count": 0, "initial_compiled_artifact_count": 0,
              "initial_trace_count": 0, "initial_lake_build_file_count": 0,
              "initial_directory_symlink_count": 0}
    compiled = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig",
                ".o", ".obj", ".a", ".so", ".dylib", ".dll", ".bc")
    for path in destination.rglob("*"):
        if not path.is_file() and not path.is_symlink():
            continue
        parts = path.relative_to(destination).parts
        # rglob does not inspect linked directories, so their build state is unknown.
        counts["initial_directory_symlink_count"] += path.is_symlink() and path.is_dir()
        counts["initial_olean_count"] += path.name.endswith(".olean")
        counts["initial_compiled_artifact_count"] += path.name.endswith(compiled)
        counts["initial_trace_count"] += path.name.endswith(".trace")
        counts["initial_lake_build_file_count"] += any(
            parts[index:index + 2] in ((".lake", "build"), (".lake", "cache"))
            for index in range(len(parts) - 1))
    start = "incremental" if any(counts.values()) else "fresh-workspace-isolated-cache"
    if counts["initial_directory_symlink_count"]:
        start = "incremental-or-external-state"
    return counts | {"build_start": start}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--slice", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=8,
                        help="LEAN_NUM_THREADS runtime setting; not a compiler-process semaphore")
    parser.add_argument("--target", action="append")
    parser.add_argument("--allow-local", action="store_true", help="Explicitly permit a heavy build outside the AWS worker")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not args.allow_local and os.environ.get("N1_CLOUD_BUILD") != "1":
        parser.error("Heavy builds run on the N1 cloud worker; local execution requires --allow-local")
    destination = args.slice.resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    lock, lake_manifest = verify_inputs()
    verify_restored(destination, lock, lake_manifest)
    target_spec = json.loads(Path(__file__).with_name("targets.json").read_text())
    targets = args.target or target_spec["targets"]
    initial = initial_build_state(destination)
    env, cache_policy = build_environment(output, args.jobs)
    lean = env.get("N_LEAN") or shutil.which("lean")
    lake = env.get("N_LAKE") or shutil.which("lake")
    if not lean or not lake:
        raise RuntimeError("Run through the N1 Nix devShell: Lean and Lake are required")
    env["PATH"] = os.pathsep.join([str(Path(lean).parent), str(Path(lake).parent), env["PATH"]])
    version = capture([lean, "--version"], destination, env)
    lake_version = capture([lake, "--version"], destination, env)
    if "version 4.34.1" not in version or "Lean version 4.34.1" not in lake_version:
        raise RuntimeError(f"Wrong Lean/Lake version: {version}; {lake_version}")
    report = {
        "schema": 1, "status": "running", "lean_version": version, "lake_version": lake_version,
        "platform": platform.platform(), "jobs": args.jobs, "cache_policy": cache_policy,
        "jobs_control": "LEAN_NUM_THREADS runtime setting; compiler-process concurrency is not enforced here",
        "dependency_lock_sha256": digest(LOCK), "preserved_sources_sha256": digest(MANIFEST),
        "oai_closure_sha256": digest(OAI_MANIFEST),
        "targets_sha256": digest(Path(__file__).with_name("targets.json")),
        **initial,
        "scope": target_spec["scope"], "axioms_audited": False,
        "axioms_policy": target_spec["axioms_policy"], "results": [],
    }
    report_path = output / "build-report.json"
    save(report_path, report)
    try:
        for index, target in enumerate(targets):
            command = [lake, "--no-cache", "--no-ansi", "build", target]
            log_path = output / f"{index:02d}.log"
            started = time.monotonic()
            print(f"Building {target}; log {log_path}", flush=True)
            with log_path.open("w") as log:
                result = subprocess.run(command, cwd=destination, env=env, stdout=log, stderr=subprocess.STDOUT)
            report["results"].append({"target": target, "command": command,
                                      "exit_code": result.returncode,
                                      "elapsed_seconds": round(time.monotonic() - started, 2),
                                      "log": log_path.name, "log_sha256": digest(log_path)})
            save(report_path, report)
        verify_restored(destination, lock, lake_manifest)
        report["status"] = "passed" if all(r["exit_code"] == 0 for r in report["results"]) else "failed"
        report["final_olean_count"] = sum(1 for _ in destination.rglob("*.olean"))
        oai_modules = json.loads(OAI_MANIFEST.read_text())["files"]
        missing = [name for name in oai_modules
                   if not (destination / ".lake/build/lib/lean" / Path(name).with_suffix(".olean")).is_file()]
        report["oai_source_modules"] = len(oai_modules)
        report["oai_compiled_modules"] = len(oai_modules) - len(missing)
        report["oai_missing_modules"] = missing
        if not args.target and missing:
            report["status"] = "failed"
        # Lake lists every workspace package's library directory, built or not (doc-gen4 and
        # other unbuilt tools have none). Record only the directories that exist.
        lake_path = capture([lake, "--no-cache", "env", "printenv", "LEAN_PATH"], destination, env).split(os.pathsep)
        environment = {
            "schema": 1, "lean": lean, "lake": lake, "slice": str(destination),
            "LEAN_PATH": os.pathsep.join(p for p in lake_path if p and Path(p).is_dir()),
            "LEAN_PATH_unbuilt": [p for p in lake_path if p and not Path(p).is_dir()],
            "packages": {p["name"]: p["commit"] for p in lock["packages"]},
            "openai_commit": lock["openai"]["commit"], "build_report": str(report_path),
            "all_requested_targets_passed": report["status"] == "passed", "axioms_audited": False,
        }
        save(output / "environment.json", environment)
    except BaseException as error:
        report["status"] = "interrupted" if isinstance(error, (KeyboardInterrupt, SystemExit)) else "error"
        report["error"] = f"{type(error).__name__}: {error}"
        raise
    finally:
        save(report_path, report)
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["status"] == "passed" else 1)


if __name__ == "__main__":
    main()
