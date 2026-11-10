#!/usr/bin/env python3
"""Run complete exports and fresh-kernel checks for the built Lean library corpus.

Phases: `bootstrap` (Init from the pinned Lean release, a quick end-to-end test before the
slice is built), `core` (all of Lean's own library: Init, Std, Lean, Lake; needs no slice) and
`libraries` (every compiled module of each slice library; needs the built slice). A library
runs only if all of its build targets passed. On the cloud worker each finished package is
uploaded at once, so a run cut short by its deadline keeps what it finished. Checked
packages are also admitted to the worker-local registry; portable archives do not carry
that machine's execution trust."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from resources import corpus_slot, load_policy, scoped_command

CORE = ("lean4", ["Init", "Std", "Lean", "Lake"])
# (package name, Lake package whose targets build it ("" is the slice root), library directory, prefixes)
LIBRARIES = [
    ("openai-math", "", ".lake/build/lib/lean", ["OAI"]),
    ("mathlib", "mathlib", ".lake/packages/mathlib/.lake/build/lib/lean", None),
    ("PrimeNumberTheoremAnd", "PrimeNumberTheoremAnd", ".lake/packages/PrimeNumberTheoremAnd/.lake/build/lib/lean", None),
    ("StrongPNT", "StrongPNT", ".lake/packages/StrongPNT/.lake/build/lib/lean", None),
    ("leancert", "leancert", ".lake/packages/leancert/.lake/build/lib/lean", None),
    ("PrimeCert", "PrimeCert", ".lake/packages/PrimeCert/.lake/build/lib/lean", None),
]
UPLOADED = ".uploaded"  # ledger of files already in S3: key, then size:mtime_ns


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def save(path, value):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def modules(directory, prefixes=None):
    result = []
    for path in directory.rglob("*.olean"):
        name = ".".join(path.relative_to(directory).with_suffix("").parts)
        if prefixes is None or any(name == prefix or name.startswith(prefix + ".") for prefix in prefixes):
            result.append(name)
    return sorted(set(result))


def target_package(target):
    """`@mathlib/Mathlib` -> `mathlib`; root targets (`@/NativeFrontier`) -> ``."""
    return target.removeprefix("@").split("/", 1)[0]


class Publisher:
    """Upload finished files beneath s3://N1_BUCKET/runs/N1_RUN_ID/ (the worker's only write
    permission) and record each in the ledger. Without those variables nothing is uploaded."""

    def __init__(self, output, timeout=3600, attempts=3):
        self.output = output
        self.bucket, self.run_id = os.environ.get("N1_BUCKET"), os.environ.get("N1_RUN_ID")
        self.lock = threading.Lock()
        self.timeout, self.attempts = timeout, attempts

    def __call__(self, *paths):
        if not (self.bucket and self.run_id):
            return None
        failed = []
        ledger_path = self.output / UPLOADED
        uploaded = {}
        if ledger_path.is_file():
            for line in ledger_path.read_text().splitlines():
                if "\t" in line:
                    key, signature = line.split("\t", 1)
                    uploaded[key] = signature
        for path in paths:
            files = [path] if path.is_file() else sorted(p for p in path.rglob("*") if p.is_file())
            files = [p for p in files if not p.name.endswith((".tmp", ".partial")) and p.name != UPLOADED]
            for item in files:
                key = item.relative_to(self.output).as_posix()
                stat = item.stat()
                if uploaded.get(key) == f"{stat.st_size}:{stat.st_mtime_ns}":
                    continue
                command = ["aws", "s3", "cp", str(item), f"s3://{self.bucket}/runs/{self.run_id}/{key}",
                           "--only-show-errors"]
                for attempt in range(self.attempts):
                    try:
                        if subprocess.run(command, timeout=self.timeout).returncode == 0:
                            break
                    except subprocess.TimeoutExpired:
                        pass
                    if attempt + 1 < self.attempts:
                        time.sleep(15 * (attempt + 1))
                else:
                    failed.append(key)
                    continue
                with self.lock, (self.output / UPLOADED).open("a") as ledger:
                    ledger.write(f"{key}\t{stat.st_size}:{stat.st_mtime_ns}\n")
        return failed


def install_package(cli, destination, registry, records, receipt, name, memory_mb, repo, output):
    """Use normal local-check admission. registry.install owns the cross-process write lock."""
    command = cli + ["install", str(destination), "--registry", str(registry)]
    admission_path = records / "registry-admission.json"
    stdout_path, log_path = records / "02-install.json", records / "02-install.log"
    admission = {"schema": 1, "kind": "worker-local-registry-admission", "status": "running",
                 "registry_path": str(registry), "trust_requirement": "local-lean-check",
                 "scope": "Local registry admission only; these portable records do not authenticate execution on another machine.",
                 "command": command, "exit_code": None, "executes_lean": False, "process_group_memory_mb": memory_mb,
                 "stdout": str(stdout_path.relative_to(output)), "log": str(log_path.relative_to(output))}
    save(admission_path, admission)
    started = time.monotonic()
    try:
        receipt_bytes = (destination / "checks/receipt.json").read_bytes()
        receipt_sha256 = hashlib.sha256(receipt_bytes).hexdigest()
        package_sha256 = receipt["package"]["package_sha256"]
        admission.update(package_sha256=package_sha256, receipt_sha256=receipt_sha256)
        if json.loads(receipt_bytes) != receipt:
            raise RuntimeError("Checked receipt changed before registry admission")
        # Keep stdout as the exact CLI entry; uv/systemd diagnostics go to the separate log.
        with stdout_path.open("w") as stdout, log_path.open("w") as log:
            completed = subprocess.run(scoped_command(command, memory_mb, f"{name}-install"),
                                       cwd=repo, stdout=stdout, stderr=log)
        admission["exit_code"] = completed.returncode
        if completed.returncode:
            raise RuntimeError(f"n install exited with {completed.returncode}")
        entry = json.loads(stdout_path.read_text())
        trust = entry.get("trust", {})
        if (entry.get("status") not in ("installed", "already installed", "reinstalled with a newer receipt")
                or entry.get("name") != name or entry.get("package_sha256") != package_sha256
                or entry.get("receipt_sha256") != receipt_sha256
                or entry.get("verification") != "source-audit-and-fresh-kernel"
                or entry.get("path") != f"packages/{name}/{package_sha256}"
                or trust.get("format") != "n1.local-execution.v1" or trust.get("kind") != "local-lean-check"
                or trust.get("package_sha256") != package_sha256 or trust.get("receipt_sha256") != receipt_sha256):
            raise RuntimeError("Registry entry does not bind this package to its trusted local check")
        installed = registry / entry["path"]
        # The returned entry is the snapshot taken by the installer under its lock.
        # Another admission may legitimately replace that digest with a newer receipt.
        entry_path = records / "registry-entry.json"
        save(entry_path, entry)
        admission.update(status="passed", entry=entry, installed_path=str(installed),
                         entry_artifact=str(entry_path.relative_to(output)), entry_sha256=digest(entry_path))
    except Exception as error:
        admission.update(status="failed", error=f"{type(error).__name__}: {error}")
    finally:
        admission["elapsed_seconds"] = round(time.monotonic() - started, 2)
        for field, path in (("stdout_sha256", stdout_path), ("log_sha256", log_path)):
            if path.is_file():
                admission[field] = digest(path)
        save(admission_path, admission)
    return admission


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--slice", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--phase", choices=["bootstrap", "core", "libraries"], default="libraries")
    parser.add_argument("--environment", type=Path,
                        help="Environment record for the libraries phase (default OUTPUT/environment.json)")
    parser.add_argument("--only", action="append", help="Run only these packages (repeatable)")
    parser.add_argument("--registry", type=Path, default=os.environ.get("N1_REGISTRY"),
                        help="Shared worker-local registry (default N1_REGISTRY or OUTPUT/../registry)")
    parser.add_argument("--parallel", type=int, default=1, help="Packages run at the same time")
    parser.add_argument("--memory-mb", type=int, default=int(os.environ.get("N1_LEAN_MEMORY_MB", 8192)),
                        help="Lean's -M for every adapter run (default N1_LEAN_MEMORY_MB or 8192)")
    parser.add_argument("--plan-only", action="store_true")
    args = parser.parse_args()
    if args.parallel < 1 or args.memory_mb < 1:
        parser.error("--parallel and --memory-mb must be positive")
    if not args.plan_only and os.environ.get("N1_CLOUD_BUILD") != "1":
        parser.error("Corpus export and replay run on the N1 cloud worker")
    resource_policy = None
    if not args.plan_only:
        if not os.environ.get("N1_RESOURCE_POLICY"):
            parser.error("N1_RESOURCE_POLICY is required for enforced shared resource limits")
        resource_policy = load_policy(os.environ["N1_RESOURCE_POLICY"])
        if args.parallel > resource_policy["corpus_slots"] or args.memory_mb > resource_policy["lean_memory_mb"]:
            parser.error("Requested corpus concurrency or Lean memory exceeds the shared resource policy")
    repo = Path(__file__).resolve().parents[2]
    output = args.output.resolve()
    requested_registry = Path(os.path.abspath(args.registry or output.parent / "registry"))
    # Resolve parent aliases for a shared registry, but leave the final component for
    # registry.install to reject if it is a symbolic link.
    registry = requested_registry.parent.resolve() / requested_registry.name
    phase = args.phase
    if phase == "bootstrap":
        environment_path = output / "bootstrap-environment.json"
        environment = {"schema": 1, "lean": os.environ["N_LEAN"], "lake": os.environ["N_LAKE"],
                       "slice": str(repo), "scope": "Bundled Lean library, independent of the slice build"}
        prefix = Path(subprocess.check_output([environment["lean"], "--print-prefix"], text=True).strip())
        environment["LEAN_PATH"] = str(prefix / "lib/lean")
        if not (prefix / "lib/lean/Init.olean").is_file():
            raise RuntimeError("The pinned Lean distribution has no bundled Init.olean")
        if not args.plan_only:
            save(environment_path, environment)
        inventory = [{"name": "lean-init", "modules": ["Init"]}]
    elif phase == "core":
        environment_path = output / "bootstrap-environment.json"
        environment = json.loads(environment_path.read_text())
        prefix = Path(subprocess.check_output([environment["lean"], "--print-prefix"], text=True).strip())
        inventory = [{"name": CORE[0], "modules": modules(prefix / "lib/lean", CORE[1])}]
    else:
        environment_path = (args.environment or output / "environment.json").resolve()
        environment = json.loads(environment_path.read_text())
        build = json.loads(Path(environment["build_report"]).read_text())
        slice_root = args.slice.resolve()
        inventory = []
        for name, lake_package, directory, prefixes in LIBRARIES:
            targets = [r for r in build["results"] if target_package(r["target"]) == lake_package]
            item = {"name": name, "build_targets": [r["target"] for r in targets]}
            failed = [r["target"] for r in targets if r["exit_code"] != 0]
            if not targets or failed:
                item["skip"] = f"build targets failed: {failed}" if failed else "no build target"
            else:
                item["modules"] = modules(slice_root / directory, prefixes)
            if lake_package == "" and build.get("oai_missing_modules"):
                item["oai_modules_not_compiled"] = len(build["oai_missing_modules"])
            inventory.append(item)
    if args.only:
        unknown = set(args.only) - {package["name"] for package in inventory}
        if unknown:
            parser.error(f"Unknown packages for phase {phase}: {sorted(unknown)}")
        inventory = [package for package in inventory if package["name"] in args.only]
    for package in inventory:
        if "skip" not in package and not package["modules"]:
            raise RuntimeError(f"No compiled modules found for required package {package['name']}")
    if args.plan_only:
        print(json.dumps([{k: (len(v) if k == "modules" else v) for k, v in p.items()} for p in inventory], indent=2))
        return
    work = output.parent / f"corpus-{phase}-work"
    work.mkdir(parents=True, exist_ok=False)
    receipts = output / f"corpus-{phase}"
    receipts.mkdir(parents=True, exist_ok=False)
    report = {"schema": 1, "status": "running", "phase": phase, "verification": "source-audit-and-fresh-kernel",
              "scope": "Every declaration in environments importing every compiled module of the requested library targets; optional unbuilt upstream targets excluded.",
              "environment": environment_path.name, "environment_sha256": digest(environment_path),
              "lean_memory_mb": args.memory_mb, "parallel": args.parallel, "resources": resource_policy,
              "registry_path": str(registry), "registry_trust_requirement": "local-lean-check", "results": []}
    report_path = output / f"corpus-{phase}-report.json"
    lock = threading.Lock()
    publish = Publisher(output)

    def update(item=None, append=None, **fields):
        """Every change to the shared report happens here, under the lock, and is saved."""
        with lock:
            if append is not None:
                append[0].append(append[1])
            if item is not None:
                item.update(fields)
            save(report_path, report)

    cli = ["uv", "run", "--locked", "--project", str(repo / "src"), "n"]
    memory = ["--memory-mb", str(args.memory_mb)]

    def run(package):
        with corpus_slot(output / ".corpus-slots", resource_policy["corpus_slots"]) as slot:
            run_in_slot(package, slot)

    def run_in_slot(package, slot):
        name = package["name"]
        item = {"name": name, "module_count": len(package.get("modules", [])), "status": "running", "shared_slot": slot, "commands": [],
                "process_group_memory_mb": resource_policy["package_memory_mb"],
                "archive_status": "not_created", "registry_admission": {"status": "not_attempted", "registry_path": str(registry)}}
        item.update({key: package[key] for key in ("build_targets", "oai_modules_not_compiled") if key in package})
        update(append=(report["results"], item))
        if "skip" in package:
            update(item, status="skipped", error=package["skip"])
            return
        destination = work / name
        records = receipts / name
        records.mkdir()
        request = records / "request.json"
        save(request, {"modules": package["modules"]})
        started = time.monotonic()
        update(item, started=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
        archive = None
        archive_manifest = None
        try:
            commands = [
                cli + ["import", "lean", str(request), str(destination), "--environment", str(environment_path),
                       "--name", name, "--compress", *memory],
                cli + ["check", str(destination), "--environment", str(environment_path), *memory],
            ]
            for index, command in enumerate(commands):
                log_path = records / f"{index:02d}.log"
                print(f"N1 corpus {name}: {command[len(cli)]}; log {log_path}", flush=True)
                step = time.monotonic()
                with log_path.open("w") as log:
                    completed = subprocess.run(scoped_command(command, resource_policy["package_memory_mb"], name),
                                               cwd=repo, stdout=log, stderr=subprocess.STDOUT)
                update(append=(item["commands"], {
                    "command": command, "exit_code": completed.returncode,
                    "elapsed_seconds": round(time.monotonic() - step, 2),
                    "log": str(log_path.relative_to(output)), "log_sha256": digest(log_path)}))
                if completed.returncode:
                    raise RuntimeError(f"{command[len(cli)]} exited with {completed.returncode}")
            verified = destination / "checks/receipt.json"
            receipt = json.loads(verified.read_text())
            if receipt.get("complete") is not True or receipt.get("verification") != "source-audit-and-fresh-kernel":
                raise RuntimeError("Missing complete source-audit-and-fresh-kernel receipt")
            completed_archive = output / f"n1-package-{name}.tar.zst"
            archive_manifest = output / f"n1-package-{name}.json"
            archive_manifest.unlink(missing_ok=True)
            partial = completed_archive.with_suffix(".zst.partial")
            command = ["tar", "-I", f"zstd -T{resource_policy['zstd_threads']} -3",
                       "-cf", str(partial), "-C", str(work), name]
            subprocess.run(scoped_command(command, resource_policy["package_memory_mb"], f"{name}-archive"), check=True)
            partial.replace(completed_archive)
            archive = completed_archive
            update(item, archive_status="passed", verification_status="passed", receipt_sha256=digest(verified),
                   declarations_checked=receipt["declarations_checked"],
                   theorems_checked=receipt["theorems_checked"], axioms=receipt["axioms"],
                   contains_sorryAx=receipt["contains_sorryAx"],
                   package_sha256=receipt["package"]["package_sha256"],
                   package_archive=archive.name, package_archive_sha256=digest(archive))
            save(archive_manifest, {"schema": 1, "kind": "n1-package-archive", "complete": True,
                                    "archive": archive.name, "sha256": item["package_archive_sha256"],
                                    "bytes": archive.stat().st_size, "receipt_sha256": digest(verified)})
            update(item, registry_admission={"status": "running", "registry_path": str(registry)},
                   registry_admission_artifact=str((records / "registry-admission.json").relative_to(output)))
            print(f"N1 corpus {name}: install; log {records / '02-install.log'}", flush=True)
            admission = install_package(cli, destination, registry, records, receipt, name,
                                        resource_policy["package_memory_mb"], repo, output)
            command_record = {key: admission[key] for key in (
                "command", "exit_code", "elapsed_seconds", "stdout", "stdout_sha256", "log", "log_sha256")
                if key in admission}
            update(append=(item["commands"], command_record))
            update(item, registry_admission=admission,
                   registry_admission_artifact=str((records / "registry-admission.json").relative_to(output)),
                   registry_admission_sha256=digest(records / "registry-admission.json"),
                   status="passed" if admission["status"] == "passed" else "failed")
            if admission["status"] != "passed":
                update(item, error=f"Registry admission failed: {admission['error']}")
        except Exception as error:
            message = f"{type(error).__name__}: {error}"
            if item["registry_admission"]["status"] == "running":
                update(item, registry_admission={**item["registry_admission"], "status": "failed", "error": message})
            update(item, status="failed", error=message)
        finally:
            if (destination / "checks").is_dir():
                shutil.copytree(destination / "checks", records / "checks", dirs_exist_ok=True,
                                ignore=shutil.ignore_patterns(".recovered-*"))
            if (destination / "manifest.json").is_file():
                shutil.copy2(destination / "manifest.json", records / "manifest.json")
            update(item, elapsed_seconds=round(time.monotonic() - started, 2))
            ready = (item["archive_status"] == "passed" and archive and archive.is_file()
                     and archive_manifest and archive_manifest.is_file())
            failed = publish(records, *([archive] if ready else [])) or []
            if not failed and ready:
                failed = publish(archive_manifest) or []
            if failed:
                update(item, upload_failed=failed)
            publish(report_path)

    try:
        with ThreadPoolExecutor(max_workers=args.parallel) as pool:
            for future in [pool.submit(run, package) for package in inventory]:
                future.result()
        ran = [item for item in report["results"] if item["status"] != "skipped"]
        update(report, status="passed" if ran and all(item["status"] == "passed" for item in report["results"])
               else "failed")
    except BaseException as error:
        update(report, status="interrupted" if isinstance(error, (KeyboardInterrupt, SystemExit)) else "error",
               error=f"{type(error).__name__}: {error}")
        raise
    finally:
        publish(report_path)
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if report["status"] == "passed" else 1)


if __name__ == "__main__":
    main()
