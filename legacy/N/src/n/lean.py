"""The Lean 4.34.1 adapter: environments, the pinned adapter build, and verification receipts."""
from __future__ import annotations

import datetime
import os
import platform
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

from . import __version__, packages, trust
from .jsonio import digest, file_digest, read, write

PROJECT = packages.PROJECT
ADAPTER = PROJECT / "adapters" / "lean"
BUILD = PROJECT / ".build"
SOURCES = ("KernelArchive.lean", "Export.lean", "Audit.lean", "Replay.lean", "ReplayChecks.lean", "build.sh")
ADAPTER_FORMAT = "n1.lean-adapter-build.v2"
LEAN_VERSION = read(packages.REGISTRY)["lean_version"]
VERIFICATION = "source-audit-and-fresh-kernel"
RECEIPT = "receipt.json"
REPORTS = ("audit.json", "replay.json", "audit.log", "replay.log")
ROOTS_SHOWN = 20
OFFICIAL_ROOTS = 64  # Replay.lean's `officialRoots`: root theorems also run through collectAxioms


class LeanError(RuntimeError):
    """A Lean run failed; `run` holds its record and `tail` the end of its log."""

    def __init__(self, message: str, run: dict | None = None, tail: str = ""):
        super().__init__(message)
        self.run, self.tail = run, tail


def now() -> str:
    return datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def tail(path: Path, lines: int = 20) -> str:
    try:
        return "\n".join(path.read_text(encoding="utf-8", errors="replace").splitlines()[-lines:])
    except OSError:
        return ""


@dataclass(frozen=True)
class Environment:
    """A Lean executable and the compiled libraries a package's source modules come from."""

    lean: str
    version: str
    prefix: str
    lean_path: str
    record: dict
    source: str

    def describe(self) -> dict:
        return {"source": self.source, "record": self.record, "record_sha256": digest(self.record),
                "lean": self.lean, "lean_version": self.version, "lean_prefix": self.prefix,
                "LEAN_PATH": self.lean_path}


def _capture(command: list[str]) -> str:
    return subprocess.run(command, check=True, capture_output=True, text=True).stdout.strip()


def _executable(lean: str) -> str:
    found = shutil.which(lean)
    if found is None:
        raise LeanError(f"Lean executable not found: {lean}")
    return str(Path(found).resolve())


def environment_record(lean: str, lean_path: list[str], lake_workspace: Path | None = None) -> dict:
    """A local environment record: the Lean executable plus the compiled library directories
    of a Lake workspace (its packages' and its own `.lake/build/lib/lean`) and any extra ones."""
    lean = _executable(lean)
    entries = []
    record = {"schema": 1, "kind": "local", "lean": lean}
    if lake_workspace is not None:
        workspace = lake_workspace.resolve()
        packages_dir = workspace / ".lake" / "packages"
        entries += sorted(str(p) for p in packages_dir.glob("*/.lake/build/lib/lean") if p.is_dir())
        if (workspace / ".lake/build/lib/lean").is_dir():
            entries.append(str(workspace / ".lake/build/lib/lean"))
        record["lake_workspace"] = str(workspace)
        manifest = workspace / "lake-manifest.json"
        if manifest.is_file():
            record["lake_manifest_sha256"] = file_digest(manifest)
            record["packages"] = {p["name"]: p.get("rev") for p in read(manifest)["packages"]}
    for entry in lean_path:
        entries += [str(Path(part).resolve()) for part in entry.split(os.pathsep) if part]
    record["LEAN_PATH"] = os.pathsep.join(entries)
    record["lean_version"] = _capture([lean, "--version"])
    return record


def resolve_environment(path: Path | None = None) -> Environment:
    """Read an environment record (from `n env`, or `src/environment/build.py`'s environment.json),
    or build one from N_LEAN and LEAN_PATH."""
    if path is not None:
        record = read(path)
        if not isinstance(record, dict) or not isinstance(record.get("lean"), str):
            raise LeanError(f"Environment record has no Lean executable: {path}")
        source = f"file {path.resolve()} (sha256 {file_digest(path)})"
    else:
        lean = os.environ.get("N_LEAN") or "lean"
        record = {"schema": 1, "kind": "process", "lean": lean, "LEAN_PATH": os.environ.get("LEAN_PATH", "")}
        source = "process environment (N_LEAN, LEAN_PATH)"
    lean = _executable(record["lean"])
    version = _capture([lean, "--version"])
    if f"version {LEAN_VERSION}," not in version:
        raise LeanError(f"Lean {LEAN_VERSION} is required; {lean} is: {version}. Set N_LEAN.")
    lean_path = record.get("LEAN_PATH") or ""
    if not isinstance(lean_path, str):
        raise LeanError("LEAN_PATH in the environment record must be a string")
    for entry in filter(None, lean_path.split(os.pathsep)):
        if not Path(entry).is_dir():
            raise LeanError(f"LEAN_PATH entry does not exist: {entry}")
    return Environment(lean=lean, version=version, prefix=_capture([lean, "--print-prefix"]),
                       lean_path=lean_path, record=record, source=source)


def _check_source_build_lineage(environment: dict) -> None:
    """A derived environment must retain its parent's compiler and native replay binding."""
    record = environment.get("record")
    if not isinstance(record, dict):
        raise LeanError("Malformed source environment record")
    native = "leanhammer" in record
    settings = record.get("leanhammer")
    seen = set()
    while record.get("kind") == "source-build":
        if id(record) in seen:
            raise LeanError("Cyclic source-build environment lineage")
        seen.add(id(record))
        parent = record.get("parent_environment")
        if (not isinstance(parent, dict) or not isinstance(parent.get("record"), dict)
                or parent.get("record_sha256") != digest(parent["record"])):
            raise LeanError("Source-build parent environment has a missing or invalid record digest")
        if any(not isinstance(environment.get(key), str) or parent.get(key) != environment[key]
               for key in ("lean", "lean_version", "lean_prefix")):
            raise LeanError("Source-build parent compiler, version, or sysroot does not match")
        parent_record = parent["record"]
        if not native and "leanhammer" in parent_record:
            raise LeanError("Derived native environment lost its replay compiler settings; rebuild from the native environment")
        if native and ("leanhammer" not in parent_record or parent_record["leanhammer"] != settings):
            raise LeanError("Source-build native replay settings differ from its parent environment")
        environment, record = parent, parent_record


def replay_environment(env: Environment) -> Environment:
    """Separate a solver-loaded source environment from its pinned kernel compiler."""
    _check_source_build_lineage(env.describe())
    if "leanhammer" not in env.record:
        return env
    settings = env.record["leanhammer"]
    if not isinstance(settings, dict) or not isinstance(settings.get("replay_lean"), str):
        raise LeanError("The native solver environment must name its plugin-free replay compiler")
    executable = _executable(settings["replay_lean"])
    expected = settings.get("replay_lean_sha256")
    if executable == str(Path(env.lean).resolve()):
        raise LeanError("Replay must not use the solver-loading Lean wrapper")
    if expected != file_digest(Path(executable)):
        raise LeanError("The pinned replay compiler changed")
    try:
        version = _capture([executable, "--version"])
        prefix = _capture([executable, "--print-prefix"])
    except subprocess.CalledProcessError as error:
        raise LeanError("The pinned replay compiler could not be inspected") from error
    if version != env.version or Path(prefix).resolve() != Path(env.prefix).resolve():
        raise LeanError("The replay compiler must have the same Lean version and sysroot")
    if expected != file_digest(Path(executable)):
        raise LeanError("The pinned replay compiler changed during inspection")
    record = {"schema": 1, "kind": "kernel-replay", "lean": executable,
              "configured_lean": settings["replay_lean"],
              "lean_sha256": expected, "lean_version": version, "LEAN_PATH": ""}
    return Environment(executable, version, env.prefix, "", record,
                       "plugin-free replay compiler bound by the source environment")


def adapter_digests() -> dict[str, str]:
    return {name: file_digest(ADAPTER / name) for name in SOURCES}


@dataclass(frozen=True)
class Adapter:
    directory: Path
    record: dict

    @property
    def lib(self) -> Path:
        return self.directory / "lib"

    @property
    def src(self) -> Path:
        return self.directory / "src"

    def describe(self) -> dict:
        record = self.record
        return {"key": record["key"], "directory": str(self.directory), "sources": record["sources"],
                "registry_sha256": record["registry_sha256"], "lean_version": record["lean_version"],
                "controls_passed": len(record["controls"]), "build_log_sha256": record["log_sha256"],
                **({"kernel_compiler": record["kernel_compiler"]} if "kernel_compiler" in record else {})}


def _clean_environment() -> dict[str, str]:
    return {key: value for key, value in os.environ.items()
            if not key.startswith(("LEAN_", "LAKE_", "ELAN_"))}


def _adapter_artifacts(directory: Path) -> dict[str, str]:
    """Bind every compiled file, including module visibility and interpreter sidecars."""
    if not directory.is_dir():
        raise LeanError(f"Adapter library directory is missing: {directory}")
    artifacts = {}
    for path in sorted(directory.rglob("*")):
        if path.is_symlink():
            raise LeanError(f"Adapter library contains a symlink: {path}")
        if path.is_file():
            artifacts[path.relative_to(directory).as_posix()] = file_digest(path)
    required = {Path(name).with_suffix(".olean").name for name in SOURCES if name.endswith(".lean")}
    if missing := required - artifacts.keys():
        raise LeanError(f"Adapter library is missing compiled modules: {sorted(missing)}")
    return artifacts


def ensure_adapter(env: Environment, *, memory_mb: int = 4096) -> Adapter:
    """Build the adapter once per (sources, Lean version) into src/.build/lean-adapter/KEY.
    The build compiles every module and runs ReplayChecks' controls; any failure is fatal.
    Scripts run from the copied sources, so a receipt names exactly what ran."""
    env = replay_environment(env)
    compiler = None
    if env.record.get("kind") == "kernel-replay":
        compiler = {"lean": env.lean, "sha256": file_digest(Path(env.lean))}
        if compiler["sha256"] != env.record.get("lean_sha256"):
            raise LeanError("The pinned replay compiler changed before the adapter build")
    sources = adapter_digests()
    key_inputs = {"format": ADAPTER_FORMAT, "sources": sources, "lean_version": env.version,
                  "registry": file_digest(packages.REGISTRY)}
    if compiler is not None:
        key_inputs["kernel_compiler"] = compiler
    key = digest(key_inputs)[:16]
    directory = BUILD / "lean-adapter" / key
    record_path = directory / "adapter.json"
    if record_path.is_file():
        record = read(record_path)
        intact = (isinstance(record, dict) and record.get("format") == ADAPTER_FORMAT
                  and record.get("sources") == sources
                  and record.get("kernel_compiler") == compiler
                  and all((directory / "src" / name).is_file()
                          and file_digest(directory / "src" / name) == sha for name, sha in sources.items())
                  and record.get("artifacts") == _adapter_artifacts(directory / "lib"))
        if intact:
            return Adapter(directory, record)
        raise LeanError(f"Adapter build {directory} does not match its record; remove it and rebuild")
    directory.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=f".{key}-", dir=directory.parent) as temporary:
        stage = Path(temporary)
        (stage / "src").mkdir()
        for name in SOURCES:
            shutil.copy2(ADAPTER / name, stage / "src" / name)
        if {name: file_digest(stage / "src" / name) for name in SOURCES} != sources:
            raise LeanError("Adapter sources changed while they were copied")
        process_env = _clean_environment() | {"N_LEAN": env.lean, "N_LEAN_MEMORY_MB": str(memory_mb)}
        log_path = stage / "build.log"
        started = time.monotonic()
        with log_path.open("w", encoding="utf-8") as log:
            result = subprocess.run(["bash", str(stage / "src" / "build.sh"), str(stage / "lib")],
                                    env=process_env, stdout=log, stderr=subprocess.STDOUT)
        if result.returncode:
            raise LeanError(f"Adapter build failed (exit {result.returncode})", tail=tail(log_path))
        controls = [line for line in log_path.read_text(encoding="utf-8").splitlines() if line.startswith("PASS ")]
        if not controls:
            raise LeanError("Adapter built, but no replay control reported PASS", tail=tail(log_path))
        record = {
            "format": ADAPTER_FORMAT, "key": key, "built": now(),
            "elapsed_seconds": round(time.monotonic() - started, 2), "lean": env.lean,
            "lean_version": env.version, "sources": sources,
            "registry_sha256": file_digest(packages.REGISTRY),
            "artifacts": _adapter_artifacts(stage / "lib"),
            "controls": controls, "log_sha256": file_digest(log_path),
        }
        if compiler is not None:
            if file_digest(Path(env.lean)) != compiler["sha256"]:
                raise LeanError("The pinned replay compiler changed during the adapter build")
            record["kernel_compiler"] = compiler
        write(stage / "adapter.json", record)
        stage.rename(directory)
    return Adapter(directory, record)


def _rss_mb(pid: int) -> int:
    result = subprocess.run(["ps", "-o", "rss=", "-p", str(pid)], capture_output=True, text=True)
    return int(result.stdout.strip() or 0) // 1024


def run_script(env: Environment, adapter: Adapter, script: str, arguments: list[Path], log_path: Path, *,
               memory_mb: int, threads: int, max_rss_mb: int | None = None,
               timeout_seconds: float | None = None) -> dict:
    """Run one adapter script in its own `lean --run` process and record how it went."""
    if file_digest(adapter.src / script) != adapter.record["sources"][script]:
        raise LeanError(f"Adapter source changed after its build: {script}")
    command = [env.lean, "-M", str(memory_mb), "-j", str(threads), "--run", str(adapter.src / script),
               *(str(Path(argument).resolve()) for argument in arguments)]
    process_env = _clean_environment()
    process_env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(adapter.lib), env.lean_path]))
    process_env["LEAN_SYSROOT"] = env.prefix
    started_at, started = now(), time.monotonic()
    killed = None
    peak_polled = 0
    with log_path.open("w", encoding="utf-8") as log:
        process = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT, env=process_env,
                                   cwd=adapter.src)
        last_poll = 0.0
        while True:
            pid, status, usage = os.wait4(process.pid, os.WNOHANG)
            if pid:
                break
            elapsed = time.monotonic() - started
            if elapsed - last_poll >= 2:
                last_poll = elapsed
                rss = _rss_mb(process.pid)
                peak_polled = max(peak_polled, rss)
                if max_rss_mb is not None and rss > max_rss_mb:
                    killed = f"resident memory {rss} MB exceeded the {max_rss_mb} MB limit"
                elif timeout_seconds is not None and elapsed > timeout_seconds:
                    killed = f"time limit of {timeout_seconds} s exceeded"
                if killed:
                    process.send_signal(signal.SIGKILL)
                    pid, status, usage = os.wait4(process.pid, 0)
                    break
            time.sleep(0.2)
    process.returncode = os.waitstatus_to_exitcode(status)
    peak = usage.ru_maxrss // (1024 * 1024 if sys.platform == "darwin" else 1024)
    return {"script": script, "command": command, "exit_code": process.returncode, "killed": killed,
            "started": started_at, "elapsed_seconds": round(time.monotonic() - started, 2),
            "peak_rss_mb": max(peak, peak_polled), "log": log_path.name, "log_sha256": file_digest(log_path)}


def export(env: Environment, request: Path, output: Path, log_path: Path, **options) -> tuple[Adapter, dict]:
    adapter = ensure_adapter(env)
    run = run_script(env, adapter, "Export.lean", [request.resolve(), output.resolve()], log_path, **options)
    if run["exit_code"] != 0 or not output.is_file():
        raise LeanError(f"Export.lean failed (exit {run['exit_code']}{'; ' + run['killed'] if run['killed'] else ''})",
                        run, tail(log_path))
    return adapter, run


def _theorem_axioms(report: dict) -> dict[str, list[str]] | None:
    rows = report.get("theorem_axioms")
    if not isinstance(rows, list):
        return None
    result = {}
    for row in rows:
        if not (isinstance(row, list) and len(row) == 2 and isinstance(row[0], str) and isinstance(row[1], list)):
            return None
        if row[0] in result:
            return None
        result[row[0]] = sorted(row[1])
    return result


def evaluate(manifest: dict, rows: list[dict], audit: dict, replay: dict, audit_exit: int, replay_exit: int) -> dict:
    """Derive the verdict from the reports. Nothing in a report is trusted as a verdict by
    itself: counts, order, statements, bodies, metadata, safety flags and per-theorem axioms
    must all agree with the package. Lean's names are matched to package rows by position."""
    checks: dict[str, bool] = {}
    notes: dict[str, str] = {}

    def check(name: str, condition, note: str, *, needs_rows: bool = True):
        checks[name] = bool(condition)
        if not condition:
            notes[name] = note if aligned or not needs_rows else "not compared: no aligned report rows"

    audit_rows = audit.get("declarations") if isinstance(audit.get("declarations"), list) else []
    replay_rows = replay.get("declarations") if isinstance(replay.get("declarations"), list) else []
    count = len(rows)
    aligned = False
    check("audit_exit_code", audit_exit == 0, f"Audit.lean exited {audit_exit}: {audit.get('error', '')}", needs_rows=False)
    check("replay_exit_code", replay_exit == 0, f"Replay.lean exited {replay_exit}: {replay.get('error', '')}", needs_rows=False)
    check("audit_complete", audit.get("complete") is True, f"the source audit is not complete {audit.get('error', '')}".rstrip(), needs_rows=False)
    check("replay_complete", replay.get("complete") is True, f"the fresh-kernel replay is not complete {replay.get('error', '')}".rstrip(), needs_rows=False)
    check("declaration_count",
          count == manifest["counts"]["declarations"] == audit.get("declarations_checked")
          == replay.get("declarations_checked") == len(audit_rows) == len(replay_rows),
          f"package {count}, manifest {manifest['counts']['declarations']}, audit "
          f"{audit.get('declarations_checked')}, replay {replay.get('declarations_checked')}", needs_rows=False)
    aligned = checks["declaration_count"]
    lean_names = [row.get("name") for row in audit_rows] if aligned else []
    mismatched = [i for i in range(len(lean_names))
                  if not isinstance(lean_names[i], str)
                  or lean_names[i].replace("«", "").replace("»", "") != rows[i]["name"]
                  or audit_rows[i].get("kind") != packages.KINDS.get(rows[i]["kind"])
                  or replay_rows[i].get("name") != lean_names[i]]
    check("declaration_order", aligned and not mismatched,
          f"{len(mismatched)} rows differ in name or kind, first {[rows[i]['name'] for i in mismatched[:5]]}")
    aligned = aligned and not mismatched
    ref_to_lean = {row["name_ref"]: lean_names[i] for i, row in enumerate(rows)} if aligned else {}
    check("modules", manifest["modules"] == audit.get("modules") == replay.get("modules"),
          f"manifest {manifest['modules']}, audit {audit.get('modules')}, replay {replay.get('modules')}", needs_rows=False)
    roots = [ref_to_lean.get(ref) for ref in manifest["roots"]]
    check("roots", aligned and roots == audit.get("roots") == replay.get("roots"), "root names differ")
    for field, name in (("statement_identical", "statements_identical"),
                        ("proof_or_value_identical", "values_identical"),
                        ("all_metadata_identical", "metadata_identical")):
        different = [row.get("name") for row in audit_rows if row.get(field) is not True]
        check(name, aligned and not different, f"{len(different)} declarations differ, first {different[:5]}")
    check("audit_failures", audit.get("failures") == [] and audit.get("exact_original_environment_match") is True,
          f"audit failures: {(audit.get('failures') or [])[:5]}", needs_rows=False)
    check("fresh_kernel", replay.get("trust_level") == 0 and replay.get("initial_declarations") == 0
          and replay.get("do_check") is True and (replay.get("kernel_groups_checked") or 0) > 0,
          "the replay did not start from an empty, checking, trust-zero kernel", needs_rows=False)
    flags = [i for i in range(len(rows)) if aligned and not (
        audit_rows[i].get("unsafe") == replay_rows[i].get("unsafe") == rows[i]["unsafe"]
        and audit_rows[i].get("partial") == replay_rows[i].get("partial") == rows[i]["partial"])]
    check("safety_flags", aligned and not flags, f"{len(flags)} unsafe/partial flags differ")
    theorems = [lean_names[i] for i, row in enumerate(rows) if row["kind"] == "Lean.ConstantInfo.thmInfo"] if aligned else []
    source_axioms, replay_axioms = _theorem_axioms(audit), _theorem_axioms(replay)
    check("theorem_set", aligned and source_axioms is not None and replay_axioms is not None
          and list(source_axioms) == theorems == list(replay_axioms),
          "the theorem lists of the package, the audit and the replay differ")
    changed = sorted(name for name in (source_axioms or {}) if (replay_axioms or {}).get(name) != source_axioms[name])
    check("theorem_axioms_unchanged", source_axioms is not None and replay_axioms is not None and not changed
          and source_axioms == replay_axioms, f"{len(changed)} theorems changed axioms, first {changed[:5]}")
    declared = {lean_names[i]: sorted(ref_to_lean[ref] for ref in row["axiom_refs"])
                for i, row in enumerate(rows) if row["kind"] == "Lean.ConstantInfo.thmInfo"} if aligned else {}
    differ = sorted(name for name in declared if (source_axioms or {}).get(name) != declared[name])
    check("theorem_axioms_match_package", aligned and source_axioms == declared,
          f"{len(differ)} theorems' package axioms differ from Lean's, first {differ[:5]}")
    official = replay.get("root_axioms_official")
    theorem_names = set(theorems)
    expected = [root for root in roots if root in theorem_names][:OFFICIAL_ROOTS]
    check("root_axioms_official", aligned and isinstance(official, list)
          and [row[0] if isinstance(row, list) and row else None for row in official] == expected
          and all(isinstance(row[1], list) and sorted(row[1]) == (source_axioms or {}).get(row[0]) for row in official),
          f"Lean's collectAxioms on the replayed roots: {official if not isinstance(official, list) else official[:3]}")
    differences = audit.get("precomputed_axiom_differences")
    exceeding = [row.get("name") for row in differences or [] if not (
        isinstance(row, dict) and isinstance(row.get("precomputed"), list)
        and set(row["precomputed"]) <= set(row.get("closure") or [])
        and sorted(row.get("closure") or []) == (source_axioms or {}).get(row.get("name")))]
    check("precomputed_axioms_within_closure", isinstance(differences, list) and not exceeding,
          f"Lean's precomputed axioms exceed the closure for {exceeding[:5]}" if isinstance(differences, list)
          else "the audit did not report Lean's precomputed axioms")
    underreported = [row["name"] for row in differences or [] if isinstance(row, dict) and row.get("name") not in exceeding]
    assumptions = sorted(ref_to_lean.get(item["name_ref"]) or "" for item in manifest["assumptions"])
    check("axiom_declarations", aligned and sorted(audit.get("axioms") or []) == sorted(replay.get("axioms") or [])
          == assumptions, f"audit {audit.get('axioms')}, replay {replay.get('axioms')}, package {assumptions}")
    sorry = "sorryAx" in assumptions
    check("sorry_reported", audit.get("contains_sorryAx") is sorry and replay.get("contains_sorryAx") is sorry,
          "sorryAx reporting differs")
    usage: dict[str, int] = {}
    for axioms in (source_axioms or {}).values():
        for name in axioms:
            usage[name] = usage.get(name, 0) + 1
    kinds: dict[str, int] = {}
    for row in rows:
        kinds[packages.KINDS[row["kind"]]] = kinds.get(packages.KINDS[row["kind"]], 0) + 1
    complete = all(checks.values())
    return {
        "complete": complete, "checks": checks,
        "failures": [f"{name}: {notes[name]}" for name in checks if not checks[name]],
        "roots": roots[:ROOTS_SHOWN], "roots_count": len(roots),
        "declarations": count, "declarations_checked": count if complete else None,
        "kernel_groups_checked": replay.get("kernel_groups_checked"),
        "declarations_by_kind": dict(sorted(kinds.items())),
        "theorems_checked": len(theorems),
        "theorems_using_axioms": sum(1 for axioms in (source_axioms or {}).values() if axioms),
        "theorem_axioms_unchanged": checks["theorem_axioms_unchanged"],
        "axioms": assumptions, "axiom_use": dict(sorted(usage.items())), "contains_sorryAx": sorry,
        "lean_precomputed_axioms_underreported": {
            "theorems": len(underreported), "first": underreported[:ROOTS_SHOWN],
            "note": "what `#print axioms` reports downstream, from axiom data cached when each .olean "
                    "was written; it may omit axioms (a cycle cut short), never add any"},
    }


def reports(checks_dir: Path) -> tuple[dict, dict]:
    def load(name):
        path = checks_dir / name
        try:
            value = read(path)
        except (OSError, ValueError) as error:
            return {"complete": False, "error": f"unreadable report {name}: {error}"}
        return value if isinstance(value, dict) else {"complete": False, "error": f"malformed report {name}"}
    return load("audit.json"), load("replay.json")


def check(package: Path, env: Environment, *, memory_mb: int = 8192, threads: int = 2,
          max_rss_mb: int | None = None, timeout_seconds: float | None = None,
          keep_recovered: bool = False, progress=lambda message: None) -> dict:
    """Rebuild the exporter format from the package and verify it with the pinned adapter:
    Audit.lean against the original environment, then Replay.lean in an empty kernel, each
    in its own process. Write and return the receipt `checks/receipt.json`."""
    started_at, started = now(), time.monotonic()
    manifest = packages.validate(package)
    checks_dir = _checks_directory(package)
    if manifest["files"]["constructors.json"] != file_digest(packages.REGISTRY):
        raise LeanError("The package's constructor registry differs from this adapter's; it cannot be checked here")
    replay_env = replay_environment(env)
    adapter = ensure_adapter(replay_env)
    checks_dir.mkdir(exist_ok=True)
    for name in (RECEIPT, *REPORTS, "recovered.json"):
        (checks_dir / name).unlink(missing_ok=True)
    options = {"memory_mb": memory_mb, "threads": threads, "max_rss_mb": max_rss_mb, "timeout_seconds": timeout_seconds}
    with tempfile.TemporaryDirectory(prefix=".recovered-", dir=checks_dir) as temporary:
        recovered = Path(temporary) / "recovered.json"
        progress("rebuilding the exporter format from terms.n")
        packages.export_archive(package, recovered)
        recovered_sha256, recovered_bytes = file_digest(recovered), recovered.stat().st_size
        progress(f"Audit.lean: comparing {manifest['counts']['declarations']} declarations with {manifest['modules']}")
        audit_run = run_script(env, adapter, "Audit.lean", [recovered, checks_dir / "audit.json"],
                               checks_dir / "audit.log", **options)
        progress(f"Replay.lean: fresh trust-zero kernel (audit exit {audit_run['exit_code']})")
        if replay_env is not env and file_digest(Path(replay_env.lean)) != replay_env.record["lean_sha256"]:
            raise LeanError("The pinned replay compiler changed before kernel replay")
        replay_run = run_script(replay_env, adapter, "Replay.lean", [recovered, checks_dir / "replay.json"],
                                checks_dir / "replay.log", **options)
        if keep_recovered:
            recovered.rename(checks_dir / "recovered.json")
    receipt = make_receipt(package, manifest, env.describe(), adapter.describe(), audit_run, replay_run,
                           recovered_sha256, recovered_bytes)
    if replay_env is not env:
        if file_digest(Path(replay_env.lean)) != replay_env.record["lean_sha256"]:
            raise LeanError("The pinned replay compiler changed during kernel replay")
        receipt["replay_environment"] = replay_env.describe()
    receipt["started"], receipt["elapsed_seconds"] = started_at, round(time.monotonic() - started, 2)
    write(checks_dir / RECEIPT, receipt)
    if receipt["complete"]:
        trust.record_local_check(package, manifest, receipt)
    return receipt


def make_receipt(package: Path, manifest: dict, environment: dict, adapter: dict, audit_run: dict,
                 replay_run: dict, recovered_sha256: str, recovered_bytes: int) -> dict:
    checks_dir = package / "checks"
    audit, replay = reports(checks_dir)
    evaluation = evaluate(manifest, list(packages.declarations(package)), audit, replay,
                          audit_run["exit_code"], replay_run["exit_code"])
    bound = {name: file_digest(checks_dir / name) for name in REPORTS if (checks_dir / name).is_file()}
    return {
        "format": "n1.receipt.v1", "verification": VERIFICATION, "complete": evaluation["complete"],
        "package": {key: manifest[key] for key in ("name", "package_sha256", "archive_sha256", "source_sha256",
                                                    "library", "space", "modules", "counts")},
        "recovered": {"sha256": recovered_sha256, "bytes": recovered_bytes,
                      "note": "the exporter format rebuilt from terms.n and fed to both checks"},
        "adapter": adapter, "environment": environment, "lean_version": environment["lean_version"],
        "runs": {"audit": audit_run, "replay": replay_run}, "reports": bound,
        **{key: value for key, value in evaluation.items() if key != "complete"},
        "host": {"platform": platform.platform(), "machine": platform.machine()},
        "n1_agent_version": __version__, "finished": now(),
    }


def _checks_directory(package: Path) -> Path:
    checks = package / "checks"
    if checks.is_symlink() or (checks.exists() and not checks.is_dir()):
        raise LeanError("Package checks must be an ordinary directory, not a symbolic link")
    for name in (RECEIPT, *REPORTS, "recovered.json"):
        path = checks / name
        if path.is_symlink() or (path.exists() and not path.is_file()):
            raise LeanError(f"Check artifact must be a regular file, not a symbolic link: {name}")
    return checks


def _verify_replay_provenance(receipt: dict) -> None:
    environment = receipt.get("environment", {})
    if not isinstance(environment, dict):
        raise LeanError("Receipt has a malformed environment")
    record = environment.get("record", {})
    if not isinstance(record, dict):
        raise LeanError("Receipt has a malformed environment record")
    if environment.get("record_sha256") != digest(record):
        raise LeanError("The receipt's source environment digest does not match its record")
    _check_source_build_lineage(environment)
    if "leanhammer" not in record:
        if "replay_environment" in receipt:
            raise LeanError("Receipt has replay provenance without its native source environment")
        return
    settings = record["leanhammer"]
    replay = receipt.get("replay_environment", {})
    runs, adapter = receipt.get("runs", {}), receipt.get("adapter", {})
    if not all(isinstance(item, dict) for item in (settings, replay, runs, adapter)):
        raise LeanError("Native solver receipt has malformed replay provenance")
    replay_record = replay.get("record", {})
    replay_run = runs.get("replay", {})
    if not isinstance(replay_record, dict) or not isinstance(replay_run, dict):
        raise LeanError("Native solver receipt has malformed replay provenance")
    command = replay_run.get("command", [])
    configured, checksum = settings.get("replay_lean"), settings.get("replay_lean_sha256")
    executable = replay_record.get("lean")
    if (not isinstance(executable, str) or not isinstance(checksum, str)
            or executable == environment.get("lean")
            or replay_record.get("configured_lean", executable) != configured
            or replay.get("lean") != executable or replay.get("LEAN_PATH") != ""
            or replay.get("lean_version") != environment.get("lean_version")
            or replay.get("lean_prefix") != environment.get("lean_prefix")
            or replay_record.get("kind") != "kernel-replay"
            or replay_record.get("lean") != executable or replay_record.get("lean_sha256") != checksum
            or replay_record.get("LEAN_PATH") != ""
            or replay.get("record_sha256") != digest(replay_record)
            or adapter.get("kernel_compiler") != {"lean": executable, "sha256": checksum}
            or not isinstance(command, list) or not command or command[0] != executable
            or any(not isinstance(arg, str) or arg.startswith("--plugin") for arg in command)):
        raise LeanError("Native solver receipt does not record a separate plugin-free kernel replay")


def verify_receipt(package: Path) -> tuple[dict, dict]:
    """Validate unsigned receipt/report consistency, not authenticity of its producer.

    Admission to the registry additionally requires local execution provenance or an
    explicit decision to trust the external producer. Consistency cannot show Lean ran.
    """
    manifest = packages.validate(package)
    checks_dir = _checks_directory(package)
    path = checks_dir / RECEIPT
    if not path.is_file():
        raise LeanError(f"No receipt: run `n check {package}` first")
    receipt = read(path)
    if receipt.get("format") != "n1.receipt.v1" or receipt.get("verification") != VERIFICATION:
        raise LeanError("Unknown receipt format")
    if receipt.get("package", {}).get("package_sha256") != manifest["package_sha256"]:
        raise LeanError("The receipt belongs to another package digest")
    bound_reports = receipt.get("reports")
    if not isinstance(bound_reports, dict) or set(bound_reports) != set(REPORTS):
        raise LeanError("The receipt does not bind every report")
    for name, expected in bound_reports.items():
        if not (checks_dir / name).is_file() or file_digest(checks_dir / name) != expected:
            raise LeanError(f"A bound report changed after the check: {name}")
    if receipt.get("adapter", {}).get("sources") != adapter_digests():
        raise LeanError("The receipt was made by a different adapter; run `n check` again")
    if receipt["adapter"].get("registry_sha256") != file_digest(packages.REGISTRY):
        raise LeanError("The receipt was made with a different constructor registry")
    _verify_replay_provenance(receipt)
    audit, replay = reports(checks_dir)
    runs = receipt.get("runs", {})
    evaluation = evaluate(manifest, list(packages.declarations(package)), audit, replay,
                          runs.get("audit", {}).get("exit_code", -1), runs.get("replay", {}).get("exit_code", -1))
    if not evaluation["complete"]:
        raise LeanError("The bound reports do not verify the package: " + "; ".join(evaluation["failures"][:3]))
    if receipt.get("complete") is not True or receipt.get("checks") != evaluation["checks"]:
        raise LeanError("The receipt's verdict differs from its reports")
    return manifest, receipt
