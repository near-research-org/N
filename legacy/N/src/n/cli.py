"""`n`: one command line for N1 packages and verified prover round trips."""
from __future__ import annotations

import os
import shutil
import sys
import tempfile
import time
from pathlib import Path
from typing import Annotated, Optional

import simplejson
import typer

from . import __version__, lean, library, packages, registry, trust
from .jsonio import file_digest, read, write

app = typer.Typer(name="n", help="N1 packages and verified prover round trips.", no_args_is_help=True,
                  add_completion=False, pretty_exceptions_enable=False)
import_app = typer.Typer(help="Read a prover environment into an N1 package.", no_args_is_help=True)
export_app = typer.Typer(help="Write an N1 package back in a prover's format.", no_args_is_help=True)
adapter_app = typer.Typer(help="The pinned prover adapters.", no_args_is_help=True)
library_app = typer.Typer(help="Versioned standard-library and third-party package snapshots.", no_args_is_help=True)
app.add_typer(import_app, name="import")
app.add_typer(export_app, name="export")
app.add_typer(adapter_app, name="adapter")
app.add_typer(library_app, name="library")

EnvironmentOption = Annotated[Optional[Path], typer.Option(
    "--environment", "-e", envvar="N1_ENVIRONMENT", dir_okay=False,
    help="Environment record (`n env -o`, or the cloud build's environment.json). "
         "Without one: N_LEAN and LEAN_PATH.")]
MemoryOption = Annotated[int, typer.Option("--memory-mb", envvar="N1_LEAN_MEMORY_MB", min=512,
                                           help="Lean's -M memory limit for each run.")]
ThreadsOption = Annotated[int, typer.Option("--threads", envvar="N1_LEAN_THREADS", min=1,
                                            help="Lean's -j thread count for each run.")]
RssOption = Annotated[Optional[int], typer.Option("--max-rss-mb", envvar="N1_MAX_RSS_MB",
                                                  help="Kill a Lean run whose resident memory exceeds this.")]
TimeoutOption = Annotated[Optional[float], typer.Option("--timeout", help="Kill a Lean run after this many seconds.")]
RegistryOption = Annotated[Optional[Path], typer.Option(
    "--registry", envvar="N1_REGISTRY", file_okay=False, help="Local registry (default src/.build/registry).")]


def emit(value) -> None:
    print(simplejson.dumps(value, indent=2, ensure_ascii=False, use_decimal=True, default=str))


def progress(message: str) -> None:
    print(f"n: {message}", file=sys.stderr, flush=True)


def fail(message: str, details: str = "") -> None:
    print(f"n: error: {message}", file=sys.stderr)
    if details:
        print(details, file=sys.stderr)
    raise typer.Exit(1)


def guarded(action):
    try:
        return action()
    except lean.LeanError as error:
        fail(str(error), error.tail)
    except (ValueError, OSError) as error:
        fail(f"{type(error).__name__}: {error}")


def _version(value: bool):
    if value:
        print(f"n {__version__} (n1-agent); Lean adapter for Lean {lean.LEAN_VERSION}")
        raise typer.Exit()


@app.callback()
def main(version: Annotated[bool, typer.Option("--version", callback=_version, is_eager=True,
                                               help="Show the version.")] = False):
    """N1 packages and verified prover round trips. Every command prints JSON."""


@app.command("env")
def env_command(
    lean_executable: Annotated[Optional[str], typer.Option("--lean", help="Lean executable (default N_LEAN).")] = None,
    lake_workspace: Annotated[Optional[Path], typer.Option(
        "--lake-workspace", file_okay=False, exists=True,
        help="A built Lake workspace, such as the OpenAI slice; its compiled libraries join LEAN_PATH.")] = None,
    lean_path: Annotated[Optional[list[str]], typer.Option(
        "--lean-path", help="More compiled-library directories (repeatable).")] = None,
    output: Annotated[Optional[Path], typer.Option("--output", "-o", dir_okay=False,
                                                   help="Write the record here.")] = None,
):
    """Describe a Lean environment as a record that `import`, `check` and receipts use."""
    def run():
        record = lean.environment_record(lean_executable or os.environ.get("N_LEAN") or "lean",
                                         lean_path or [], lake_workspace)
        if output is None:
            return emit(record)
        output.parent.mkdir(parents=True, exist_ok=True)
        write(output, record)
        environment = lean.resolve_environment(output)
        emit({"environment": str(output), **environment.describe()})
    guarded(run)


@adapter_app.command("build")
def adapter_build(environment: EnvironmentOption = None):
    """Build the Lean adapter (cached by source digest) and run its replay controls."""
    guarded(lambda: emit(lean.ensure_adapter(lean.resolve_environment(environment)).describe()))


def _request(path: Path) -> dict:
    value = read(path)
    if not isinstance(value, dict) or set(value) - {"modules", "roots"}:
        raise ValueError('A request is {"modules": [...], "roots": [...]}; roots are optional')
    modules, roots = value.get("modules"), value.get("roots", [])
    if not modules or not isinstance(modules, list) or not all(isinstance(m, str) and m for m in modules):
        raise ValueError("A request needs at least one compiled module name")
    if not isinstance(roots, list) or not all(isinstance(r, str) and r for r in roots):
        raise ValueError("Roots must be declaration names")
    return value


@import_app.command("lean")
def import_lean(
    request: Annotated[Path, typer.Argument(exists=True, dir_okay=False,
                                            help='{"modules": [...], "roots": [...]}; omit roots for every declaration; [] selects none.')],
    package: Annotated[Path, typer.Argument(help="New package directory.")],
    name: Annotated[Optional[str], typer.Option(help="Package name (default: the directory name).")] = None,
    compress: Annotated[bool, typer.Option(help="Store terms.n gzip-compressed (same package digest).")] = False,
    keep_source: Annotated[Optional[Path], typer.Option(dir_okay=False,
                                                        help="Also keep the exporter's JSON here.")] = None,
    environment: EnvironmentOption = None,
    memory_mb: MemoryOption = 8192,
    threads: ThreadsOption = 2,
    max_rss_mb: RssOption = None,
    timeout: TimeoutOption = None,
):
    """Run the pinned Export.lean and encode its kernel environment as an N1 package."""
    def run():
        value = _request(request)
        if package.exists():
            raise ValueError(f"Destination already exists: {package}")
        env = lean.resolve_environment(environment)
        package.parent.mkdir(parents=True, exist_ok=True)
        started = time.monotonic()
        with tempfile.TemporaryDirectory(prefix=".n-export-", dir=package.parent) as temporary:
            source, log = Path(temporary) / "export.json", Path(temporary) / "export.log"
            progress(f"Export.lean: {value}")
            adapter, export_run = lean.export(env, request, source, log, memory_mb=memory_mb, threads=threads,
                                              max_rss_mb=max_rss_mb, timeout_seconds=timeout)
            source_bytes = source.stat().st_size
            progress(f"encoding {source_bytes:,} exporter bytes as library constructors")
            encode_started = time.monotonic()
            manifest = packages.import_archive(source, package, name or package.name, compress=compress)
            encode_seconds = round(time.monotonic() - encode_started, 2)
            shutil.copy2(log, package / "export.log")
            if keep_source is not None:
                keep_source.parent.mkdir(parents=True, exist_ok=True)
                shutil.move(source, keep_source)
        provenance = {
            "format": "n1.import.v1", "request": value, "environment": env.describe(),
            "adapter": adapter.describe(), "export": export_run, "source_bytes": source_bytes,
            "source_sha256": manifest["source_sha256"], "encode_seconds": encode_seconds,
            "compressed": compress, "stored_bytes": packages.stored_bytes(package),
            "imported": lean.now(), "elapsed_seconds": round(time.monotonic() - started, 2),
            "note": "Provenance only; the package digest covers manifest.json and its artifacts.",
        }
        write(package / "import.json", provenance)
        emit({"package": str(package), "name": manifest["name"], "package_sha256": manifest["package_sha256"],
              "archive_sha256": manifest["archive_sha256"], "modules": manifest["modules"],
              "counts": manifest["counts"], "assumptions": [a["name"] for a in manifest["assumptions"]],
              "source_bytes": source_bytes, "stored_bytes": provenance["stored_bytes"], "compressed": compress,
              "export_seconds": export_run["elapsed_seconds"], "export_peak_rss_mb": export_run["peak_rss_mb"],
              "encode_seconds": encode_seconds, "status": "imported, unchecked"})
    guarded(run)


@export_app.command("lean")
def export_lean(
    package: Annotated[Path, typer.Argument(exists=True, file_okay=False)],
    output: Annotated[Path, typer.Argument(dir_okay=False, help="lean-kernel-environment-v1 JSON to write.")],
):
    """Rebuild the exporter's format from the package's terms.n (no proof checking)."""
    def run():
        manifest = packages.export_archive(package, output)
        emit({"output": str(output), "bytes": output.stat().st_size, "sha256": file_digest(output),
              "package_sha256": manifest["package_sha256"], "archive_sha256": manifest["archive_sha256"],
              "counts": manifest["counts"], "status": "exported; run `n check` to verify"})
    guarded(run)


@app.command()
def check(
    package: Annotated[Path, typer.Argument(exists=True, file_okay=False)],
    environment: EnvironmentOption = None,
    memory_mb: MemoryOption = 8192,
    threads: ThreadsOption = 2,
    max_rss_mb: RssOption = None,
    timeout: TimeoutOption = None,
    keep_recovered: Annotated[bool, typer.Option(help="Keep the rebuilt exporter JSON in checks/.")] = False,
):
    """Rebuild the exporter format, audit it against the source environment and replay it in a
    fresh trust-zero kernel (separate processes); write checks/receipt.json."""
    def run():
        env = lean.resolve_environment(environment)
        receipt = lean.check(package, env, memory_mb=memory_mb, threads=threads, max_rss_mb=max_rss_mb,
                             timeout_seconds=timeout, keep_recovered=keep_recovered, progress=progress)
        runs = {name: {key: run[key] for key in ("exit_code", "elapsed_seconds", "peak_rss_mb", "killed")}
                for name, run in receipt["runs"].items()}
        emit({"receipt": str(package / "checks" / lean.RECEIPT), "complete": receipt["complete"],
              "package_sha256": receipt["package"]["package_sha256"],
              **{key: receipt[key] for key in ("declarations", "declarations_checked", "kernel_groups_checked",
                                               "declarations_by_kind", "theorems_checked", "theorems_using_axioms",
                                               "theorem_axioms_unchanged", "axioms", "axiom_use",
                                               "contains_sorryAx", "lean_precomputed_axioms_underreported",
                                               "checks", "failures")},
              "runs": runs, "elapsed_seconds": receipt["elapsed_seconds"]})
        if not receipt["complete"]:
            raise typer.Exit(1)
    guarded(run)


@app.command()
def show(package: Annotated[Path, typer.Argument(exists=True, file_okay=False)]):
    """Summarize a package, receipt consistency and recorded local verification."""
    def run():
        manifest = packages.validate(package)
        try:
            _, receipt = lean.verify_receipt(package)
            local = trust.local_check(package, manifest, receipt)
            verification = {"verified": local is not None, "receipt_consistent": True,
                            "locally_checked": local is not None,
                            "trust": local or {"kind": "unverified-producer"},
                            "declarations_checked": receipt["declarations_checked"],
                            "theorems_checked": receipt["theorems_checked"], "axioms": receipt["axioms"],
                            "contains_sorryAx": receipt["contains_sorryAx"], "checked": receipt["finished"]}
        except (lean.LeanError, ValueError, OSError) as error:
            verification = {"verified": False, "receipt_consistent": False,
                            "locally_checked": False, "reason": str(error)}
        imported = read(package / "import.json") if (package / "import.json").is_file() else {}
        emit({"package": str(package), **{k: manifest[k] for k in ("name", "package_sha256", "archive_sha256",
                                                                  "library", "space", "modules", "counts")},
              "assumptions": [a["name"] for a in manifest["assumptions"]],
              "stored_bytes": packages.stored_bytes(package),
              "compressed": packages.artifact_path(package, "terms.n")[1],
              "request": imported.get("request"), "verification": verification})
    guarded(run)


@app.command("list")
def list_command(registry_dir: RegistryOption = None,
                 verify: Annotated[bool, typer.Option(
                     help="Validate receipts and recorded trust decisions; does not rerun Lean.")] = False):
    """List the packages in the local registry."""
    guarded(lambda: emit(registry.entries(registry_dir, verify=verify)))


@library_app.command("snapshot")
def library_snapshot(
    standard: Annotated[Optional[list[str]], typer.Option(
        "--std", help="Standard-library package name or exact digest (repeatable).")] = None,
    third_party: Annotated[Optional[list[str]], typer.Option(
        "--third-party", help="External package name or exact digest (repeatable).")] = None,
    output: Annotated[Optional[Path], typer.Option("--output", "-o", dir_okay=False)] = None,
    registry_dir: RegistryOption = None,
):
    """Pin admitted packages and receipts; this does not publish or rerun their proofs."""
    def run():
        result = library.snapshot(standard or [], third_party or [], registry_dir)
        if output is not None:
            output.parent.mkdir(parents=True, exist_ok=True)
            write(output, result)
        emit(result)
    guarded(run)


@library_app.command("verify")
def library_verify(
    manifest: Annotated[Path, typer.Argument(exists=True, dir_okay=False)],
    registry_dir: RegistryOption = None,
):
    """Check a snapshot against exact packages, receipts and registry admission records."""
    guarded(lambda: emit(library.verify(read(manifest), registry_dir)))


@app.command()
def install(
    package: Annotated[Path, typer.Argument(exists=True, file_okay=False)],
    registry_dir: RegistryOption = None,
    check_first: Annotated[bool, typer.Option(
        "--check", help="Run a fresh Lean audit and kernel replay before installing.")] = False,
    trust_receipt: Annotated[bool, typer.Option(
        "--trust-receipt", help="Explicitly trust the producer of a consistent external receipt without rerunning Lean.")] = False,
    environment: EnvironmentOption = None,
    memory_mb: MemoryOption = 8192,
    threads: ThreadsOption = 2,
    max_rss_mb: RssOption = None,
    timeout: TimeoutOption = None,
):
    """Install a locally checked package, or explicitly record trust in its producer."""
    def run():
        if check_first and trust_receipt:
            raise ValueError("Choose --check or --trust-receipt, not both")
        if check_first:
            receipt = lean.check(package, lean.resolve_environment(environment), memory_mb=memory_mb,
                                 threads=threads, max_rss_mb=max_rss_mb, timeout_seconds=timeout,
                                 progress=progress)
            if not receipt["complete"]:
                emit({"status": "check failed; not installed", "complete": False,
                      "failures": receipt["failures"]})
                raise typer.Exit(1)
        emit(registry.install(package, registry_dir, trust_receipt=trust_receipt))
    guarded(run)


# Agent tools: each lives in its own module with its own command group.
from . import build, goals, hammer, search, tree  # noqa: E402

app.add_typer(search.app, name="search")
app.add_typer(goals.app, name="goals")
app.add_typer(hammer.app, name="hammer")
tree.register(app)
build.register(app)

from . import cloud, sources  # noqa: E402

app.add_typer(cloud.app, name="cloud")
sources.register(app)


if __name__ == "__main__":
    app()
