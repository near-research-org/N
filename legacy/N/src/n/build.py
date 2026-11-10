"""Compile one user Lean source file, retaining inputs, diagnostics and module sidecars.

Compilation is not package verification. `n import lean` and `n check` perform the
separate source audit, fresh-kernel replay and axiom comparison.
"""
from __future__ import annotations

import copy
import os
import shutil
import subprocess
from dataclasses import replace
from pathlib import Path
from typing import Annotated, Optional

import typer

from . import goals, lean
from .jsonio import file_digest, write

FORMAT = "n1.source-build.v1"
NOTE = ("Compilation only; statements and axioms have not been audited or replayed. "
        "Source imports must already be compiled in the supplied environment. "
        "No Lake dependency build or native-code build is performed.")


def source_plan(file: Path, root: Path, output: Path) -> tuple[Path, Path, Path, Path, str]:
    """Validate all requested locations without creating anything."""
    file, root = file.resolve(), root.resolve()
    if not root.is_dir():
        raise ValueError(f"Source root is not a directory: {root}")
    if not file.is_file() or file.suffix != ".lean":
        raise ValueError(f"Source must be an existing .lean file: {file}")
    if not file.is_relative_to(root):
        raise ValueError(f"Source is outside its root: {file} (root {root})")
    relative = file.relative_to(root)
    parts = relative.with_suffix("").parts
    # Export.lean's string-to-name conversion splits on dots. A literal dot in a
    # filename component would make the generated import request name another module.
    if any(not part or "." in part or any(ord(char) < 32 for char in part) for part in parts):
        raise ValueError("Module path components cannot be empty or contain dots or control characters")
    if output.exists() or output.is_symlink():
        raise ValueError(f"Build destination already exists: {output}")
    output = output.resolve()
    if os.pathsep in str(output):
        raise ValueError(f"Build destination cannot contain LEAN_PATH separator {os.pathsep!r}: {output}")
    parent = output.parent
    while not parent.exists():
        parent = parent.parent
    if not parent.is_dir():
        raise ValueError(f"Build destination parent is not a directory: {parent}")
    return file, root, output, relative, ".".join(parts)


def _artifacts(directory: Path, output: Path) -> dict:
    artifacts = {}
    for path in sorted(directory.rglob("*")):
        if path.is_symlink():
            raise ValueError(f"Compiler output contains a symlink: {path}")
        if path.is_file():
            artifacts[path.relative_to(output).as_posix()] = {
                "sha256": file_digest(path), "bytes": path.stat().st_size}
        elif not path.is_dir():
            raise ValueError(f"Compiler output is not a regular file or directory: {path}")
    return artifacts


def _namespace_overlay(output: Path, relative: Path, dependencies: list[str], prefix: str) -> dict | None:
    """Preserve the original first-prefix search result while adding one module.

    Lean chooses the first root containing a namespace directory or its root
    .olean, before looking for the complete module path. A new partial namespace
    therefore needs a view of the selected dependency root, not a union of roots.
    """
    parts = relative.with_suffix("").parts
    search = [Path(entry) for entry in dependencies] + [Path(prefix) / "lib" / "lean"]
    selected = next((path for path in search
                     if (path / parts[0]).is_dir() or (path / f"{parts[0]}.olean").exists()), None)
    if selected is None:
        return None
    overlay = output / "overlay"
    overlay.mkdir()
    links = {}

    def link(source: Path, target: Path) -> None:
        target.symlink_to(source.resolve(), target_is_directory=source.is_dir())
        links[target.relative_to(overlay).as_posix()] = str(source.resolve())

    def branch(source: Path, target: Path, remaining: tuple[str, ...]) -> None:
        target.mkdir()
        for item in sorted(source.iterdir()) if source.is_dir() else []:
            if len(remaining) > 1 and item.name == remaining[0] and item.is_dir():
                branch(item, target / item.name, remaining[1:])
            elif len(remaining) == 1 and item.name.startswith(remaining[0] + "."):
                # Exclude every old sidecar of this module, including IR and future suffixes.
                continue
            else:
                link(item, target / item.name)
        if len(remaining) > 1 and not (target / remaining[0]).exists():
            branch(source / remaining[0], target / remaining[0], remaining[1:])

    namespace = selected / parts[0]
    if len(parts) > 1:
        branch(namespace, overlay / parts[0], parts[1:])
        for item in sorted(selected.iterdir()):
            if item.name.startswith(parts[0] + "."):
                link(item, overlay / item.name)
    elif namespace.is_dir():
        link(namespace, overlay / parts[0])
    return {"path": str(overlay), "prefix": parts[0], "selected_root": str(selected),
            "search_path": [str(path) for path in search], "dependency_links": links,
            "own_links": {}}


def _complete_overlay(output: Path, record: dict) -> None:
    """Link regular compiler outputs without ever writing through dependency links."""
    overlay = output / "overlay"
    links = {}
    for name in record["artifacts"]:
        source = output / name
        target = overlay / source.relative_to(output / "lib")
        for parent in target.parents:
            if parent == overlay:
                break
            if parent.is_symlink():
                raise ValueError(f"Compiler output would overwrite a dependency directory: {target}")
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists() or target.is_symlink():
            raise ValueError(f"Compiler output conflicts with a dependency: {target}")
        target.symlink_to(source)
        links[target.relative_to(overlay).as_posix()] = str(source)
    record["namespace_overlay"]["own_links"] = links


def _write_record(output: Path, record: dict) -> None:
    """Keep the initial unfinished record intact if final publication is interrupted."""
    temporary = output / ".build.json.tmp"
    write(temporary, record)
    temporary.replace(output / "build.json")


def build_file(file: Path, root: Path, output: Path, env: lean.Environment, *,
               memory_mb: int = 4096, threads: int = 1, timeout: float = 600,
               max_rss_mb: int | None = None) -> dict:
    """Build to a fresh directory; failed runs retain logs and quarantine partial artifacts."""
    file, root, output, relative, module = source_plan(file, root, output)
    goals.validate_run_limits(memory_mb, threads, timeout, max_rss_mb)
    if f"version {lean.LEAN_VERSION}," not in env.version:
        raise ValueError(f"Lean {lean.LEAN_VERSION} is required; got {env.version}")
    lean.replay_environment(env)
    native_settings = copy.deepcopy(env.record["leanhammer"]) if "leanhammer" in env.record else None
    dependencies = [str(Path(entry).resolve()) for entry in env.lean_path.split(os.pathsep) if entry]
    for entry in dependencies:
        if os.pathsep in entry:
            raise ValueError(f"Resolved dependency cannot contain LEAN_PATH separator {os.pathsep!r}: {entry}")
        if not Path(entry).is_dir():
            raise ValueError(f"LEAN_PATH entry does not exist: {entry}")
    source_sha256 = file_digest(file)
    lib = output / "lib"
    olean = lib / relative.with_suffix(".olean")
    ilean = lib / relative.with_suffix(".ilean")
    copied_source = output / "src" / relative
    stdout, stderr = output / "stdout.log", output / "stderr.log"
    record = {"format": FORMAT, "started": lean.now(), "output": str(output), "module": module,
              "source": {"path": str(file), "root": str(root), "relative_path": relative.as_posix(),
                         "sha256": source_sha256, "sha256_after": None,
                         "snapshot": str(copied_source)},
              "environment": env.describe(),
              "limits": {"memory_mb": memory_mb, "threads": threads, "timeout_seconds": timeout,
                         "max_rss_mb": max_rss_mb},
              "run": None, "compiled": False, "status": "building", "failures": [], "artifacts": {},
              "interrupted": False,
              "namespace_overlay": None,
              "request_path": None, "environment_path": None,
              "verification": {"checked": False, "note": NOTE}}
    # An existing destination is never reused, even if its previous build failed.
    output.parent.mkdir(parents=True, exist_ok=True)
    output.mkdir()
    try:
        _write_record(output, record)
        olean.parent.mkdir(parents=True)
        copied_source.parent.mkdir(parents=True)
        shutil.copyfile(file, copied_source)
        if file_digest(copied_source) != source_sha256:
            raise ValueError("Source changed while its snapshot was copied")
        record["namespace_overlay"] = _namespace_overlay(output, relative, dependencies, env.prefix)
        search_root = output / "overlay" if record["namespace_overlay"] is not None else lib
        compile_env = replace(env, lean_path=os.pathsep.join([str(search_root), *dependencies]))
        record["run"] = goals.run_lean_process(
            compile_env, [f"--root={root}", "-o", str(olean), "-i", str(ilean), str(file)],
            stdout, stderr, cwd=root, memory_mb=memory_mb, threads=threads, timeout=timeout,
            max_rss_mb=max_rss_mb)
        record["diagnostics"] = goals.read_lean_output(stdout, stderr)
        run = record["run"]
        record["interrupted"] = run.get("interrupted", False)
        if run["launch_error"] or run["killed"] or run["exit_code"] != 0:
            record["failures"].append({"stage": "compile", "message":
                run["launch_error"] or run["killed"] or f"Lean exited with code {run['exit_code']}"})
        if any(message.get("severity") == "error" for message in record["diagnostics"]["messages"]):
            record["failures"].append({"stage": "diagnostics", "message": "Lean reported an error"})
        for path in (olean, ilean):
            if not path.is_file() or path.is_symlink() or path.stat().st_size == 0:
                record["failures"].append({"stage": "artifacts", "message": f"Missing or invalid artifact: {path}"})
        record["artifacts"] = _artifacts(lib, output)
    except KeyboardInterrupt:
        record["interrupted"] = True
        record["failures"].append({"stage": "build", "message": "Interrupted by user"})
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        record["failures"].append({"stage": "build", "message": f"{type(error).__name__}: {error}"})
    # Preserve diagnostics even if monitoring or artifact inspection was interrupted.
    if stdout.is_file() and stderr.is_file() and "diagnostics" not in record:
        try:
            record["diagnostics"] = goals.read_lean_output(stdout, stderr)
        except OSError as error:
            record["failures"].append({"stage": "diagnostics", "message": str(error)})
    try:
        record["source"]["sha256_after"] = file_digest(file)
        if record["source"]["sha256_after"] != source_sha256:
            record["failures"].append({"stage": "source", "message": "Source changed during compilation"})
    except OSError as error:
        record["failures"].append({"stage": "source", "message": f"Cannot re-read source: {error}"})
    request, environment = output / "request.json", output / "environment.json"
    if not record["failures"]:
        try:
            lean.replay_environment(env)
            if env.record.get("leanhammer") != native_settings:
                raise lean.LeanError("Native replay settings changed during compilation")
            if record["namespace_overlay"] is not None:
                _complete_overlay(output, record)
            # Omitted roots mean the complete imported environment. An explicit [] means no declarations.
            write(request, {"modules": [module]})
            write(environment, {"schema": 1, "kind": "source-build", "lean": env.lean,
                                "lean_version": env.version,
                                "LEAN_PATH": compile_env.lean_path,
                                **({"leanhammer": native_settings} if native_settings is not None else {}),
                                "source_build": {"record": str(output / "build.json"), "module": module,
                                                 "source_sha256": source_sha256},
                                "parent_environment": env.describe()})
        except (OSError, ValueError, lean.LeanError, KeyboardInterrupt) as error:
            record["interrupted"] |= isinstance(error, KeyboardInterrupt)
            record["failures"].append({"stage": "publication", "message": f"{type(error).__name__}: {error}"})
        else:
            record.update(compiled=True, status="compiled; unchecked", request_path=str(request),
                          environment_path=str(environment))

    def quarantine():
        record.update(compiled=False, status="failed", request_path=None, environment_path=None)
        for path in (request, environment):
            try:
                path.unlink(missing_ok=True)
            except OSError as error:
                record["failures"].append({"stage": "cleanup", "message": f"Cannot remove {path}: {error}"})
        # Keep partial outputs for diagnosis, away from the successful library path.
        if lib.exists():
            try:
                lib.rename(output / "failed-lib")
                record["artifacts"] = {key.replace("lib/", "failed-lib/", 1): value
                                       for key, value in record["artifacts"].items()}
            except OSError as error:
                record["failures"].append({"stage": "cleanup", "message": f"Cannot quarantine {lib}: {error}"})
        overlay = output / "overlay"
        if overlay.exists():
            try:
                overlay.rename(output / "failed-overlay")
                if record["namespace_overlay"] is not None:
                    record["namespace_overlay"]["path"] = str(output / "failed-overlay")
            except OSError as error:
                record["failures"].append({"stage": "cleanup", "message": f"Cannot quarantine {overlay}: {error}"})

    if record["failures"]:
        quarantine()
    record["finished"] = lean.now()
    try:
        _write_record(output, record)
    except (OSError, ValueError, KeyboardInterrupt) as error:
        record["interrupted"] |= isinstance(error, KeyboardInterrupt)
        record["failures"].append({"stage": "publication", "message": f"Cannot write build record: {error}"})
        quarantine()
    return record


def register(app: typer.Typer) -> None:
    @app.command("build")
    def build_command(
        file: Annotated[Path, typer.Argument(help="One .lean source file; its imports must already be compiled.")],
        root: Annotated[Path, typer.Option("--root", help="Source root determining the module's dotted name.")],
        output: Annotated[Path, typer.Option("--output", "-o", help="New build directory; never reused.")],
        environment: Annotated[Optional[Path], typer.Option("--environment", "-e", envvar="N1_ENVIRONMENT")] = None,
        memory_mb: Annotated[int, typer.Option("--memory-mb", envvar="N1_LEAN_MEMORY_MB", min=512)] = 4096,
        threads: Annotated[int, typer.Option("--threads", envvar="N1_LEAN_THREADS", min=1)] = 1,
        timeout: Annotated[float, typer.Option("--timeout", help="Wall-clock seconds allowed for compilation.")] = 600,
        max_rss_mb: Annotated[Optional[int], typer.Option("--max-rss-mb", envvar="N1_MAX_RSS_MB")] = None,
    ):
        """Compile a source file and prepare import records; compilation is not proof certification."""
        from . import cli

        try:
            source_plan(file, root, output)
            goals.validate_run_limits(memory_mb, threads, timeout, max_rss_mb)
            env = lean.resolve_environment(environment)
            result = build_file(file, root, output, env, memory_mb=memory_mb, threads=threads,
                                timeout=timeout, max_rss_mb=max_rss_mb)
        except (lean.LeanError, OSError, ValueError, subprocess.SubprocessError) as error:
            cli.emit({"format": FORMAT, "compiled": False, "status": "validation failed",
                      "failures": [{"stage": "validation", "message": str(error)}]})
            raise typer.Exit(1) from error
        cli.emit(result)
        if not result["compiled"]:
            raise typer.Exit(130 if result["interrupted"] else 1)
