#!/usr/bin/env python3
"""Pinned, offline LeanHammer/cvc5 reconstruction build; heavy execution is cloud-only.

Upstream's 4.34.0 sources are compiled with N's 4.34.1 compiler and existing library
pins. The cvc5 FFI uses its upstream static libraries, not an unrelated cvc5 executable.
The resulting smoke proof must pass the N1 fresh-kernel round trip.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import dataclasses
import graphlib
import inspect
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import tarfile
import tempfile
import time
import urllib.request

from n import goals, hammer, lean, packages, trust
from n.jsonio import digest, file_digest, read, write

HERE = Path(__file__).resolve().parent
LOCK = HERE / "leanhammer-lock.json"
SMOKE = HERE / "LeanHammerOffline.lean"
NATIVE_PLUGIN = "libcvc5_cvc5.so"
REMOTE_SELECTOR = ("set_library_suggestions open Lean.LibrarySuggestions in "
                   "Cloud.premiseSelector <|> sineQuaNonSelector.intersperse currentFile")
LOCAL_SELECTOR = ("set_library_suggestions open Lean.LibrarySuggestions in "
                  "sineQuaNonSelector.intersperse currentFile")
SELECTOR_PATCHES = {
    "Hammer.Tactic": (
        (REMOTE_SELECTOR, LOCAL_SELECTOR),
        ("let defaultSelector := Cloud.premiseSelector <|> sineQuaNonSelector.intersperse currentFile",
         "let defaultSelector := sineQuaNonSelector.intersperse currentFile"),
        ("`Cloud.premiseSelector <|> sineQuaNonSelector.intersperse currentFile`",
         "`sineQuaNonSelector.intersperse currentFile`"),
    ),
    "PremiseSelection.Tactic": (
        ("let defaultSelector := Cloud.premiseSelector <|> mepoSelector (useRarity := true) (p := 0.6) (c := 0.9)",
         "let defaultSelector := mepoSelector (useRarity := true) (p := 0.6) (c := 0.9)"),
    ),
}


def staged_text(module: str, text: str) -> str:
    if module == "Auto.Tactic":
        text = hammer._smt_core_source(text)
    for original, replacement in SELECTOR_PATCHES.get(module, ()):
        if text.count(original) != 1:
            raise ValueError(f"Pinned {module} selector changed")
        text = text.replace(original, replacement)
    if module in SELECTOR_PATCHES and "Cloud.premiseSelector" in text:
        raise ValueError(f"Unrecognized cloud selector in {module}")
    return hammer._meta_imports(text)


def check_destination(destination: Path) -> None:
    result = destination / "result.json"
    if (destination / "package").exists() or (result.is_file() and read(result).get("complete") is True):
        raise ValueError(f"Preserve this completed or packaged run and use a new destination: {destination}")


def module_artifacts(lib: Path, module: str) -> dict:
    base = lib / Path(*module.split("."))
    files = sorted(base.parent.glob(base.name + ".*"))
    if any(path.is_symlink() for path in files):
        raise ValueError(f"Compiled module artifacts must not be symlinks: {module}")
    artifacts = {str(p.relative_to(lib)): file_digest(p) for p in files if p.is_file()}
    if str(base.with_suffix(".olean").relative_to(lib)) not in artifacts:
        raise ValueError(f"Compiled module is missing: {module}")
    return artifacts


def module_current(previous: dict, key: str, lib: Path, module: str) -> bool:
    if not isinstance(previous, dict) or previous.get("key") != key:
        return False
    try:
        return previous.get("artifacts") == module_artifacts(lib, module)
    except (ValueError, OSError):
        return False


def artifact_inventory(directory: Path) -> dict:
    files = sorted(directory.rglob("*"))
    if not directory.is_dir() or any(path.is_symlink() for path in files):
        raise ValueError(f"Expected an ordinary compiled library directory: {directory}")
    return {str(p.relative_to(directory)): file_digest(p) for p in files if p.is_file()}


def build_transform_sha256() -> str:
    return digest({"lock": read(LOCK), "base": hammer._build_spec(),
                   "selector_patches": SELECTOR_PATCHES,
                   "staging": inspect.getsource(staged_text), "meta_imports": inspect.getsource(hammer._meta_imports)})


def dependency_inventory(destination: Path, base: dict, compiled: dict) -> dict:
    def imports(items):
        result = {}
        for module, item in items.items():
            root = Path(item["root"])
            artifacts = hammer._module_artifacts(root, module, allow_symlinks=True)
            if artifacts is None:
                raise ValueError(f"Missing compiled dependency: {module}")
            result[module] = {"root": str(root), "artifacts": artifacts}
        return result
    return {"native": artifact_inventory(destination / "native/.lake/build/lib"),
            "tactics": artifact_inventory(destination / "lib"),
            "base": {module: {"root": base["lib"], "artifacts": module_artifacts(Path(base["lib"]), module)}
                     for module in base["module_artifacts"]},
            "base_external": imports(base["build_inputs"]["imports"]),
            "extension_external": imports(compiled["external_artifacts"]),
            "build_helper_sha256": compiled["build_helper_sha256"]}


def verified_build(destination: Path) -> dict | None:
    """Availability from bound artifacts and local checker execution, without running Lean."""
    return _verified_build(destination, file_digest(Path(__file__)))


def _verified_build(destination: Path, helper_sha256: str) -> dict | None:
    destination = destination.resolve()
    try:
        result = read(destination / "result.json")
        if result.get("format") != "n1.leanhammer-build.v1" or result.get("complete") is not True:
            return None
        if (result.get("lock_sha256") != file_digest(LOCK) or result.get("lock") != read(LOCK)
                or result.get("helper_sha256") != helper_sha256
                or result.get("smoke_source_sha256") != file_digest(SMOKE)):
            return None
        environment_path = destination / "environment.json"
        wrapper = destination / "bin/lean"
        if (result.get("environment") != str(environment_path)
                or result.get("environment_sha256") != file_digest(environment_path)
                or result.get("wrapper_sha256") != file_digest(wrapper)):
            return None
        environment = read(environment_path)
        settings = environment.get("leanhammer", {})
        if (environment.get("lean") != str(wrapper)
                or settings.get("result_path") != str(destination / "result.json")
                or settings.get("lock_sha256") != result["lock_sha256"]
                or settings.get("wrapper_sha256") != result["wrapper_sha256"]
                or settings.get("verification_helper_sha256") != helper_sha256
                or settings.get("smoke_source_sha256") != file_digest(SMOKE)
                or settings.get("offline_default_selector") is not True):
            return None
        replay_lean = settings["replay_lean"]
        if replay_lean == str(wrapper) or settings["replay_lean_sha256"] != file_digest(Path(replay_lean)):
            return None
        native_lib = destination / "native/.lake/build/lib"
        if (result["native"].get("asset_sha256") != result["lock"]["native"]["sha256"]
                or result["native"].get("artifacts") != artifact_inventory(native_lib)
                or result["native"]["plugin_sha256"] != file_digest(native_lib / NATIVE_PLUGIN)
                or settings.get("plugin_sha256") != result["native"]["plugin_sha256"]):
            return None
        if result["native"]["compiler"]["abi"] != result["lock"]["native"]["cxx_abi"]:
            return None
        for name in ("ffi", "cvc5"):
            abi = result["native"]["abi_check"][name]
            if abi["libcxx_references"] <= 0 or abi["libstdcxx_references"] != 0:
                return None
        lib = destination / "lib"
        if result.get("library_artifacts") != artifact_inventory(lib):
            return None
        base = result["base_hammer"]
        if (base.get("complete") is not True
                or base.get("build_spec_sha256") != hammer._build_spec()):
            return None
        for name in ("auto", "Duper"):
            if base["sources"][name]["commit"] != result["lock"]["reused"][name]:
                return None
        if base.get("tool_sha256") != file_digest(hammer.TOOLS / "N1Hammer.lean"):
            return None
        if not base.get("module_artifacts"):
            return None
        for module, artifacts in base["module_artifacts"].items():
            if module_artifacts(Path(base["lib"]), module) != artifacts:
                return None
        for module, item in base["build_inputs"]["imports"].items():
            if hammer._module_artifacts(Path(item["root"]), module, allow_symlinks=True) != item["artifacts"]:
                return None
        compiled = result["compiled"]
        if (compiled["build_transform_sha256"] != build_transform_sha256()
                or settings.get("build_transform_sha256") != compiled["build_transform_sha256"]
                or settings.get("build_helper_sha256") != compiled["build_helper_sha256"]
                or settings.get("artifact_sha256") != digest(dependency_inventory(destination, base, compiled))):
            return None
        package = destination / "package"
        if result.get("package") != str(package):
            return None
        manifest, receipt = lean.verify_receipt(package)
        if (result.get("receipt_sha256") != file_digest(package / "checks/receipt.json")
                or receipt["environment"]["record"] != environment
                or receipt["roots"] != ["n1_hammer_offline", "n1_cvc5_offline"]
                or receipt["replay_environment"]["lean"] != replay_lean
                or receipt["replay_environment"]["LEAN_PATH"] != ""
                or receipt["runs"]["replay"]["command"][0] != replay_lean
                or not set(receipt["axioms"]) <= hammer.STANDARD_AXIOMS
                or trust.local_check(package, manifest, receipt) is None):
            return None
        return result
    except (KeyError, TypeError, AttributeError, ValueError, OSError, lean.LeanError):
        return None


def download(spec: dict, directory: Path, suffix: str) -> Path:
    directory.mkdir(parents=True, exist_ok=True)
    target = directory / (spec["sha256"] + suffix)
    if not target.exists():
        partial = target.with_suffix(target.suffix + ".partial")
        try:
            with urllib.request.urlopen(spec["url"], timeout=120) as source, partial.open("wb") as out:
                shutil.copyfileobj(source, out)
            if file_digest(partial) != spec["sha256"]:
                raise ValueError(f"Downloaded archive checksum mismatch: {spec['url']}")
            partial.replace(target)
        finally:
            partial.unlink(missing_ok=True)
    if file_digest(target) != spec["sha256"]:
        raise ValueError(f"Cached archive checksum mismatch: {target}")
    return target


def source_tree(directory: Path) -> dict:
    return {str(p.relative_to(directory)): file_digest(p) for p in sorted(directory.rglob("*"))
            if p.is_file() and p.name != ".n-source.json"}


def restore_source(spec: dict, directory: Path, downloads: Path) -> Path:
    archive = download(spec, downloads, ".tar.gz")
    marker = directory / ".n-source.json"
    if directory.exists():
        expected = read(marker)
        if expected != {"archive_sha256": spec["sha256"], "files": source_tree(directory)}:
            raise ValueError(f"Pinned source tree changed: {directory}")
        return directory
    directory.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=directory.parent, prefix=".source-") as temporary:
        root = Path(temporary)
        with tarfile.open(archive, "r:gz") as source:
            source.extractall(root, filter="data")
        children = list(root.iterdir())
        if len(children) != 1 or not children[0].is_dir():
            raise ValueError("Source archive must have one root directory")
        children[0].rename(directory)
    write(marker, {"archive_sha256": spec["sha256"], "files": source_tree(directory)})
    return directory


def command(argv: list[str], *, cwd: Path, env: dict, log: Path) -> dict:
    started = time.monotonic()
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w") as out:
        result = subprocess.run(argv, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)
    record = {"command": argv, "exit_code": result.returncode,
              "elapsed_seconds": round(time.monotonic() - started, 2),
              "log": str(log), "log_sha256": file_digest(log)}
    if result.returncode:
        raise lean.LeanError(f"LeanHammer build failed: {argv[0]}", record, lean.tail(log, 30))
    return record


def libcxx_compiler(clang: str, version: str) -> dict:
    probe = subprocess.run([clang, "-dM", "-E", "-x", "c++", "-stdlib=libc++", "-include", "string", "-"],
                           input="", capture_output=True, text=True)
    match = re.search(r"^#define _LIBCPP_VERSION (\d+)$", probe.stdout, re.MULTILINE)
    if probe.returncode or match is None or "#define _GLIBCXX_RELEASE " in probe.stdout:
        raise ValueError("The cvc5 archive requires libc++ headers/ABI: use pinned llvmPackages_19.libcxxClang. "
                         + probe.stderr[-1200:])
    if not match.group(1).startswith("19"):
        raise ValueError(f"Expected LLVM 19 libc++ headers, got {match.group(1)}")
    return {"path": clang, "resolved_path": str(Path(clang).resolve()),
            "sha256": file_digest(Path(clang)), "version": version, "abi": "libc++",
            "header_version": match.group(1), "probe": "preprocess <string> with actual compiler environment"}


def prepare_native_compiler(native: Path, compiler: dict) -> list[str]:
    marker = native / ".n-compiler.json"
    invalidated = []
    if not marker.is_file() or read(marker) != compiler:
        for path in (native / ".lake/build/ffi").glob("ffi.o*"):
            if path.is_file() or path.is_symlink():
                invalidated.append(str(path.relative_to(native)))
                path.unlink()
    write(marker, compiler)
    return invalidated


def check_cvc5_abi(native: Path) -> dict:
    nm = shutil.which("llvm-nm") or shutil.which("nm")
    if nm is None:
        raise ValueError("An nm tool is required to check the cvc5 C++ ABI")
    evidence = {}
    for name, path in {"ffi": native / ".lake/build/ffi/ffi.o",
                       "cvc5": native / "cvc5-Linux-x86_64-static/lib/libcvc5.a"}.items():
        symbols = subprocess.check_output([nm, "-u", str(path)], text=True, stderr=subprocess.DEVNULL)
        counts = {"libcxx_references": symbols.count("St3__1"), "libstdcxx_references": symbols.count("__cxx11")}
        if counts["libcxx_references"] == 0 or counts["libstdcxx_references"] != 0:
            raise ValueError(f"Mismatched cvc5 C++ ABI in {name}: {counts}")
        evidence[name] = {"sha256": file_digest(path), **counts}
    return evidence


def stage_native(source: Path, destination: Path, asset: Path) -> dict:
    """Keep upstream Lake's FFI recipe, replacing its unverified download by our checked asset."""
    destination.mkdir(parents=True, exist_ok=True)
    for path in source.rglob("*"):
        if path.is_file() and path.name != ".n-source.json":
            target = destination / path.relative_to(source)
            target.parent.mkdir(parents=True, exist_ok=True)
            data = path.read_bytes()
            if not target.is_file() or target.read_bytes() != data:
                target.write_bytes(data)
    lakefile = destination / "lakefile.lean"
    original = (source / "lakefile.lean").read_text()
    needle = "    download url zipPath\n"
    if original.count(needle) != 1:
        raise ValueError("Pinned cvc5 download recipe changed")
    patched = original.replace(needle, "    pure () -- archive supplied and SHA256-checked by N1\n")
    lakefile.write_text(patched)
    (destination / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
    shutil.copy2(asset, destination / "cvc5-Linux-x86_64-static.zip")
    return {"lakefile_original_sha256": file_digest(source / "lakefile.lean"),
            "lakefile_staged_sha256": file_digest(lakefile), "asset_sha256": file_digest(asset),
            "changes": ["Use checked static archive", "Compile upstream 4.34.0 source with Lean 4.34.1"]}


def compile_modules(env: lean.Environment, sources: dict[str, Path], destination: Path,
                    plugin: Path, *, jobs: int, memory_mb: int, dependencies: dict,
                    fallback_sources: dict[str, Path] | None = None) -> dict:
    """Reuse N1's import reader and module staging; only these three new libraries are built."""
    graph, paths, pending, external = {}, {}, ["Hammer"], set()
    search = [Path(p) for p in env.lean_path.split(os.pathsep) if p] + [Path(env.prefix) / "lib/lean"]
    def compiled_root(module):
        return next((p for p in search if (p / Path(*module.split("."))).with_suffix(".olean").is_file()), None)
    while pending:
        module = pending.pop()
        if module in graph or module in external:
            continue
        path = hammer._source(module, sources)
        if path is None and compiled_root(module) is None:
            path = hammer._source(module, fallback_sources or {})
        if path is None:
            external.add(module)
            continue
        paths[module] = path
        graph[module] = hammer._imports(path)
        pending.extend(graph[module])
    resolved = {m: compiled_root(m) for m in sorted(external)}
    missing = [m for m, p in resolved.items() if p is None]
    if missing:
        raise ValueError(f"Missing compiled LeanHammer dependencies: {missing}")
    graph = {m: [d for d in deps if d in graph] for m, deps in graph.items()}
    lib, staged = destination / "lib", destination / "staged"
    lib.mkdir(parents=True, exist_ok=True)
    staged.mkdir(parents=True, exist_ok=True)
    keys, stage_paths = {}, {}
    inputs = {"lean": env.version, "environment": digest(env.describe()), "plugin": file_digest(plugin),
              "dependencies": dependencies,
              "external": {m: module_artifacts(p, m) for m, p in resolved.items()}}
    for module in graphlib.TopologicalSorter(graph).static_order():
        target = staged / Path(*module.split(".")).with_suffix(".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        data = staged_text(module, paths[module].read_text())
        if not target.exists() or target.read_text() != data:
            target.write_text(data)
        stage_paths[module] = target
        keys[module] = digest({**inputs, "source": file_digest(target),
                               "imports": {d: keys[d] for d in graph[module]}})
    state_file = destination / "compile-state.json"
    previous = read(state_file) if state_file.exists() else {}
    done = {m: previous[m] for m, key in keys.items()
            if module_current(previous.get(m), key, lib, m)}
    process_env = goals.process_environment(env) | {"LEAN_PATH": str(lib) + os.pathsep + env.lean_path}
    runs = []

    def compile_one(module):
        output = lib / Path(*module.split("."))
        output.parent.mkdir(parents=True, exist_ok=True)
        run = command([env.lean, f"--plugin={plugin}", "-M", str(memory_mb), "-j", "1",
                       f"--root={staged}", "-o", str(output.with_suffix(".olean")),
                       str(stage_paths[module])], cwd=staged, env=process_env,
                      log=destination / "logs" / f"{module}.log")
        return module, run

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) < len(graph):
            ready = [m for m in graph if m not in done and all(d in done for d in graph[m])]
            if not ready:
                raise ValueError("No ready modules in LeanHammer import graph")
            for task in as_completed([pool.submit(compile_one, m) for m in ready]):
                module, run = task.result()
                done[module] = {"key": keys[module], "artifacts": module_artifacts(lib, module)}
                runs.append({"module": module, **run})
                write(state_file, done)
                print(f"Compiled {module} ({len(done)}/{len(graph)})", flush=True)
    return {"complete": True, "modules": len(graph), "compiled_now": len(runs), "runs": runs,
            "external_modules": sorted(external), "lib": str(lib), "transform": hammer.META_NOTE,
            "default_selector": "local sineQuaNonSelector interspersed with currentFile; cloud fallback removed",
            "artifacts": {module: value["artifacts"] for module, value in done.items()},
            "external_artifacts": {m: {"root": str(p), "artifacts": module_artifacts(p, m)}
                                   for m, p in resolved.items()},
            "build_transform_sha256": build_transform_sha256(),
            "build_helper_sha256": file_digest(Path(__file__))}


def copy_base_namespace(base: dict, destination: Path, namespace: str) -> None:
    for module, artifacts in base["module_artifacts"].items():
        if module != namespace and not module.startswith(namespace + "."):
            continue
        for relative, expected in artifacts.items():
            source = Path(base["lib"]) / relative
            if source.is_symlink() or file_digest(source) != expected:
                raise ValueError(f"Base namespace artifact changed: {relative}")
            target = destination / "lib" / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.is_file() or file_digest(target) != expected:
                shutil.copy2(source, target)


def make_wrapper(path: Path, executable: str, plugin: Path, library_path: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("#!/usr/bin/env bash\nset -euo pipefail\n" +
                    "export LD_LIBRARY_PATH=" + shlex.quote(library_path) +
                    '${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}\n' +
                    "exec " + shlex.quote(executable) + " " + shlex.quote(f"--plugin={plugin}") + ' "$@"\n')
    path.chmod(0o755)


def verify_fixture(env: lean.Environment, destination: Path, source: Path,
                   roots: list[str], memory_mb: int) -> dict:
    adapter = lean.ensure_adapter(env)
    lib = destination / "smoke-lib"
    lib.mkdir(parents=True, exist_ok=True)
    env = dataclasses.replace(env, lean_path=os.pathsep.join([str(lib), str(adapter.lib), env.lean_path]))
    smoke = command([env.lean, "-M", str(memory_mb), "-j", "1", f"--root={source.parent}",
                     "-o", str(lib / (source.stem + ".olean")), str(source)],
                    cwd=source.parent, env=goals.process_environment(env), log=destination / "smoke.log")
    request = destination / "request.json"
    write(request, {"modules": [source.stem], "roots": roots})
    archive = destination / "export.json"
    lean.export(env, request, archive, destination / "export.log", memory_mb=memory_mb, threads=1)
    package = destination / "package"
    if package.exists():
        raise ValueError(f"Round-trip package already exists; use a new destination: {package}")
    packages.import_archive(archive, package, source.stem.lower(), compress=True)
    receipt = lean.check(package, env, memory_mb=memory_mb, threads=1, progress=print)
    if not receipt["complete"] or not set(receipt["axioms"]) <= hammer.STANDARD_AXIOMS:
        raise ValueError(f"Smoke round trip did not certify: {receipt['failures']}")
    return {"smoke": smoke, "package": str(package),
            "receipt_sha256": file_digest(package / "checks/receipt.json"),
            "declarations_checked": receipt["declarations_checked"], "axioms": receipt["axioms"]}


def z3_core_evidence(text: str) -> dict:
    match = re.search(r"z3 says Unsat, unsat core:\s*(\([^)]*\))", text)
    if match is None or "Native prover found proof" not in text:
        raise ValueError("Smoke did not record both Z3 unsat and a rebuilt native proof")
    supplied = set(re.findall(r"valid_fact_(\d+)", text[:match.start()]))
    selected = set(re.findall(r"valid_fact_(\d+)", match.group(1)))
    if not selected or not selected < supplied:
        raise ValueError("Z3 smoke did not demonstrate a strictly smaller premise set")
    return {"solver_status": "unsat", "supplied_facts": len(supplied),
            "selected_facts": len(selected), "selected_ids": sorted(map(int, selected)),
            "route": "Z3 premise selection, proof rebuilt by Duper; not Z3 proof-object reconstruction"}


def build_z3(args) -> dict:
    if os.environ.get("N1_CLOUD_BUILD") != "1":
        raise ValueError("Z3 and Lean validation run on the AWS worker")
    if args.jobs not in (1, 2) or args.memory_mb < 512:
        raise ValueError("Use 1–2 compiler jobs and at least 512 MB per process")
    check_destination(args.destination)
    destination = args.destination.resolve()
    destination.mkdir(parents=True, exist_ok=True)
    env = lean.resolve_environment(args.environment)
    base = hammer.build(env, memory_mb=args.memory_mb, jobs=args.jobs, progress=print)
    if not base.get("complete") or not base.get("smt_core_premise_selection"):
        raise ValueError("The recorded SMT-core staging patch must be built first")
    solver = hammer.fetch(["z3"], progress=print)["solvers"]["z3"]
    os.environ["PATH"] = str(Path(solver["binary"]).parent) + os.pathsep + os.environ["PATH"]
    env = hammer.hammer_environment(env)
    source = HERE / "Z3DuperOffline.lean"
    checked = verify_fixture(env, destination, source, ["n1_z3_duper_offline"], args.memory_mb)
    evidence = z3_core_evidence((destination / "smoke.log").read_text())
    negative = destination / "Z3WithoutReconstruction.lean"
    text = source.read_text()
    needle = "set_option auto.native true in"
    if text.count(needle) != 1:
        raise ValueError("Z3 negative control has an unexpected source")
    negative.write_text(text.replace(needle, "set_option auto.native false in"))
    adapter = lean.ensure_adapter(env)
    negative_env = dataclasses.replace(env, lean_path=str(adapter.lib) + os.pathsep + env.lean_path)
    negative_log = destination / "without-reconstruction.log"
    try:
        command([env.lean, "-M", str(args.memory_mb), "-j", "1", str(negative)],
                cwd=destination, env=goals.process_environment(negative_env), log=negative_log)
    except lean.LeanError as error:
        output = negative_log.read_text()
        if error.run["exit_code"] <= 0 or "Auto failed to find proof" not in output or "z3 says Unsat" not in output:
            raise ValueError("Negative control failed for an unrelated reason") from error
        negative_record = error.run
    else:
        raise ValueError("Z3 unsat unexpectedly closed the goal without trust or reconstruction")
    return {"format": "n1.z3-duper-check.v1", "complete": True, "base_hammer": base,
            "solver": solver, "evidence": evidence, "without_reconstruction": negative_record, **checked}


def build(args) -> dict:
    if os.environ.get("N1_CLOUD_BUILD") != "1":
        raise ValueError("LeanHammer native and Lean builds run on the AWS worker")
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise ValueError("This lock currently supports only Linux x86_64")
    if args.jobs < 1 or args.jobs > 2 or args.memory_mb < 512:
        raise ValueError("Use 1–2 compiler jobs and at least 512 MB per process")
    check_destination(args.destination)
    clang = shutil.which("clang")
    if not clang:
        raise ValueError("Run in the pinned LLVM 19 clang/libc++ environment")
    version = subprocess.check_output([clang, "--version"], text=True).splitlines()[0]
    if not re.search(r"clang version 19[.]", version):
        raise ValueError(f"The upstream native archive requires clang/libc++ 19: {version}")
    compiler = libcxx_compiler(clang, version)
    env = lean.resolve_environment(args.environment)
    lock = read(LOCK)
    for name in ("auto", "Duper"):
        if hammer.SOURCES[name]["commit"] != lock["reused"][name]:
            raise ValueError(f"Existing {name} pin differs from LeanHammer lock")
    for name in ("aesop", "Qq", "batteries"):
        if env.record.get("packages", {}).get(name) != lock["reused"][name]:
            raise ValueError(f"Environment does not record the locked {name} source")
    destination = args.destination.resolve()
    destination.mkdir(parents=True, exist_ok=True)
    sources = {name: restore_source(spec, destination / "sources" / name, destination / "downloads")
               for name, spec in lock["sources"].items()}
    base = hammer.build(env, memory_mb=args.memory_mb, jobs=args.jobs, progress=print)
    if not base["complete"]:
        raise ValueError("The existing Auto/Duper build failed")
    env = hammer.hammer_environment(env)
    asset = download(lock["native"], destination / "downloads", ".zip")
    native = destination / "native"
    native_record = stage_native(sources["cvc5"], native, asset)
    native_record["compiler"] = compiler
    native_record["invalidated_ffi_artifacts"] = prepare_native_compiler(native, compiler)
    proc_env = goals.process_environment(env)
    proc_env.update({"PATH": os.pathsep.join([str(Path(clang).parent), str(Path(env.lean).parent), proc_env["PATH"]]),
                     "LEAN": env.lean, "LAKE_OVERRIDE_LEAN": "true", "LEAN_NUM_THREADS": "1"})
    if override := os.environ.get("N1_LEANHAMMER_SYSROOT"):
        proc_env["LEAN_SYSROOT"] = override
    lake = os.environ.get("N_LAKE") or str(Path(env.prefix) / "bin/lake")
    native_record["run"] = command([lake, "--no-cache", "--no-ansi", "build", "cvc5:shared"],
                                    cwd=native, env=proc_env, log=destination / "native.log")
    plugin = native / ".lake/build/lib" / NATIVE_PLUGIN
    if not plugin.is_file():
        raise ValueError(f"Native cvc5 plugin was not produced: {plugin}")
    native_record["abi_check"] = check_cvc5_abi(native)
    native_record["plugin_sha256"] = file_digest(plugin)
    native_record["artifacts"] = artifact_inventory(native / ".lake/build/lib")
    env = dataclasses.replace(env, lean_path=str(native / ".lake/build/lib/lean") + os.pathsep + env.lean_path)
    copy_base_namespace(base, destination, "Auto")
    compiled = compile_modules(env, {k: v for k, v in sources.items() if k != "cvc5"}, destination,
                               plugin, jobs=args.jobs, memory_mb=args.memory_mb,
                               dependencies={"base_hammer": base["module_artifacts"],
                                             "native": native_record["artifacts"]},
                               fallback_sources={"auto": Path(base["sources"]["auto"]["path"])})
    return finish_build(args, env, destination, base, native_record, compiled)


def finish_build(args, env: lean.Environment, destination: Path, base: dict,
                 native_record: dict, compiled: dict) -> dict:
    plugin = destination / "native/.lake/build/lib" / NATIVE_PLUGIN
    wrapper = destination / "bin/lean"
    make_wrapper(wrapper, env.lean, plugin, os.environ.get("LD_LIBRARY_PATH", ""))
    env_path = destination / "environment.json"
    libraries = [compiled["lib"], env.lean_path]
    record = lean.environment_record(str(wrapper), libraries)
    record["leanhammer"] = {"lock_sha256": file_digest(LOCK), "plugin_sha256": file_digest(plugin),
                            "offline_default_selector": True, "smoke_offline": True,
                            "result_path": str(destination / "result.json"), "wrapper_sha256": file_digest(wrapper),
                            "replay_lean": env.lean, "replay_lean_sha256": file_digest(Path(env.lean)),
                            "compatibility_port": "4.34.0 sources on Lean 4.34.1",
                            "verification_helper_sha256": file_digest(Path(__file__)),
                            "smoke_source_sha256": file_digest(SMOKE),
                            "build_helper_sha256": compiled["build_helper_sha256"],
                            "build_transform_sha256": compiled["build_transform_sha256"],
                            "artifact_sha256": digest(dependency_inventory(destination, base, compiled))}
    write(env_path, record)
    checked_env = lean.resolve_environment(env_path)
    checked = verify_fixture(checked_env, destination, SMOKE,
                             ["n1_hammer_offline", "n1_cvc5_offline"], args.memory_mb)
    return {"format": "n1.leanhammer-build.v1", "complete": True, "lean_version": env.version,
            "lock": read(LOCK), "lock_sha256": file_digest(LOCK), "native": native_record,
            "helper_sha256": file_digest(Path(__file__)), "smoke_source_sha256": file_digest(SMOKE),
            "base_hammer": base, "compiled": compiled, "environment": str(env_path),
            "environment_sha256": file_digest(env_path), "wrapper_sha256": file_digest(wrapper),
            "library_artifacts": artifact_inventory(destination / "lib"), **checked}


def revalidate(args) -> dict:
    """Preserve a prior run, copy its validated libraries, and freshly check with this helper."""
    if os.environ.get("N1_CLOUD_BUILD") != "1":
        raise ValueError("LeanHammer proof revalidation runs on the AWS worker")
    if args.memory_mb < 512:
        raise ValueError("Use at least 512 MB per Lean process")
    check_destination(args.destination)
    if args.revalidate_helper is None:
        raise ValueError("Revalidation needs the original snapshot's --revalidate-helper source")
    parent = args.revalidate_from.resolve()
    helper_sha256 = file_digest(args.revalidate_helper)
    previous = _verified_build(parent, helper_sha256)
    if previous is None:
        raise ValueError("Parent build failed artifact, source, or proof-receipt validation")
    env = lean.resolve_environment(args.environment)
    if previous["base_hammer"]["build_inputs"]["environment_sha256"] != digest(env.describe()):
        raise ValueError("Revalidation requires the same original base environment")
    destination = args.destination.resolve()
    if destination == parent or parent in destination.parents or destination in parent.parents:
        raise ValueError("Revalidation destination must be separate from its parent run")
    destination.mkdir(parents=True, exist_ok=True)
    for relative in ("native/.lake/build/lib", "lib"):
        shutil.copytree(parent / relative, destination / relative)
    native_record = dict(previous["native"])
    if artifact_inventory(destination / "native/.lake/build/lib") != native_record["artifacts"]:
        raise ValueError("Native artifact copy differs from the preserved parent")
    compiled = dict(previous["compiled"], lib=str(destination / "lib"), compiled_now=0, runs=[])
    env = dataclasses.replace(env, lean_path=os.pathsep.join([
        str(destination / "native/.lake/build/lib/lean"), previous["base_hammer"]["lib"], env.lean_path]))
    result = finish_build(args, env, destination, previous["base_hammer"], native_record, compiled)
    result["revalidation"] = {"parent": str(parent), "parent_helper": str(args.revalidate_helper.resolve()),
        "parent_helper_sha256": helper_sha256, "parent_result_sha256": file_digest(parent / "result.json"),
        "parent_receipt_sha256": previous["receipt_sha256"], "native_recompiled": False,
        "native_artifacts_unchanged": True, "proof_check": "fresh smoke, export, audit, and kernel replay"}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--environment", required=True, type=Path)
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--memory-mb", type=int, default=4096)
    parser.add_argument("--z3-only", action="store_true", help="Check Z3 premise selection plus Duper after the native pilot")
    parser.add_argument("--revalidate-from", type=Path, help="Copy a preserved build and freshly check its proofs")
    parser.add_argument("--revalidate-helper", type=Path, help="Original helper source bound by the preserved build")
    args = parser.parse_args()
    if args.z3_only and args.revalidate_from is not None:
        parser.error("Use either --z3-only or --revalidate-from")
    if args.revalidate_from is not None:
        parent, destination = args.revalidate_from.resolve(), args.destination.resolve()
        if destination == parent or parent in destination.parents or destination in parent.parents:
            parser.error("Revalidation destination must be separate from its parent run")
    try:
        check_destination(args.destination)
    except ValueError as error:
        parser.error(str(error))
    try:
        result = revalidate(args) if args.revalidate_from is not None else build_z3(args) if args.z3_only else build(args)
    except Exception as error:
        result = {"format": "n1.leanhammer-build.v1", "complete": False,
                  "error": f"{type(error).__name__}: {error}", "tail": getattr(error, "tail", "")}
        args.destination.mkdir(parents=True, exist_ok=True)
        write(args.destination / "result.json", result)
        print(json.dumps(result, indent=2))
        raise SystemExit(1)
    write(args.destination / "result.json", result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
