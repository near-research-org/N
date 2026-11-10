"""`n hammer`: automatic provers for Lean goals, with explicit fresh-process verification.

- `n hammer provers` lists what is available: Lean's own automation (grind, omega, simp,
  exact?, bv_decide with the CaDiCaL that ships with Lean), the tactic libraries on the
  environment's LEAN_PATH (Aesop, Mathlib's linarith and friends, Duper, Lean-auto,
  LeanHammer), and the external provers (E, Vampire, Zipperposition, z3, cvc5).
- `n hammer fetch` builds E, Vampire, z3 and cvc5 from the nixpkgs revision pinned in
  `src/nix/flake.lock`, with GC roots under `src/.build/hammer/solvers/`.
- `n hammer build` compiles Lean-auto and Duper at their Lean 4.34.1 tags against the
  environment's compiled libraries (Batteries from the slice; Mathlib is not built), plus
  `src/tools/hammer/N1Hammer.lean`, which makes Duper Lean-auto's native prover. A goal can then
  go to E or Vampire through Lean-auto: the external prover's refutation selects the premises,
  Duper rebuilds the proof in Lean, and Lean's kernel checks it. Z3's unsat core can likewise
  select Duper's premises without trusting a solver axiom.
- `n hammer build-leanhammer` builds the pinned offline LeanHammer/cvc5 route on the AWS
  worker. Its portfolio entries require a checked build receipt bound to the selected environment.
- `n hammer try FILE LINE:COLUMN` and `n hammer prove STATEMENT` run a portfolio of these on one
  `sorry` through Lean's language server, then re-check each success in a fresh `lean` process
  and check the finished declaration's uncached axiom closure against the standard whitelist.
  `prove --n1` also imports the proof as
  an N1 package and replays it in a fresh trust-zero kernel (`n check`).

A tactic whose result is only trusted (Lean-auto's explicit trusted SMT variants use the axiom
`autoSMTSorry`) stays visible as a `trusted result`, with `kernel_checked: false` and its axioms.
Default verification re-elaborates against imported libraries; only `--n1` replays their
dependency closure from an empty kernel.
"""
from __future__ import annotations

import dataclasses
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Annotated, Optional

import typer

from . import goals, lean, packages, registry
from .jsonio import digest, file_digest, read, write

HAMMER = lean.BUILD / "hammer"
TOOLS = packages.PROJECT / "tools" / "hammer"
FLAKE_LOCK = packages.PROJECT / "nix" / "flake.lock"
SOLVERS = {
    "eprover-ho": {"attr": "eprover-ho", "binary": "eprover-ho", "version": ["--version"],
                   "route": "Lean-auto TPTP: premise selection, proof rebuilt by Duper"},
    "vampire": {"attr": "vampire", "binary": "vampire", "version": ["--version"],
                "route": "Lean-auto TPTP: premise selection, proof rebuilt by Duper"},
    "z3": {"attr": "z3", "binary": "z3", "version": ["--version"],
           "route": "Lean-auto SMT: unsat-core premise selection, proof rebuilt by Duper"},
    "cvc5": {"attr": "cvc5", "binary": "cvc5", "version": ["--version"],
             "route": "Lean-auto SMT: trusted variant (autoSMTSorry); checked native cvc5 is exposed separately"},
    "zipperposition": {"attr": "zipperposition", "binary": "zipperposition", "version": ["--version"],
                       "route": "Lean-auto TPTP: premise selection, proof rebuilt by Duper",
                       "optional": "about 625 MB unpacked (it pulls in OCaml); fetched only with --zipperposition"},
}
SOURCES = {
    "auto": {"url": "https://github.com/leanprover-community/lean-auto.git", "tag": "v4.34.1",
             "commit": "6b2774cde4d1cb7ac4d48ac61c34e950e0588d69"},
    "Duper": {"url": "https://github.com/leanprover-community/duper.git", "tag": "v4.34.1",
              "commit": "9e09cd05fd541d6cef4c485882b7978d32c7e0a3"},
}
LIBRARIES = {  # module whose .olean marks the library, and the tactics it brings
    "Aesop": ["aesop"], "Mathlib.Tactic.Linarith": ["linarith", "nlinarith"],
    "Mathlib.Tactic.Positivity": ["positivity"], "Mathlib.Tactic.NormNum": ["norm_num"],
    "Mathlib.Tactic.Tauto": ["tauto"], "Mathlib.Tactic.ITauto": ["itauto"], "Mathlib.Tactic.Hint": ["hint"],
    "Mathlib.Tactic.Polyrith": ["polyrith (calls a remote Sage service)"], "Plausible": ["plausible (counterexamples)"],
    "Duper": ["duper"], "Auto.Tactic": ["auto"], "Hammer": ["hammer"], "Smt": ["smt"], "Canonical": ["canonical"],
    "LeanSearchClient": ["#leansearch, #loogle (web search)"],
}
CORE = {  # Lean 4.34.1's own automation, by the module that defines it
    "Lean.Elab.Tactic.Grind": ["grind"], "Lean.Elab.Tactic.Omega": ["omega"],
    "Lean.Elab.Tactic.Simp": ["simp", "simp_all"], "Lean.Elab.Tactic.LibrarySearch": ["exact?", "apply?"],
    "Lean.Elab.Tactic.BVDecide": ["bv_decide (CaDiCaL SAT solver, LRAT certificate)"],
    "Lean.Elab.Tactic.Try": ["try?"], "Lean.Elab.Tactic.Decide": ["decide"],
}
BUILTIN = [
    ("rfl", "rfl"), ("decide", "decide"), ("simp", "simp"), ("simp_all", "simp_all"), ("omega", "omega"),
    ("grind", "grind"), ("exact?", "exact?"), ("aesop", "aesop"), ("tauto", "tauto"), ("linarith", "linarith"),
    ("nlinarith", "nlinarith"), ("positivity", "positivity"), ("norm_num", "norm_num"), ("bv_decide", "bv_decide"),
    ("try?", "try?"),
]
TRUST_AXIOMS = {"autoSMTSorry", "autoTPTPSorry", "sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat",
                "Lean.trustCompiler"}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def trusting(axioms: set[str]) -> list[str]:
    """Axioms through which a proof trusts something other than the kernel: sorry, Lean-auto's
    solver axioms, native evaluation (`Lean.ofReduceBool`, and the `._native.` axioms that
    `bv_decide` and `native_decide` generate)."""
    return sorted(a for a in axioms if a in TRUST_AXIOMS or "._native." in a)


def _axiom_list(value) -> bool:
    return (isinstance(value, list) and all(isinstance(name, str) and name for name in value)
            and len(set(value)) == len(value))


def standard_axioms(value) -> bool:
    """An empty dependency list is valid; a missing list is not."""
    return _axiom_list(value) and set(value) <= STANDARD_AXIOMS


def _cli():
    from . import cli
    return cli


# Pins.
def nixpkgs() -> dict:
    node = read(FLAKE_LOCK)["nodes"]["nixpkgs"]["locked"]
    return {"rev": node["rev"], "narHash": node["narHash"],
            "flake": f"github:{node['owner']}/{node['repo']}/{node['rev']}?narHash={node['narHash']}"}


def _run(command: list[str], **options) -> subprocess.CompletedProcess:
    return subprocess.run(command, capture_output=True, text=True, **options)


def _version(path: str, arguments: list[str]) -> str | None:
    try:
        result = _run([path, *arguments], timeout=20)
    except (OSError, subprocess.TimeoutExpired):
        return None
    text = (result.stdout or result.stderr).strip().splitlines()
    return text[0][:200] if text else None


def solvers_record() -> dict:
    path = HAMMER / "solvers.json"
    return read(path) if path.is_file() else {}


def solver_paths() -> dict[str, str]:
    """Fetched solvers (GC roots under src/.build/hammer/solvers), then anything on PATH."""
    found = {}
    for name, item in solvers_record().get("solvers", {}).items():
        if Path(item["binary"]).is_file():
            found[name] = item["binary"]
    for name, spec in SOLVERS.items():
        if name not in found and shutil.which(spec["binary"]):
            found[name] = shutil.which(spec["binary"])
    return found


CALLS = HAMMER / "logs" / "tptp-calls.jsonl"


def adapter(name: str, binary: str) -> str:
    """The executable Lean-auto calls for a TPTP prover: tools/hammer/tptp_adapter.py in front of it."""
    kind = {"eprover-ho": "e", "vampire": "vampire"}[name]
    path = HAMMER / "bin" / f"{name}-for-auto"
    script = ("#!/bin/sh\n"
              f"N1_HAMMER_LOG=\"${{N1_HAMMER_LOG:-{CALLS}}}\" exec {json.dumps(sys.executable)} "
              f"{json.dumps(str(TOOLS / 'tptp_adapter.py'))} {kind} {json.dumps(binary)} \"$@\"\n")
    path.parent.mkdir(parents=True, exist_ok=True)
    CALLS.parent.mkdir(parents=True, exist_ok=True)
    if not path.is_file() or path.read_text(encoding="utf-8") != script:
        path.write_text(script, encoding="utf-8")
        path.chmod(0o755)
    return str(path)


def calls_since(moment: float, path: Path | None = None) -> list[dict]:
    path = CALLS if path is None else path
    if not path.is_file():
        return []
    found = []
    for line in path.read_text(encoding="utf-8").splitlines():
        try:
            entry = json.loads(line)
        except json.JSONDecodeError:
            continue
        if entry.get("time", 0) >= moment:
            found.append({key: entry[key] for key in ("prover", "binary", "status", "facts", "used", "exit_code",
                                                      "seconds") if key in entry})
    return found


def solver_evidence(text: str, calls: list[dict]) -> list[dict]:
    """Report observed solver use separately from proof acceptance and requested tactic names."""
    rebuilt = "Duper" if "Native prover found proof" in text else None
    evidence = []
    for call in calls:
        used, supplied = call.get("used"), call.get("facts")
        if (call.get("prover") not in {"e", "vampire"}
                or call.get("status") not in {"Unsatisfiable", "Theorem", "ContradictoryAxioms"}
                or not isinstance(used, list) or not used or type(supplied) is not int
                or not all(isinstance(name, str) and re.fullmatch(r"fact\d+", name) for name in used)
                or len(set(used)) > supplied):
            continue
        evidence.append({"solver": "eprover-ho" if call["prover"] == "e" else "vampire",
                         "status": "unsat", "supplied_facts": supplied, "selected_facts": len(set(used)),
                         "selected_ids": sorted(int(name[4:]) for name in set(used)),
                         "proof_rebuilt_by": rebuilt})
    for match in re.finditer(r"z3 says Unsat, unsat core:\s*\(([^)]*)\)", text):
        supplied = set(re.findall(r"valid_fact_(\d+)", text[:match.start()]))
        selected = set(re.findall(r"valid_fact_(\d+)", match.group(1)))
        if selected and selected <= supplied:
            evidence.append({"solver": "z3", "status": "unsat", "supplied_facts": len(supplied),
                             "selected_facts": len(selected), "selected_ids": sorted(map(int, selected)),
                             "proof_rebuilt_by": rebuilt})
    if re.search(r"\[smt(?:\.[^\]]*)?\][\s\S]*?unsat core:", text):
        evidence.append({"solver": "cvc5", "status": "unsat", "proof_rebuilt_by": "lean-smt"})
    if "Total hammer runtime:" in text:
        evidence.append({"solver": "LeanHammer", "status": "completed", "proof_rebuilt_by": "LeanHammer"})
    return evidence


def fetch(names: list[str], progress=lambda message: None) -> dict:
    """Build the solvers from the pinned nixpkgs (binary cache downloads) with GC roots."""
    nix = shutil.which("nix")
    if nix is None:
        raise ValueError("nix is not installed; install it or put the solvers on PATH")
    pin = nixpkgs()
    roots = HAMMER / "solvers"
    roots.mkdir(parents=True, exist_ok=True)
    record = solvers_record() or {"format": "n1.hammer-solvers.v1", "solvers": {}}
    record["nixpkgs"] = pin
    for name in names:
        spec = SOLVERS[name]
        progress(f"nix build {spec['attr']} from nixpkgs {pin['rev'][:12]}")
        result = _run([nix, "--extra-experimental-features", "nix-command flakes",
                       "build", "--print-out-paths", "--out-link", str(roots / name),
                       f"{pin['flake']}#{spec['attr']}"], timeout=3600)
        if result.returncode:
            raise ValueError(f"nix build {spec['attr']} failed: {result.stderr[-2000:]}")
        outputs = result.stdout.split()
        binary = next((str(Path(out) / "bin" / spec["binary"]) for out in outputs
                       if (Path(out) / "bin" / spec["binary"]).is_file()), None)
        if binary is None:
            raise ValueError(f"{spec['attr']} has no bin/{spec['binary']} in {outputs}")
        size = _run(["du", "-sk", *outputs]).stdout.split()
        record["solvers"][name] = {"attr": spec["attr"], "outputs": outputs, "binary": binary,
                                   "version": _version(binary, spec["version"]), "gc_root": str(roots / name),
                                   "kilobytes": sum(int(v) for v in size[::2] if v.isdigit()), "fetched": lean.now()}
    HAMMER.mkdir(parents=True, exist_ok=True)
    write(HAMMER / "solvers.json", record)
    return record


# Building Lean-auto, Duper and N1Hammer without Lake (Mathlib and Batteries come compiled from
# the environment's LEAN_PATH and are never rebuilt).
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$")


def _imports(path: Path) -> list[str]:
    text = re.sub(r"/-.*?-/", "", path.read_text(encoding="utf-8"), flags=re.S)
    modules = []
    for line in text.splitlines():
        line = line.split("--")[0].strip()
        if not line or line in ("module", "prelude"):
            continue
        match = IMPORT.match(line)
        if not match:
            break
        modules += match.group(1).split()
    return modules


META_NOTE = ("Each plain import in a `module` file is also imported with `meta` (the pattern Duper's own "
             "Tactic.lean uses). Lean-auto and Duper are built by Lake with precompileModules, so the "
             "initializers of plainly imported modules (options, deriving handlers, attributes) run from native "
             "code; compiled here without native code, they run only for meta imports.")
SMT_CORE_NOTE = ("Lean-auto's pinned SMT caller passes the solver's unsatisfiable-core premises to "
                 "Duper instead of discarding them. Duper rebuilds a Lean proof; this is premise "
                 "selection, not reconstruction of an SMT proof object. auto.smt.trust remains false "
                 "for checked use.")
SMT_CORE_ORIGINAL = """    -- **SMT**
    if auto.smt.get (← getOptions) then
      let (proof, _) ← querySMT exportFacts exportInds
      if let .some proof := proof then
        return proof
    -- **Native Prover**"""
SMT_CORE_REPLACEMENT = """    -- **SMT**
    if auto.smt.get (← getOptions) then
      let (proof, unsatCore) ← querySMT exportFacts exportInds
      if let .some proof := proof then
        return proof
      if let .some unsatCore := unsatCore then
        exportFacts := unsatCore
    -- **Native Prover**"""
HEADER_IMPORT = re.compile(r"^(public\s+)?import\s+(?!all\s)(.+)$")


def _smt_core_source(text: str) -> str:
    """Apply only the exact pinned Lean-auto caller overlay, leaving upstream sources intact."""
    if text.count(SMT_CORE_ORIGINAL) != 1:
        raise ValueError("The pinned Lean-auto SMT caller does not match the premise-selection overlay")
    return text.replace(SMT_CORE_ORIGINAL, SMT_CORE_REPLACEMENT, 1)


def _meta_imports(text: str) -> str:
    """Add a `meta` twin of every plain import in a module file's header."""
    lines = text.split("\n")
    existing = {line.strip() for line in lines}
    result, depth, is_module = [], 0, False
    for index, line in enumerate(lines):
        result.append(line)
        stripped = line.strip()
        if depth or stripped.startswith("/-"):
            depth += line.count("/-") - line.count("-/")
            continue
        if not stripped or stripped.startswith("--"):
            continue
        if stripped == "module":
            is_module = True
            continue
        if stripped == "prelude":
            continue
        match = HEADER_IMPORT.match(stripped)
        if match:
            twin = f"{match.group(1) or ''}meta import {match.group(2)}"
            if is_module and twin not in existing:
                result.append(twin)
            continue
        if not IMPORT.match(stripped):
            return "\n".join(result + lines[index + 1:])
    return "\n".join(result)


def _source(module: str, roots: dict[str, Path]) -> Path | None:
    relative = Path(*module.split(".")).with_suffix(".lean")
    for root in roots.values():
        if (root / relative).is_file():
            return root / relative
    return None


def _module_artifacts(lib: Path, module: str, *, allow_symlinks: bool = False) -> dict[str, str] | None:
    """The compiled module and every sidecar must match a reusable build record."""
    parts = module.split(".")
    if any(not part or "/" in part or "\\" in part for part in parts):
        return None
    target = lib.joinpath(*parts)
    if not target.with_suffix(".olean").is_file():
        return None
    artifacts = {}
    for path in sorted(target.parent.iterdir()):
        if path.name.startswith(target.name + "."):
            if (path.is_symlink() and not allow_symlinks) or not path.is_file():
                return None
            artifacts[path.relative_to(lib).as_posix()] = file_digest(path)
    return artifacts


def _build_spec() -> str:
    return digest({"sources": SOURCES, "meta_imports": META_NOTE,
                   "smt_original": SMT_CORE_ORIGINAL, "smt_replacement": SMT_CORE_REPLACEMENT})


def _build_inputs(env: lean.Environment, external: set[str]) -> dict:
    search = [Path(p) for p in env.lean_path.split(os.pathsep) if p] + [Path(env.prefix) / "lib" / "lean"]
    imports = {}
    for module in sorted(external):
        root = next((root for root in search
                     if (root / Path(*module.split("."))).with_suffix(".olean").is_file()), None)
        artifacts = _module_artifacts(root, module, allow_symlinks=True) if root is not None else None
        if artifacts is None:
            raise ValueError(f"Compiled dependency is missing or incomplete: {module}")
        imports[module] = {"root": str(root.absolute()), "artifacts": artifacts}
    return {"environment_sha256": digest(env.describe()), "imports": imports}


def build(env: lean.Environment, *, memory_mb: int = 4096, jobs: int = 2, progress=lambda message: None) -> dict:
    """Clone the pinned sources (once), compile the import closure of N1Hammer.lean in
    dependency order, `jobs` Lean processes at a time, and record what was built."""
    started = time.monotonic()
    source_root = HAMMER / "src"
    source_root.mkdir(parents=True, exist_ok=True)
    roots = {}
    for name, spec in SOURCES.items():
        checkout = source_root / name
        if not checkout.is_dir():
            progress(f"git clone {spec['url']} at {spec['tag']}")
            result = _run(["git", "-c", "advice.detachedHead=false", "clone", "-q", "--depth", "1", "--branch",
                           spec["tag"], spec["url"], str(checkout)], timeout=600)
            if result.returncode:
                raise ValueError(f"git clone {spec['url']} failed: {result.stderr[-1000:]}")
        head = _run(["git", "-C", str(checkout), "rev-parse", "HEAD"]).stdout.strip()
        if head != spec["commit"]:
            raise ValueError(f"{checkout} is at {head}, expected {spec['commit']} ({spec['tag']})")
        status = _run(["git", "-C", str(checkout), "status", "--porcelain", "--untracked-files=all"])
        if status.returncode != 0 or status.stdout.strip():
            raise ValueError(f"Pinned source checkout has local changes or cannot be inspected: {checkout}; "
                             "preserve those changes before rebuilding")
        roots[name] = checkout
    tool = TOOLS / "N1Hammer.lean"
    roots["n1"] = TOOLS
    lib = HAMMER / "lib"
    lib.mkdir(parents=True, exist_ok=True)
    # The closure: modules found in these sources; everything else must be on LEAN_PATH.
    graph: dict[str, list[str]] = {}
    pending = ["N1Hammer"]
    external = set()
    while pending:
        module = pending.pop()
        if module in graph:
            continue
        path = _source(module, roots)
        if path is None:
            external.add(module)
            continue
        graph[module] = _imports(path)
        pending += graph[module]
    graph = {module: [d for d in deps if d in graph or _source(d, roots)] for module, deps in graph.items()}
    # Stage the closure with meta twins of plain imports (see META_NOTE), keeping each package's layout.
    staged_root = HAMMER / "staged"
    staged: dict[str, Path] = {}
    for module in graph:
        path = _source(module, roots)
        package = next(name for name, root in roots.items() if path.is_relative_to(root))
        target = staged_root / package / path.relative_to(roots[package])
        target.parent.mkdir(parents=True, exist_ok=True)
        text = path.read_text(encoding="utf-8")
        if module == "Auto.Tactic":
            text = _smt_core_source(text)
        text = _meta_imports(text)
        if not target.is_file() or target.read_text(encoding="utf-8") != text:
            target.write_text(text, encoding="utf-8")
        staged[module] = target
    staged_roots = {name: staged_root / name for name in roots}
    search = [Path(p) for p in env.lean_path.split(os.pathsep) if p] + [Path(env.prefix) / "lib" / "lean"]
    missing = sorted(m for m in external
                     if not any((root / Path(*m.split("."))).with_suffix(".olean").is_file() for root in search))
    if missing:
        raise ValueError(f"Not on LEAN_PATH (needed by Lean-auto/Duper): {missing[:10]}")
    inputs = _build_inputs(env, external)
    inputs_sha = digest(inputs)
    process_env = goals.process_environment(env) | {"LEAN_PATH": os.pathsep.join([str(lib), env.lean_path])}
    # A module is current when its key (its staged source and its imports' keys) is unchanged.
    keys: dict[str, str] = {}

    def key(module: str) -> str:
        if module not in keys:
            keys[module] = digest({"source": file_digest(staged[module]), "lean": env.version,
                                   "build_spec": _build_spec(), "build_inputs": inputs_sha,
                                   "imports": [key(d) for d in sorted(graph[module])]})
        return keys[module]
    for module in graph:
        key(module)
    state_path = HAMMER / "build-state.json"
    state = read(state_path) if state_path.is_file() else {}
    done: dict[str, str] = {}
    for module in staged:
        cached = state.get(module)
        artifacts = _module_artifacts(lib, module)
        if (isinstance(cached, dict) and cached.get("source_key") == keys[module]
                and artifacts is not None and cached.get("artifacts") == artifacts):
            done[module] = keys[module]
    running: dict[str, tuple[subprocess.Popen, Path, float]] = {}
    failed = {}
    logs = HAMMER / "logs"
    logs.mkdir(exist_ok=True)
    compiled = 0
    while len(done) + len(failed) < len(graph):
        ready = [m for m in graph if m not in done and m not in running and m not in failed
                 and all(d in done for d in graph[m])]
        blocked = [m for m in graph if m not in done and m not in running and m not in failed
                   and any(d in failed for d in graph[m])]
        for module in blocked:
            failed[module] = "a dependency failed"
        while ready and len(running) < jobs:
            module = ready.pop(0)
            path = staged[module]
            root = next(r for r in staged_roots.values() if path.is_relative_to(r))
            target = lib / Path(*module.split("."))
            target.parent.mkdir(parents=True, exist_ok=True)
            log = (logs / f"{module}.log").open("w", encoding="utf-8")
            command = [env.lean, "-M", str(memory_mb), "-j", "1", f"--root={root}",
                       "-o", str(target.with_suffix(".olean")), "-i", str(target.with_suffix(".ilean")), str(path)]
            running[module] = (subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT, env=process_env,
                                                cwd=root), path, time.monotonic())
            log.close()
        if not running:
            if len(done) + len(failed) < len(graph):
                raise ValueError("The import graph has a cycle")
            break
        time.sleep(0.2)
        for module, (process, path, begun) in list(running.items()):
            if process.poll() is None:
                continue
            del running[module]
            artifacts = _module_artifacts(lib, module) if process.returncode == 0 else None
            if process.returncode == 0 and artifacts is not None:
                done[module] = keys[module]
                compiled += 1
                state[module] = {"source_key": done[module], "artifacts": artifacts}
                write(state_path, state)
                progress(f"compiled {module} ({len(done)}/{len(graph)}, {time.monotonic() - begun:.0f} s)")
            else:
                failed[module] = (lean.tail(logs / f"{module}.log", 15) if process.returncode != 0
                                  else "Lean exited zero without a complete compiled module")
                progress(f"FAILED {module}")
    record = {"format": "n1.hammer-build.v2", "built": lean.now(), "lean_version": env.version,
              "build_spec_sha256": _build_spec(), "build_inputs": inputs,
              "sources": {name: {**SOURCES[name], "path": str(roots[name])} for name in SOURCES},
              "tool_sha256": file_digest(tool), "lib": str(lib), "modules": len(graph), "compiled_now": compiled,
              "transform": META_NOTE,
              "smt_core_premise_selection": True, "smt_core_transform": {
                  "note": SMT_CORE_NOTE, "source_commit": SOURCES["auto"]["commit"],
                  "source_sha256": file_digest(_source("Auto.Tactic", roots)),
                  "staged_sha256": file_digest(staged["Auto.Tactic"])},
              "transformed_files": sum(staged[m].read_text(encoding="utf-8") != _source(m, roots).read_text(encoding="utf-8")
                                       for m in graph),
              "failed": failed, "complete": not failed, "elapsed_seconds": round(time.monotonic() - started, 2),
              "lean_path_libraries": sorted(external),
              "module_artifacts": {module: state[module]["artifacts"] for module in done}}
    write(HAMMER / "build.json", record)
    return record


def built(env: lean.Environment | None = None) -> dict | None:
    path = HAMMER / "build.json"
    if not path.is_file():
        return None
    record = read(path)
    if (record.get("format") != "n1.hammer-build.v2" or record.get("complete") is not True
            or record.get("build_spec_sha256") != _build_spec()
            or (env is not None and record.get("lean_version") != env.version)
            or record.get("tool_sha256") != file_digest(TOOLS / "N1Hammer.lean")):
        return None
    inputs = record.get("build_inputs")
    if (not isinstance(inputs, dict) or not isinstance(inputs.get("imports"), dict)
            or not isinstance(inputs.get("environment_sha256"), str)
            or (env is not None and inputs["environment_sha256"] != digest(env.describe()))):
        return None
    for module, item in inputs["imports"].items():
        if (not isinstance(module, str) or not isinstance(item, dict) or not isinstance(item.get("root"), str)
                or not isinstance(item.get("artifacts"), dict)):
            return None
        try:
            if _module_artifacts(Path(item["root"]), module, allow_symlinks=True) != item["artifacts"]:
                return None
        except OSError:
            return None
    modules = record.get("module_artifacts")
    if (not isinstance(modules, dict) or "N1Hammer" not in modules or len(modules) != record.get("modules")
            or any(not isinstance(module, str) or not isinstance(artifacts, dict)
                   or _module_artifacts(HAMMER / "lib", module) != artifacts
                   for module, artifacts in modules.items())):
        return None
    return record


def _leanhammer_helper():
    spec = importlib.util.spec_from_file_location("n1_leanhammer_build", TOOLS / "build_leanhammer.py")
    if spec is None or spec.loader is None:
        raise ValueError("The pinned LeanHammer build helper is missing")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def native_build(env: lean.Environment) -> dict | None:
    """A checked native build bound to this exact selected source environment."""
    settings = env.record.get("leanhammer")
    if not isinstance(settings, dict) or not isinstance(settings.get("result_path"), str):
        return None
    result = _leanhammer_helper().verified_build(Path(settings["result_path"]).parent)
    if result is None:
        return None
    try:
        record = read(Path(result["environment"]))
        if (record != env.record or str(Path(record["lean"]).resolve()) != env.lean
                or record["LEAN_PATH"] != env.lean_path or result["lean_version"] != env.version):
            return None
    except (KeyError, TypeError, ValueError, OSError):
        return None
    return result


def hammer_environment(env: lean.Environment) -> lean.Environment:
    """The environment with N1Hammer's library on LEAN_PATH (when built)."""
    if built(env) is None:
        return env
    return dataclasses.replace(env, lean_path=os.pathsep.join(filter(None, [str(HAMMER / "lib"), env.lean_path])))


# The survey.
def _find_module(module: str, search: list[Path]) -> str | None:
    relative = Path(*module.split(".")).with_suffix(".olean")
    for root in search:
        if (root / relative).is_file():
            return str(root / relative)
    return None


def survey(env: lean.Environment) -> dict:
    native = native_build(env)
    search = [Path(p) for p in hammer_environment(env).lean_path.split(os.pathsep) if p]
    core_lib = Path(env.prefix) / "lib" / "lean"
    cadical = Path(env.prefix) / "bin" / "cadical"
    core = [{"module": module, "tactics": tactics, "available": _find_module(module, [core_lib]) is not None}
            for module, tactics in CORE.items()]
    libraries = []
    for module, tactics in LIBRARIES.items():
        path = _find_module(module, search)
        libraries.append({"module": module, "tactics": tactics,
                          "available": path is not None and (module not in {"Hammer", "Smt"} or native is not None),
                          "olean": path})
    paths = solver_paths()
    record = solvers_record()
    external = []
    for name, spec in SOLVERS.items():
        binary = paths.get(name)
        external.append({"name": name, "available": binary is not None, "binary": binary,
                         "version": _version(binary, spec["version"]) if binary else None,
                         "route": spec["route"], "nix_attr": spec["attr"], **({"note": spec["optional"]}
                                                                               if "optional" in spec else {})})
    nix = shutil.which("nix")
    build_record = native["base_hammer"] if native else built(env)
    unavailable = {"Sledgehammer, CoqHammer": "other provers' hammers; they come with those environments"}
    if native is None:
        unavailable.update({"LeanHammer": "requires a checked offline build; use n hammer build-leanhammer",
                            "lean-smt": "requires the checked LeanHammer/cvc5 build and its environment"})
    return {
        "lean": {"version": env.version, "cadical": str(cadical) if cadical.is_file() else None,
                 "cadical_version": _version(str(cadical), ["--version"]) if cadical.is_file() else None},
        "core_tactics": core, "libraries": libraries, "external_provers": external,
        "n1_hammer": {"built": build_record is not None,
                      "lib": build_record.get("lib", str(HAMMER / "lib")) if build_record else str(HAMMER / "lib"),
                      "sources": SOURCES, "record": build_record},
        "leanhammer": {"available": native is not None,
                       **({"environment": native["environment"], "package": native["package"],
                           "receipt_sha256": native["receipt_sha256"], "offline": True,
                           "backends": {"Aesop": True, "grind": True, "cvc5": True,
                                        "Duper via Zipperposition": "zipperposition" in paths}} if native else {})},
        "nix": {"available": nix is not None, "version": _version(nix, ["--version"]) if nix else None,
                "nixpkgs": nixpkgs(), "fetched": record.get("solvers", {})},
        "not_available": unavailable,
    }


# The portfolio.
def candidates(env: lean.Environment, *, external: bool = True, trusted: bool = False,
               only: list[str] | None = None, timeout: int = 10) -> list[dict]:
    """The tactics to try. Built-in ones need nothing; the rest need N1Hammer (and a solver)."""
    found = [{"name": name, "tactic": tactic, "needs_n1hammer": False, "kernel_checked": True,
              "prover": "Lean"} for name, tactic in BUILTIN]
    paths = solver_paths()
    native = native_build(env) if external else None
    build_record = native["base_hammer"] if native else built(env) if external else None
    if build_record is not None:
        found.append({"name": "duper", "tactic": "duper [*]", "needs_n1hammer": True, "kernel_checked": True,
                      "prover": "Duper (superposition in Lean)"})
        tptp = {"eprover-ho": ("eprover-ho", "auto.tptp.eproverHo.path"),
                "vampire": ("vampire", "auto.tptp.vampire.path"),
                "zipperposition": ("zipperposition", "auto.tptp.zipperposition.customPath")}
        for name, (solver, option) in tptp.items():
            if name not in paths:
                continue
            extra = 'set_option auto.tptp.zipperposition.useDefault false in ' if name == "zipperposition" else ""
            binary = paths[name] if name == "zipperposition" else adapter(name, paths[name])
            found.append({
                "name": f"auto+{name}", "needs_n1hammer": True, "kernel_checked": True, "solver": name,
                "prover": f"{name} via Lean-auto (premise selection), proof rebuilt by Duper"
                          + ("" if name == "zipperposition" else "; output read by tools/hammer/tptp_adapter.py"),
                "tactic": (f'set_option trace.auto.native.printProof true in '
                           f'set_option auto.smt false in set_option auto.tptp true in '
                           f'set_option auto.tptp.premiseSelection true in '
                           f'set_option auto.tptp.solver.name "{solver}" in {extra}'
                           f'set_option {option} {json.dumps(binary)} in '
                           f'set_option auto.tptp.timeout {timeout} in set_option auto.native true in auto [*]')})
        safe_z3 = "z3" in paths and build_record.get("smt_core_premise_selection") is True
        if safe_z3 or trusted:
            # Lean-auto runs SMT solvers by name, so their directories go first on PATH.
            directories = list(dict.fromkeys(str(Path(paths[name]).parent) for name in ("z3", "cvc5") if name in paths))
            current = os.environ.get("PATH", "").split(os.pathsep)
            os.environ["PATH"] = os.pathsep.join(directories + [d for d in current if d not in directories])
        if safe_z3:
            found.append({
                "name": "auto+z3", "needs_n1hammer": True, "kernel_checked": True, "solver": "z3",
                "prover": "z3 via Lean-auto (unsat-core premise selection), proof rebuilt by Duper",
                "tactic": (f'set_option trace.auto.smt.printCommands true in '
                           f'set_option trace.auto.smt.result true in set_option trace.auto.native.printProof true in '
                           f'set_option auto.tptp false in set_option auto.smt true in '
                           f'set_option auto.smt.trust false in set_option auto.smt.solver.name "z3" in '
                           f'set_option auto.smt.timeout {timeout} in set_option auto.native true in auto [*]')})
        if trusted:
            for name in ("z3", "cvc5"):
                if name in paths:
                    found.append({
                        "name": f"auto+{name} (trusted)", "needs_n1hammer": True, "kernel_checked": False,
                        "prover": f"{name} via Lean-auto SMT; the goal is closed by the axiom autoSMTSorry",
                        "tactic": (f'set_option auto.smt true in set_option auto.smt.trust true in '
                                   f'set_option auto.smt.solver.name "{name}" in set_option auto.smt.timeout {timeout} in '
                                   f'set_option auto.native false in auto [*]')})
    if native:
        zipperposition = paths.get("zipperposition")
        zipper_options = (f'set_option auto.tptp.zipperposition.useDefault false in '
                          f'set_option auto.tptp.zipperposition.customPath {json.dumps(zipperposition)} in '
                          if zipperposition else "")
        found.extend([
            {"name": "leanhammer", "imports": ["Hammer"], "needs_n1hammer": False, "kernel_checked": True,
             "solver": "LeanHammer", "reconstructor": "LeanHammer", "prover": "offline LeanHammer",
             "backend_warnings": [] if zipperposition else [
                 "LeanHammer's Duper route needs Zipperposition; run n hammer fetch --zipperposition"],
             "tactic": "set_option trace.hammer.premises true in set_option trace.hammer.profiling true in "
                       + zipper_options + "hammer {parallelism := false}"},
            {"name": "leanhammer+cvc5", "imports": ["Hammer"], "needs_n1hammer": False, "kernel_checked": True,
             "empty_suggestions": True,
             "solver": "cvc5", "reconstructor": "lean-smt", "prover": "cvc5 proof reconstruction by lean-smt",
             "tactic": "set_option trace.smt true in set_option trace.hammer.profiling true in "
                       "hammer {parallelism := false, disableAesop := true, disableDuper := true, "
                       "disableGrind := true, preprocessing := no_preprocessing, smtPremises := 0}"},
        ])
    if only:
        wanted = set(only)
        found = [c for c in found if c["name"] in wanted] + \
            [{"name": t, "tactic": t, "needs_n1hammer": False, "kernel_checked": True, "prover": "given"}
             for t in only if t not in {c["name"] for c in found}]
    return found


def _overlaps(diagnostic: dict, line: int, start: int, end: int) -> bool:
    first, last = (diagnostic["line"], diagnostic["column"]), (diagnostic["end_line"], diagnostic["end_column"])
    return first <= (line, end) and last >= (line, start)


def _with_import(text: str, module: str = "N1Hammer", *, meta: bool = False, after: str = "") -> str:
    """Add a verification/tactic import after the file's imports."""
    lines = text.split("\n")
    last, last_column, depth = -1, 0, 0
    module_system = False
    for index, line in enumerate(lines):
        # Keep the module/prelude header ahead of imports, including nested license comments.
        visible, positions, cursor = [], [], 0
        while cursor < len(line):
            if line.startswith("/-", cursor):
                depth += 1
                cursor += 2
            elif depth and line.startswith("-/", cursor):
                depth -= 1
                cursor += 2
            elif not depth and line.startswith("--", cursor):
                break
            else:
                if not depth:
                    visible.append(line[cursor])
                    positions.append(cursor)
                cursor += 1
        stripped = "".join(visible).strip()
        if IMPORT.match(stripped) or stripped in ("module", "prelude"):
            module_system = module_system or stripped == "module"
            last = index
            last_column = max(position + 1 for character, position in zip(visible, positions)
                              if not character.isspace())
        elif stripped:
            break
    command = f"{'meta ' if meta and module_system else ''}import {module}"
    if after:
        command += "\n" + after
    if last >= 0:
        lines[last] = lines[last][:last_column] + "\n" + command + lines[last][last_column:]
    else:
        lines.insert(0, command)
    return "\n".join(lines)


def _candidate_imports(candidate: dict) -> tuple[str, ...]:
    return tuple(candidate.get("imports", ["N1Hammer"] if candidate["needs_n1hammer"] else []))


def _candidate_source(text: str, imports: tuple[str, ...], *, empty_suggestions: bool = False) -> str:
    for module in imports:
        text = _with_import(text, module, meta=True,
                            after=("set_library_suggestions Lean.LibrarySuggestions.empty" if empty_suggestions else
                                   "set_library_suggestions open Lean.LibrarySuggestions in "
                                   "sineQuaNonSelector.intersperse currentFile") if module == "Hammer" else "")
    return text


def _route_observed(candidate: dict, evidence: list[dict]) -> bool:
    return any(row.get("solver") == candidate.get("solver")
               and row.get("proof_rebuilt_by") == candidate.get("reconstructor", "Duper") for row in evidence)


def _replacement(tactic: str, mode: str) -> str:
    return f"(by {tactic})" if mode == "term" else f"focus ({tactic}; done)"


def _declaration(symbols: list, position: dict, prefix: str = "") -> str | None:
    for symbol in symbols:
        start, end = symbol["range"]["start"], symbol["range"]["end"]
        inside = (start["line"], start["character"]) <= (position["line"], position["character"]) <= \
            (end["line"], end["character"])
        if not inside:
            continue
        name = f"{prefix}{symbol['name']}"
        if symbol.get("children"):
            inner = _declaration(symbol["children"], position, name + ".")
            if inner:
                return inner
        return None if symbol["kind"] == 3 or symbol["name"] == "example" else name
    return None


AXIOMS = re.compile(r"^'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$")
AXIOM_MARKER = "N1HAMMER_AXIOMS "


def _axiom_source(text: str, declaration: str | None) -> str:
    """Use the adapter's uncached closure traversal in the candidate's fresh environment."""
    if declaration is None:
        return text + "\n"
    wanted = json.dumps(declaration, ensure_ascii=False)
    return _with_import(text, "KernelArchive", meta=True) + f'''

#print axioms {declaration}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← Lean.getEnv).setExporting false
  let roots := env.constants.toList.toArray.filter fun item => item.1.toString == {wanted}
  if roots.size != 1 then
    Lean.throwError "Expected exactly one finished declaration"
  let root := roots[0]!.1
  let axioms ← match N1LeanArchive.axiomsForDeclaration env root with
    | .ok names => pure names
    | .error message => Lean.throwError message
  Lean.logInfo ({json.dumps(AXIOM_MARKER)} ++ (Lean.Json.mkObj [
    ("declaration", Lean.toJson root.toString),
    ("complete", Lean.toJson true),
    ("axioms", Lean.toJson (axioms.map Lean.Name.toString))]).compress)
'''


def verify(env: lean.Environment, text: str, declaration: str | None, line: int, start: int, end: int,
           baseline_errors: int, **options) -> dict:
    """Re-elaborate the whole finished file; existing errors never excuse a failed check.

    Cached `#print axioms` is reported separately. The adapter's dependency traversal avoids
    that cache, but imported declarations are only replayed from scratch with `prove --n1`.
    """
    adapter = lean.ensure_adapter(env, memory_mb=options.get("memory_mb", 4096))
    check_env = dataclasses.replace(env, lean_path=os.pathsep.join(filter(None, [str(adapter.lib), env.lean_path])))
    with tempfile.TemporaryDirectory(prefix="n1-hammer-evidence-") as temporary:
        call_log = Path(temporary) / "calls.jsonl"
        result = goals.run_lean_source(check_env, _axiom_source(text, declaration),
                                       process_env={"N1_HAMMER_LOG": str(call_log)}, **options)
        external_calls = calls_since(0, call_log)
    raw_messages = result.get("messages")
    report_complete = (isinstance(raw_messages, list)
                       and all(isinstance(m, dict) and isinstance(m.get("data"), str)
                               and isinstance(m.get("severity"), str)
                               and m["severity"] in {"information", "warning", "error"}
                               and all(m.get(key) is None or isinstance(m[key], dict) for key in ("pos", "endPos"))
                               for m in raw_messages)
                       and all(key in result for key in ("exit_code", "killed", "elapsed_seconds",
                                                         "other_output", "stderr")))
    messages = [goals.message_summary({**m, **{key: m.get(key) if isinstance(m.get(key), dict) else None
                                             for key in ("pos", "endPos")}})
                for m in (raw_messages if isinstance(raw_messages, list) else []) if isinstance(m, dict)]
    errors = [m for m in messages if m["severity"] == "error"]
    in_span = [m for m in errors if all(isinstance(m[key], int) for key in
                                      ("line", "column", "end_line", "end_column"))
               and _overlaps(m, line, start, end)]
    reports, closures = [], []
    for message in messages:
        match = AXIOMS.fullmatch(message["message"]) if isinstance(message["message"], str) else None
        if match and declaration and match.group(1).replace("«", "").replace("»", "") == declaration:
            reports.append([a.strip() for a in (match.group(2) or "").split(",") if a.strip()])
        if isinstance(message["message"], str) and message["message"].startswith(AXIOM_MARKER):
            try:
                closures.append(json.loads(message["message"][len(AXIOM_MARKER):]))
            except ValueError:
                closures.append(None)
    cached_axioms = reports[0] if len(reports) == 1 else None
    closure = closures[0] if len(closures) == 1 and isinstance(closures[0], dict) else {}
    axioms = closure.get("axioms")
    closure_complete = (closure.get("complete") is True and closure.get("declaration") == declaration
                        and _axiom_list(axioms))
    failures = []
    if not report_complete:
        failures.append("incomplete or malformed Lean process report")
    if type(result.get("exit_code")) is not int or result["exit_code"] != 0:
        failures.append(f"Lean exited {result.get('exit_code')}")
    if result.get("killed") is not None:
        failures.append(f"Lean was stopped: {result['killed']}")
    if errors:
        failures.append(f"Lean reported {len(errors)} errors")
    if result.get("stderr") or result.get("other_output"):
        failures.append("Lean produced unparsed output or stderr")
    if cached_axioms is None or not closure_complete:
        failures.append("expected complete cached and uncached axiom reports for the finished declaration")
    if closure_complete and cached_axioms is not None and not set(cached_axioms) <= set(axioms):
        failures.append("Lean's cached axioms exceed the uncached dependency closure")
    elaborated = not failures
    if not standard_axioms(axioms):
        failures.append("the declaration has missing, malformed, or nonstandard axioms")
    accepted = not failures
    return {"accepted": accepted, "errors": len(errors), "errors_in_hole": [m["message"] for m in in_span][:3],
            "warnings": [m["message"] for m in messages if m["severity"] == "warning"],
            "elaborated": elaborated, "axioms": axioms if closure_complete else None,
            "lean_precomputed_axioms": cached_axioms, "declaration": declaration,
            "seconds": result.get("elapsed_seconds"),
            "exit_code": result.get("exit_code"), "killed": result.get("killed"), "failures": failures,
            "external_calls": external_calls,
            "solver_evidence_scope": "source_process",
            "premise_observations": [m["message"] for m in messages if isinstance(m["message"], str)
                                     and "[hammer.premises]" in m["message"]],
            "solver_evidence": solver_evidence("\n".join(m["message"] for m in messages
                                                         if isinstance(m["message"], str)), external_calls),
            "axiom_scope": "uncached_declaration_closure", "closure_complete": closure_complete,
            "axiom_note": "Uncached dependencies in the fresh source environment; --n1 also replays imported declarations"}


def run_portfolio(path: Path, text: str, env: lean.Environment, line: int, column: int | None, *,
                  tactics: list[dict], each_timeout: float = 120, memory_mb: int = 8192, threads: int = 2,
                  max_rss_mb: int | None = None, stop_after: int | None = None, single_goal_source: bool = False,
                  progress=lambda message: None) -> dict:
    """Try each tactic in place of the `sorry` at (line, column), then re-check the successes."""
    started = time.monotonic()
    holes = goals.sorries(text)
    chosen = [h for h in holes if h[0] == line and (column is None or h[1] == column)]
    if not chosen:
        chosen = [h for h in holes if (h[0], h[1]) >= (line, column or 0)][:1]
    if not chosen:
        raise ValueError(f"No `sorry` at or after {line}:{column if column is not None else 0} "
                         f"(the file has {len(holes)}: {[f'{h[0]}:{h[1]}' for h in holes[:10]]})")
    hole_line, hole_column, offset = chosen[0]
    base_env = hammer_environment(env) if any(c["needs_n1hammer"] for c in tactics) else env
    attempts = []
    phases = {}
    for candidate in tactics:
        phases.setdefault((_candidate_imports(candidate), bool(candidate.get("empty_suggestions"))), []).append(candidate)
    goal_info = mode = declaration = None
    successes = 0
    for (imports, empty_suggestions), group in phases.items():
        if not group or (stop_after is not None and successes >= stop_after):
            continue
        working = _candidate_source(text, imports, empty_suggestions=empty_suggestions)
        shift = working.count("\n") - text.count("\n")
        lines = working.split("\n")
        work_line = hole_line + shift
        phase_env = base_env if "N1Hammer" in imports else env
        progress(f"elaborating {path.name}{' with import ' + ', '.join(imports) if imports else ''}")
        with goals.LeanServer(phase_env, memory_mb=memory_mb, threads=threads,
                              max_rss_mb=max_rss_mb) as server:
            uri = server.open(path, working)
            diagnostics = goals.diagnostics_summary(lines, server.wait(uri, timeout=max(each_timeout, 600)))
            errors_before = sum(d["severity"] == "error" for d in diagnostics)
            if imports and any(any(module in (d["message"] or "") for module in imports)
                               for d in diagnostics if d["severity"] == "error"):
                for candidate in group:
                        attempts.append({**candidate, "status": "unavailable", "kernel_checked": False,
                                         "message": f"import {', '.join(imports)} failed"})
                continue
            if goal_info is None:
                at = goals.goals_at(server, uri, lines, work_line, hole_column)
                mode = at["mode"] or "tactic"
                goal_info = at
                position = goals.lsp_position(lines, work_line, hole_column)
                declaration = _declaration(server.symbols(uri), position)
            for candidate in group:
                if stop_after is not None and successes >= stop_after:
                    break
                replacement = _replacement(candidate["tactic"], mode)
                line_text = lines[work_line - 1]
                new_line = line_text[:hole_column] + replacement + line_text[hole_column + 5:]
                attempt_text = "\n".join(lines[:work_line - 1] + [new_line] + lines[work_line:])
                end_column = hole_column + len(replacement)
                begun, moment = time.monotonic(), time.time()
                server.change(uri, attempt_text)
                try:
                    found = goals.diagnostics_summary(attempt_text.split("\n"), server.wait(uri, timeout=each_timeout))
                except goals.ServerError as error:
                    attempts.append({**candidate, "status": "timeout", "kernel_checked": False,
                                     "seconds": round(time.monotonic() - begun, 2),
                                     "message": str(error)})
                    progress(f"{candidate['name']}: timeout")
                    continue
                seconds = round(time.monotonic() - begun, 2)
                errors = [d for d in found if d["severity"] == "error"]
                in_hole = [d for d in errors if _overlaps(d, work_line, hole_column, end_column)]
                infos = [d["message"] for d in found if d["severity"] == "information"
                         and _overlaps(d, work_line, hole_column, end_column)]
                if not in_hole and len(errors) <= errors_before:
                    status, message = "proved", None
                else:
                    first = (in_hole or errors)[0]["message"] if (in_hole or errors) else ""
                    unknown = re.search(r"unknown (tactic|identifier|constant)|unexpected (identifier|token)|"
                                        r"expected '|unknown option|please include `import", first)
                    status, message = ("unavailable" if unknown else "failed"), first[:400]
                entry = {**candidate, "status": status, "seconds": seconds, "kernel_checked": False}
                external_calls = calls_since(moment)
                if external_calls:
                    entry["external_calls"] = external_calls
                if message:
                    entry["message"] = message
                if infos:
                    entry["suggestions"] = [m[:400] for m in infos[:3]]
                if status == "proved":
                    check = verify(phase_env, attempt_text, declaration, work_line, hole_column, end_column,
                                   errors_before, memory_mb=memory_mb, threads=threads,
                                   timeout=max(each_timeout, 600), max_rss_mb=max_rss_mb)
                    entry["fresh_check"] = check
                    axioms = check.get("axioms")
                    nonstandard = sorted(set(axioms) - STANDARD_AXIOMS) if _axiom_list(axioms) else []
                    if nonstandard:
                        entry["trusts"] = nonstandard
                    entry["kernel_checked"] = bool(candidate["kernel_checked"] and check.get("accepted") is True
                                                   and check.get("closure_complete") is True
                                                   and standard_axioms(axioms))
                    if candidate.get("solver"):
                        entry["solver_assisted"] = (entry["kernel_checked"] and _route_observed(
                            candidate, check.get("solver_evidence", []))) if single_goal_source else None
                        entry["proof_route"] = (
                            candidate["prover"] if entry["solver_assisted"] else
                            "source-level solver observations cannot be attributed to this declaration"
                            if not single_goal_source else
                            "proof checked; requested solver contribution was not confirmed"
                            if entry["kernel_checked"] else "proof was not accepted")
                    entry["replacement"] = replacement
                    if entry["kernel_checked"]:
                        successes += 1
                    elif check.get("elaborated") is True and nonstandard:
                        entry["status"] = "trusted result"
                    else:
                        entry["status"] = "rejected on re-check"
                attempts.append(entry)
                progress(f"{candidate['name']}: {entry['status']} ({seconds} s)")
    proved = [a for a in attempts if a["status"] == "proved"]
    return {"file": str(path), "hole": {"line": hole_line, "column": hole_column, "mode": mode,
                                        "declaration": declaration, "goal": goal_info},
            "environment": env.source, "lean_version": env.version,
            "proved": [{"name": a["name"], "replacement": a["replacement"], "axioms": a["fresh_check"]["axioms"],
                        "kernel_checked": a["kernel_checked"], "seconds": a["seconds"],
                        **({"solver_assisted": a["solver_assisted"], "proof_route": a["proof_route"]}
                           if "solver_assisted" in a else {})} for a in proved],
            "attempts": attempts, "elapsed_seconds": round(time.monotonic() - started, 2)}


GOAL_FILE = "N1HammerGoal"

N1_REQUIRED_CHECKS = {
    "audit_exit_code", "replay_exit_code", "audit_complete", "replay_complete", "declaration_count",
    "declaration_order", "modules", "roots", "statements_identical", "values_identical", "metadata_identical",
    "audit_failures", "fresh_kernel", "safety_flags", "theorem_set", "theorem_axioms_unchanged",
    "theorem_axioms_match_package", "root_axioms_official", "precomputed_axioms_within_closure",
    "axiom_declarations", "sorry_reported",
}


def n1_failures(report: dict) -> list[str]:
    """Validate the requested closure replay and its declared standard-axiom policy."""
    failures = []
    if report.get("complete") is not True:
        failures.append("the N1 closure replay is incomplete")
    checks = report.get("checks")
    if (not isinstance(checks, dict) or not N1_REQUIRED_CHECKS <= checks.keys()
            or any(value is not True for value in checks.values())):
        failures.append("the N1 closure replay has failed or missing checks")
    if report.get("failures") != []:
        failures.append("the N1 closure replay did not report an empty failure list")
    if report.get("theorem_axioms_unchanged") is not True:
        failures.append("the N1 closure replay did not confirm unchanged theorem axioms")
    if report.get("verification") != lean.VERIFICATION:
        failures.append("the N1 closure replay lacks source-audit-and-fresh-kernel verification")
    count, groups = report.get("declarations"), report.get("kernel_groups_checked")
    if type(count) is not int or type(groups) is not int or not 0 < groups <= count:
        failures.append("the N1 closure replay lacks valid declaration and kernel-group counts")
    package_sha = report.get("package_sha256")
    if not isinstance(package_sha, str) or re.fullmatch(r"[0-9a-f]{64}", package_sha) is None:
        failures.append("the N1 closure replay lacks a package digest")
    for field in ("axioms", "n1_goal_axioms"):
        if not standard_axioms(report.get(field)):
            failures.append(f"{field} is missing, malformed, or contains nonstandard axioms")
    if (_axiom_list(report.get("axioms")) and _axiom_list(report.get("n1_goal_axioms"))
            and not set(report["n1_goal_axioms"]) <= set(report["axioms"])):
        failures.append("the goal uses axioms absent from the closure's declared axioms")
    return failures


def goal_source(statement: str, imports: list[str], opens: list[str]) -> tuple[str, int, int]:
    """A standalone file `theorem n1_goal : STATEMENT := by sorry`; returns (text, line, column)."""
    text = statement.strip()
    signature = text if text[:1] in "({[⦃:" else f": {text}"
    header = "".join(f"import {m}\n" for m in imports)
    opened = f"open {' '.join(opens)}\n" if opens else ""
    source = f"{header}{opened}\ntheorem n1_goal {signature} := by\n  sorry\n"
    line = source.split("\n").index("  sorry") + 1
    return source, line, 2


def n1_replay(env: lean.Environment, source: str, *, memory_mb: int = 8192, threads: int = 2,
              registry_dir: Path | None = None, progress=lambda message: None) -> dict:
    """Compile the proved goal as a module, import it into an N1 package and run `n check` on it:
    the source-environment audit and a replay in a fresh trust-zero kernel."""
    (HAMMER / "tmp").mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="replay-", dir=HAMMER / "tmp"))
    retained = False
    try:
        (work / f"{GOAL_FILE}.lean").write_text(source, encoding="utf-8")
        call_log = work / "calls.jsonl"
        compile_env = goals.process_environment(env) | {"N1_HAMMER_LOG": str(call_log)}
        result = _run([env.lean, "-M", str(memory_mb), "-j", str(threads), f"--root={work}",
                       "-o", str(work / f"{GOAL_FILE}.olean"), str(work / f"{GOAL_FILE}.lean")],
                      env=compile_env, cwd=work, timeout=3600)
        if result.returncode != 0:
            raise ValueError(f"Compiling the proved goal failed: {(result.stdout + result.stderr)[-1500:]}")
        external_calls = calls_since(0, call_log)
        evidence = solver_evidence(result.stdout + result.stderr, external_calls)
        goal_env = dataclasses.replace(env, lean_path=os.pathsep.join(filter(None, [str(work), env.lean_path])))
        request = work / "request.json"
        write(request, {"modules": [GOAL_FILE], "roots": ["n1_goal"]})
        progress("Export.lean on the proved goal")
        lean.export(goal_env, request, work / "export.json", work / "export.log", memory_mb=memory_mb, threads=threads)
        package = work / "package"
        manifest = packages.import_archive(work / "export.json", package, "hammer-goal")
        progress(f"n check: {manifest['counts']['declarations']} declarations")
        receipt = lean.check(package, goal_env, memory_mb=memory_mb, threads=threads, progress=progress)
        replayed = read(package / "checks" / "replay.json").get("theorem_axioms")
        roots = [row[1] for row in replayed if isinstance(row, list) and len(row) == 2
                 and row[0] == "n1_goal"] if isinstance(replayed, list) else []
        root_axioms = roots[0] if len(roots) == 1 else None
        report = {"complete": receipt["complete"], "package_sha256": manifest["package_sha256"],
                "declarations": receipt["declarations"], "kernel_groups_checked": receipt["kernel_groups_checked"],
                "theorem_axioms_unchanged": receipt["theorem_axioms_unchanged"], "axioms": receipt["axioms"],
                "n1_goal_axioms": root_axioms, "failures": receipt["failures"], "checks": receipt["checks"],
                "external_calls": external_calls, "solver_evidence": evidence, "solver_evidence_scope": "source_process",
                "verification": lean.VERIFICATION}
        failures = n1_failures(report)
        report["complete"] = not failures
        report["acceptance_failures"] = failures
        if not failures:
            # Admission verifies both the receipt and the matching local Lean execution record.
            # Keep the checked package if admission fails, so a valid proof is never lost.
            retained = True
            registry_path = registry.root(registry_dir).absolute()
            try:
                installed = registry.install(package, registry_path)
            except (ValueError, OSError, lean.LeanError) as error:
                report.update({"complete": False, "registered": False, "package": str(package),
                               "retained": True, "registry": str(registry_path),
                               "installation_error": str(error)})
                report["acceptance_failures"].append(f"registry admission failed: {error}")
            else:
                report.update({"registered": True, "package": str(registry_path / installed["path"]),
                               "registry": str(registry_path), "registry_entry": installed})
                retained = False
        return report
    finally:
        if not retained:
            shutil.rmtree(work, ignore_errors=True)


# The command group.
app = typer.Typer(help="Automatic provers for Lean goals; every proof is checked by Lean's kernel.",
                  no_args_is_help=True)
EnvironmentOption = goals.EnvironmentOption
MemoryOption = goals.MemoryOption
ThreadsOption = goals.ThreadsOption
RssOption = goals.RssOption
TacticOption = Annotated[Optional[list[str]], typer.Option(
    "--tactic", "-t", help="Only these portfolio entries (by name, e.g. grind, auto+eprover-ho) or any "
                           "tactic text (repeatable).")]
EachTimeout = Annotated[float, typer.Option("--each-timeout", help="Seconds per attempt.")]
StopOption = Annotated[Optional[int], typer.Option("--stop-after", min=1, help="Stop after this many proofs.")]
TrustedOption = Annotated[bool, typer.Option(help="Also try z3/cvc5 through Lean-auto's SMT route, which closes "
                                                  "goals with an axiom (reported, kernel_checked false).")]
SolverTimeout = Annotated[int, typer.Option("--solver-timeout", min=1, help="Seconds for each external prover.")]


@app.command("provers")
def provers_command(environment: EnvironmentOption = None):
    """What is available: Lean's automation, tactic libraries on LEAN_PATH, external provers."""
    cli = _cli()
    cli.guarded(lambda: cli.emit(survey(lean.resolve_environment(environment))))


@app.command("fetch")
def fetch_command(zipperposition: Annotated[bool, typer.Option(help="Also Zipperposition (about 625 MB).")] = False):
    """Build E (higher-order), Vampire, z3 and cvc5 from the nixpkgs pinned in src/nix/flake.lock."""
    cli = _cli()
    names = ["eprover-ho", "vampire", "z3", "cvc5"] + (["zipperposition"] if zipperposition else [])
    cli.guarded(lambda: cli.emit(fetch(names, progress=cli.progress)))


@app.command("build")
def build_command(environment: EnvironmentOption = None,
                  memory_mb: Annotated[int, typer.Option("--memory-mb", min=512)] = 4096,
                  jobs: Annotated[int, typer.Option("--jobs", min=1, max=2, help="Lean processes at once.")] = 2):
    """Compile Lean-auto and Duper (Lean 4.34.1 tags) and N1Hammer against the environment."""
    cli = _cli()

    def run():
        record = build(lean.resolve_environment(environment), memory_mb=memory_mb, jobs=jobs, progress=cli.progress)
        cli.emit(record)
        if not record["complete"]:
            raise typer.Exit(1)
    cli.guarded(run)


@app.command("build-leanhammer")
def build_leanhammer_command(
        destination: Annotated[Path, typer.Option("--destination", help="New directory for the pinned native build.")],
        environment: EnvironmentOption = None,
        memory_mb: Annotated[int, typer.Option("--memory-mb", min=512)] = 8192,
        jobs: Annotated[int, typer.Option("--jobs", min=1, max=2, help="Lean processes at once.")] = 2):
    """Build offline LeanHammer/cvc5 on the AWS worker and check its proofs through N1."""
    cli = _cli()

    def run():
        if environment is None:
            raise ValueError("The native build requires --environment with a recorded Lean environment")
        if os.environ.get("N1_CLOUD_BUILD") != "1":
            raise ValueError("LeanHammer native builds and dependency fetches run on the AWS worker")
        fetch(["zipperposition"], progress=cli.progress)
        command = [sys.executable, str(TOOLS / "build_leanhammer.py"), "--environment", str(environment),
                   "--destination", str(destination), "--memory-mb", str(memory_mb), "--jobs", str(jobs)]
        result = subprocess.run(command, stdout=sys.stderr, stderr=sys.stderr)
        if result.returncode != 0:
            raise typer.Exit(result.returncode if result.returncode > 0 else 1)
        record = _leanhammer_helper().verified_build(destination)
        if record is None:
            raise ValueError("The native build did not produce a current, locally verified proof receipt")
        cli.emit({"complete": True, "environment": record["environment"], "package": record["package"],
                  "receipt_sha256": record["receipt_sha256"], "offline": True,
                  "provers": ["leanhammer", "leanhammer+cvc5"]})
    cli.guarded(run)


@app.command("try")
def try_command(file: goals.FileArgument,
                position: Annotated[str, typer.Argument(help="LINE:COLUMN or LINE of the `sorry` (Lean's "
                                                             "convention: lines from 1, columns from 0).")],
                tactic: TacticOption = None, environment: EnvironmentOption = None,
                external: Annotated[bool, typer.Option(help="Include Duper and Lean-auto's external provers.")] = True,
                trusted: TrustedOption = False, each_timeout: EachTimeout = 120, solver_timeout: SolverTimeout = 10,
                stop_after: StopOption = None, memory_mb: MemoryOption = 8192, threads: ThreadsOption = 2,
                max_rss_mb: RssOption = None):
    """Try the portfolio on the `sorry` at POSITION; re-check every proof in a fresh process."""
    cli = _cli()

    def run():
        path, text = goals.read_input(file)
        line, column = goals.parse_position(position)
        env = lean.resolve_environment(environment)
        tactics = candidates(env, external=external, trusted=trusted, only=tactic, timeout=solver_timeout)
        cli.emit(run_portfolio(path, text, env, line, column, tactics=tactics, each_timeout=each_timeout,
                               memory_mb=memory_mb, threads=threads, max_rss_mb=max_rss_mb, stop_after=stop_after,
                               progress=cli.progress))
    cli.guarded(goals._server_errors(run))


@app.command("prove")
def prove_command(statement: Annotated[str, typer.Argument(help="A Lean statement, or a signature such as "
                                                               "'(p q : Prop) (hp : p) : p ∨ q'.")],
                  imports: Annotated[Optional[list[str]], typer.Option("--import", help="Modules (repeatable).")] = None,
                  opens: Annotated[Optional[list[str]], typer.Option("--open", help="Namespaces (repeatable).")] = None,
                  tactic: TacticOption = None, environment: EnvironmentOption = None,
                  external: Annotated[bool, typer.Option(help="Include Duper and Lean-auto's external provers.")] = True,
                  trusted: TrustedOption = False, each_timeout: EachTimeout = 120, solver_timeout: SolverTimeout = 10,
                  stop_after: StopOption = None,
                  n1: Annotated[bool, typer.Option("--n1", help="Also import the first kernel-checked proof as an N1 "
                                                                "package, run `n check`, and install it in the registry.")] = False,
                  registry_dir: Annotated[Optional[Path], typer.Option("--registry", help="Destination registry "
                                                                                      "for --n1 imports.")] = None,
                  memory_mb: MemoryOption = 8192, threads: ThreadsOption = 2, max_rss_mb: RssOption = None):
    """Prove STATEMENT as `theorem n1_goal` with the portfolio."""
    cli = _cli()

    def run():
        env = lean.resolve_environment(environment)
        source, line, column = goal_source(statement, imports or [], opens or [])
        tactics = candidates(env, external=external, trusted=trusted, only=tactic, timeout=solver_timeout)
        with tempfile.TemporaryDirectory(prefix="n1-prove-") as temporary:
            path = Path(temporary) / f"{GOAL_FILE}.lean"
            path.write_text(source, encoding="utf-8")
            result = run_portfolio(path, source, env, line, column, tactics=tactics, each_timeout=each_timeout,
                                   memory_mb=memory_mb, threads=threads, max_rss_mb=max_rss_mb,
                                   stop_after=stop_after, single_goal_source=True, progress=cli.progress)
        result["statement"] = statement
        if n1:
            first = next((a for a in result["attempts"] if a["status"] == "proved" and a["kernel_checked"]), None)
            if first is None:
                result["n1"] = {"complete": False, "reason": "no kernel-checked proof to import"}
            else:
                lines = source.split("\n")
                lines[line - 1] = lines[line - 1][:column] + first["replacement"] + lines[line - 1][column + 5:]
                text = "\n".join(lines)
                text = _candidate_source(text, _candidate_imports(first),
                                         empty_suggestions=bool(first.get("empty_suggestions")))
                replay_env = hammer_environment(env) if first["needs_n1hammer"] else env
                result["n1"] = {"tactic": first["name"],
                                **n1_replay(replay_env, text, memory_mb=memory_mb, threads=threads,
                                            registry_dir=registry_dir, progress=cli.progress)}
                if first.get("solver"):
                    result["n1"]["solver_assisted"] = result["n1"].get("complete") is True and _route_observed(
                        first, result["n1"].get("solver_evidence", []))
            failures = n1_failures(result["n1"])
            result["n1"]["complete"] = not failures
            result["n1"]["acceptance_failures"] = failures
        cli.emit(result)
        if n1 and result["n1"]["complete"] is not True:
            raise typer.Exit(1)
    cli.guarded(goals._server_errors(run))
