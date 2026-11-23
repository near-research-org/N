"""Compile actual mathematical progress and ports of the existing science models.

A checked conditional model is not relabelled as a prediction of FTN. Every
entry retains its scope, provenance, axiom audit and any executable output.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess


def evaluation_rows(stdout):
    """Keep Lean's axiom-print diagnostics separate from executable JSON rows."""
    rows = []
    identifiers = set()
    def finite_float(value):
        result = float(value)
        if not math.isfinite(result):
            raise ValueError("Non-finite number in Lean evaluation")
        return result

    def invalid_constant(value):
        raise ValueError(f"Non-JSON constant in Lean evaluation: {value}")

    for line in stdout.splitlines():
        line = line.strip()
        if not line or re.fullmatch(r"'.+' (?:depends on axioms: \[.*\]|does not depend on any axioms)", line):
            continue
        row = json.loads(line, parse_float=finite_float, parse_constant=invalid_constant)
        if not isinstance(row, dict):
            raise ValueError("A Lean evaluation row must be a JSON object")
        identifier = row.get("id")
        if not isinstance(identifier, str) or not identifier or identifier in identifiers:
            raise ValueError("Lean evaluation rows need distinct, nonempty string IDs")
        identifiers.add(identifier)
        rows.append(row)
    if not rows:
        raise ValueError("The Lean JSON-lines evaluator emitted no data rows")
    return rows


def evaluate(root, build, lean, version, dependencies, compile_file, existing=()):
    manifests = sorted((root / "experiments/math/Progress").glob("*-manifest.json"))
    manifests += [p for p in (root / "experiments/physics/Lean/manifest.json",
                              root / "experiments/economics/Lean/manifest.json") if p.exists()]
    manifests += sorted((root / "experiments/physics/Lean").glob("*-manifest.json"))
    manifests += sorted((root / "experiments/economics/Lean").glob("*-manifest.json"))
    directories = [root / p for p in ("experiments/math/GRH", "experiments/math/PvsNP", "experiments/math/Millennium",
                    "experiments/math/Progress", "experiments/math/Diagnostics", "experiments/math/NumberTheory", "experiments/physics/Lean",
                    "experiments/physics/Lean/Existing", "experiments/economics/Lean")]
    directories += [root / "experiments/physics/ToE/src" / p for p in ("force", "time", "space", "hierarchy")]
    sources = {}
    for folder in directories:
        for source in folder.glob("*.lean"):
            if source.stem not in sources:
                sources[source.stem] = [source]
    directories += sorted({p.parent for candidates in sources.values() for p in candidates}
                          - set(directories))
    paths = [build, *(d / ".build" for d in directories), build / "inventions/checker/third_party/hodge", *dependencies]
    compiled = {Path(r["source"]): r for r in existing if r["status"] in ("checked", "proved")}
    prerequisites, records, visiting = [], [], set()
    hodge_checked = False

    def compile_source(source, target=False, declaration=None):
        nonlocal hodge_checked
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        previous = compiled.get(source)
        if previous and previous["sha256"] == digest and not target:
            if declaration is None or declaration in previous["axiom_audits"]:
                return previous
        if source in visiting:
            raise ValueError(f"Cyclic project import: {source}")
        visiting.add(source)
        imports = re.findall(r"^(?:public )?import ([\w.]+)", source.read_text(), re.M)
        for module in imports:
            if module in ("FTN", "Mathlib", "Lean", "Std", "Batteries") or module.startswith(("Mathlib.", "Lean.", "Std.", "Batteries.")):
                continue
            if module.startswith(("HodgeConjecture.", "Other.")):
                if not hodge_checked:
                    from inventions.checker.benchmarks.hodge_library import build_library
                    from inventions.checker import check
                    library, _ = build_library(lean, version, dependencies, root, build, check.PIN)
                    if library["status"] != "checked":
                        raise ValueError("Hodge prerequisites failed")
                    hodge_checked = True
                continue
            candidates = sources.get(module, [])
            if len(candidates) != 1:
                raise ValueError(f"Import {module} has {len(candidates)} project sources")
            dependency = compile_source(candidates[0])
            if dependency["status"] not in ("checked", "proved"):
                raise ValueError(f"Dependency {module} failed: {dependency['status']}")
        visiting.remove(source)
        result = compile_file(lean, paths, source.parent, source.stem, target, declaration)
        compiled[source] = result
        prerequisites.append(result)
        return result

    for manifest in manifests:
        data = json.loads(manifest.read_text())
        entries = data if isinstance(data, list) else data["modules"]
        for entry in entries:
            record = dict(entry, manifest=str(manifest.relative_to(root)))
            source = root / entry["source"] if "source" in entry else (
                root / entry["repo"] if "repo" in entry else manifest.parent) / (entry["module"] + ".lean")
            try:
                if entry["role"] == "open_bridge":
                    raise ValueError("Extra open targets are not allowed in derivation manifests; unresolved goals belong in the original unconditional mathematical objectives.")
                result = compile_source(source, False, entry.get("declaration"))
                record.update(result)
                if entry.get("evaluation") and result["status"] in ("checked", "proved"):
                    specification = entry["evaluation"]
                    timeout = specification.get("timeout_seconds", 300)
                    if type(timeout) is not int or not 1 <= timeout <= 3600:
                        raise ValueError("Evaluation timeout_seconds must be an integer from 1 to 3600")
                    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
                               ELAN_TOOLCHAIN=(root / "inventions/n/lean/lean-toolchain").read_text().strip())
                    run = subprocess.run([lean, "--run", str(source), *specification.get("args", [])],
                                         cwd=root, env=env, capture_output=True, text=True, timeout=timeout)
                    record["evaluation_result"] = {"exit_code": run.returncode,
                                                    "stdout": run.stdout, "stderr": run.stderr}
                    if run.returncode:
                        record["status"] = "build_error"
                    elif specification.get("format") == "json_lines":
                        rows = evaluation_rows(run.stdout)
                        if "expected_rows" in specification and len(rows) != specification["expected_rows"]:
                            raise ValueError(f"Expected {specification['expected_rows']} evaluation rows, got {len(rows)}")
                        record["evaluation_result"]["rows"] = rows
            except (OSError, ValueError, subprocess.SubprocessError) as exc:
                visiting.clear()
                record.update(status="build_error", errors=[{"data": str(exc)}])
            records.append(record)
            print(f"Derivation {entry['module']}: {record['status'].upper()} ({entry['role']})", flush=True)
    status = "build_error" if any(r["status"] == "build_error" for r in records) else (
        "open" if any(r["status"] == "open" for r in records) else "checked")
    report = {"status": status, "records": records, "prerequisites": prerequisites,
              "runner_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "manifest_hashes": {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
                                  for p in manifests}}
    (build / "derivations.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    return report
