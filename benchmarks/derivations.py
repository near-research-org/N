"""Compile actual mathematical progress and ports of the existing science models.

A checked conditional model is not relabelled as a prediction of FTN. Every
entry retains its scope, provenance, axiom audit and any executable output.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


def evaluate(root, build, lean, version, dependencies, compile_file, existing=()):
    manifests = sorted((root / "math/Progress").glob("*-manifest.json"))
    manifests += [p for p in (root / "physics/Lean/manifest.json",
                              root / "economics/Lean/manifest.json") if p.exists()]
    manifests += sorted((root / "physics/Lean").glob("*-manifest.json"))
    directories = [root / p for p in ("math/GRH", "math/PvsNP", "math/Millennium",
                    "math/Progress", "math/Diagnostics", "math/NumberTheory", "physics/Lean",
                    "physics/Lean/Existing", "economics/Lean")]
    directories += [root / "physics/ToE/src" / p for p in ("force", "time", "space", "hierarchy")]
    sources = {}
    for folder in directories:
        for source in folder.glob("*.lean"):
            if source.stem not in sources:
                sources[source.stem] = [source]
    directories += sorted({p.parent for candidates in sources.values() for p in candidates}
                          - set(directories))
    paths = [build, *(d / ".build" for d in directories), build / "third_party/hodge", *dependencies]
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
            if module in ("FTN", "Mathlib", "Lean", "Std") or module.startswith(("Mathlib.", "Lean.", "Std.")):
                continue
            if module.startswith(("HodgeConjecture.", "Other.")):
                if not hodge_checked:
                    from benchmarks.hodge_library import build_library
                    import check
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
                result = compile_source(source, entry["role"] == "open_bridge", entry.get("declaration"))
                record.update(result)
                if entry.get("evaluation") and result["status"] in ("checked", "proved"):
                    specification = entry["evaluation"]
                    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
                               ELAN_TOOLCHAIN=(root / "lean-toolchain").read_text().strip())
                    run = subprocess.run([lean, "--run", str(source), *specification.get("args", [])],
                                         cwd=root, env=env, capture_output=True, text=True, timeout=300)
                    record["evaluation_result"] = {"exit_code": run.returncode,
                                                    "stdout": run.stdout, "stderr": run.stderr}
                    if run.returncode:
                        record["status"] = "build_error"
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
