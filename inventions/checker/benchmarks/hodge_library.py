"""Build the pinned Hodge statement's real dependency closure, with checked caching."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

FLAGS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
DEFAULT_ROOTS = ("HodgeConjecture.Statement", "Other.AlgebraicGeometry.Hodge.DimensionZero")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dependency_graph(source, roots=DEFAULT_ROOTS):
    graph = {}

    def visit(module):
        if module in graph:
            return
        path = source / (module.replace(".", "/") + ".lean")
        imports = re.findall(r"^(?:public )?import ([\w.]+)", path.read_text(), re.M)
        graph[module] = [x for x in imports if x.startswith(("HodgeConjecture.", "Other."))]
        for dep in graph[module]:
            visit(dep)

    for root in roots:
        visit(root)
    return graph


def source_keys(source, graph, version, pin):
    keys = {}

    def key(module):
        if module not in keys:
            record = [version, pin, FLAGS, sha(source / (module.replace(".", "/") + ".lean")),
                      [(dep, key(dep)) for dep in graph[module]]]
            keys[module] = hashlib.sha256(json.dumps(record).encode()).hexdigest()
        return keys[module]

    for module in graph:
        key(module)
    return keys


def build_library(lean, version, paths, root, build, pin, workers=4, roots=DEFAULT_ROOTS):
    # The primary statement remains part of every build and keeps its own key.
    roots = tuple(dict.fromkeys(("HodgeConjecture.Statement", *roots)))
    source = root / "inventions/checker/third_party/hodge"
    output = build / "inventions/checker/third_party/hodge"
    output.mkdir(parents=True, exist_ok=True)
    graph = dependency_graph(source, roots)
    keys = source_keys(source, graph, version, pin)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [output, *paths])),
               ELAN_TOOLCHAIN=(root / "inventions/n/lean/lean-toolchain").read_text().strip())

    def compile_module(module):
        rel = module.replace(".", "/")
        artifact = output / (rel + ".olean")
        stamp = output / (rel + ".stamp.json")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        if stamp.exists() and artifact.exists():
            data = json.loads(stamp.read_text())
            if data.get("key") == keys[module] and data.get("artifact_sha256") == sha(artifact):
                return {"module": module, "status": "cached", "key": keys[module]}
        stamp.unlink(missing_ok=True)
        for suffix in (".olean", ".olean.private", ".olean.server", ".ilean"):
            (output / (rel + suffix)).unlink(missing_ok=True)
        process = subprocess.run([lean, "--json", *FLAGS, "-o", str(artifact),
                                  str(source / (rel + ".lean"))], cwd=source, env=env,
                                 capture_output=True, text=True, timeout=180)
        log = output / (rel + ".jsonl")
        log.write_text(process.stdout + process.stderr)
        errors, admissions = [], []
        for line in process.stdout.splitlines():
            try:
                message = json.loads(line)
            except ValueError:
                errors.append({"data": line})
                continue
            if message.get("severity") == "error":
                errors.append(message)
            if message.get("severity") == "warning" and "sorry" in message.get("data", ""):
                admissions.append(message)
        valid = not process.returncode and not errors and not admissions and artifact.exists()
        if valid:
            stamp.write_text(json.dumps({"key": keys[module], "artifact_sha256": sha(artifact)}) + "\n")
        else:
            for suffix in (".olean", ".olean.private", ".olean.server", ".ilean"):
                (output / (rel + suffix)).unlink(missing_ok=True)
        return {"module": module, "status": "checked" if valid else "build_error",
                "errors": errors, "admissions": admissions, "exit_code": process.returncode,
                "log": str(log), "key": keys[module]}

    done, failed, pending, results = set(), set(), set(graph), []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        active = {}
        while pending or active:
            ready = sorted(m for m in pending if all(d in done for d in graph[m]))
            for module in ready[:workers - len(active)]:
                active[pool.submit(compile_module, module)] = module
                pending.remove(module)
            if not active:
                break
            completed, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in completed:
                module = active.pop(future)
                try:
                    result = future.result()
                except (OSError, ValueError, subprocess.SubprocessError) as exc:
                    result = {"module": module, "status": "build_error", "errors": [{"data": str(exc)}]}
                results.append(result)
                if result["status"] == "build_error":
                    failed.add(module)
                    print(f"Hodge dependency failed: {module}", flush=True)
                else:
                    done.add(module)
                    if len(done) % 25 == 0:
                        print(f"Hodge statement dependencies checked: {len(done)}/{len(graph)}", flush=True)
    report = {"status": "build_error" if failed or pending else "checked",
              "modules": len(graph), "failed": sorted(failed), "blocked": sorted(pending),
              "roots": list(roots),
              "statement_key": keys["HodgeConjecture.Statement"], "results": results}
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return report, output
