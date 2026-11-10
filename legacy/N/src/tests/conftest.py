"""A small synthetic lean-kernel-environment-v1 archive and Lean-shaped reports for it."""
from __future__ import annotations

import copy
import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest

from n import lean, packages
from n.jsonio import digest, file_digest

NAMES = [
    [0], [1, 0, "p"], [1, 0, "hp"], [1, 0, "id"], [1, 0, "ax"], [1, 0, "useAx"], [1, 0, "f"], [1, 0, "g"],
    [1, 0, "x"], [1, 0, "u"], [2, 3, 7], [1, 0, "Nat"], [1, 0, "note"], [1, 0, "Unit"], [1, 13, "unit"],
    [1, 13, "rec"], [1, 0, "motive"],
]
SOURCE_INFO = [0, ["source text", 0, 0], 0, ["source text", 1, 2], 1]
SYNTAX = [1, [2], 12, [[2, SOURCE_INFO, "x"], [3, [1, 0, 1, True], ["source text", 0, 1], 8, [[0, 11], [1, 11, ["a"]]]], [0]]]
EXPRESSIONS = [
    [3, 0], [0, 0], [0, 1], [7, 2, 1, 2, 0], [7, 1, 0, 3, 0], [6, 2, 1, 1, 0], [6, 1, 0, 5, 1], [4, 4, []],
    [10, [[12, [0, "kept"]], [12, [1, True]], [12, [2, 8]], [12, [3, 7]], [12, [4, -3]], [12, [5, SYNTAX]]], 7],
    [9, 0, 2 ** 80], [9, 1, "s→\n"], [8, 8, 0, 0, 1, True], [11, 13, 0, 1], [3, 3], [4, 13, []], [4, 11, []],
]
DECLARATIONS = [
    [2, 3, [], 4, [6, [3]]],
    [0, 4, [], 4, [False]],
    [2, 5, [], 4, [8, [5]]],
    [1, 6, [9], 13, [0, [2, 3], 1, [6, 7]]],
    [1, 7, [], 0, [7, [0], 0, [6, 7]]],
    [5, 13, [], 0, [0, 0, [13], [14], 0, False, False, False]],
    [6, 14, [], 14, [13, 0, 0, 0, False]],
    [7, 15, [9], 0, [[13], 0, 0, 1, 1, [[14, 0, 1]], False, False]],
    [4, 11, [], 15, [0]],
]
EDGES = [
    [3, [], [3]], [4, [], []], [5, [4], [5]], [6, [], [6, 7]], [7, [4], [6, 7]],
    [13, [], [13, 14]], [14, [13], [13]], [15, [], [13, 14]], [11, [11], []],
]
LEAN_NAMES = {3: "id", 4: "ax", 5: "useAx", 6: "f", 7: "g", 13: "Unit", 14: "Unit.unit", 15: "Unit.rec", 11: "Nat"}


def archive() -> dict:
    return copy.deepcopy({"format": "lean-kernel-environment-v1", "modules": ["Synthetic"], "roots": [5, 6],
            "names": NAMES, "levels": [[0], [1, 0], [4, 9], [2, 1, 2]], "expressions": EXPRESSIONS,
            "declarations": DECLARATIONS, "dependency_edges": EDGES, "metadata_preserved": True})


@pytest.fixture
def source(tmp_path) -> Path:
    path = tmp_path / "source.json"
    path.write_text(json.dumps(archive(), ensure_ascii=False))
    return path


@pytest.fixture
def package(tmp_path, source) -> Path:
    destination = tmp_path / "synthetic"
    packages.import_archive(source, destination, "synthetic")
    return destination


def reports_for(package: Path) -> tuple[dict, dict]:
    """What Audit.lean and Replay.lean report for a package that round-trips exactly."""
    manifest = packages.validate(package)
    rows = list(packages.declarations(package))
    names = [row["name"] for row in rows]
    by_ref = {row["name_ref"]: row["name"] for row in rows}
    declarations = [{"name": row["name"], "kind": packages.KINDS[row["kind"]], "statement_identical": True,
                     "proof_or_value_identical": True, "all_metadata_identical": True,
                     "unsafe": row["unsafe"], "partial": row["partial"]} for row in rows]
    theorems = [[row["name"], sorted(by_ref[ref] for ref in row["axiom_refs"])]
                for row in rows if row["kind"] == "Lean.ConstantInfo.thmInfo"]
    axioms = [row["name"] for row in rows if row["axiom"]]
    common = {"complete": True, "modules": manifest["modules"], "roots": [by_ref[r] for r in manifest["roots"]],
              "declarations_checked": len(names), "declarations": declarations, "theorem_axioms": theorems,
              "axioms": axioms, "contains_sorryAx": "sorryAx" in axioms}
    audit = {**copy.deepcopy(common), "exact_original_environment_match": True, "exact_transitive_closure": True,
             "all_exported_metadata_matches": True, "failures": [], "precomputed_axiom_differences": []}
    theorem_axioms = dict((name, axioms) for name, axioms in theorems)
    official = [[root, theorem_axioms[root]] for root in common["roots"] if root in theorem_axioms][:64]
    replay = {**copy.deepcopy(common), "kernel_groups_checked": len(names) - 1, "trust_level": 0, "do_check": True,
              "initial_declarations": 0, "axiom_types": [], "all_exported_metadata_matches": True,
              "root_axioms_official": official}
    return audit, replay


def write_reports(package: Path, audit: dict, replay: dict) -> tuple[dict, dict]:
    checks = package / "checks"
    checks.mkdir(exist_ok=True)
    (checks / "audit.json").write_text(json.dumps(audit))
    (checks / "replay.json").write_text(json.dumps(replay))
    runs = {}
    for name in ("audit", "replay"):
        (checks / f"{name}.log").write_text(f"{name} log\n")
        runs[name] = {"script": f"{name.title()}.lean", "exit_code": 0, "killed": None, "elapsed_seconds": 0.1,
                      "peak_rss_mb": 1, "log": f"{name}.log", "log_sha256": file_digest(checks / f"{name}.log")}
    return runs["audit"], runs["replay"]


def adapter_description() -> dict:
    return {"key": "test", "sources": lean.adapter_digests(), "registry_sha256": file_digest(packages.REGISTRY),
            "lean_version": "test", "controls_passed": 0, "build_log_sha256": "0" * 64}


def environment_description() -> dict:
    return {"source": "test", "record": {}, "record_sha256": digest({}), "lean": "lean",
            "lean_version": "Lean (version 4.34.1, test)", "lean_prefix": "/", "LEAN_PATH": ""}


def lean_executable() -> str | None:
    candidate = os.environ.get("N_LEAN")
    if not candidate or not shutil.which(candidate):
        return None
    version = subprocess.run([candidate, "--version"], capture_output=True, text=True).stdout
    return candidate if f"version {lean.LEAN_VERSION}," in version else None
