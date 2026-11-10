"""Exact source metadata controls; execute with the pinned Lean on AWS."""
from __future__ import annotations

import copy
import os
import subprocess

import pytest

from conftest import lean_executable
from n import lean, packages
from n.jsonio import read, write

LEAN = lean_executable()
pytestmark = pytest.mark.skipif(LEAN is None, reason="set N_LEAN to Lean 4.34.1 on AWS")

FIXTURE = r'''
import Lean
open Lean

run_meta do
  let fixtures : Array (Name × Syntax) := #[
    (`fidelityLeft, .atom (.synthetic ⟨1⟩ ⟨2⟩ true) "x"),
    (`fidelityRight, .atom (.synthetic ⟨3⟩ ⟨4⟩ false) "x"),
    (`fidelityRawLeft, .ident .none ⟨"x!", ⟨0⟩, ⟨1⟩⟩ `x []),
    (`fidelityRawRight, .ident .none ⟨"!x", ⟨1⟩, ⟨2⟩⟩ `x [])]
  for (name, stx) in fixtures do
    let data : MData := ⟨[(`source, .ofSyntax stx)]⟩
    let type := Expr.forallE `p (.mdata data (.sort .zero))
      (.forallE `hp (.bvar 0) (.bvar 1) .default) .default
    let value := Expr.lam `p (.mdata data (.sort .zero))
      (.lam `hp (.bvar 0) (.bvar 0) .default) .default
    addDecl (.thmDecl {
      name := name
      levelParams := []
      type := .mdata data type
      value := .mdata data value
      all := [name]
    })
'''


def test_fidelity_export_round_trip_and_forged_source_metadata(tmp_path):
    source = tmp_path / "FidelityFixture.lean"
    source.write_text(FIXTURE)
    process_env = {key: value for key, value in os.environ.items()
                   if not key.startswith(("LEAN_", "LAKE_", "ELAN_"))}
    compiled = subprocess.run(
        [LEAN, "-j", "1", "-M", "4096", "--root=.", "-o", "FidelityFixture.olean", source.name],
        cwd=tmp_path, env=process_env, capture_output=True, text=True, timeout=120,
    )
    assert compiled.returncode == 0, compiled.stdout + compiled.stderr
    environment = tmp_path / "environment.json"
    write(environment, lean.environment_record(LEAN, [str(tmp_path)]))
    env = lean.resolve_environment(environment)
    roots = ["fidelityLeft", "fidelityRight", "fidelityRawLeft", "fidelityRawRight"]
    request, exported = tmp_path / "request.json", tmp_path / "export.json"
    write(request, {"modules": ["FidelityFixture"], "roots": roots})
    lean.export(env, request, exported, tmp_path / "export.log", memory_mb=4096, threads=1)
    archive = read(exported)
    assert archive["format"] == "lean-kernel-environment-v1"
    declarations = archive["declarations"]
    assert len(declarations) == 4
    # Ordinary Expr.equal considers each pair equal. Exact interning must retain
    # four different metadata records on both statements and proof values.
    # Metadata also occurs below forall/lam parents: fixing only mdata interning
    # while retaining ordinary equality for parents must still fail source audit.
    assert len({row[3] for row in declarations}) == 4
    assert len({row[4][0] for row in declarations}) == 4
    syntax = [archive["expressions"][row[3]][1][0][1][1] for row in declarations]
    assert syntax == [
        [2, [1, 1, 2, True], "x"], [2, [1, 3, 4, False], "x"],
        [3, [2], ["x!", 0, 1], syntax[2][3], []],
        [3, [2], ["!x", 1, 2], syntax[3][3], []],
    ]
    package = tmp_path / "valid"
    packages.import_archive(exported, package, "fidelity-valid")
    receipt = lean.check(package, env, memory_mb=4096, threads=1)
    assert receipt["complete"], receipt["failures"]
    assert all(receipt["checks"].values())

    for target, field in (("statement", 3), ("proof", None)):
        forged = copy.deepcopy(archive)
        row = forged["declarations"][0]
        expression = row[field] if field is not None else row[4][0]
        # Change only a source position; the kernel's proposition and proof are unchanged.
        forged["expressions"][expression][1][0][1][1][1][1] = 99
        forged_source = tmp_path / f"forged-{target}.json"
        write(forged_source, forged)
        forged_package = tmp_path / f"forged-{target}"
        packages.import_archive(forged_source, forged_package, f"fidelity-forged-{target}")
        forged_receipt = lean.check(forged_package, env, memory_mb=4096, threads=1)
        assert not forged_receipt["complete"]
        audit = read(forged_package / "checks" / "audit.json")
        [failure] = [row for row in audit["declarations"] if not row["all_metadata_identical"]]
        assert failure["name"] == "fidelityLeft"
        assert failure["statement_identical"] == (target != "statement")
        assert failure["proof_or_value_identical"] == (target != "proof")
        assert audit["failures"] == ["fidelityLeft"]
        with pytest.raises(lean.LeanError):
            lean.verify_receipt(forged_package)
