"""End-to-end checks with the pinned Lean. Skipped unless N_LEAN is a Lean 4.34.1 executable."""
import json

import pytest
from typer.testing import CliRunner

from n import lean, packages
from n.cli import app
from n.jsonio import read, write

from conftest import lean_executable

LEAN = lean_executable()
pytestmark = pytest.mark.skipif(LEAN is None, reason="set N_LEAN to a Lean 4.34.1 executable")
REQUEST = {"modules": ["Init"], "roots": ["Nat.add_comm"]}


@pytest.fixture(scope="module")
def environment(tmp_path_factory):
    path = tmp_path_factory.mktemp("environment") / "environment.json"
    write(path, lean.environment_record(LEAN, []))
    return path


def cli(*arguments):
    result = CliRunner().invoke(app, [str(argument) for argument in arguments])
    return result.exit_code, result.stdout


def test_cli_round_trip_of_nat_add_comm(environment, tmp_path):
    request = tmp_path / "request.json"
    write(request, REQUEST)
    package, registry = tmp_path / "nat-add-comm", tmp_path / "registry"
    code, output = cli("import", "lean", request, package, "-e", environment, "--memory-mb", 4096,
                       "--threads", 1)
    assert code == 0, output
    imported = json.loads(output)
    assert imported["counts"]["declarations"] == 47 and imported["assumptions"] == []
    code, output = cli("check", package, "-e", environment, "--memory-mb", 4096, "--threads", 1)
    checked = json.loads(output)
    assert code == 0 and checked["complete"], checked["failures"]
    assert checked["declarations_checked"] == 47 and checked["theorem_axioms_unchanged"]
    assert all(checked["checks"].values())
    code, output = cli("install", package, "--registry", registry)
    assert code == 0 and json.loads(output)["status"] == "installed"
    code, output = cli("list", "--registry", registry, "--verify")
    assert [entry["verified_now"] for entry in json.loads(output)] == [True]


def used_constants(expressions, root):
    """Lean's Expr.getUsedConstants order: domains before bodies, functions before arguments."""
    visited, found = set(), []

    def visit(index):
        if index in visited:
            return
        visited.add(index)
        row = expressions[index]
        children = {6: row[2:4], 7: row[2:4], 8: row[2:5], 5: row[1:3], 10: row[2:3], 11: row[3:4]}
        if row[0] == 4 and row[1] not in found:
            found.append(row[1])
        for child in children.get(row[0], []):
            visit(child)
    visit(root)
    return found


def test_forged_statement_is_caught_by_audit_and_kernel(environment, tmp_path):
    request, source = tmp_path / "request.json", tmp_path / "export.json"
    write(request, REQUEST)
    env = lean.resolve_environment(environment)
    lean.export(env, request, source, tmp_path / "export.log", memory_mb=4096, threads=1)
    value = json.loads(source.read_text())
    expressions, declarations = value["expressions"], value["declarations"]
    [index] = [i for i, row in enumerate(declarations) if row[1] == value["roots"][0]]
    outer = expressions[declarations[index][3]]
    inner = expressions[outer[3]]
    equation = expressions[inner[3]]
    left = expressions[equation[1]]
    assert (outer[0], inner[0], equation[0], left[0]) == (7, 7, 5, 5)
    # n + m = m + n becomes n + m = n + m: the same constants, a different statement.
    expressions.append([5, equation[1], left[2]])
    expressions.append([7, inner[1], inner[2], len(expressions) - 1, inner[4]])
    expressions.append([7, outer[1], outer[2], len(expressions) - 1, outer[4]])
    declarations[index][3] = len(expressions) - 1
    edge = value["dependency_edges"][index]
    names = []
    for root in (declarations[index][3], declarations[index][4][0]):
        names += [name for name in used_constants(expressions, root) if name not in names]
    assert names == edge[1]
    forged = tmp_path / "forged.json"
    forged.write_text(json.dumps(value))
    package = tmp_path / "forged"
    packages.import_archive(forged, package, "forged")
    receipt = lean.check(package, env, memory_mb=4096, threads=1)
    assert not receipt["complete"]
    assert not receipt["checks"]["statements_identical"] and not receipt["checks"]["replay_complete"]
    audit, replay = read(package / "checks" / "audit.json"), read(package / "checks" / "replay.json")
    assert [row["name"] for row in audit["declarations"] if not row["statement_identical"]] == ["Nat.add_comm"]
    assert "Kernel rejected Nat.add_comm" in replay["error"]
    with pytest.raises(lean.LeanError):
        lean.verify_receipt(package)
