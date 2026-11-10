import json

from typer.testing import CliRunner

from n.cli import app
from n.jsonio import loads

from conftest import archive

runner = CliRunner()


def run(*arguments):
    return runner.invoke(app, [str(argument) for argument in arguments])


def test_help_lists_the_commands():
    result = run("--help")
    assert result.exit_code == 0
    for command in ("import", "export", "check", "list", "install", "env", "adapter", "show", "search", "goals",
                    "hammer"):
        assert command in result.output


def test_export_show_and_search(package, tmp_path):
    registry = tmp_path / "registry"
    output = tmp_path / "recovered.json"
    result = run("export", "lean", package, output)
    assert result.exit_code == 0, result.output
    assert json.loads(result.output)["counts"]["declarations"] == 9
    assert loads(output.read_text()) == archive()
    shown = json.loads(run("show", package).output)
    assert shown["verification"]["verified"] is False and "No receipt" in shown["verification"]["reason"]
    found = json.loads(run("search", "name", "use", "--package", package, "--registry", registry).stdout)
    assert [(item["name"], item["kind"], item["axioms"]) for item in found] == [("useAx", "theorem", ["ax"])]


def test_install_refuses_unchecked_packages(package, tmp_path):
    result = run("install", package, "--registry", tmp_path / "registry")
    assert result.exit_code == 1 and "No receipt" in result.output
    listed = run("list", "--registry", tmp_path / "registry")
    assert listed.exit_code == 0 and json.loads(listed.output) == []


def test_requests_are_validated_before_lean_runs(tmp_path):
    request = tmp_path / "request.json"
    for value in ({"module": ["Init"]}, {"modules": []}, {"modules": ["Init"], "roots": "Nat.add_comm"}):
        request.write_text(json.dumps(value))
        result = run("import", "lean", request, tmp_path / "package")
        assert result.exit_code == 1 and not (tmp_path / "package").exists()
