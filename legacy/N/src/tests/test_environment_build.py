"""Production environment-build cache policy, with mocked Lean/Lake subprocesses."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

import pytest


DIRECTORY = Path(__file__).resolve().parents[1] / "environment"
SPEC = importlib.util.spec_from_file_location("environment_build", DIRECTORY / "build.py")
builder = importlib.util.module_from_spec(SPEC)
sys.path.insert(0, str(DIRECTORY))
try:
    SPEC.loader.exec_module(builder)
finally:
    sys.path.remove(str(DIRECTORY))


@pytest.fixture
def workspace(tmp_path, monkeypatch):
    destination, output = tmp_path / "slice", tmp_path / "output"
    destination.mkdir()
    output.mkdir()
    lock = {"packages": [], "openai": {"commit": "a" * 40}}
    for constant, name, value in (("LOCK", "lock.json", lock), ("MANIFEST", "sources.json", {}),
                                  ("OAI_MANIFEST", "oai.json", {"files": {}})):
        path = tmp_path / name
        path.write_text(json.dumps(value))
        monkeypatch.setattr(builder, constant, path)
    monkeypatch.setattr(builder, "verify_inputs", lambda: (lock, {}))
    monkeypatch.setattr(builder, "verify_restored", lambda *_: None)
    monkeypatch.setattr(builder.platform, "platform", lambda: "test platform")
    monkeypatch.setenv("N1_CLOUD_BUILD", "1")
    monkeypatch.setenv("N_LEAN", "/fake/bin/lean")
    monkeypatch.setenv("N_LAKE", "/fake/bin/lake")
    monkeypatch.setenv("LAKE_ARTIFACT_CACHE", "true")
    shared = tmp_path / "shared-cache"
    shared.mkdir()
    (shared / "old-artifact").write_text("must not be read")
    config = tmp_path / "user-config.toml"
    config.write_text("must not be loaded")
    monkeypatch.setenv("LAKE_CACHE_DIR", str(shared))
    monkeypatch.setenv("LAKE_CONFIG", str(config))
    monkeypatch.setenv("MATHLIB_NO_CACHE_ON_UPDATE", "0")
    monkeypatch.setenv("LEAN_PATH", "inherited-search-path")
    monkeypatch.setattr(sys, "argv", ["build.py", "--slice", str(destination), "--output", str(output),
                                      "--target", "@/Fixture", "--jobs", "3"])
    invocations = []
    library = destination / ".lake/build/lib/lean"

    def record_invocation(command, env):
        invocations.append((command, {key: env[key] for key in (
            "LAKE_ARTIFACT_CACHE", "LAKE_CACHE_DIR", "LAKE_CONFIG", "MATHLIB_NO_CACHE_ON_UPDATE", "LEAN_NUM_THREADS")}))

    def check_environment(env):
        assert env["LAKE_ARTIFACT_CACHE"] == "false"
        assert env["MATHLIB_NO_CACHE_ON_UPDATE"] == "1"
        assert env["LEAN_NUM_THREADS"] == "3"
        assert "LEAN_PATH" not in env
        assert Path(env["LAKE_CACHE_DIR"]).is_dir()
        assert Path(env["LAKE_CACHE_DIR"]) != shared
        assert Path(env["LAKE_CONFIG"]) != config
        assert Path(env["LAKE_CONFIG"]).read_text() == ""

    def capture(command, cwd, env):
        check_environment(env)
        assert cwd == destination
        record_invocation(command, env)
        if command[-1] == "--version":
            return "Lean (version 4.34.1, fake)" if command[0].endswith("/lean") else "Lake (Lean version 4.34.1)"
        assert command == ["/fake/bin/lake", "--no-cache", "env", "printenv", "LEAN_PATH"]
        return str(library)

    def run(command, *, cwd, env, stdout, stderr):
        check_environment(env)
        record_invocation(command, env)
        assert command == ["/fake/bin/lake", "--no-cache", "--no-ansi", "build", "@/Fixture"]
        assert cwd == destination and stderr == subprocess.STDOUT
        assert not list(Path(env["LAKE_CACHE_DIR"]).iterdir())
        library.mkdir(parents=True, exist_ok=True)
        (library / "Fixture.olean").write_text("mock compiled module")
        (library / "Fixture.olean.trace").write_text("mock build trace")
        (Path(env["LAKE_CACHE_DIR"]) / "this-run-artifact").write_text("fresh output")
        stdout.write("mock build completed\n")
        return subprocess.CompletedProcess(command, 0)

    monkeypatch.setattr(builder, "capture", capture)
    monkeypatch.setattr(builder.subprocess, "run", run)
    return destination, output, invocations


def run_build(output):
    with pytest.raises(SystemExit) as result:
        builder.main()
    assert result.value.code == 0
    return json.loads((output / "build-report.json").read_text())


def test_fresh_cache_and_config_are_applied_to_every_subprocess(workspace):
    _, output, invocations = workspace
    report = run_build(output)
    policy = report["cache_policy"]
    assert policy["package_cache_downloads"] is False
    assert policy["artifact_cache_initially_empty"] is True
    assert policy["config_sha256"] == builder.digest(Path(policy["environment"]["LAKE_CONFIG"]))
    assert len(invocations) == 4
    assert all(env["LAKE_CACHE_DIR"] == policy["environment"]["LAKE_CACHE_DIR"] for _, env in invocations)
    assert report["build_start"] == "fresh-workspace-isolated-cache"
    assert report["initial_olean_count"] == report["initial_compiled_artifact_count"] == 0
    assert report["initial_trace_count"] == report["initial_lake_build_file_count"] == 0
    assert "not enforced" in report["jobs_control"] and report["jobs"] == 3
    assert os.environ["LAKE_ARTIFACT_CACHE"] == "true"
    assert os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] == "0"


def test_second_invocation_keeps_incremental_status_and_gets_distinct_cache(workspace):
    _, output, _ = workspace
    first = run_build(output)
    second = run_build(output)
    first_cache = Path(first["cache_policy"]["environment"]["LAKE_CACHE_DIR"])
    second_cache = Path(second["cache_policy"]["environment"]["LAKE_CACHE_DIR"])
    assert first_cache != second_cache
    assert (first_cache / "this-run-artifact").is_file()
    assert (second_cache / "this-run-artifact").is_file()
    assert first["build_start"] == "fresh-workspace-isolated-cache"
    assert second["build_start"] == "incremental"
    assert second["initial_olean_count"] == second["initial_compiled_artifact_count"] == 1
    assert second["initial_trace_count"] == 1 and second["initial_lake_build_file_count"] == 2


@pytest.mark.parametrize("prior", ["Fixture.olean.private", "Fixture.ir.sig", "Fixture.olean.trace",
                                  "Fixture.o", ".lake/build/bin/fixture", ".lake/cache/artifact"])
def test_prior_state_without_olean_is_incremental(workspace, prior):
    destination, output, _ = workspace
    path = destination / prior
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("prior state")
    report = run_build(output)
    assert report["initial_olean_count"] == 0
    assert report["build_start"] == "incremental"


def test_symlinked_package_cannot_claim_fresh_workspace(workspace):
    destination, output, _ = workspace
    package = destination.parent / "existing-package"
    library = package / ".lake/build/lib/lean"
    library.mkdir(parents=True)
    (library / "Fixture.olean").write_text("existing compiled package")
    packages = destination / ".lake/packages"
    packages.mkdir(parents=True)
    (packages / "Fixture").symlink_to(package, target_is_directory=True)
    report = run_build(output)
    assert report["initial_olean_count"] == 0
    assert report["initial_directory_symlink_count"] == 1
    assert report["build_start"] == "incremental-or-external-state"
