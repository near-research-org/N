"""Corpus admission uses checked local provenance; every CLI and scope call is synthetic."""

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace

import pytest


INFRA = Path(__file__).resolve().parents[1] / "cloud"
SPEC = importlib.util.spec_from_file_location("infra_corpus_admission", INFRA / "check_corpus.py")
corpus = importlib.util.module_from_spec(SPEC)
sys.path.insert(0, str(INFRA))
try:
    SPEC.loader.exec_module(corpus)
finally:
    sys.path.remove(str(INFRA))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def value_sha(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":"),
                                    ensure_ascii=False, allow_nan=False).encode()).hexdigest()


@pytest.fixture
def admission(tmp_path, monkeypatch):
    output = tmp_path / "artifacts"
    records = output / "corpus-core/example"
    records.mkdir(parents=True)
    destination = tmp_path / "work/example"
    (destination / "checks").mkdir(parents=True)
    receipt = {"complete": True, "verification": "source-audit-and-fresh-kernel",
               "package": {"package_sha256": "a" * 64},
               "adapter": {"sources": {"Audit.lean": "b" * 64}},
               "environment": {"lean_version": "test", "record": {"description": "λ"}}}
    receipt_path = destination / "checks/receipt.json"
    receipt_path.write_text(json.dumps(receipt) + "\n")
    entry = {
        "name": "example", "status": "installed", "package_sha256": "a" * 64,
        "receipt_sha256": sha(receipt_path), "verification": "source-audit-and-fresh-kernel",
        "path": f"packages/example/{'a' * 64}", "installed": "2026-11-05T00:00:00Z",
        "trust": {"format": "n1.local-execution.v1", "kind": "local-lean-check",
                  "package_sha256": "a" * 64, "receipt_sha256": sha(receipt_path),
                  "adapter_sha256": value_sha(receipt["adapter"]),
                  "environment_sha256": value_sha(receipt["environment"])}}
    state = SimpleNamespace(output=output, records=records, destination=destination, receipt=receipt,
                            receipt_path=receipt_path, registry=tmp_path / "registry",
                            repo=tmp_path, entry=entry, payload=None, exit_code=0, calls=[], scopes=[],
                            cli=["uv", "run", "--locked", "--project", str(tmp_path / "src"), "n"],
                            memory_mb=2048)

    def scope(command, memory_mb, label):
        state.scopes.append((command, memory_mb, label))
        return ["synthetic-scope", *command]

    def run(command, *, cwd, stdout, stderr):
        assert stdout is not stderr
        assert Path(stdout.name).name == "02-install.json"
        assert Path(stderr.name).name == "02-install.log"
        state.calls.append((command, cwd))
        stdout.write(state.payload if state.payload is not None else json.dumps(state.entry, indent=3) + "\n")
        stderr.write("uv/systemd diagnostic belongs on stderr\n")
        return subprocess.CompletedProcess(command, state.exit_code)

    monkeypatch.setattr(corpus, "scoped_command", scope)
    monkeypatch.setattr(corpus.subprocess, "run", run)
    return state


def install(state):
    return corpus.install_package(state.cli, state.destination, state.registry, state.records,
                                  state.receipt, "example", state.memory_mb, state.repo, state.output)


@pytest.mark.parametrize("status", ["installed", "already installed", "reinstalled with a newer receipt"])
def test_successful_local_admission_keeps_exact_cli_and_entry_metadata(admission, status):
    admission.entry["status"] = status
    result = install(admission)
    assert result["status"] == "passed"
    assert result["entry"] == admission.entry
    assert result["package_sha256"] == admission.receipt["package"]["package_sha256"]
    assert result["receipt_sha256"] == sha(admission.receipt_path)
    assert result["trust_requirement"] == "local-lean-check"
    assert result["executes_lean"] is False
    assert result["process_group_memory_mb"] == admission.memory_mb
    assert result["registry_path"] == str(admission.registry)
    assert result["installed_path"] == str(admission.registry / admission.entry["path"])
    assert result["exit_code"] == 0
    assert result["elapsed_seconds"] >= 0
    assert not admission.registry.exists(), "Admission must not reread a mutable installed tree after the CLI lock releases"
    stdout = admission.output / result["stdout"]
    log = admission.output / result["log"]
    saved_entry = admission.output / result["entry_artifact"]
    assert stdout.read_text() == json.dumps(admission.entry, indent=3) + "\n"
    assert "diagnostic" in log.read_text() and "diagnostic" not in stdout.read_text()
    assert result["stdout_sha256"] == sha(stdout)
    assert result["log_sha256"] == sha(log)
    assert result["entry_sha256"] == sha(saved_entry)
    assert json.loads(saved_entry.read_text()) == admission.entry
    assert json.loads((admission.records / "registry-admission.json").read_text()) == result


def test_install_command_uses_scoped_existing_local_check_without_trust_override(admission):
    result = install(admission)
    expected = admission.cli + ["install", str(admission.destination), "--registry", str(admission.registry)]
    assert admission.scopes == [(expected, admission.memory_mb, "example-install")]
    assert admission.calls == [(["synthetic-scope", *expected], admission.repo)]
    assert result["command"] == expected
    assert "--check" not in expected and "--trust-receipt" not in expected
    assert "--environment" not in expected


def assert_failed(state, result):
    assert result["status"] == "failed"
    assert result["error"]
    assert "entry" not in result and "entry_sha256" not in result
    assert not (state.records / "registry-entry.json").exists()
    assert json.loads((state.records / "registry-admission.json").read_text()) == result


@pytest.mark.parametrize("payload", ["", "{", "diagnostic\n{}", "[]", "null", '"entry"'])
def test_malformed_or_nonobject_cli_output_never_passes(admission, payload):
    admission.payload = payload
    result = install(admission)
    assert_failed(admission, result)
    assert result["exit_code"] == 0
    assert result["stdout_sha256"] == sha(admission.records / "02-install.json")
    assert result["log_sha256"] == sha(admission.records / "02-install.log")


def test_nonzero_cli_exit_fails_even_with_a_valid_entry(admission):
    admission.exit_code = 9
    result = install(admission)
    assert_failed(admission, result)
    assert result["exit_code"] == 9
    assert "exited with 9" in result["error"]
    assert result["stdout_sha256"] == sha(admission.records / "02-install.json")


@pytest.mark.parametrize("keys, value", [
    (("status",), "check failed; not installed"),
    (("name",), "another-package"),
    (("package_sha256",), "c" * 64),
    (("receipt_sha256",), "d" * 64),
    (("verification",), "receipt-consistency-only"),
    (("path",), "../outside"),
    (("path",), "/absolute/packages/example"),
    (("path",), f"packages/example/{'c' * 64}"),
    (("trust", "format"), "unrecognized-format"),
    (("trust", "kind"), "explicit-producer-trust"),
    (("trust", "package_sha256"), "e" * 64),
    (("trust", "receipt_sha256"), "f" * 64),
    (("trust",), {}),
    (("trust",), None),
])
def test_entry_must_bind_the_requested_package_receipt_and_local_trust(admission, keys, value):
    target = admission.entry
    for key in keys[:-1]:
        target = target[key]
    target[keys[-1]] = value
    result = install(admission)
    assert_failed(admission, result)
    assert result["exit_code"] == 0


def test_unavailable_scope_fails_without_running_install(admission, monkeypatch):
    def refuse(*args):
        raise RuntimeError("cgroup enforcement unavailable")

    monkeypatch.setattr(corpus, "scoped_command", refuse)
    result = install(admission)
    assert_failed(admission, result)
    assert admission.calls == []
    assert "cgroup enforcement unavailable" in result["error"]


def test_supplied_receipt_cannot_differ_from_the_receipt_bytes(admission):
    changed = copy.deepcopy(admission.receipt)
    changed["package"]["package_sha256"] = "c" * 64
    admission.receipt_path.write_text(json.dumps(changed) + "\n")
    # A superficially matching stdout must not hide disagreement with the actual receipt.
    admission.entry["receipt_sha256"] = sha(admission.receipt_path)
    admission.entry["trust"]["receipt_sha256"] = sha(admission.receipt_path)
    result = install(admission)
    assert_failed(admission, result)


def test_missing_checked_receipt_retains_failed_admission_metadata(admission):
    admission.receipt_path.unlink()
    result = install(admission)
    assert_failed(admission, result)
    assert result["exit_code"] is None
    assert admission.calls == []
