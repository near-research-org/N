"""Install policy at the CLI boundary; no Lean process is launched here."""
import json

import pytest
from typer.testing import CliRunner

from n import lean, packages, trust
from n.cli import app
from n.jsonio import write

from conftest import adapter_description, environment_description, reports_for, write_reports


@pytest.fixture(autouse=True)
def private_state(monkeypatch, tmp_path):
    monkeypatch.setenv("N1_LOCAL_CHECKS", str(tmp_path / "execution-records"))


def receipt_for(package):
    audit_run, replay_run = write_reports(package, *reports_for(package))
    receipt = lean.make_receipt(package, packages.validate(package), environment_description(),
                                adapter_description(), audit_run, replay_run, "0" * 64, 0)
    write(package / "checks" / lean.RECEIPT, receipt)
    return receipt


def run(*arguments):
    return CliRunner().invoke(app, [str(argument) for argument in arguments])


def test_consistent_unsigned_receipt_requires_explicit_decision(package, tmp_path):
    receipt_for(package)
    root = tmp_path / "registry"
    refused = run("install", package, "--registry", root)
    assert refused.exit_code == 1 and "no trusted local execution" in refused.output
    assert not root.exists()
    installed = run("install", package, "--registry", root, "--trust-receipt")
    assert installed.exit_code == 0, installed.output
    assert json.loads(installed.output)["trust"]["kind"] == "explicit-producer-trust"
    shown = run("show", package)
    verification = json.loads(shown.output)["verification"]
    assert verification["receipt_consistent"]
    assert not verification["verified"] and not verification["locally_checked"]


def test_check_then_install_threads_resource_arguments(package, tmp_path, monkeypatch):
    environment = object()
    env_path = tmp_path / "environment.json"
    env_path.write_text("{}")
    calls = []

    def resolve(path):
        assert path == env_path
        return environment

    def check(path, env, **kwargs):
        assert path == package and env is environment
        calls.append(kwargs)
        receipt = receipt_for(path)
        trust.record_local_check(path, packages.validate(path), receipt)
        return receipt

    monkeypatch.setattr(lean, "resolve_environment", resolve)
    monkeypatch.setattr(lean, "check", check)
    result = run("install", package, "--registry", tmp_path / "registry", "--check",
                 "-e", env_path, "--memory-mb", "1024", "--threads", "1",
                 "--max-rss-mb", "2048", "--timeout", "30")
    assert result.exit_code == 0, result.output
    assert json.loads(result.output)["trust"]["kind"] == "local-lean-check"
    assert len(calls) == 1
    assert {k: v for k, v in calls[0].items() if k != "progress"} == {
        "memory_mb": 1024, "threads": 1, "max_rss_mb": 2048, "timeout_seconds": 30.0}
    shown = json.loads(run("show", package).output)["verification"]
    assert shown["verified"] and shown["locally_checked"] and shown["receipt_consistent"]


def test_failed_check_never_falls_back_to_install(package, tmp_path, monkeypatch):
    monkeypatch.setattr(lean, "resolve_environment", lambda _: object())
    monkeypatch.setattr(lean, "check", lambda *args, **kwargs: {
        "complete": False, "failures": ["kernel rejected"]})
    root = tmp_path / "registry"
    result = run("install", package, "--check", "--registry", root)
    assert result.exit_code == 1
    assert json.loads(result.output)["failures"] == ["kernel rejected"]
    assert not root.exists()


def test_fresh_check_and_producer_trust_are_mutually_exclusive(package, monkeypatch):
    monkeypatch.setattr(lean, "resolve_environment", lambda _: pytest.fail("must reject first"))
    result = run("install", package, "--check", "--trust-receipt")
    assert result.exit_code == 1 and "not both" in result.output
