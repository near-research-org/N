"""Lightweight orchestration tests; no Lean, systemd or cloud workload runs here."""
import json
from pathlib import Path
import subprocess
import sys

import pytest

INFRA = Path(__file__).resolve().parents[1] / "cloud"
sys.path.insert(0, str(INFRA))
import check_corpus as corpus
import resources


@pytest.fixture
def bootstrap(tmp_path, monkeypatch):
    output = tmp_path / "artifacts"
    output.mkdir()
    prefix = tmp_path / "lean"
    (prefix / "lib/lean").mkdir(parents=True)
    (prefix / "lib/lean/Init.olean").write_text("compiled")
    policy = resources.policy(32768, {})
    policy_path = tmp_path / "resource-policy.json"
    policy_path.write_text(json.dumps(policy))
    monkeypatch.setenv("N1_CLOUD_BUILD", "1")
    monkeypatch.setenv("N1_RESOURCE_POLICY", str(policy_path))
    monkeypatch.setenv("N1_LEAN_MEMORY_MB", str(policy["lean_memory_mb"]))
    monkeypatch.setenv("N_LEAN", "lean")
    monkeypatch.setenv("N_LAKE", "lake")
    monkeypatch.delenv("N1_REGISTRY", raising=False)
    monkeypatch.setattr(sys, "argv", ["check_corpus.py", "--phase", "bootstrap", "--slice", str(tmp_path), "--output", str(output)])
    monkeypatch.setattr(corpus.subprocess, "check_output", lambda *a, **k: str(prefix))
    return output, policy


@pytest.mark.parametrize("failure", [None, "tar", "install"])
@pytest.mark.parametrize("registry_source", ["default", "environment", "option"])
def test_scoped_work_and_admission_preserve_only_complete_archives(bootstrap, monkeypatch, failure, registry_source):
    output, policy = bootstrap
    expected_registry = output.parent / ("registry" if registry_source == "default" else "custom-registry")
    if registry_source == "environment":
        monkeypatch.setenv("N1_REGISTRY", str(expected_registry))
    elif registry_source == "option":
        sys.argv += ["--registry", str(expected_registry)]
    scoped, published = [], []

    def scope(command, memory_mb, label):
        scoped.append((command, memory_mb, label))
        return command

    def run(command, **kwargs):
        if "import" in command:
            destination = Path(command[command.index("import") + 3])
            (destination / "checks").mkdir(parents=True)
            (destination / "checks/receipt.json").write_text(json.dumps({
                "complete": True, "verification": "source-audit-and-fresh-kernel", "declarations_checked": 1,
                "theorems_checked": 0, "axioms": [], "contains_sorryAx": False, "package": {"package_sha256": "a" * 64}}))
        if "install" in command:
            destination = Path(command[command.index("install") + 1])
            receipt_sha = corpus.digest(destination / "checks/receipt.json")
            entry = {"name": "lean-init", "package_sha256": "a" * 64, "receipt_sha256": receipt_sha,
                     "status": "installed", "path": "packages/lean-init/" + "a" * 64,
                     "verification": "source-audit-and-fresh-kernel",
                     "trust": {"format": "n1.local-execution.v1", "kind": "local-lean-check",
                               "package_sha256": "a" * 64, "receipt_sha256": receipt_sha}}
            kwargs["stdout"].write(json.dumps(entry))
            kwargs["stderr"].write("admission diagnostics")
            if failure == "install":
                return subprocess.CompletedProcess(command, 1)
        if command[0] == "tar":
            Path(command[command.index("-cf") + 1]).write_bytes(b"archive")
            if failure == "tar":
                raise subprocess.CalledProcessError(1, command)
        return subprocess.CompletedProcess(command, 0)

    def publish(*paths):
        published.extend(path.name for path in paths)
        return []

    monkeypatch.setattr(corpus, "scoped_command", scope)
    monkeypatch.setattr(corpus.subprocess, "run", run)
    monkeypatch.setattr(corpus, "Publisher", lambda *a, **k: publish)
    with pytest.raises(SystemExit) as result:
        corpus.main()
    assert result.value.code == int(failure is not None)
    assert len(scoped) == (3 if failure == "tar" else 4)
    assert all(memory_mb == policy["package_memory_mb"] for _, memory_mb, _ in scoped)
    assert scoped[0][0][0] == "uv" and "import" in scoped[0][0]
    assert "check" in scoped[1][0]
    assert "zstd -T2 -3" in scoped[2][0]
    assert scoped[2][0][scoped[2][0].index("-cf") + 1].endswith(".partial")
    report = json.loads((output / "corpus-bootstrap-report.json").read_text())
    assert report["resources"] == policy
    assert report["results"][0]["process_group_memory_mb"] == policy["package_memory_mb"]
    if failure == "tar":
        assert "n1-package-lean-init.tar.zst" not in published
        assert "n1-package-lean-init.json" not in published
        assert not (output / "n1-package-lean-init.json").exists()
    else:
        assert published.index("n1-package-lean-init.tar.zst") < published.index("n1-package-lean-init.json")
        assert report["results"][0]["archive_status"] == "passed"
        assert "install" in scoped[3][0]
        assert "--check" not in scoped[3][0] and "--trust-receipt" not in scoped[3][0]
        assert scoped[3][0][-2:] == ["--registry", str(expected_registry)]
        assert report["registry_path"] == str(expected_registry)
        admission = report["results"][0]["registry_admission"]
        assert admission["status"] == ("failed" if failure == "install" else "passed")
        assert admission["registry_path"] == str(expected_registry)
        assert (output / "corpus-bootstrap/lean-init/registry-admission.json").is_file()
        assert report["status"] == ("failed" if failure == "install" else "passed")
        if failure == "install":
            assert "Registry admission failed" in report["results"][0]["error"]
            assert report["results"][0]["verification_status"] == "passed"
        else:
            assert admission["entry"]["trust"]["kind"] == "local-lean-check"
            assert admission["entry_sha256"] == corpus.digest(output / admission["entry_artifact"])


def test_corpus_refuses_policy_oversubscription_before_work(bootstrap, monkeypatch):
    sys.argv += ["--parallel", "99"]
    with pytest.raises(SystemExit) as error:
        corpus.main()
    assert error.value.code == 2


def test_publisher_skips_unfinished_files_and_unchanged_uploaded_files(tmp_path, monkeypatch):
    monkeypatch.setenv("N1_BUCKET", "bucket")
    monkeypatch.setenv("N1_RUN_ID", "run")
    calls = []
    monkeypatch.setattr(corpus.subprocess, "run", lambda command, **kwargs: calls.append(command) or subprocess.CompletedProcess(command, 0))
    for name in ("report.json", "archive.tar.zst.partial", "state.tmp"):
        (tmp_path / name).write_text("data")
    publisher = corpus.Publisher(tmp_path)
    assert publisher(tmp_path) == []
    assert len(calls) == 1 and Path(calls[0][3]).name == "report.json"
    assert publisher(tmp_path) == []
    assert len(calls) == 1
    (tmp_path / "report.json").write_text("new report")
    assert publisher(tmp_path) == []
    assert len(calls) == 2


def test_failed_check_never_attempts_registry_admission(bootstrap, monkeypatch):
    output, _ = bootstrap
    commands = []

    def run(command, **kwargs):
        commands.append(command)
        return subprocess.CompletedProcess(command, 1 if "check" in command else 0)

    monkeypatch.setattr(corpus, "scoped_command", lambda command, *_: command)
    monkeypatch.setattr(corpus.subprocess, "run", run)
    monkeypatch.setattr(corpus, "Publisher", lambda *_: lambda *paths: [])
    with pytest.raises(SystemExit) as result:
        corpus.main()
    assert result.value.code == 1
    assert len(commands) == 2 and "import" in commands[0] and "check" in commands[1]
    report = json.loads((output / "corpus-bootstrap-report.json").read_text())
    assert report["results"][0]["registry_admission"]["status"] == "not_attempted"
    assert not (output / "corpus-bootstrap/lean-init/registry-admission.json").exists()
    assert not (output / "n1-package-lean-init.tar.zst").exists()
