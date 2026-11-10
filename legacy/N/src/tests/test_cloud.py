"""`n cloud`: the reproducible source bundle, worker variables and run summaries; no AWS calls."""
import datetime
import json
import subprocess
import tarfile

import pytest
from typer.testing import CliRunner

from n import cloud
from n.cli import app

NOW = datetime.datetime(2026, 11, 5, 1, 0, 0, tzinfo=datetime.UTC)
SHA = "a" * 64


def git(repo, *args):
    subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True)


@pytest.fixture
def repo(tmp_path):
    root = tmp_path / "repo"
    for name, text in {"src/nix/flake.lock": "{}", "src/uv.lock": "lock", "src/environment/dependency-lock.json": "{}",
                       ".gitignore": "*.log\n", "src/cloud/job.sh": "#!/bin/sh\n"}.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text)
    (root / "src/cloud/job.sh").chmod(0o755)
    git(root, "init", "-q")
    git(root, "add", "-A")
    git(root, "-c", "user.email=n@example.com", "-c", "user.name=n", "commit", "-qm", "base")
    (root / "src/new.py").write_text("print(1)\n")   # untracked, not ignored: included
    (root / "run.log").write_text("ignored\n")      # ignored: left out
    (root / "src/uv.lock").write_text("changed\n")   # modified: the working-tree text is bundled
    return root


def test_bundle_is_the_working_tree_and_reproducible(repo, tmp_path):
    first = cloud.make_bundle(repo, tmp_path / "a.tar.gz")
    second = cloud.make_bundle(repo, tmp_path / "b.tar.gz")
    assert first["sha256"] == second["sha256"]
    assert (tmp_path / "a.tar.gz").read_bytes() == (tmp_path / "b.tar.gz").read_bytes()
    assert first["source_key"] == f"sources/{first['sha256']}.tar.gz"
    assert sorted(first["uncommitted"]) == ["src/new.py", "src/uv.lock"]
    with tarfile.open(tmp_path / "a.tar.gz") as bundle:
        members = {member.name: member for member in bundle.getmembers()}
        assert sorted(members) == [".gitignore", "src/cloud/job.sh", "src/environment/dependency-lock.json",
                                   "src/new.py", "src/nix/flake.lock", "src/uv.lock"]
        assert all(member.isfile() and member.uid == 0 for member in members.values())
        assert members["src/cloud/job.sh"].mode == 0o755 and members["src/new.py"].mode == 0o644
        assert bundle.extractfile("src/uv.lock").read() == b"changed\n"


def test_bundle_refuses_links_and_missing_locks(repo, tmp_path):
    (repo / "link").symlink_to("src/nix/flake.lock")
    with pytest.raises(ValueError, match="symbolic links"):
        cloud.make_bundle(repo, tmp_path / "a.tar.gz")
    (repo / "link").unlink()
    (repo / "src/uv.lock").unlink()
    with pytest.raises(ValueError, match="src/uv.lock"):
        cloud.make_bundle(repo, tmp_path / "a.tar.gz")


def variables(**changes):
    options = dict(bucket="n1-artifacts", source_sha256=SHA, run_id="mathlib-1", hours=12,
                   instance_type="r7i.16xlarge", volume_gib=500, jobs=64, max_minutes=700, now=NOW)
    return cloud.worker_variables(**(options | changes))


def test_worker_variables_carry_an_explicit_deadline():
    result = variables()
    assert result["terminate_at_utc"] == "2026-11-05T13:00:00"
    assert result["source_key"] == f"sources/{SHA}.tar.gz"
    assert result["ami_id"].startswith("ami-") and result["region"] == "us-east-1"
    assert result["availability_zone"] == ""
    assert variables(availability_zone="us-east-1a")["availability_zone"] == "us-east-1a"


@pytest.mark.parametrize("changes", [dict(hours=12.5), dict(hours=0), dict(max_minutes=715), dict(jobs=65),
                                     dict(run_id="Upper"), dict(source_sha256="abc"),
                                     dict(availability_zone="eu-west-1a")])
def test_worker_variables_reject_unsafe_values(changes):
    with pytest.raises(ValueError):
        variables(**changes)


def test_summary_reads_the_reports():
    summary = cloud.summarize({
        "worker-result.json": {"status": "passed"},
        "build-report.json": {"status": "failed", "results": [{"target": "@mathlib/Mathlib", "exit_code": 0,
                                                                "elapsed_seconds": 3.5, "log": "00.log"}]},
        "corpus-libraries-report.json": {"status": "failed", "results": [
            {"name": "mathlib", "status": "passed", "declarations_checked": 7, "commands": []},
            {"name": "PrimeCert", "status": "skipped", "error": "build targets failed"}]},
    })
    assert summary["build"]["targets"] == [{"target": "@mathlib/Mathlib", "exit_code": 0, "elapsed_seconds": 3.5}]
    assert summary["corpus_libraries"]["results"][0] == {"name": "mathlib", "status": "passed",
                                                         "declarations_checked": 7}
    assert summary["corpus_libraries"]["results"][1]["status"] == "skipped"


def test_cloud_is_a_command_group(tmp_path):
    runner = CliRunner()
    result = runner.invoke(app, ["cloud", "--help"])
    assert result.exit_code == 0
    for command in ("bundle", "tfvars", "status"):
        assert command in result.output
    options = ["cloud", "tfvars", "--bucket", "b-1", "--source-sha256", SHA, "--run-id", "r",
               "--output", str(tmp_path / "vars.json")]
    refused = runner.invoke(app, options + ["--hours", "13"])
    assert refused.exit_code != 0 and isinstance(refused.exception, ValueError)
    assert not (tmp_path / "vars.json").exists()
    written = runner.invoke(app, options + ["--hours", "6", "--max-minutes", "350"])
    assert written.exit_code == 0, written.output
    assert json.loads((tmp_path / "vars.json").read_text())["max_minutes"] == 350
