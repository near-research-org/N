"""Tiny synthetic cache archives: stable inputs, honest partial status, and publication order."""

import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
from types import SimpleNamespace

import pytest


INFRA = Path(__file__).resolve().parents[1] / "cloud"
SPEC = importlib.util.spec_from_file_location("infra_lean_cache", INFRA / "lean_cache.py")
cache = importlib.util.module_from_spec(SPEC)
sys.path.insert(0, str(INFRA))
try:
    SPEC.loader.exec_module(cache)
finally:
    sys.path.remove(str(INFRA))

SOURCE_SHA = "a" * 64
TARGETS = ["@/Root", "@dependency/Dependency"]


def write_json(path, value):
    path.write_text(json.dumps(value) + "\n")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


@pytest.fixture
def inputs(tmp_path):
    root, output = tmp_path / "slice", tmp_path / "output"
    root.mkdir()
    output.mkdir()
    write_json(root / "lake-manifest.json", {"packages": [{"name": "dependency"}]})
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
    write_json(root / "n1-restoration.json", {"schema": 1, "restored": True})
    root_build = root / ".lake/build"
    dependency_build = root / ".lake/packages/dependency/.lake/build"
    for path in (root_build, dependency_build):
        (path / "lib/lean").mkdir(parents=True)
        (path / "lib/lean/Test.olean").write_bytes(b"synthetic compiled output")
    targets = tmp_path / "targets.json"
    write_json(targets, {"schema": 1, "targets": TARGETS})
    build = {"schema": 1, "status": "passed", "initial_olean_count": 0, "final_olean_count": 2,
             "results": [{"target": target, "exit_code": 0} for target in TARGETS]}
    write_json(output / "build-report.json", build)
    write_json(output / "environment.json", {
        "schema": 1, "all_requested_targets_passed": True,
        "build_report": str(output / "build-report.json"), "LEAN_PATH": str(root_build / "lib/lean")})
    return SimpleNamespace(root=root, output=output, targets=targets, build=build,
                           root_build=root_build, dependency_build=dependency_build)


@pytest.fixture
def fake_tar(monkeypatch):
    calls = []

    def run(command, *, check):
        assert check is True
        assert command[0] == "tar"
        calls.append(command)
        Path(command[command.index("-cf") + 1]).write_bytes(b"tiny completed archive")
        return SimpleNamespace(returncode=0)

    monkeypatch.setattr(cache.subprocess, "run", run)
    return calls


def create(inputs, **kwargs):
    return cache.create_cache(inputs.root, inputs.output, source_sha256=SOURCE_SHA,
                              targets_path=inputs.targets, **kwargs)


def test_full_cache_records_source_metadata_and_stable_inputs(inputs, fake_tar):
    manifest = create(inputs)
    assert manifest["schema"] == 2
    assert manifest["complete"] is True
    assert manifest["cache_completeness"] == "full"
    assert manifest["build_status"] == "passed"
    assert manifest["all_requested_targets_passed"] is True
    assert manifest["n1_roundtrip_certified"] is False
    assert manifest["failed_targets"] == manifest["unattempted_targets"] == []
    assert manifest["source_sha256"] == SOURCE_SHA
    archive = inputs.output / manifest["archive"]
    assert manifest["sha256"] == sha(archive)
    assert manifest["bytes"] == archive.stat().st_size
    assert manifest["build_report_sha256"] == sha(inputs.output / "build-report.json")
    assert manifest["targets_sha256"] == sha(inputs.targets)
    assert manifest["build_environment_sha256"] == sha(inputs.output / "environment.json")
    assert manifest["environment_sha256"] == sha(inputs.output / manifest["environment"])
    assert manifest["input_sha256"]["lean-toolchain"] == sha(inputs.root / "lean-toolchain")
    snapshot = json.loads((inputs.output / manifest["environment"]).read_text())
    assert snapshot["source_sha256"] == SOURCE_SHA
    assert snapshot["build_environment_available"] is True
    assert snapshot["input_sha256"] == manifest["input_sha256"]
    assert manifest["inputs_stable"] is True
    paths = [inputs.root / name for name in manifest["roots"]]
    assert manifest["input_snapshot_sha256"] == cache.snapshot_digest(cache.snapshot(inputs.root, paths))
    assert manifest["input_count"] > len(paths)
    assert "zstd -T2 -3" in fake_tar[0]
    assert fake_tar[0][fake_tar[0].index("-cf") + 1].endswith(".partial")
    assert not (inputs.output / "lean-cache.tar.zst.partial").exists()
    assert cache.ready_archive(inputs.output, inputs.output / "lean-cache.json")[-2:] == [
        archive, inputs.output / "lean-cache.json"]


@pytest.mark.parametrize("case", ["failed-target", "root-missing", "interrupted", "running", "missing-target", "missing-oai"])
def test_partial_cache_never_claims_all_targets_passed(inputs, fake_tar, case):
    if case in ("failed-target", "root-missing"):
        inputs.build["status"] = "failed"
        inputs.build["results"][0]["exit_code"] = 1
    elif case in ("interrupted", "running"):
        inputs.build["status"] = case
        inputs.build["results"] = inputs.build["results"][:1]
        inputs.build["error"] = "source build interrupted"
        (inputs.output / "environment.json").unlink()
    elif case == "missing-target":
        inputs.build["results"] = inputs.build["results"][:1]
    else:
        inputs.build["oai_missing_modules"] = ["OAI/Unbuilt.lean"]
    if case == "root-missing":
        shutil.rmtree(inputs.root_build)
    write_json(inputs.output / "build-report.json", inputs.build)
    manifest = create(inputs)
    assert manifest["cache_completeness"] == "partial"
    assert manifest["all_requested_targets_passed"] is False
    assert manifest["n1_roundtrip_certified"] is False
    assert "status" not in manifest
    assert manifest["build_status"] == inputs.build["status"]
    if case in ("failed-target", "root-missing"):
        assert manifest["failed_targets"] == [TARGETS[0]]
    if case in ("interrupted", "running", "missing-target"):
        assert manifest["unattempted_targets"] == [TARGETS[1]]
    if case == "root-missing":
        assert ".lake/build" not in manifest["roots"]
        assert ".lake/packages/dependency/.lake/build" in manifest["roots"]
    if case in ("interrupted", "running"):
        environment = json.loads((inputs.output / manifest["environment"]).read_text())
        assert environment["build_environment_available"] is False
        assert environment["build_environment"] is None
        assert environment["restoration"] == {"schema": 1, "restored": True}
        assert manifest["build_environment_sha256"] is None
        assert manifest["build_error"] == "source build interrupted"


@pytest.mark.parametrize("change", ["add", "delete", "replace", "metadata", "report", "targets", "new-root", "new-environment"])
def test_changing_inputs_never_get_a_completion_marker(inputs, fake_tar, monkeypatch, change):
    if change == "new-environment":
        (inputs.output / "environment.json").unlink()
    original_tar = cache.subprocess.run

    def mutate(command, **kwargs):
        result = original_tar(command, **kwargs)
        compiled = inputs.root_build / "lib/lean/Test.olean"
        if change == "add":
            compiled.with_name("Added.olean").write_bytes(b"new")
        elif change == "delete":
            compiled.unlink()
        elif change == "replace":
            replacement = inputs.root / "replacement"
            replacement.write_bytes(compiled.read_bytes())
            replacement.replace(compiled)
        elif change == "metadata":
            replacement = inputs.root / "replacement"
            metadata = inputs.root / "lean-toolchain"
            replacement.write_bytes(metadata.read_bytes())
            replacement.replace(metadata)
        elif change == "report":
            write_json(inputs.output / "build-report.json", {**inputs.build, "status": "failed"})
        elif change == "targets":
            write_json(inputs.targets, {"targets": [*TARGETS, "@new/Target"]})
        elif change == "new-root":
            path = inputs.root / ".lake/packages/new/.lake/build"
            path.mkdir(parents=True)
            (path / "New.olean").write_bytes(b"new")
        else:
            write_json(inputs.output / "environment.json", {"schema": 1})
        return result

    monkeypatch.setattr(cache.subprocess, "run", mutate)
    with pytest.raises((RuntimeError, OSError)):
        create(inputs)
    assert not (inputs.output / "lean-cache.json").exists()
    assert not (inputs.output / "lean-cache.tar.zst").exists()


def test_tar_failure_keeps_only_unfinished_archive(inputs, monkeypatch):
    def fail(command, **kwargs):
        Path(command[command.index("-cf") + 1]).write_bytes(b"unfinished")
        raise subprocess.CalledProcessError(2, command)

    monkeypatch.setattr(cache.subprocess, "run", fail)
    with pytest.raises(subprocess.CalledProcessError):
        create(inputs)
    assert (inputs.output / "lean-cache.tar.zst.partial").exists()
    assert not (inputs.output / "lean-cache.tar.zst").exists()
    assert not (inputs.output / "lean-cache.json").exists()


def test_report_cannot_change_between_parsing_and_initial_hash(inputs, fake_tar, monkeypatch):
    original_loads = cache.json.loads
    changed = False

    def mutate_after_parse(value, *args, **kwargs):
        nonlocal changed
        parsed = original_loads(value, *args, **kwargs)
        if isinstance(parsed, dict) and parsed.get("results") == inputs.build["results"] and not changed:
            changed = True
            write_json(inputs.output / "build-report.json", {**inputs.build, "status": "failed"})
        return parsed

    monkeypatch.setattr(cache.json, "loads", mutate_after_parse)
    with pytest.raises((RuntimeError, ValueError)):
        create(inputs)
    assert changed
    assert not (inputs.output / "lean-cache.json").exists()
    assert not (inputs.output / "lean-cache.tar.zst").exists()


def test_changes_during_archive_hashing_are_still_rejected(inputs, fake_tar, monkeypatch):
    original_digest = cache.digest

    def change_after_hash(path):
        result = original_digest(path)
        if path.name.endswith(".partial"):
            write_json(inputs.output / "build-report.json", {**inputs.build, "status": "failed"})
        return result

    monkeypatch.setattr(cache, "digest", change_after_hash)
    with pytest.raises(RuntimeError, match="inputs changed"):
        create(inputs)
    assert not (inputs.output / "lean-cache.json").exists()
    assert not (inputs.output / "lean-cache.tar.zst").exists()


@pytest.mark.parametrize("change", ["duplicate-request", "duplicate-result", "unrequested-result"])
def test_target_records_cannot_claim_an_ambiguous_build(inputs, fake_tar, change):
    if change == "duplicate-request":
        write_json(inputs.targets, {"targets": [TARGETS[0], TARGETS[0]]})
    else:
        extra = {"target": TARGETS[0] if change == "duplicate-result" else "@unknown/Target", "exit_code": 0}
        inputs.build["results"].append(extra)
        write_json(inputs.output / "build-report.json", inputs.build)
    with pytest.raises(ValueError):
        create(inputs)
    assert fake_tar == []


@pytest.mark.parametrize("source", [None, "", "not-a-hash", "A" * 64])
def test_cache_requires_exact_source_hash(inputs, fake_tar, source):
    with pytest.raises(ValueError, match="source archive"):
        cache.create_cache(inputs.root, inputs.output, source_sha256=source, targets_path=inputs.targets)
    assert fake_tar == []


@pytest.mark.parametrize("field", ["archive", "marker"])
def test_cache_refuses_to_replace_existing_preservation(inputs, fake_tar, field):
    path = inputs.output / ("lean-cache.tar.zst" if field == "archive" else "lean-cache.json")
    path.write_bytes(b"preserved")
    with pytest.raises(FileExistsError, match="preserve"):
        create(inputs)
    assert path.read_bytes() == b"preserved"
    assert fake_tar == []


class Recorder:
    def __init__(self, fail=()):
        self.calls = []
        self.fail = set(fail)

    def __call__(self, *paths):
        names = [path.name for path in paths]
        self.calls.append(names)
        return [name for name in names if name in self.fail]


@pytest.mark.parametrize("failed_name", ["lean-cache.tar.zst", "lean-cache-environment.json", "build-report.json"])
def test_failed_prerequisite_upload_suppresses_cache_marker(inputs, fake_tar, failed_name):
    manifest = create(inputs)
    publish = Recorder([failed_name])
    assert cache.publish_cache(inputs.output, manifest, publish) == [failed_name]
    assert all("lean-cache.json" not in call for call in publish.calls)


def test_cache_publishes_completion_marker_after_all_prerequisites(inputs, fake_tar):
    manifest = create(inputs)
    publish = Recorder()
    assert cache.publish_cache(inputs.output, manifest, publish) == []
    assert set(publish.calls[0]) == {"lean-cache.tar.zst", "lean-cache-environment.json", "build-report.json"}
    assert publish.calls[-1] == ["lean-cache.json"]


@pytest.mark.parametrize("change", ["archive-hash", "archive-missing", "metadata-hash", "metadata-missing", "incomplete", "unsafe-path"])
def test_ready_archive_rejects_invalid_completion_markers(inputs, fake_tar, change):
    manifest = create(inputs)
    marker = inputs.output / "lean-cache.json"
    if change == "archive-hash":
        archive = inputs.output / manifest["archive"]
        archive.write_bytes(b"X" * archive.stat().st_size)
    elif change == "archive-missing":
        (inputs.output / manifest["archive"]).unlink()
    elif change == "metadata-hash":
        (inputs.output / manifest["environment"]).write_text("{}")
    elif change == "metadata-missing":
        (inputs.output / manifest["build_report"]).unlink()
    else:
        manifest["complete" if change == "incomplete" else "archive"] = False if change == "incomplete" else "../escape.tar.zst"
        write_json(marker, manifest)
    with pytest.raises(ValueError):
        cache.ready_archive(inputs.output, marker)


def test_exit_upload_skips_unfinished_files_and_publishes_marker_last(inputs, fake_tar, monkeypatch):
    create(inputs)
    for name in ("unfinished.tmp", "lean-cache.tar.zst.partial", "orphan.tar.zst", ".uploaded", "worker-result.json"):
        (inputs.output / name).write_text("unfinished")
    (inputs.output / ".corpus-slots").mkdir()
    (inputs.output / ".corpus-slots/0.lock").touch()
    publish = Recorder()
    monkeypatch.setattr(cache, "Publisher", lambda _, **kwargs: publish)
    assert cache.upload_ready(inputs.output) == []
    uploaded = [name for call in publish.calls for name in call]
    assert not set(uploaded) & {"unfinished.tmp", "lean-cache.tar.zst.partial", "orphan.tar.zst", ".uploaded", "worker-result.json", "0.lock"}
    assert uploaded[-1] == "lean-cache.json"
    assert uploaded.index("lean-cache.tar.zst") < uploaded.index("lean-cache.json")


def test_exit_upload_suppresses_marker_on_archive_failure(inputs, fake_tar, monkeypatch):
    create(inputs)
    publish = Recorder(["lean-cache.tar.zst"])
    monkeypatch.setattr(cache, "Publisher", lambda _, **kwargs: publish)
    assert cache.upload_ready(inputs.output) == ["lean-cache.tar.zst"]
    assert all("lean-cache.json" not in call for call in publish.calls)


def test_exit_upload_rejects_an_invalid_package_archive(inputs, monkeypatch):
    (inputs.output / "n1-package-test.tar.zst").write_bytes(b"unfinished")
    write_json(inputs.output / "n1-package-test.json", {
        "kind": "n1-package-archive", "complete": False, "archive": "n1-package-test.tar.zst"})
    publish = Recorder()
    monkeypatch.setattr(cache, "Publisher", lambda _, **kwargs: publish)
    assert cache.upload_ready(inputs.output) == ["n1-package-test.json"]
    assert not any(name.startswith("n1-package-") for call in publish.calls for name in call)
