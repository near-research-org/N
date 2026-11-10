"""Registry boundaries and execution provenance; all Lean runs here are mocked."""
import os
import shutil
from types import SimpleNamespace

import pytest

from n import lean, packages, registry, trust
from n.jsonio import file_digest, read, write

from conftest import adapter_description, environment_description, reports_for, write_reports


@pytest.fixture(autouse=True)
def local_state(monkeypatch, tmp_path):
    path = tmp_path / "private-local-checks"
    monkeypatch.setenv("N1_LOCAL_CHECKS", str(path))
    return path


def unsigned_receipt(package):
    """An attacker can synthesize every one of these mutually consistent files."""
    audit_run, replay_run = write_reports(package, *reports_for(package))
    receipt = lean.make_receipt(package, packages.validate(package), environment_description(),
                                adapter_description(), audit_run, replay_run, "0" * 64, 0)
    write(package / "checks" / lean.RECEIPT, receipt)
    return receipt


def mocked_check(package, monkeypatch, *, fail=False):
    audit, replay = reports_for(package)
    if fail:
        replay["complete"] = False
    calls = []

    def run(env, adapter, script, arguments, log_path, **options):
        calls.append(script)
        write(arguments[1], audit if script == "Audit.lean" else replay)
        log_path.write_text("mocked Lean process\n")
        return {"script": script, "exit_code": 0, "killed": None, "elapsed_seconds": 0,
                "peak_rss_mb": 1, "log": log_path.name, "log_sha256": file_digest(log_path)}

    monkeypatch.setattr(lean, "ensure_adapter", lambda env: SimpleNamespace(describe=adapter_description))
    monkeypatch.setattr(lean, "run_script", run)
    result = lean.check(package, SimpleNamespace(record={}, describe=environment_description))
    assert calls == ["Audit.lean", "Replay.lean"]
    return result


def test_unsigned_consistent_reports_do_not_authenticate_execution(package, tmp_path, local_state):
    unsigned_receipt(package)
    lean.verify_receipt(package)  # Consistency is distinct from execution provenance.
    with pytest.raises(lean.LeanError, match="no trusted local execution"):
        registry.install(package, tmp_path / "registry")
    assert not local_state.exists() and not (tmp_path / "registry").exists()
    entry = registry.install(package, tmp_path / "registry", trust_receipt=True)
    assert entry["trust"]["kind"] == "explicit-producer-trust"
    assert not local_state.exists()


def test_check_orchestration_records_and_reuses_exact_local_execution(package, tmp_path,
                                                                    monkeypatch, local_state):
    receipt = mocked_check(package, monkeypatch)
    manifest = packages.validate(package)
    record = trust.local_check(package, manifest, receipt)
    assert record["kind"] == "local-lean-check"
    assert local_state.stat().st_mode & 0o077 == 0
    assert all(path.stat().st_mode & 0o077 == 0 for path in local_state.iterdir())
    copied = tmp_path / "copied-package"
    shutil.copytree(package, copied)
    entry = registry.install(copied, tmp_path / "registry")
    assert entry["trust"] == record
    assert registry.install(copied, tmp_path / "registry")["status"] == "already installed"
    assert registry.entries(tmp_path / "registry", verify=True)[0]["verified_now"]
    receipt["finished"] = "2099-01-01T00:00:00Z"
    write(copied / "checks" / lean.RECEIPT, receipt)
    with pytest.raises(lean.LeanError, match="no trusted local execution"):
        registry.install(copied, tmp_path / "registry")


def test_failed_check_does_not_record_execution(package, monkeypatch, local_state):
    assert not mocked_check(package, monkeypatch, fail=True)["complete"]
    assert not local_state.exists()


@pytest.mark.parametrize("component", ["registry", "packages", "name", "digest", "index"])
@pytest.mark.parametrize("dangling", [False, True])
def test_registry_owned_symlinks_cannot_redirect_install(package, tmp_path, component, dangling):
    unsigned_receipt(package)
    root = tmp_path / "registry"
    manifest = packages.validate(package)
    digest_path = root / "packages" / manifest["name"] / manifest["package_sha256"]
    paths = {"registry": root, "packages": root / "packages", "name": digest_path.parent,
             "digest": digest_path, "index": root / "index.json"}
    link = paths[component]
    link.parent.mkdir(parents=True, exist_ok=True)
    outside = tmp_path / "outside"
    if not dangling:
        outside.mkdir()
        (outside / "sentinel").write_text("unchanged")
    link.symlink_to(outside, target_is_directory=True)
    with pytest.raises(ValueError, match="symbolic link"):
        registry.install(package, root, trust_receipt=True)
    assert link.is_symlink()
    if not dangling:
        assert list(outside.iterdir()) == [outside / "sentinel"]
        assert (outside / "sentinel").read_text() == "unchanged"
    else:
        assert not outside.exists()


@pytest.mark.parametrize("path", ["../outside", "/tmp/outside", "packages/x/../outside", r"packages\x"])
def test_index_paths_are_validated_before_use(package, tmp_path, path):
    unsigned_receipt(package)
    root = tmp_path / "registry"
    root.mkdir()
    manifest = packages.validate(package)
    write(root / "index.json", {"format": "n1.registry.v1", "packages": [
        {"name": manifest["name"], "package_sha256": manifest["package_sha256"], "path": path}]})
    with pytest.raises(ValueError, match="canonical"):
        registry.install(package, root, trust_receipt=True)
    assert not (root / "packages").exists()


@pytest.mark.parametrize("name", ["..", "../escape", "/absolute", "a/b", r"a\b", "."])
def test_registry_rejects_manifest_names_even_with_recomputed_digests(package, tmp_path, name):
    manifest = read(package / "manifest.json")
    manifest["name"] = name
    manifest["package_sha256"] = packages.package_digest(manifest)
    write(package / "manifest.json", manifest)
    with pytest.raises(ValueError, match="Package name"):
        registry.install(package, tmp_path / "registry", trust_receipt=True)
    assert not (tmp_path / "registry").exists()


def test_fixed_index_temporary_symlink_is_never_followed(package, tmp_path):
    unsigned_receipt(package)
    root = tmp_path / "registry"
    root.mkdir()
    outside = tmp_path / "outside"
    outside.write_text("unchanged")
    (root / "index.json.tmp").symlink_to(outside)
    registry.install(package, root, trust_receipt=True)
    assert outside.read_text() == "unchanged"


@pytest.mark.parametrize("node", ["directory", "fifo"])
def test_nonregular_index_is_rejected_before_writes(package, tmp_path, node):
    unsigned_receipt(package)
    root = tmp_path / "registry"
    root.mkdir()
    if node == "directory":
        (root / "index.json").mkdir()
    else:
        os.mkfifo(root / "index.json")
    with pytest.raises(ValueError, match="regular file"):
        registry.install(package, root, trust_receipt=True)
    assert not (root / "packages").exists()


@pytest.mark.parametrize("node", ["symlink-file", "symlink-directory", "dangling", "fifo"])
def test_package_tree_special_files_are_rejected(package, tmp_path, node):
    unsigned_receipt(package)
    path = package / "extra"
    if node == "fifo":
        os.mkfifo(path)
    else:
        target = tmp_path / "target"
        if node == "symlink-directory":
            target.mkdir()
        elif node == "symlink-file":
            target.write_text("external")
        path.symlink_to(target, target_is_directory=node == "symlink-directory")
    with pytest.raises(ValueError, match="symbolic link or special file"):
        registry.install(package, tmp_path / "registry", trust_receipt=True)
    assert not (tmp_path / "registry").exists()


@pytest.mark.parametrize("artifact", ["checks", "checks/receipt.json", "checks/audit.json"])
def test_lean_check_and_receipt_verification_refuse_symlinks(package, tmp_path, artifact, monkeypatch):
    unsigned_receipt(package)
    path = package / artifact
    external = tmp_path / "external"
    path.rename(external)
    path.symlink_to(external, target_is_directory=artifact == "checks")
    before = (external / "receipt.json").read_bytes() if external.is_dir() else external.read_bytes()
    with pytest.raises(lean.LeanError, match="symbolic link"):
        lean.verify_receipt(package)
    monkeypatch.setattr(lean, "ensure_adapter", lambda env: pytest.fail("must reject before building Lean"))
    with pytest.raises(lean.LeanError, match="symbolic link"):
        lean.check(package, None)
    after = (external / "receipt.json").read_bytes() if external.is_dir() else external.read_bytes()
    assert after == before


@pytest.mark.parametrize("name", ["../../../outside", "/tmp/outside"])
def test_receipt_report_names_are_checked_before_reading(package, name, monkeypatch):
    receipt = unsigned_receipt(package)
    receipt["reports"][name] = "0" * 64
    write(package / "checks" / lean.RECEIPT, receipt)
    monkeypatch.setattr(lean, "file_digest", lambda path: pytest.fail(f"unexpected report read: {path}"))
    with pytest.raises(lean.LeanError, match="does not bind every report"):
        lean.verify_receipt(package)


def test_local_execution_state_is_not_importable_from_package(package, monkeypatch):
    monkeypatch.setenv("N1_LOCAL_CHECKS", str(package / "local-checks"))
    unsigned_receipt(package)
    with pytest.raises(ValueError, match="outside the package"):
        registry.install(package, trust_receipt=True)


@pytest.mark.parametrize("node", ["symlink", "public-directory"])
def test_local_execution_state_must_be_private(package, tmp_path, local_state, node):
    receipt = unsigned_receipt(package)
    if node == "symlink":
        local_state.symlink_to(tmp_path / "absent", target_is_directory=True)
    else:
        local_state.mkdir(mode=0o755)
        local_state.chmod(0o755)
    with pytest.raises(ValueError, match="symbolic link|private"):
        trust.local_check(package, packages.validate(package), receipt)


def test_registry_verification_needs_its_local_execution_record(package, tmp_path,
                                                              monkeypatch, local_state):
    mocked_check(package, monkeypatch)
    root = tmp_path / "registry"
    registry.install(package, root)
    for path in local_state.iterdir():
        path.unlink()
    [entry] = registry.entries(root, verify=True)
    assert not entry["verified_now"] and "No matching trusted local execution" in entry["error"]


def test_install_does_not_overwrite_an_unindexed_directory(package, tmp_path):
    unsigned_receipt(package)
    manifest = packages.validate(package)
    root = tmp_path / "registry"
    destination = root / "packages" / manifest["name"] / manifest["package_sha256"]
    destination.mkdir(parents=True)
    (destination / "sentinel").write_text("unchanged")
    with pytest.raises(ValueError, match="Unindexed registry directory"):
        registry.install(package, root, trust_receipt=True)
    assert (destination / "sentinel").read_text() == "unchanged"


def test_receipt_change_during_copy_cannot_reuse_an_admission(package, tmp_path, monkeypatch):
    unsigned_receipt(package)
    original = registry._link_tree

    def copy_then_change(source, destination):
        original(source, destination)
        receipt = read(destination / "checks" / lean.RECEIPT)
        receipt["finished"] = "2099-01-01T00:00:00Z"
        write(destination / "checks" / lean.RECEIPT, receipt)

    monkeypatch.setattr(registry, "_link_tree", copy_then_change)
    with pytest.raises(lean.LeanError, match="changed while it was copied"):
        registry.install(package, tmp_path / "registry", trust_receipt=True)
    assert registry.entries(tmp_path / "registry") == []
