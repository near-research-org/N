"""Library selection and trust boundaries using synthetic packages and mocked Lean."""
import pytest
from typer.testing import CliRunner

from n import lean, library, packages, registry
from n.cli import app
from n.jsonio import digest, loads, read, write

from test_registry import mocked_check, unsigned_receipt


@pytest.fixture(autouse=True)
def local_state(monkeypatch, tmp_path):
    path = tmp_path / "private-local-checks"
    monkeypatch.setenv("N1_LOCAL_CHECKS", str(path))
    return path


def installed(package, tmp_path):
    unsigned_receipt(package)
    root = tmp_path / "registry"
    entry = registry.install(package, root, trust_receipt=True)
    return root, entry


def reversion(manifest):
    manifest["version"] = "sha256:" + digest({key: value for key, value in manifest.items() if key != "version"})


def test_snapshot_classifies_pins_without_copying_packages(package, source, tmp_path):
    root, entry = installed(package, tmp_path)
    second = tmp_path / "external"
    packages.import_archive(source, second, "external", compress=True)
    unsigned_receipt(second)
    external = registry.install(second, root, trust_receipt=True)
    before = set(root.rglob("*"))
    snapshot = library.snapshot(["synthetic"], [external["package_sha256"]], root)
    assert [(pin["name"], pin["kind"]) for pin in snapshot["packages"]] == [
        ("synthetic", "standard"), ("external", "third-party")]
    assert snapshot == library.snapshot([entry["package_sha256"]], ["external"], root)
    result = library.verify(snapshot, root)
    assert result["verified"] is True
    assert all(pin["trust"]["kind"] == "explicit-producer-trust" for pin in result["packages"])
    assert set(root.rglob("*")) == before


def test_snapshot_identity_ignores_install_time_but_tracks_classification(package, tmp_path):
    root, _ = installed(package, tmp_path)
    original = library.snapshot(["synthetic"], [], root)
    index = read(root / "index.json")
    index["packages"][0]["installed"] = "2099-01-01T00:00:00Z"
    write(root / "index.json", index)
    assert library.snapshot(["synthetic"], [], root) == original
    assert library.snapshot([], ["synthetic"], root)["version"] != original["version"]


@pytest.mark.parametrize("field,value", [("kind", "third-party"), ("package_sha256", "0" * 64),
                                       ("receipt_sha256", "0" * 64), ("space", "invented")])
def test_tampered_snapshot_is_rejected(package, tmp_path, field, value):
    root, _ = installed(package, tmp_path)
    snapshot = library.snapshot(["synthetic"], [], root)
    snapshot["packages"][0][field] = value
    with pytest.raises(ValueError, match="version digest mismatch"):
        library.verify(snapshot, root)


@pytest.mark.parametrize("field,value", [("receipt_sha256", "0" * 64), ("space", "invented"),
                                       ("archive_sha256", "0" * 64)])
def test_rehashing_cannot_forge_a_receipt_or_semantics(package, tmp_path, field, value):
    root, _ = installed(package, tmp_path)
    snapshot = library.snapshot(["synthetic"], [], root)
    snapshot["packages"][0][field] = value
    reversion(snapshot)
    with pytest.raises(lean.LeanError, match="differs from library snapshot"):
        library.verify(snapshot, root)


def test_snapshot_is_not_a_producer_trust_grant(package, tmp_path):
    root, _ = installed(package, tmp_path)
    snapshot = library.snapshot(["synthetic"], [], root)
    with pytest.raises(ValueError, match="not installed"):
        library.verify(snapshot, tmp_path / "other-registry")
    index = read(root / "index.json")
    index["packages"][0]["trust"] = {}
    write(root / "index.json", index)
    with pytest.raises(lean.LeanError, match="not currently admitted"):
        library.verify(snapshot, root)


def test_snapshot_verification_rechecks_installed_payload(package, tmp_path):
    root, entry = installed(package, tmp_path)
    snapshot = library.snapshot(["synthetic"], [], root)
    (root / entry["path"] / "terms.n").write_text("changed after admission\n")
    with pytest.raises(lean.LeanError, match="not currently admitted"):
        library.verify(snapshot, root)


def test_local_execution_provenance_is_rechecked(package, tmp_path, monkeypatch, local_state):
    mocked_check(package, monkeypatch)
    root = tmp_path / "registry"
    registry.install(package, root)
    snapshot = library.snapshot(["synthetic"], [], root)
    assert library.verify(snapshot, root)["packages"][0]["trust"]["kind"] == "local-lean-check"
    for record in local_state.iterdir():
        record.unlink()
    with pytest.raises(lean.LeanError, match="No matching trusted local execution"):
        library.verify(snapshot, root)


def test_selection_requires_one_explicit_version(package, source, tmp_path):
    root, first = installed(package, tmp_path)
    archive = read(source)
    archive["modules"] = ["Other"]
    write(source, archive)
    second = tmp_path / "second"
    packages.import_archive(source, second, "synthetic")
    unsigned_receipt(second)
    other = registry.install(second, root, trust_receipt=True)
    assert first["package_sha256"] != other["package_sha256"]
    with pytest.raises(ValueError, match="Ambiguous"):
        library.snapshot(["synthetic"], [], root)
    assert library.snapshot([first["package_sha256"]], [], root)["packages"][0]["package_sha256"] == first["package_sha256"]
    with pytest.raises(ValueError, match="more than once"):
        library.snapshot([first["package_sha256"]], [other["package_sha256"]], root)


def test_snapshot_pins_manifest_not_untrusted_index_metadata(package, tmp_path):
    root, _ = installed(package, tmp_path)
    original = library.snapshot(["synthetic"], [], root)
    index = read(root / "index.json")
    index["packages"][0]["library"] = "forged-library"
    index["packages"][0]["space"] = "forged-rules"
    write(root / "index.json", index)
    assert library.snapshot(["synthetic"], [], root) == original


def test_new_receipt_requires_a_new_snapshot(package, tmp_path):
    root, _ = installed(package, tmp_path)
    snapshot = library.snapshot(["synthetic"], [], root)
    receipt = read(package / "checks" / lean.RECEIPT)
    receipt["finished"] = "2099-01-01T00:00:00Z"
    write(package / "checks" / lean.RECEIPT, receipt)
    registry.install(package, root, trust_receipt=True)
    with pytest.raises(lean.LeanError, match="differs from library snapshot"):
        library.verify(snapshot, root)
    assert library.snapshot(["synthetic"], [], root)["version"] != snapshot["version"]


def test_cli_writes_then_verifies_exact_snapshot(package, tmp_path):
    root, _ = installed(package, tmp_path)
    target = tmp_path / "library.json"
    runner = CliRunner()
    result = runner.invoke(app, ["library", "snapshot", "--std", "synthetic", "--registry", str(root), "-o", str(target)])
    assert result.exit_code == 0, result.output
    manifest = read(target)
    assert manifest["packages"][0]["kind"] == "standard"
    result = runner.invoke(app, ["library", "verify", str(target), "--registry", str(root)])
    assert result.exit_code == 0, result.output
    assert loads(result.output)["verified"] is True
    manifest["packages"][0]["receipt_sha256"] = "0" * 64
    write(target, manifest)
    result = runner.invoke(app, ["library", "verify", str(target), "--registry", str(root)])
    assert result.exit_code == 1
    assert "version digest mismatch" in result.output
