import gzip
import json

import pytest

from n import packages
from n.jsonio import loads, read, write

from conftest import archive


def test_round_trip_reconstructs_the_archive(package, source, tmp_path):
    manifest = packages.validate(package)
    assert manifest["counts"] == {"names": 17, "levels": 4, "expressions": 16, "declarations": 9,
                                  "dependency_edges": 9}
    recovered = tmp_path / "recovered.json"
    packages.export_archive(package, recovered)
    assert loads(recovered.read_text()) == loads(source.read_text())


def test_terms_are_named_constructors(package):
    lines = [json.loads(line) for line in (package / "terms.n").read_text().splitlines()]
    nodes = [line["value"] for line in lines if line["kind"] == "node"]
    assert {"constructor": "Lean.Name.num", "arguments": {"parent": {"ref": "names/3"}, "segment": 7}} in nodes
    assert any(node.get("constructor") == "Lean.Expr.mdata" for node in nodes)
    assert any(node.get("constructor") == "Lean.ConstantInfo.recInfo" for node in nodes)


def test_compressed_storage_keeps_the_package_digest(source, package, tmp_path):
    compressed = tmp_path / "compressed" / "synthetic"
    manifest = packages.import_archive(source, compressed, "synthetic", compress=True)
    assert not (compressed / "terms.n").exists() and (compressed / "terms.n.gz").is_file()
    assert manifest == packages.validate(package)
    recovered = tmp_path / "recovered.json"
    packages.export_archive(compressed, recovered)
    assert loads(recovered.read_text()) == archive()
    assert gzip.decompress((compressed / "terms.n.gz").read_bytes()) == (package / "terms.n").read_bytes()


def test_tampered_or_ambiguous_artifacts_are_rejected(package):
    terms = package / "terms.n"
    original = terms.read_text()
    terms.write_text(original.replace('"segment":"useAx"', '"segment":"useAy"'))
    with pytest.raises(ValueError, match="artifact changed: terms.n"):
        packages.validate(package)
    terms.write_text(original)
    packages.validate(package)
    (package / "terms.n.gz").write_bytes(gzip.compress(original.encode()))
    with pytest.raises(ValueError, match="Ambiguous"):
        packages.validate(package)


def test_manifest_digest_covers_the_manifest(package):
    manifest = json.loads((package / "manifest.json").read_text())
    manifest["modules"] = ["Other"]
    (package / "manifest.json").write_text(json.dumps(manifest))
    with pytest.raises(ValueError, match="digest mismatch"):
        packages.validate(package)


@pytest.mark.parametrize("name", ["", ".", "..", "../escape", "/absolute", "a/b", r"a\b",
                                 ".hidden", "a\x00b", "a b", r"C:\absolute"])
def test_package_names_are_validated_on_import_and_read(package, source, tmp_path, name):
    destination = tmp_path / "not-created"
    with pytest.raises(ValueError, match="Package name"):
        packages.import_archive(source, destination, name)
    assert not destination.exists()
    manifest = read(package / "manifest.json")
    manifest["name"] = name
    manifest["package_sha256"] = packages.package_digest(manifest)
    write(package / "manifest.json", manifest)
    with pytest.raises(ValueError, match="Package name"):
        packages.validate(package)


def test_import_rejects_a_dangling_destination_symlink(source, tmp_path):
    destination = tmp_path / "link"
    destination.symlink_to(tmp_path / "absent", target_is_directory=True)
    with pytest.raises(ValueError, match="Destination already exists"):
        packages.import_archive(source, destination, "valid-name_1.2")
    assert destination.is_symlink() and not destination.exists()


def test_manifest_symlink_is_rejected(package, tmp_path):
    manifest = package / "manifest.json"
    outside = tmp_path / "manifest.json"
    manifest.rename(outside)
    manifest.symlink_to(outside)
    with pytest.raises(ValueError, match="symbolic links"):
        packages.validate(package)


def test_axioms_follow_lean_collect_axioms(package):
    rows = {row["name"]: row for row in packages.declarations(package)}
    assert rows["useAx"]["axioms"] == ["ax"]
    assert rows["ax"]["axioms"] == ["ax"]
    assert rows["g"]["axioms"] == ["ax"]
    # `f` shares a mutual `all` group with `g`; collectAxioms does not follow `all`.
    assert rows["f"]["axioms"] == []
    assert rows["id"]["axioms"] == [] and rows["Nat"]["axioms"] == []
    assert rows["g"]["unsafe"] and not rows["f"]["unsafe"]
    assert [a["name"] for a in packages.validate(package)["assumptions"]] == ["ax"]


@pytest.mark.parametrize("change, message", [
    (lambda a: a["expressions"].append([99, 0]), "Unknown kernel constructor tag"),
    (lambda a: a["expressions"].__setitem__(5, [6, 2, 1, 9, 0]), "forward reference"),
    (lambda a: a["levels"].append([1, 0, 0]), "Wrong arity"),
    (lambda a: a["dependency_edges"].pop(), "does not cover"),
    (lambda a: a["dependency_edges"][2][1].append(8), "Dependency has no declaration"),
    (lambda a: a.pop("metadata_preserved"), "Missing exporter field"),
    (lambda a: a.__setitem__("format", "other"), "Expected 'lean-kernel-environment-v1'"),
])
def test_malformed_archives_are_rejected(tmp_path, change, message):
    value = archive()
    change(value)
    source = tmp_path / "bad.json"
    source.write_text(json.dumps(value))
    with pytest.raises(ValueError, match=message):
        packages.import_archive(source, tmp_path / "bad", "bad")
    assert not (tmp_path / "bad").exists()


def test_duplicate_keys_are_rejected(tmp_path):
    source = tmp_path / "duplicate.json"
    text = json.dumps(archive())
    source.write_text(text[:-1] + ', "modules": ["Again"]}')
    with pytest.raises(ValueError, match="duplicate"):
        packages.import_archive(source, tmp_path / "dup", "dup")


def test_search(package):
    assert [row["name"] for row in packages.search(package, "use")] == ["useAx"]
    assert len(packages.search(package, "unit", limit=1)) == 1
