"""Unverified source statements cannot acquire proof status through packaging."""
import copy
from pathlib import Path

import pytest
import typer
from typer.testing import CliRunner

from n import registry, sources
from n.jsonio import digest, loads, read, write


TEXT = """module cited
uses logic
mark admissible bounded
function count
target cited.bound: |- all(imp(admissible(_0), bounded(count(_0))))
"""


@pytest.fixture
def source_package(tmp_path):
    directory = tmp_path / "cited"
    directory.mkdir()
    (directory / "cited.n").write_text(TEXT)
    metadata = {
        "name": "cited", "status": "formal-import-pending",
        "provenance": [{"url": "https://example.org/paper", "title": "Test source",
                        "authors": ["Example Author"], "version": "v1"}],
        "modules": ["cited.n"],
        "declarations": [{"module": "cited", "name": "cited.bound", "status": "source-theorem",
                          "source": 0, "locator": "Theorem 1", "meaning": "The source claims a bound for admissible inputs."}],
        "dictionary": {"admissible": "Input satisfies the stated source hypotheses.",
                       "bounded": "Value meets the bound stated in Theorem 1.",
                       "count": "The counting function defined by that source."},
    }
    return directory, metadata


def test_sealed_source_is_a_target_not_a_proof(source_package):
    directory, metadata = source_package
    sealed = sources.create(directory, metadata)
    assert sealed["format"] == "n1.source.v1"
    assert sealed["status"] == "formal-import-pending"
    assert sealed["syntax_checked"] and sealed["integrity_checked"]
    assert not sealed["kernel_verified"] and not sealed["meaning_verified"]
    assert sealed["syntax"]["targets"] == 1
    inspected = sources.inspect(directory)
    assert not inspected["syntax_checked"]
    assert inspected["declarations"][0]["status"] == "source-theorem"
    assert sources.check(directory) == sealed
    with pytest.raises(ValueError, match="already exists"):
        sources.create(directory, metadata)


def test_source_catalog_is_not_admissible_as_a_verified_package(source_package, tmp_path):
    directory, metadata = source_package
    sources.create(directory, metadata)
    with pytest.raises((ValueError, RuntimeError)):
        registry.install(directory, tmp_path / "registry", trust_receipt=True)
    assert not (tmp_path / "registry").exists()


@pytest.mark.parametrize("replacement", [
    "rule cited.bound (library): |- all(imp(admissible(_0), bounded(count(_0))))",
    "theorem cited.bound: |- imp(A, A)\nproof\n1: id {A := A}\nqed",
    "rule build (logic): |- bounded(A)\ninductive bounded by build",
])
def test_source_declarations_cannot_smuggle_rules_or_proofs(source_package, replacement):
    directory, metadata = source_package
    (directory / "cited.n").write_text(TEXT[:TEXT.index("target ")] + replacement + "\n")
    with pytest.raises(ValueError, match="must be targets"):
        sources.create(directory, metadata)
    assert not (directory / "source.json").exists()


@pytest.mark.parametrize("replacement,expected", [
    ("uses placement", "only the standard logic"),
    ("target cited.other: |- admissible(A)", "do not match"),
    ("target cited.bound: |- admissible(_0)", "loose hole"),
    ("target cited.bound: |- undeclared(A)", "not declared"),
])
def test_syntax_and_manifest_statement_coverage(source_package, replacement, expected):
    directory, metadata = source_package
    if replacement.startswith("uses"):
        text = TEXT.replace("uses logic", replacement)
    else:
        text = TEXT[:TEXT.index("target ")] + replacement + "\n"
    (directory / "cited.n").write_text(text)
    with pytest.raises(ValueError, match=expected):
        sources.create(directory, metadata)


def test_dictionary_must_cover_mathematical_vocabulary(source_package):
    directory, metadata = source_package
    del metadata["dictionary"]["count"]
    with pytest.raises(ValueError, match="dictionary omits symbols: count"):
        sources.create(directory, metadata)


def test_module_digest_and_metadata_version_are_checked(source_package):
    directory, metadata = source_package
    sources.create(directory, metadata)
    (directory / "cited.n").write_text(TEXT + "\n-- changed\n")
    with pytest.raises(ValueError, match="module digest mismatch"):
        sources.check(directory)
    (directory / "cited.n").write_text(TEXT)
    manifest = read(directory / "source.json")
    manifest["provenance"][0]["version"] = "v2"
    write(directory / "source.json", manifest)
    with pytest.raises(ValueError, match="version digest mismatch"):
        sources.inspect(directory)


def test_source_record_cannot_claim_verified_status_even_if_rehashed(source_package):
    directory, metadata = source_package
    sources.create(directory, metadata)
    manifest = read(directory / "source.json")
    manifest["status"] = "kernel-verified"
    body = {key: value for key, value in manifest.items() if key not in ("version", "source_sha256")}
    manifest["source_sha256"] = digest(body)
    manifest["version"] = "sha256:" + manifest["source_sha256"]
    write(directory / "source.json", manifest)
    with pytest.raises(ValueError, match="source-only.*formal-import-pending"):
        sources.inspect(directory)


@pytest.mark.parametrize("name", ["../cited.n", "/tmp/cited.n", "a/cited.n", "a\\cited.n"])
def test_paths_cannot_escape_source_package(source_package, name):
    directory, metadata = source_package
    metadata["modules"] = [name]
    metadata["declarations"][0]["module"] = Path(name).stem
    with pytest.raises(ValueError, match="Invalid source module filename"):
        sources.create(directory, metadata)


def test_extra_modules_and_symlinks_are_rejected(source_package, tmp_path):
    directory, metadata = source_package
    extra = directory / "unlisted.n"
    extra.write_text("module unlisted\n")
    with pytest.raises(ValueError, match="unlisted"):
        sources.create(directory, metadata)
    extra.unlink()
    original = directory / "cited.n"
    moved = tmp_path / "moved.n"
    original.rename(moved)
    original.symlink_to(moved)
    with pytest.raises(ValueError, match="regular file"):
        sources.create(directory, metadata)


@pytest.mark.parametrize("mutation", ["no-citation", "bad-citation-index", "proof-status", "duplicate-declaration"])
def test_source_provenance_and_status_are_required(source_package, mutation):
    directory, metadata = source_package
    if mutation == "no-citation":
        metadata["provenance"] = []
    elif mutation == "bad-citation-index":
        metadata["declarations"][0]["source"] = 1
    elif mutation == "proof-status":
        metadata["declarations"][0]["status"] = "proved"
    else:
        metadata["declarations"].append(copy.deepcopy(metadata["declarations"][0]))
    with pytest.raises(ValueError):
        sources.create(directory, metadata)


def test_source_cli_reports_limits(source_package):
    directory, metadata = source_package
    write(directory / "source-metadata.json", metadata)
    app = typer.Typer()
    sources.register(app)
    runner = CliRunner()
    sealed = runner.invoke(app, ["sources", "seal", str(directory), str(directory / "source-metadata.json")])
    assert sealed.exit_code == 0, sealed.output
    assert loads(sealed.output)["kernel_verified"] is False
    checked = runner.invoke(app, ["sources", "check", str(directory)])
    assert checked.exit_code == 0, checked.output
    report = loads(checked.output)
    assert report["syntax_checked"] is True and report["meaning_verified"] is False
    assert "no imported proof" in report["verification"]
