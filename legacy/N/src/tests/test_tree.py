"""Lossless bounded graph inspection; synthetic packages, no Lean process."""
import gzip
import io
import json

import pytest
from typer.testing import CliRunner

from n import packages, tree
from n.cli import app
from n.constructors import Codec
from n.jsonio import loads, read, write


def encoded_node(package, table, index):
    current = None
    with packages.open_artifact(package, "terms.n") as stream:
        for line in stream:
            record = loads(line)
            if record["kind"] == "table":
                current = record["name"]
            if record["kind"] == "node" and current == table and record["index"] == index:
                return record["value"]
    raise AssertionError("missing synthetic node")


def rebind(package):
    manifest = read(package / "manifest.json")
    manifest["files"]["terms.n"] = packages.artifact_digest(package, "terms.n")
    manifest["package_sha256"] = packages.package_digest(manifest)
    write(package / "manifest.json", manifest)


def test_type_root_is_exact_and_depth_zero_keeps_references(package):
    view = tree.inspect(package, "id", depth=0)
    manifest = packages.validate(package)
    assert view["package_sha256"] == manifest["package_sha256"]
    assert view["terms_sha256"] == manifest["files"]["terms.n"]
    assert view["root"] == {"ref": "expressions/4"}
    assert view["nodes"] == [{"ref": "expressions/4", "value": encoded_node(package, "expressions", 4)}]
    assert set(view["unexpanded"]) == {"names/1", "expressions/0", "expressions/3"}
    assert not view["complete"]


def test_metadata_and_duplicate_keys_are_retained_without_reencoding(package):
    view = tree.inspect(package, "useAx", part="value", depth=0)
    assert view["root"] == {"ref": "expressions/8"}
    assert view["nodes"][0]["value"] == encoded_node(package, "expressions", 8)
    text = json.dumps(view, ensure_ascii=False)
    assert "source text" in text and "kept" in text
    assert "Lean.SourceInfo.original" in text and "Lean.SourceInfo.synthetic" in text


def test_max_nodes_bounds_shared_graph_without_losing_references(package):
    view = tree.inspect(package, "id", depth=32, max_nodes=2)
    assert len(view["nodes"]) == 2
    assert len({node["ref"] for node in view["nodes"]}) == 2
    assert view["unexpanded"] and not view["complete"]
    complete = tree.inspect(package, "id", depth=32, max_nodes=64)
    assert complete["complete"] and not complete["unexpanded"]


def test_compressed_storage_has_identical_view(package, source, tmp_path):
    packed = tmp_path / "packed"
    packages.import_archive(source, packed, "synthetic", compress=True)
    assert tree.inspect(packed, "useAx", part="value", depth=3) == tree.inspect(package, "useAx", part="value", depth=3)


@pytest.mark.parametrize("declaration,part,message", [
    ("missing", "type", "Expected one declaration"),
    ("ax", "value", "has no value expression"),
    ("id", "proof", "Tree part must be type or value"),
])
def test_precise_selection_errors(package, declaration, part, message):
    with pytest.raises(ValueError, match=message):
        tree.inspect(package, declaration, part=part)


def test_oversized_metadata_is_an_error_not_silent_truncation(package):
    before = (package / "terms.n").read_bytes()
    with pytest.raises(ValueError, match="max-bytes"):
        tree.inspect(package, "useAx", part="value", max_bytes=256)
    assert (package / "terms.n").read_bytes() == before


@pytest.mark.parametrize("change,message", [
    (lambda rows: rows.pop(), "Truncated N1 tables"),
    (lambda rows: rows.__setitem__(5, {"kind": "node", "index": 17, "value": {}}), "Invalid node index"),
    (lambda rows: rows.__setitem__(5, []), "record must be an object"),
])
def test_rebound_malformed_stream_fails_both_view_and_export(package, tmp_path, change, message):
    rows = [loads(line) for line in (package / "terms.n").read_text().splitlines()]
    change(rows)
    (package / "terms.n").write_text("".join(json.dumps(row) + "\n" for row in rows))
    rebind(package)
    for action in (lambda: tree.inspect(package, "id"),
                   lambda: packages.export_archive(package, tmp_path / "output.json")):
        with pytest.raises(ValueError, match=message):
            action()
    assert not (tmp_path / "output.json").exists()


def test_unbound_artifact_change_is_rejected(package):
    with (package / "terms.n").open("a") as stream:
        stream.write("\n")
    with pytest.raises(ValueError, match="Immutable package artifact changed"):
        tree.inspect(package, "id")


def test_cli_outputs_json_without_checking_or_writing(package):
    before = {str(p): p.read_bytes() for p in package.iterdir() if p.is_file()}
    result = CliRunner().invoke(app, ["tree", str(package), "useAx", "--part", "value", "--depth", "0"])
    assert result.exit_code == 0, result.output
    view = json.loads(result.stdout)
    assert view["format"] == "n1.tree.v1" and view["root"] == {"ref": "expressions/8"}
    assert "no proof checking" in view["status"]
    assert {str(p): p.read_bytes() for p in package.iterdir() if p.is_file()} == before


@pytest.mark.parametrize("newline", [b"\n", b"\r\n", b"\r"])
@pytest.mark.parametrize("compressed", [False, True])
def test_raw_reader_and_export_preserve_line_endings(source, tmp_path, newline, compressed):
    source.write_text(source.read_text().replace("source text", "source λ 🌿"))
    package = tmp_path / "unicode"
    packages.import_archive(source, package, "unicode", compress=compressed)
    expected = tree.inspect(package, "useAx", part="value", depth=3)
    path, _ = packages.artifact_path(package, "terms.n")
    raw = gzip.decompress(path.read_bytes()) if compressed else path.read_bytes()
    raw = raw.replace(b"\n", newline)
    path.write_bytes(gzip.compress(raw) if compressed else raw)
    rebind(package)
    output = tmp_path / "export.json"
    packages.export_archive(package, output)
    assert loads(output.read_text()) == loads(source.read_text())
    actual = tree.inspect(package, "useAx", part="value", depth=3)
    for key in ("package_sha256", "terms_sha256"):
        expected.pop(key)
        actual.pop(key)
    assert actual == expected
    spool = io.BytesIO()
    list(packages.archive_records(package, packages.validate(package), spool=spool))
    assert spool.getvalue() == raw


@pytest.mark.parametrize("reference,message", [
    ("expressions/5", "forward reference"),
    ("expressions/6", "forward reference"),
    ("expressions/01", "Noncanonical reference"),
    ("names/1", "Invalid reference"),
])
def test_decoder_still_rejects_invalid_references(package, reference, message):
    rows = [loads(line) for line in (package / "terms.n").read_text().splitlines()]
    for record in rows:
        if record.get("kind") == "node" and record["value"].get("constructor") == "Lean.Expr.lam":
            record["value"]["arguments"]["body"] = {"ref": reference}
            break
    (package / "terms.n").write_text("".join(json.dumps(row) + "\n" for row in rows))
    rebind(package)
    with pytest.raises(ValueError, match=message):
        tree.inspect(package, "id")


def test_decode_does_not_compute_unused_structural_fingerprints(package, monkeypatch):
    def forbidden(*args, **kwargs):
        raise AssertionError("Decode validation does not consume structural fingerprints")
    monkeypatch.setattr(Codec, "structural", forbidden)
    assert tree.inspect(package, "id", depth=32)["complete"]


def test_tree_never_seeks_or_tells_in_compressed_source(source, tmp_path, monkeypatch):
    package = tmp_path / "packed"
    packages.import_archive(source, package, "packed", compress=True)
    expected = tree.inspect(package, "useAx", part="value", depth=3)
    original = packages.open_artifact

    class ForwardOnly:
        def __init__(self, stream):
            self.stream = stream

        def __enter__(self):
            return self

        def __exit__(self, *args):
            self.stream.close()

        def __getattr__(self, name):
            if name in {"tell", "seek"}:
                raise AssertionError("The compressed source must be read sequentially")
            return getattr(self.stream, name)

    def open_artifact(path, name):
        stream = original(path, name)
        return ForwardOnly(stream) if name == "terms.n" else stream

    monkeypatch.setattr(packages, "open_artifact", open_artifact)
    assert tree.inspect(package, "useAx", part="value", depth=3) == expected


def test_schema_valid_rebound_mutation_still_fails_semantic_digest(package):
    path = package / "terms.n"
    path.write_text(path.read_text().replace("Lean.BinderInfo.default", "Lean.BinderInfo.implicit"))
    rebind(package)
    with pytest.raises(ValueError, match="Reconstructed archive differs"):
        tree.inspect(package, "id")


def test_changes_after_validation_cannot_be_bound_to_old_digest(package, monkeypatch):
    original = packages.archive_records

    def changing(*args, **kwargs):
        yield from original(*args, **kwargs)
        path = package / "terms.n"
        path.write_text(path.read_text().replace("Lean.BinderInfo.default", "Lean.BinderInfo.implicit"))

    monkeypatch.setattr(packages, "archive_records", changing)
    with pytest.raises(ValueError, match="changed while inspecting"):
        tree.inspect(package, "id")
