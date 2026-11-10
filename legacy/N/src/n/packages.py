from __future__ import annotations

import gzip
import hashlib
import re
import shutil
import tempfile
from pathlib import Path

import networkx as nx
from pydantic import BaseModel, ConfigDict, field_validator

from .constructors import Codec
from .jsonio import digest, dumps, file_digest, loads, read, split_archive, write

TABLES = ("names", "levels", "expressions", "declarations", "dependency_edges")
ARTIFACTS = ("constructors.json", "terms.n", "declarations.jsonl")
PROJECT = Path(__file__).resolve().parents[1]
REGISTRY = PROJECT / "registry" / "lean4-ast.json"
COMPRESSED = ".gz"
KINDS = {
    "Lean.ConstantInfo.axiomInfo": "axiom", "Lean.ConstantInfo.defnInfo": "definition",
    "Lean.ConstantInfo.thmInfo": "theorem", "Lean.ConstantInfo.opaqueInfo": "opaque",
    "Lean.ConstantInfo.quotInfo": "quotient", "Lean.ConstantInfo.inductInfo": "inductive",
    "Lean.ConstantInfo.ctorInfo": "constructor", "Lean.ConstantInfo.recInfo": "recursor",
}


class Manifest(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)
    format: str
    name: str
    library: str
    space: str
    source_format: str
    source_sha256: str
    archive_sha256: str
    modules: list[str]
    roots: list[int]
    counts: dict[str, int]
    assumptions: list[dict]
    files: dict[str, str]
    package_sha256: str

    @field_validator("name")
    @classmethod
    def valid_name(cls, name: str) -> str:
        return validate_name(name)


def package_digest(manifest):
    return digest({key: value for key, value in manifest.items() if key != "package_sha256"})


def validate_name(name: str) -> str:
    """A package name is one portable, non-hidden path component."""
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", name):
        raise ValueError("Package name must start with a letter or number and contain only "
                         "letters, numbers, dots, underscores or hyphens")
    return name


def artifact_path(package: Path, name: str) -> tuple[Path, bool]:
    """Where an artifact is stored, and whether it is gzip-compressed.

    An artifact may be stored as ``name`` or as ``name.gz``. Its digest is always taken over
    the uncompressed text, so compression never changes a package digest."""
    plain, packed = package / name, package / (name + COMPRESSED)
    if plain.exists() and packed.exists():
        raise ValueError(f"Ambiguous artifact storage: both {name} and {name}{COMPRESSED}")
    path, compressed = (packed, True) if packed.exists() else (plain, False)
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"Missing package artifact: {name}")
    return path, compressed


def open_artifact(package: Path, name: str):
    path, compressed = artifact_path(package, name)
    if compressed:
        return gzip.open(path, "rt", encoding="utf-8")
    return path.open(encoding="utf-8")


def artifact_digest(package: Path, name: str) -> str:
    path, compressed = artifact_path(package, name)
    if not compressed:
        return file_digest(path)
    value = hashlib.sha256()
    with gzip.open(path, "rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            value.update(chunk)
    return value.hexdigest()


def stored_bytes(package: Path) -> int:
    return sum(artifact_path(package, name)[0].stat().st_size for name in ARTIFACTS) + \
        (package / "manifest.json").stat().st_size


def read_manifest(package: Path) -> dict:
    """Validate the manifest's identity without reading the potentially large artifacts."""
    if package.is_symlink() or (package / "manifest.json").is_symlink():
        raise ValueError("Package and manifest must not be symbolic links")
    if not (package / "manifest.json").is_file():
        raise ValueError("Missing package manifest")
    manifest = Manifest.model_validate(read(package / "manifest.json")).model_dump()
    if manifest["format"] != "n1.package.v1" or set(manifest["files"]) != set(ARTIFACTS):
        raise ValueError("Unknown package format or artifact set")
    if package_digest(manifest) != manifest["package_sha256"]:
        raise ValueError("Package manifest digest mismatch")
    return manifest


def validate(package: Path):
    manifest = read_manifest(package)
    for name, expected in manifest["files"].items():
        if artifact_digest(package, name) != expected:
            raise ValueError(f"Immutable package artifact changed: {name}")
    return manifest


def declarations(package: Path):
    """The package's declaration rows, in archive order."""
    with open_artifact(package, "declarations.jsonl") as rows:
        for line in rows:
            yield loads(line)


class _Writer:
    """Write text, optionally gzip-compressed, hashing the uncompressed bytes."""

    def __init__(self, path: Path, compress: bool):
        self.hash = hashlib.sha256()
        self.raw = path.open("wb")
        self.stream = (gzip.GzipFile(filename="", mode="wb", fileobj=self.raw, compresslevel=6, mtime=0)
                       if compress else self.raw)

    def write(self, text: str):
        data = text.encode()
        self.hash.update(data)
        self.stream.write(data)

    def close(self):
        if self.stream is not self.raw:
            self.stream.close()
        self.raw.close()
        return self.hash.hexdigest()


def _declaration(codec, row, encoded, fingerprint):
    tag, name, params, type_ref, payload = row
    arguments = encoded["arguments"]
    result = {
        "name": codec.names[name], "name_ref": name,
        "name_sha256": codec.reference("names", name),
        "kind": encoded["constructor"], "declaration_sha256": fingerprint,
        "type_sha256": digest({"type": codec.reference("expressions", type_ref),
                               "parameters": [codec.reference("names", ref) for ref in params]}),
        "value_sha256": codec.reference("expressions", payload[0]) if tag in (1, 2, 3) else None,
        "unsafe": arguments["payload"].get("isUnsafe", False)
                  or arguments["payload"].get("safety") == "Lean.DefinitionSafety.unsafe",
        "partial": arguments["payload"].get("safety") == "Lean.DefinitionSafety.partial",
        "axiom": tag == 0,
    }
    return result


def _collected(row, edge):
    """The names Lean's `collectAxioms` follows from a declaration (Lean/Util/CollectAxioms.lean):
    constants in its type and value (an edge's expression names), an inductive type's
    constructors, and nothing from a quotient. Mutual `all` groups are not followed. The only
    surplus is a recursor's rule right-hand sides, which name recursors of the same group."""
    tag, payload = row[0], row[4]
    if tag == 4:
        return []
    if tag == 5:
        return edge[1] + payload[3]
    return edge[1]


def _axioms(declarations, edges, rows):
    by_name = {item["name_ref"]: item for item in declarations}
    if len(by_name) != len(declarations):
        raise ValueError("Duplicate declarations")
    graph = nx.DiGraph()
    graph.add_nodes_from(by_name)
    seen = set()
    for edge in edges:
        name, expression_names, structural_names = edge
        if name in seen or name not in by_name:
            raise ValueError("Duplicate or unknown dependency source")
        seen.add(name)
        for dependency in expression_names + structural_names:
            if dependency not in by_name:
                raise ValueError(f"Dependency has no declaration: {dependency}")
        for dependency in _collected(rows[name], edge):
            graph.add_edge(name, dependency)
    if seen != set(by_name):
        raise ValueError("Dependency graph does not cover every declaration")
    condensed = nx.condensation(graph)
    axiom_names = sorted(name for name, item in by_name.items() if item["axiom"])
    bits = {name: 1 << index for index, name in enumerate(axiom_names)}
    inherited = {}
    for component in reversed(list(nx.topological_sort(condensed))):
        value = 0
        for name in condensed.nodes[component]["members"]:
            value |= bits.get(name, 0)
        for dependency in condensed.successors(component):
            value |= inherited[dependency]
        inherited[component] = value
    for item in declarations:
        value = inherited[condensed.graph["mapping"][item["name_ref"]]]
        dependencies = [name for index, name in enumerate(axiom_names) if value & (1 << index)]
        item["axiom_refs"] = dependencies
        item["axioms"] = [by_name[name]["name"] for name in dependencies]
        item["axioms_sha256"] = digest(sorted(by_name[name]["declaration_sha256"] for name in dependencies))
    return [{"name": by_name[name]["name"], "name_ref": name,
             "type_sha256": by_name[name]["type_sha256"]} for name in axiom_names]


def import_archive(source: Path, package: Path, name: str, *, compress: bool = False):
    validate_name(name)
    if package.exists() or package.is_symlink():
        raise ValueError(f"Destination already exists: {package}")
    package.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".n-import-", dir=package.parent) as temporary:
        stage = Path(temporary)
        fields = split_archive(source, stage, TABLES)
        registry = read(REGISTRY)
        codec = Codec(registry)
        counts = {}
        declarations = []
        rows = {}
        edges = []
        semantic = hashlib.sha256()
        terms = _Writer(stage / ("terms.n" + (COMPRESSED if compress else "")), compress)
        try:
            def emit(record, original=None):
                terms.write(dumps(record) + "\n")
                semantic.update((dumps(record if original is None else original) + "\n").encode())
            for key in sorted(fields):
                emit({"kind": "field", "name": key, "value": fields[key]})
            for table in TABLES:
                emit({"kind": "table", "name": table})
                count = 0
                raw_path = stage / f"{table}.jsonl"
                with raw_path.open(encoding="utf-8") as lines:
                    for line in lines:
                        raw = loads(line)
                        if table == "dependency_edges":
                            encoded = codec.transform(registry["definitions"]["DependencyEdge"], raw)
                            edges.append(raw)
                        else:
                            encoded, fingerprint = codec.row(table, raw)
                            if table == "declarations":
                                declarations.append(_declaration(codec, raw, encoded, fingerprint))
                                rows[raw[1]] = raw if raw[0] in (4, 5) else raw[:4] + [None]
                        emit({"kind": "node", "index": count, "value": encoded},
                             {"kind": "node", "index": count, "value": raw})
                        count += 1
                raw_path.unlink()
                counts[table] = count
                emit({"kind": "end", "name": table, "count": count})
        finally:
            terms_sha256 = terms.close()
        _validate_fields(codec, fields)
        assumptions = _axioms(declarations, edges, rows)
        with (stage / "declarations.jsonl").open("w", encoding="utf-8") as output:
            for item in declarations:
                output.write(dumps(item) + "\n")
        shutil.copyfile(REGISTRY, stage / "constructors.json")
        files = {f: file_digest(stage / f) for f in ARTIFACTS if f != "terms.n"}
        files["terms.n"] = terms_sha256
        manifest = {
            "format": "n1.package.v1", "name": name, "library": registry["library"],
            "space": registry["space"], "source_format": fields["format"],
            "source_sha256": file_digest(source), "archive_sha256": semantic.hexdigest(),
            "modules": fields["modules"], "roots": fields["roots"], "counts": counts,
            "assumptions": assumptions, "files": {f: files[f] for f in ARTIFACTS},
        }
        manifest["package_sha256"] = package_digest(manifest)
        write(stage / "manifest.json", manifest)
        stage.rename(package)
    return manifest


def _validate_fields(codec, fields):
    for name in ("format", "modules", "roots", "metadata_preserved"):
        if name not in fields:
            raise ValueError(f"Missing exporter field: {name}")
        codec.transform(codec.registry["top_level_fields"][name], fields[name])


def archive_records(package: Path, manifest: dict, *, positions: bool = False, spool=None):
    """Read lossless records with the same validation used by export.

    Pass the result of validate(package), and consume this iterator completely before
    accepting its output. Each item is (text seek position, encoded record, raw record,
    resolved declaration name or None). With positions=True, positions refer to
    open_artifact's text stream; otherwise they are None, avoiding tell() per export row.
    A seekable binary spool receives the exact encoded bytes at its current position;
    returned positions then refer to that spool.
    The complete stream must match the manifest's counts, archive and artifact digests.
    """
    with open_artifact(package, "constructors.json") as stream:
        codec = Codec(loads(stream.read()), fingerprints=False)
    fields, counts = {}, {}
    semantic = hashlib.sha256()
    artifact = hashlib.sha256()
    table, index, table_number = None, 0, 0
    spool_position = spool.tell() if spool is not None else 0
    with open_artifact(package, "terms.n") as records:
        records.reconfigure(newline="")
        while True:
            position = spool_position if spool is not None else records.tell() if positions else None
            line = records.readline()
            if not line:
                break
            encoded = line.encode()
            artifact.update(encoded)
            if spool is not None:
                spool.write(encoded)
                spool_position += len(encoded)
            record = loads(line)
            if not isinstance(record, dict):
                raise ValueError("An N1 record must be an object")
            kind, original, name = record.get("kind"), record, None
            if kind == "field" and table is None and table_number == 0:
                if set(record) != {"kind", "name", "value"} or record["name"] in fields:
                    raise ValueError("Duplicate or malformed field record")
                fields[record["name"]] = record["value"]
            elif kind == "table" and table is None:
                if set(record) != {"kind", "name"} or table_number >= len(TABLES) or record["name"] != TABLES[table_number]:
                    raise ValueError("Unexpected table order")
                table, index = record["name"], 0
            elif kind == "node" and table is not None:
                if set(record) != {"kind", "index", "value"} or type(record["index"]) is not int or record["index"] != index:
                    raise ValueError("Invalid node index")
                if table == "dependency_edges":
                    raw = codec.transform(codec.registry["definitions"]["DependencyEdge"], record["value"], decode=True)
                else:
                    raw, _ = codec.row(table, record["value"], decode=True)
                    if table == "declarations":
                        name = codec.names[raw[1]]
                original = {"kind": "node", "index": index, "value": raw}
                index += 1
            elif kind == "end" and table is not None:
                if record != {"kind": "end", "name": table, "count": index}:
                    raise ValueError("Table length mismatch")
                counts[table] = index
                table, table_number = None, table_number + 1
            else:
                raise ValueError("Invalid N1 record sequence")
            semantic.update((dumps(original) + "\n").encode())
            yield position, record, original, name
    if table is not None or table_number != len(TABLES):
        raise ValueError("Truncated N1 tables")
    _validate_fields(codec, fields)
    if (counts != manifest["counts"] or fields["modules"] != manifest["modules"]
            or fields["roots"] != manifest["roots"]
            or semantic.hexdigest() != manifest["archive_sha256"]
            or artifact.hexdigest() != manifest["files"]["terms.n"]):
        raise ValueError("Reconstructed archive differs from the imported archive")


def export_archive(package: Path, destination: Path):
    manifest = validate(package)
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=destination.parent,
                                     delete=False) as output:
        temporary = Path(output.name)
        try:
            output.write("{")
            separator = ""
            for _, record, original, _ in archive_records(package, manifest):
                if record["kind"] == "field":
                    output.write(separator + dumps(record["name"]) + ":" + dumps(record["value"]))
                    separator = ","
                elif record["kind"] == "table":
                    output.write(separator + dumps(record["name"]) + ":[")
                elif record["kind"] == "node":
                    output.write(("," if record["index"] else "") + dumps(original["value"]))
                else:
                    output.write("]")
                    separator = ","
            output.write("}\n")
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    temporary.replace(destination)
    return manifest


def search(package: Path, query: str, limit: int = 30):
    validate(package)
    results = []
    for item in declarations(package):
        if query.casefold() in item["name"].casefold():
            results.append(item)
            if len(results) >= limit:
                break
    return results
