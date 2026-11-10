"""Source-linked N1 statements, separate from verified packages and registry admission.

The content digest binds the recorded citation and N1 text; it does not authenticate
the cited publication or certify that the N1 vocabulary expresses its mathematics.
All mathematical declarations remain targets, including reported source theorems.
"""
from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from pathlib import Path
from typing import Annotated, Literal
from urllib.parse import urlsplit

from pydantic import BaseModel, ConfigDict, Field, field_validator

from . import packages
from .jsonio import digest, dumps, file_digest, loads, read

FORMAT = "n1.source.v1"
MANIFEST = "source.json"
Text = Annotated[str, Field(min_length=1)]


class Record(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)


class Citation(Record):
    url: Text
    title: Text
    authors: Annotated[list[Text], Field(min_length=1)]
    version: Text

    @field_validator("url")
    @classmethod
    def public_url(cls, value):
        parsed = urlsplit(value)
        if parsed.scheme not in ("https", "http") or not parsed.hostname or parsed.username or parsed.password:
            raise ValueError("Citation must be an HTTP(S) URL without credentials")
        return value


class Declaration(Record):
    module: Text
    name: Text
    status: Literal["definition", "source-theorem", "conjecture"]
    source: Annotated[int, Field(ge=0)]
    locator: Text
    meaning: Text


class Metadata(Record):
    name: Text
    status: Literal["source-only", "formal-import-pending"]
    provenance: Annotated[list[Citation], Field(min_length=1)]
    modules: Annotated[list[Text], Field(min_length=1)]
    declarations: Annotated[list[Declaration], Field(min_length=1)]
    dictionary: dict[Text, Text]

    @field_validator("name")
    @classmethod
    def package_name(cls, value):
        return packages.validate_name(value)


def _file(directory: Path, name: str) -> Path:
    if (not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.-]*\.n", name) or ".." in name):
        raise ValueError(f"Invalid source module filename: {name}")
    path = directory / name
    if directory.is_symlink() or not directory.is_dir() or path.is_symlink() or not path.is_file():
        raise ValueError(f"Source module must be a regular file: {path}")
    return path


def _metadata(value: dict) -> dict:
    data = Metadata.model_validate(value).model_dump()
    if len(set(data["modules"])) != len(data["modules"]):
        raise ValueError("Duplicate source module")
    seen = set()
    modules = {Path(name).stem for name in data["modules"]}
    for declaration in data["declarations"]:
        key = (declaration["module"], declaration["name"])
        if key in seen:
            raise ValueError("Duplicate source declaration")
        seen.add(key)
        if declaration["module"] not in modules:
            raise ValueError("Source declaration names an unlisted module")
        if declaration["source"] >= len(data["provenance"]):
            raise ValueError("Source declaration names an absent citation")
    return data


def _payload(directory: Path, manifest: dict) -> dict:
    if not isinstance(manifest, dict) or not isinstance(manifest.get("modules"), dict):
        raise ValueError("Malformed source manifest")
    if manifest.get("format") != FORMAT:
        raise ValueError("Unknown source manifest format")
    data = {key: value for key, value in manifest.items() if key not in ("format", "version", "source_sha256")}
    data["modules"] = list(manifest["modules"])
    metadata = _metadata(data)
    expected = digest({key: value for key, value in manifest.items() if key not in ("version", "source_sha256")})
    if manifest.get("source_sha256") != expected or manifest.get("version") != "sha256:" + expected:
        raise ValueError("Source manifest version digest mismatch")
    listed = set(metadata["modules"])
    if {p.name for p in directory.glob("*.n")} != listed:
        raise ValueError("Source directory contains unlisted or missing N1 modules")
    texts = {}
    for name, expected in manifest["modules"].items():
        path = _file(directory, name)
        text = path.read_text(encoding="utf-8")
        if file_digest(path) != expected:
            raise ValueError(f"Source module digest mismatch: {name}")
        # Pass the same bytes checked here to the isolated parser.
        if hashlib.sha256(text.encode()).hexdigest() != expected:
            raise ValueError(f"Source module changed while reading: {name}")
        texts[name] = text
    return {"metadata": metadata, "texts": texts}


_PARSE = r'''
import json, sys
sys.path.insert(0, sys.argv[1])
from n import World
from kernel import Rejected
from serial import numeral
from syntax import FUNCTIONS, parse_module
from pathlib import Path
payload = json.load(sys.stdin)
logic = parse_module(Path(sys.argv[1], 'lib', 'logic.n').read_text(), numeral)
logical = set(logic['marks']) | set(logic.get('functions', []))
actual = set()
symbols = set()
for filename, text in sorted(payload['texts'].items()):
    FUNCTIONS.clear()
    module = parse_module(text, numeral)
    if module['name'] != Path(filename).stem:
        raise Rejected('Source filename and declared module name differ')
    if set(module['uses']) - {'logic'}:
        raise Rejected('Source-only modules may use only the standard logic vocabulary')
    world = World(quiet=True, roots=[])
    world.marks = set(module['marks']) | (logical if 'logic' in module['uses'] else set())
    world.functions = set(module.get('functions', []))
    symbols |= (set(module['marks']) | world.functions) - logical
    for item in module['items']:
        if item['kind'] != 'target':
            raise Rejected('Source-only declarations must be targets; rules and proofs are not admitted')
        key = (module['name'], item['name'])
        if key in actual:
            raise Rejected('Duplicate source target')
        actual.add(key)
        world.add(module['name'], item)
expected = {(item['module'], item['name']) for item in payload['metadata']['declarations']}
if actual != expected:
    raise Rejected('Source manifest declarations do not match N1 targets')
missing = symbols - payload['metadata']['dictionary'].keys()
if missing:
    raise Rejected('Source dictionary omits symbols: ' + ', '.join(sorted(missing)))
print(json.dumps({'targets': len(actual), 'dictionary_symbols': len(symbols)}))
'''


def _syntax(payload: dict) -> dict:
    try:
        result = subprocess.run([sys.executable, "-I", "-c", _PARSE, str(packages.PROJECT / "lang")],
                                input=dumps(payload), text=True, capture_output=True, timeout=30)
    except subprocess.TimeoutExpired as error:
        raise ValueError("Source syntax check exceeded 30 seconds") from error
    if result.returncode:
        error = result.stderr.strip().splitlines()
        raise ValueError("Source syntax check failed: " + (error[-1] if error else f"parser exited {result.returncode}"))
    return loads(result.stdout)


def _report(manifest: dict, syntax: dict | None = None) -> dict:
    return {**manifest, "integrity_checked": True, "syntax_checked": syntax is not None,
            "kernel_verified": False, "meaning_verified": False,
            "verification": "source-only: statement records, no imported proof or new axiom",
            **({"syntax": syntax} if syntax is not None else {})}


def create(directory: Path, metadata: dict) -> dict:
    """Seal cited statements after syntax checking, without entering a proof registry."""
    data = _metadata(metadata)
    manifest = {"format": FORMAT, **data, "modules": {
        name: file_digest(_file(directory, name)) for name in sorted(data["modules"])}}
    manifest["source_sha256"] = digest(manifest)
    manifest["version"] = "sha256:" + manifest["source_sha256"]
    syntax = _syntax(_payload(directory, manifest))
    target = directory / MANIFEST
    if target.exists() or target.is_symlink():
        raise ValueError("Source manifest already exists; do not silently replace a sealed version")
    with target.open("x", encoding="utf-8") as stream:
        stream.write(dumps(manifest) + "\n")
    return _report(manifest, syntax)


def _read_manifest(directory: Path) -> dict:
    target = directory / MANIFEST
    if directory.is_symlink() or target.is_symlink() or not target.is_file():
        raise ValueError("Source manifest must be a regular file")
    return read(target)


def inspect(directory: Path) -> dict:
    manifest = _read_manifest(directory)
    _payload(directory, manifest)
    return _report(manifest)


def check(directory: Path) -> dict:
    manifest = _read_manifest(directory)
    return _report(manifest, _syntax(_payload(directory, manifest)))


def register(app):
    import typer
    from .cli import emit, guarded
    source_app = typer.Typer(help="Cited N1 statements; syntax and integrity checks do not prove them.",
                            no_args_is_help=True)
    app.add_typer(source_app, name="sources")

    @source_app.command("seal")
    def seal_command(directory: Path, metadata: Path):
        """Record exact source-module digests and citation/declaration metadata."""
        guarded(lambda: emit(create(directory, read(metadata))))

    @source_app.command("show")
    def show_command(directory: Path):
        """Inspect source provenance, statement status, and file integrity."""
        guarded(lambda: emit(inspect(directory)))

    @source_app.command("check")
    def check_command(directory: Path):
        """Validate N1 targets and their vocabulary; do not prove source claims."""
        guarded(lambda: emit(check(directory)))
