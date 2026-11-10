"""Read-only, bounded views of the package's lossless syntax graph."""
from __future__ import annotations

import tempfile
from array import array
from enum import Enum
from pathlib import Path
from typing import Annotated

import typer

from . import packages
from .jsonio import dumps, file_digest, loads


class Part(str, Enum):
    type = "type"
    value = "value"


def references(value) -> set[str]:
    pending, found = [value], set()
    while pending:
        item = pending.pop()
        if isinstance(item, dict):
            if set(item) == {"ref"}:
                found.add(item["ref"])
            else:
                pending.extend(item.values())
        elif isinstance(item, list):
            pending.extend(item)
    return found


def inspect(package: Path, declaration: str, *, part: str = "type", depth: int = 1,
            max_nodes: int = 64, max_bytes: int = 1_048_576) -> dict:
    """Validate the entire archive and inspect a bounded graph from a temporary byte spool."""
    if part not in {"type", "value"}:
        raise ValueError("Tree part must be type or value")
    if not 0 <= depth <= 32 or not 1 <= max_nodes <= 10_000 or max_bytes < 256:
        raise ValueError("Use depth 0–32, max-nodes 1–10000, and max-bytes at least 256")
    manifest = packages.validate(package)
    if manifest["files"]["constructors.json"] != file_digest(packages.REGISTRY):
        raise ValueError("Tree inspection requires this adapter's Lean constructor registry")
    summaries = [item for item in packages.declarations(package) if item.get("name") == declaration]
    if len(summaries) != 1:
        raise ValueError(f"Expected one declaration named {declaration!r}; found {len(summaries)}")
    summary = summaries[0]
    with tempfile.TemporaryFile() as records:
        return _inspect(package, manifest, summary, declaration, part, depth, max_nodes, max_bytes, records)


def _inspect(package, manifest, summary, declaration, part, depth, max_nodes, max_bytes, records):
    offsets = {name: array("Q") for name in packages.TABLES}
    selected, table = None, None
    for position, record, _, name in packages.archive_records(package, manifest, spool=records):
        if record["kind"] == "table":
            table = record["name"]
        elif record["kind"] == "end":
            offsets[table].append(position)
        elif record["kind"] == "node":
            offsets[table].append(position)
            if name == declaration:
                if selected is not None:
                    raise ValueError(f"Duplicate declaration in syntax graph: {declaration}")
                selected = record["value"]
    if selected is None:
        raise ValueError(f"Declaration index disagrees with syntax graph: {declaration}")
    arguments = selected["arguments"]
    if (selected["constructor"] != summary["kind"]
            or arguments["name"] != {"ref": f"names/{summary['name_ref']}"}):
        raise ValueError(f"Declaration index disagrees with syntax graph: {declaration}")
    root = arguments["type"] if part == "type" else arguments["payload"].get("value")
    if root is None:
        raise ValueError(f"{declaration} has no value expression ({selected['constructor']})")
    result = {"format": "n1.tree.v1", "package": manifest["name"],
              "package_sha256": manifest["package_sha256"], "archive_sha256": manifest["archive_sha256"],
              "terms_sha256": manifest["files"]["terms.n"], "library": manifest["library"],
              "space": manifest["space"], "declaration": declaration, "declaration_node": selected,
              "part": part, "root": root, "nodes": [], "unexpanded": [],
              "limits": {"depth": depth, "max_nodes": max_nodes, "max_bytes": max_bytes},
              "status": "syntax inspected; no proof checking performed"}
    nodes, wanted = {}, {root["ref"]}
    output_bytes = len(dumps(result).encode())

    def position(ref):
        try:
            table, index = ref.split("/")
            index = int(index)
            if not 0 <= index < len(offsets[table]) - 1:
                raise IndexError(index)
            return offsets[table][index]
        except (ValueError, KeyError, IndexError) as error:
            raise ValueError(f"Invalid syntax reference: {ref}") from error

    for level in range(depth + 1):
        next_refs = set()
        for ref in sorted(wanted - nodes.keys(), key=position):
            if len(nodes) == max_nodes:
                break
            start = position(ref)
            table, index = ref.split("/")
            end = offsets[table][int(index) + 1]
            records.seek(start)
            record = loads(records.read(end - start).decode("utf-8"))
            node = {"ref": ref, "value": record["value"]}
            output_bytes += len(dumps(node).encode()) + 1
            if output_bytes > max_bytes:
                raise ValueError("Tree output exceeds --max-bytes; lower --depth/--max-nodes "
                                 "or explicitly raise --max-bytes. Metadata is never silently truncated")
            nodes[ref] = node
            next_refs.update(references(record["value"]))
        if level == depth or len(nodes) == max_nodes:
            break
        wanted = next_refs
    result["nodes"] = list(nodes.values())
    result["unexpanded"] = sorted(set().union(*(references(n["value"]) for n in nodes.values())) - nodes.keys())
    result["complete"] = not result["unexpanded"]
    if len(dumps(result).encode()) > max_bytes:
        raise ValueError("Tree output exceeds --max-bytes; explicitly raise the limit")
    if packages.read_manifest(package) != manifest or packages.artifact_digest(package, "terms.n") != manifest["files"]["terms.n"]:
        raise ValueError("Package changed while inspecting its syntax graph")
    return result


def register(app: typer.Typer):
    @app.command("tree")
    def tree_command(
        package: Annotated[Path, typer.Argument(exists=True, file_okay=False)],
        declaration: Annotated[str, typer.Argument(help="Exact declaration name in the package.")],
        part: Annotated[Part, typer.Option(help="Inspect the type or proof/definition value.")] = Part.type,
        depth: Annotated[int, typer.Option(min=0, max=32, help="Reference edges to expand; zero shows only the root.")] = 1,
        max_nodes: Annotated[int, typer.Option(min=1, max=10_000)] = 64,
        max_bytes: Annotated[int, typer.Option(min=256, help="Maximum compact JSON bytes; oversized metadata is an error.")] = 1_048_576,
    ):
        """Inspect exact N1 constructors; remaining children stay as table references."""
        from . import cli
        cli.guarded(lambda: cli.emit(inspect(package, declaration, part=part.value, depth=depth,
                                            max_nodes=max_nodes, max_bytes=max_bytes)))
