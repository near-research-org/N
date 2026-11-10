"""Load the retained native N1 modules without copying their implementations."""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib.util
import io
import json
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[2]
CATALOG = Path(__file__).with_name("modules.json")
_loaded: dict[tuple[str, str], ModuleType] = {}


def _digest(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def _json_bytes(value) -> bytes:
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def list_modules() -> list[dict]:
    return json.loads(CATALOG.read_text())["modules"]


def describe(module_id: str) -> dict:
    for entry in list_modules():
        if module_id in (entry["id"], f"{entry['id']}@{entry['version']}"):
            return entry
    raise ValueError(f"Unknown native module: {module_id}")


def verify_sources(module_id: str) -> dict:
    entry = describe(module_id)
    for source in entry["sources"]:
        path = (ROOT / source["path"]).resolve()
        if not path.is_relative_to(ROOT):
            raise ValueError(f"Source is outside the repository: {source['path']}")
        if _digest(path.read_bytes()) != source["sha256"]:
            raise ValueError(f"Native module source changed: {source['path']}")
    return {"module": f"{entry['id']}@{entry['version']}",
            "manifest_sha256": _digest(_json_bytes(entry)),
            "source_sha256": {s["path"]: s["sha256"] for s in entry["sources"]}}


def load_module(module_id: str) -> ModuleType:
    receipt = verify_sources(module_id)
    entry = describe(module_id)
    key = (entry["id"], receipt["manifest_sha256"])
    if key not in _loaded:
        spec = importlib.util.spec_from_file_location(
            "_n1_native_" + entry["id"].replace(".", "_"), ROOT / entry["python"])
        if spec is None or spec.loader is None:
            raise ImportError(f"Cannot load {entry['python']}")
        module = importlib.util.module_from_spec(spec)
        with contextlib.redirect_stdout(io.StringIO()):
            spec.loader.exec_module(module)
        _loaded[key] = module
    return _loaded[key]


def _document(document: dict | None) -> dict:
    if document is not None:
        return document
    return json.loads((ROOT / describe("n1.placement")["records"]).read_text())


def check_records(document: dict | None = None) -> dict:
    checker = load_module("n1.placement")
    document = _document(document)
    checked = checker.check(document)
    records = [{"name": r["name"], "kind": r["kind"],
                "status": "conditional" if r["holes"] else "placement-checked",
                "left": checker.draw(r["a"]), "right": checker.draw(r["b"]),
                "holes": [{"name": name, "before": checker.draw(a), "after": checker.draw(b)}
                          for name, (a, b) in r["holes"].items()]}
               for r in checked]
    return {"format": "n1.native-check.v1", **verify_sources("n1.placement"),
            "input_sha256": _digest(_json_bytes(document)),
            "status": "conditional" if any(r["holes"] for r in records) else "placement-checked",
            "records": records,
            "lean": {"status": "not-run", "certificate_sha256": _digest(checker.emit(checked).encode())}}


def emit_records(document: dict | None = None) -> str:
    checker = load_module("n1.placement")
    return checker.emit(checker.check(_document(document)))


def normalize(text: str) -> str:
    checker = load_module("n1.placement")
    return checker.draw(checker.canonical(checker.parse(text)))


def from_number(number: int) -> str:
    if type(number) is not int or number < 1:
        raise ValueError("A flower count must be a positive integer")
    return load_module("n1.flowers").flower(number)


def to_number(text: str) -> int:
    flower = normalize(text)
    return int(load_module("n1.flowers").number(flower))


def merge(left: str, right: str) -> str:
    left, right = normalize(left), normalize(right)
    flowers = load_module("n1.flowers")
    return normalize("(" + "".join(flowers.petals(left) + flowers.petals(right)) + ")")


def wrap(text: str) -> str:
    return "(" + normalize(text) + ")"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("list")
    describe_parser = commands.add_parser("describe")
    describe_parser.add_argument("module")
    for name in ("check", "emit"):
        sub = commands.add_parser(name)
        sub.add_argument("--records", type=Path)
    commands.add_parser("flower").add_argument("number", type=int)
    for name in ("number", "normalize", "wrap"):
        commands.add_parser(name).add_argument("flower")
    merge_parser = commands.add_parser("merge")
    merge_parser.add_argument("left")
    merge_parser.add_argument("right")
    args = parser.parse_args()
    try:
        if args.command == "list":
            result = list_modules()
        elif args.command == "describe":
            result = {**describe(args.module), "source_verification": verify_sources(args.module)}
        elif args.command in ("check", "emit"):
            document = json.loads(args.records.read_text()) if args.records else None
            result = check_records(document) if args.command == "check" else emit_records(document)
        elif args.command == "flower":
            result = from_number(args.number)
        elif args.command == "merge":
            result = merge(args.left, args.right)
        else:
            operation = {"number": to_number, "normalize": normalize, "wrap": wrap}[args.command]
            result = operation(args.flower)
        print(result if isinstance(result, str) else json.dumps(result, ensure_ascii=False, indent=2))
    except (ValueError, OSError, ImportError, RecursionError) as error:
        parser.exit(1, f"native module rejected: {error}\n")


if __name__ == "__main__":
    main()
