from __future__ import annotations

import hashlib
import sys
from pathlib import Path

import ijson
import simplejson as json

sys.set_int_max_str_digits(0)
# The constructor codec recurses about five frames per level of nested Lean `Syntax` metadata.
sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))


def dumps(value) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                      use_decimal=True, allow_nan=False)


def loads(value):
    def unique(pairs):
        result = {}
        for key, item in pairs:
            if key in result:
                raise ValueError(f"Duplicate JSON key: {key}")
            result[key] = item
        return result
    return json.loads(value, use_decimal=True, object_pairs_hook=unique)


def read(path: Path):
    return loads(path.read_text(encoding="utf-8"))


def write(path: Path, value):
    path.write_text(dumps(value) + "\n", encoding="utf-8")


def digest(value) -> str:
    return hashlib.sha256(dumps(value).encode()).hexdigest()


def file_digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_value(events, first):
    event, value = first
    if event not in ("start_map", "start_array"):
        if event in ("end_map", "end_array", "map_key"):
            raise ValueError("Malformed JSON value")
        return value
    builder = ijson.common.ObjectBuilder()
    stack = []
    while True:
        if event == "start_map":
            stack.append(set())
        elif event == "start_array":
            stack.append(None)
        elif event == "map_key":
            if value in stack[-1]:
                raise ValueError(f"Duplicate JSON key: {value}")
            stack[-1].add(value)
        elif event in ("end_map", "end_array"):
            stack.pop()
        builder.event(event, value)
        if not stack:
            return builder.value
        event, value = next(events)


def split_archive(source: Path, destination: Path, tables: tuple[str, ...]):
    fields = {}
    seen = set()
    with source.open("rb") as stream:
        events = iter(ijson.basic_parse(stream))
        if next(events) != ("start_map", None):
            raise ValueError("Archive must be a JSON object")
        for event, value in events:
            if event == "end_map":
                break
            if event != "map_key" or value in seen:
                raise ValueError(f"Invalid or duplicate archive field: {value}")
            name = value
            seen.add(name)
            first = next(events)
            if name in tables:
                if first != ("start_array", None):
                    raise ValueError(f"{name} must be an array")
                with (destination / f"{name}.jsonl").open("w", encoding="utf-8") as output:
                    for first in events:
                        if first == ("end_array", None):
                            break
                        output.write(dumps(read_value(events, first)) + "\n")
            else:
                fields[name] = read_value(events, first)
        if next(events, None) is not None:
            raise ValueError("Trailing archive data")
    if not set(tables) <= seen:
        raise ValueError(f"Missing archive tables: {set(tables) - seen}")
    return fields
