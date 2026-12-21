#!/usr/bin/env python3
"""Stdio JSON-RPC LSP bridge between host Zed and Lean 4 inside Docker (`n-dev`).

Why this exists:
- N's Lean 4.37.1 toolchain and `.lake` build artifacts (including `Verifier.olean`,
  `Sugar.olean`, `N.olean`, `StandardModel/Constants.olean`, `StandardModel/Higgs.olean`,
  `StandardModel/Photon.olean`,
  `ComputerScience/IO.olean`, `axiomAudit`, and `mathlib`) live inside the `n-dev` Docker
  container at `/workspace/N/Flake/Lean/.lake` (Docker volume `n-workspace`).
- Running `lake serve --` on the macOS host sees no root `lakefile.toml` or
  `lean-toolchain`, falls back to host elan's default toolchain, and fails with
  `unknown module prefix 'Verifier'` on `Kernel/N.lean`.
- This wrapper launches `lean --server` under `lake env` inside `n-dev` via `docker exec -i`,
  rewrites `file://` URIs and filesystem paths bidirectionally between the host
  workspace root and `/workspace/N`, and ensures `textDocument/foldingRange`
  includes a single `kind: "imports"` fold covering the full file header
  (optional `module`, `prelude`, and imports including `public meta import`).
- Combines Lean responses with dynamize cycle edits computed
  from the open document, including changes that have not reached disk.

Environment overrides (optional):
- `N_DOCKER_CONTAINER`: container name (default: `n-dev`)
- `N_CONTAINER_ROOT`: workspace root inside container (default: `/workspace/N`)
- `N_HOST_ROOT`: workspace root on host (default: auto-detected from script path)
- `N_LAKE_MODE`: `problems` (default; uses `Problems.toml`, which requires `N`
  and `mathlib` so `Verifier`, `Sugar`, `N`, `ComputerScience`, `StandardModel` and `Langlands` all work)
  or `core` (uses `Flake/Lean/lakefile.toml` only)
"""

from __future__ import annotations

import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import threading
import urllib.parse
from typing import Any, BinaryIO

from lean_source import code_lines, header_line_count


def find_docker() -> str:
    found = shutil.which("docker")
    if found:
        return found
    for candidate in ("/opt/homebrew/bin/docker", "/usr/local/bin/docker"):
        if os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    raise FileNotFoundError(
        "Could not locate `docker` binary in PATH, /opt/homebrew/bin, or /usr/local/bin"
    )


def build_replacements(src_root: str, dst_root: str) -> list[tuple[str, str]]:
    src_root = src_root.rstrip("/")
    dst_root = dst_root.rstrip("/")
    src_uri = "file://" + urllib.parse.quote(src_root, safe="/")
    dst_uri = "file://" + urllib.parse.quote(dst_root, safe="/")
    pairs: list[tuple[str, str]] = [(src_uri, dst_uri)]
    raw_src_uri = "file://" + src_root
    raw_dst_uri = "file://" + dst_root
    if raw_src_uri != src_uri:
        pairs.append((raw_src_uri, raw_dst_uri))
    pairs.append((src_root, dst_root))
    return pairs


def rewrite_value(value: Any, pairs: list[tuple[str, str]]) -> Any:
    if isinstance(value, str):
        out = value
        for old, new in pairs:
            if old in out:
                out = out.replace(old, new)
        return out
    if isinstance(value, list):
        return [rewrite_value(item, pairs) for item in value]
    if isinstance(value, dict):
        return {
            rewrite_value(k, pairs) if isinstance(k, str) else k: rewrite_value(
                v, pairs
            )
            for k, v in value.items()
        }
    return value


def line_col_to_offset(text: str, line: int, character: int) -> int:
    lines = text.splitlines(keepends=True)
    if line < 0:
        return 0
    if line >= len(lines):
        return len(text)
    base = sum(len(l) for l in lines[:line])
    line_str = lines[line]
    # LSP positions use UTF-16 code units; translate cleanly to Python code points.
    utf16_count = 0
    idx = 0
    while idx < len(line_str) and utf16_count < character:
        utf16_count += 2 if ord(line_str[idx]) > 0xFFFF else 1
        idx += 1
    return base + idx


def apply_content_changes(text: str, changes: list[dict[str, Any]]) -> str:
    for change in changes:
        rng = change.get("range")
        new_text = change.get("text", "")
        if rng is None:
            text = new_text
        else:
            start = rng["start"]
            end = rng["end"]
            start_off = line_col_to_offset(text, start["line"], start["character"])
            end_off = line_col_to_offset(text, end["line"], end["character"])
            text = text[:start_off] + new_text + text[end_off:]
    return text


def compute_header_fold_end_line(text: str) -> int | None:
    """Return the 0-indexed last header line covering `module`/`prelude`/`import`s.

    Returns `None` unless the file starts with a Lean header directive and the
    header spans at least two lines (so line 0 can fold through `end_line`).
    """
    last_header_line = header_line_count(code_lines(text.splitlines())) - 1
    return last_header_line if last_header_line > 0 else None


DYN_HEADER = re.compile(
    r"^([ \t]*)(?:(?:@\[[^\]]*\]|public|private|protected)\s+)*"
    r"(?P<keyword>dynamize)\s+(?P<target>[^\s:]+)(?:\s+with\s+(?P<initial>.+?)\s*:"
    r"|(?:\s+as\s+[^\s:]+)?\s*:?)$"
)
COMPONENT = re.compile(r"([↑─↓→←])\s+(?:and\s+)?([↻∅↺])")
HEADER_SEPARATOR = re.compile(r",\s*(?:and\s+with\s+)?")
TITLE = "Dynamize: autofill cycle until closure or halt"
State = tuple[str, str]


def components(source: str, header: bool = False) -> list[State]:
    parts = HEADER_SEPARATOR.split(source) if header else source.split(",")
    result = []
    for part in parts:
        match = COMPONENT.fullmatch(part.strip())
        if not match:
            return []
        result.append((match[1], match[2]))
    return result


def combine(a: State, b: State) -> State:
    def axis(x: str, y: str, zero: str) -> str:
        if x == zero:
            return y
        if y == zero or x == y:
            return x
        return zero

    return axis(a[0], b[0], "─"), axis(a[1], b[1], "∅")


def cycle(initial: list[State], legacy: bool, pin: str | None = None, counter: bool = False) -> list[str]:
    if pin is not None:
        if len(initial) != 1 or initial[0][0] != pin:
            return []
        # The two idle crossings are distinct phases of the free axis.
        ring = "↻∅↺∅"
        start = ring.index(initial[0][1])
        if counter and initial[0][1] == "∅":
            start += 2
        return [f"{pin} and {ring[(start + i) % 4]}" for i in range(1, len(ring))]
    # Two different quarter-turns project to ─. Compare the internal positions
    # for closure so a start at neutral doesn't close after just two steps.
    ring = "↑→↓←" if legacy else "↑─↓─"
    if any(p not in ring for p, _ in initial):
        return []
    start = [ring.index(p) for p, _ in initial]
    positions = start
    directions = [{"↻": 1, "↺": -1, "∅": 0}[e] for _, e in initial]
    rows = []
    for _ in range(len(ring)):
        positions = [(p + d) % 4 for p, d in zip(positions, directions)]
        if positions == start:
            return rows
        states = [(ring[i], e) for i, (_, e) in zip(positions, initial)]
        row = ", ".join(f"{p} and {e}" for p, e in states)
        p, e = combine(*states) if len(states) == 2 else states[0]
        if e == "∅" and len(states) == 2 and p in ring and any(directions):
            row += f" as {p} and ∅"
        rows.append(row)
        if e == "∅":
            return rows
    return []  # Never offer an unverified truncated trace.


def position(line: int, prefix: str) -> dict[str, int]:
    return {"line": line, "character": len(prefix.encode("utf-16-le")) // 2}


VERTICAL_ROW = re.compile(r"\s+(with|loop|then|and)\s+(.+)")


def row_content(line: str, vertical: bool) -> str:
    if not vertical:
        return line
    row = VERTICAL_ROW.fullmatch(line)
    return row[2] if row else ""


STATE_NAME = r"(?:0|1\u0304?|[^\W\d][\w'!?]*\u0304?)"
NAMED_ROW = re.compile(COMPONENT.pattern + rf"\s+as\s+({STATE_NAME})")
STATE_PAIR = re.compile(rf"({STATE_NAME})\s+and\s+({STATE_NAME})")
# Each alias carries its observed axes and its *named* successor. The two
# neutral crossings can have equal axes and different successors.
Transitions = dict[str, tuple[State, str]]
COUNTER = str.maketrans("↑↓↻↺", "↓↑↺↻")


def record_cycle(lines: list[str], transitions: Transitions) -> None:
    entries = []
    for line in lines:
        if not line:
            continue
        row = VERTICAL_ROW.fullmatch(line)
        match = row and NAMED_ROW.fullmatch(row[2])
        if not match or (entries and entries[-1][0] == "and"):
            return
        entries.append((row[1], match[3], (match[1], match[2])))
    if not entries:
        return
    kinds = [kind for kind, _, _ in entries]
    if kinds == ["loop", "then", "then", "then", "loop"]:
        if entries[-1] != entries[0]:
            return
        entries.pop()
    elif kinds not in (["with"], ["with", "then", "then", "and"]):
        return
    states = [state for _, _, state in entries]
    if states[0][1] == "∅":
        if len(entries) != 1:
            return
    else:
        if len(entries) != 4:
            return
        expected = cycle([states[0]], any(p in "→←" for p, _ in states))
        if expected != [f"{p} and {e}" for p, e in states[1:]]:
            return
    names = [name for _, name, _ in entries]
    if len(set(names)) != len(names) or any(name in transitions for name in names):
        return
    # A barred state is available only after its own checked source row.
    for _, name, (p, e) in entries:
        if name.endswith("̄"):
            base = transitions.get(name[:-1])
            if not base or base[0] != (p.translate(COUNTER), e.translate(COUNTER)):
                return
    for (_, name, state), (_, successor, _) in zip(entries, entries[1:] + entries[:1]):
        transitions[name] = state, successor


def named_cycle(start: tuple[str, str], transitions: Transitions) -> list[str]:
    rows = []
    pair = start
    while True:
        (a, left), (b, right) = (transitions[name] for name in pair)
        if a[1] == b[1] == "∅":
            return rows
        if combine(a, b) == ("─", "∅"):
            return rows + ["─ and ∅"]
        pair = left, right
        if pair == start:
            return rows
        rows.append(f"{left} and {right}")


def dynamize_blocks(code: list[str]):
    """Find well-formed headers without requiring a complete Lean document."""
    i = 0
    while i < len(code):
        header = DYN_HEADER.fullmatch(code[i])
        first = i
        i += 1
        if not header:
            continue
        indent = header[1]
        while i < len(code) and (not code[i] or code[i].startswith((indent + " ", indent + "\t"))):
            i += 1
        yield header, first, i


def blocks(code: list[str], transitions: Transitions):
    for header, first, i in dynamize_blocks(code):
        indent = header[1]
        # Infer the component count from the input tuples. This works equally
        # for named/anonymous structure fields, recurse and imported aliases.
        vertical = header["initial"] is None
        anchor = first
        source = header["initial"]
        if vertical:
            anchor = next((j for j in range(first + 1, i) if code[j]), i)
            if anchor == i:
                continue
            row = VERTICAL_ROW.fullmatch(code[anchor])
            if not row or row[1] not in ("with", "loop"):
                continue
            indent = re.sub(r"\S", " ", code[first][:header.start("keyword")])
            source = row[2]
            if alias := NAMED_ROW.fullmatch(source):
                record_cycle(code[anchor:i], transitions)
                # Keep named observations when completing a partial Spin cycle.
                if all(not line or NAMED_ROW.fullmatch(row_content(line, True))
                       or COMPONENT.fullmatch(row_content(line, True))
                       for line in code[anchor + 1:i]):
                    yield first, anchor, i, indent, [(alias[1], alias[2])], vertical, None
                continue
            pair = STATE_PAIR.fullmatch(source)
            if pair and pair[1] in transitions and pair[2] in transitions:
                yield first, anchor, i, indent, [], vertical, named_cycle((pair[1], pair[2]), transitions)
                continue
        initial = components(source, header=True)
        if len(initial) in (1, 2):
            yield first, anchor, i, indent, initial, vertical, None


def first_pin(code: list[str], first: int) -> tuple[str | None, bool]:
    """Read a local structure's first field, including unsaved river edits."""
    target = DYN_HEADER.fullmatch(code[first])["target"]
    for i in range(first - 1, -1, -1):
        header = re.fullmatch(r"\s*structure\s+(\S+?)(?:\s+as\s+([^\s:]+))?\s*:?", code[i])
        if header and target in header.groups():
            field = next((line for line in code[i + 1:first] if line), "")
            match = re.fullmatch(r"\s*(?:with\s+)?.+?\s+as\s+([↑─↓])", field)
            if not match:
                return None, False
            pin = match[1]
            # An explicit return block follows the completed pinned cycle.
            prior = code[i + 1:first]
            for previous, start, stop in dynamize_blocks(prior):
                if previous["target"] != target:
                    continue
                rows = [line.split() for line in prior[start + 1:stop] if line]
                if len(rows) == 5 and rows[0][:2] == ["loop", pin] and rows[-1] == rows[0]:
                    return pin.translate(COUNTER), True
            return pin, False
    return None, False


def cycle_edit(text: str, cursor: int, imported: Transitions | None = None) -> dict | None:
    lines = text.splitlines()
    code = list(code_lines(lines))
    for first, anchor, stop, indent, initial, vertical, named in blocks(code, imported or {}):
        if not first <= cursor < stop:
            continue
        last = max(i for i in range(first, stop) if code[i])
        # A header starting at ↑ or ↓ is ambiguous. Check for a local
        # four-phase enumeration or explicit horizontal phases in this block.
        legacy = any(re.fullmatch(r"\s+(?:.+\s+as\s+)?[→←]", line)
                     for line in code[:first]) or any(
            "→" in line or "←" in line for line in code[first:last + 1])
        rows = named.copy() if named is not None else cycle(initial, legacy, *first_pin(code, first))
        if not rows:
            return None

        # Make one edit so clients can preview the whole replacement. Preserve
        # comments and explicit observations, even when a row is unfinished.
        newline = "\r\n" if "\r\n" in text else "\n"
        body = []
        start = position(anchor, lines[anchor])
        if vertical:
            first_row = VERTICAL_ROW.fullmatch(code[anchor])
            if named is not None:
                known = set(named)
                known.add(" ".join(first_row[2].split()))
            # Preserve the single state's value column, including the padding
            # beneath a long type name. Pairs always start just after "with ".
            gap = code[anchor][first_row.end(1):first_row.start(2)] if len(initial) <= 1 else " "
            # Halt rows retain with/and. A moving trace repeats the opening
            # tuple and its alias after the three intermediate ticks.
            halt = rows[-1] == "─ and ∅" or any(
                " as " in row and row.endswith("∅") for row in rows + code[anchor + 1:last + 1])
            loop = not halt
            if loop:
                rows.append(first_row[2])
            prefix = indent + ("    loop" if loop else "    with") + gap
            if lines[anchor][:first_row.start(2)] != prefix:
                start = position(anchor, "")
                body.append(prefix + lines[anchor][first_row.start(2):])

        def step(row: str, closing: bool) -> str:
            if not vertical:
                return indent + "    " + row
            end = "    loop" if loop else "     and"
            return indent + (end if closing else "    then") + gap + row

        for i in range(anchor + 1, last + 1):
            if not code[i]:
                body.append(lines[i])
                continue
            content = row_content(code[i], vertical)
            state, *output = re.split(r"\s+as\s+", content, maxsplit=1)
            if named is not None and STATE_PAIR.fullmatch(state):
                # Replace only recognized state rows, never unrelated code.
                if output or " ".join(state.split()) not in known:
                    return None
            elif not re.fullmatch(r"(?:[\s↑─↓→←↻∅↺,]|and)+", state):
                return None  # Never overwrite unrelated indented code.
            if not rows:
                if output or lines[i] != code[i]:
                    return None
                continue
            row = rows.pop(0)
            if output:
                row = row.partition(" as ")[0] + " as " + output[0]
                if output[0].endswith("∅"):
                    rows.clear()
            body.append(step(row, not rows) + lines[i][len(code[i]):])
        body.extend(step(row, j == len(rows) - 1) for j, row in enumerate(rows))
        return {
            "range": {"start": start, "end": position(last, lines[last])},
            "newText": (newline if start["character"] else "") + newline.join(body),
        }
    return None


def code_actions(text: str, params: dict, imported: Transitions) -> list[dict]:
    only = params.get("context", {}).get("only")
    kind = "quickfix"
    if only and kind not in only:
        if "refactor" not in only:
            return []
        kind = "refactor"
    cursor = params.get("range", {}).get("start", {}).get("line", -1)
    edit = cycle_edit(text, cursor, imported)
    if edit is None:
        return []
    uri = params["textDocument"]["uri"]
    return [{"title": TITLE, "kind": kind, "edit": {"changes": {uri: [edit]}}}]


class BridgeState:
    def __init__(self, host_root: str, container_root: str) -> None:
        self.lock = threading.Lock()
        self.docs: dict[str, str] = {}
        self.pending_features: dict[Any, tuple[str, dict, str | None]] = {}
        self.pending_folding: dict[Any, str] = {}
        self.host_root = host_root.rstrip("/")
        self.container_root = container_root.rstrip("/")

    def on_client_message(self, obj: Any) -> None:
        if not isinstance(obj, dict):
            return
        method = obj.get("method")
        params = obj.get("params")
        if not isinstance(params, dict):
            return
        if "id" in obj and method in ("initialize", "textDocument/inlayHint", "textDocument/codeAction"):
            uri = params.get("textDocument", {}).get("uri")
            with self.lock:
                self.pending_features[obj["id"]] = (method, params, self.docs.get(uri))
        elif method == "textDocument/didOpen":
            td = params.get("textDocument")
            if isinstance(td, dict) and isinstance(td.get("uri"), str):
                with self.lock:
                    self.docs[td["uri"]] = td.get("text", "")
        elif method == "textDocument/didChange":
            td = params.get("textDocument")
            changes = params.get("contentChanges")
            if (
                isinstance(td, dict)
                and isinstance(td.get("uri"), str)
                and isinstance(changes, list)
            ):
                uri = td["uri"]
                with self.lock:
                    cur = self.docs.get(uri, "")
                    self.docs[uri] = apply_content_changes(cur, changes)
        elif method == "textDocument/didClose":
            td = params.get("textDocument")
            if isinstance(td, dict) and isinstance(td.get("uri"), str):
                with self.lock:
                    self.docs.pop(td["uri"], None)
        elif method == "textDocument/foldingRange" and "id" in obj:
            td = params.get("textDocument")
            if isinstance(td, dict) and isinstance(td.get("uri"), str):
                with self.lock:
                    self.pending_folding[obj["id"]] = td["uri"]

    def _get_doc_text(self, host_uri: str) -> str | None:
        with self.lock:
            if host_uri in self.docs:
                return self.docs[host_uri]
        parsed = urllib.parse.urlparse(host_uri)
        if parsed.scheme == "file":
            path = urllib.parse.unquote(parsed.path)
            try:
                return pathlib.Path(path).read_text(encoding="utf-8")
            except OSError:
                return None
        return None

    def _imported_transitions(self, text: str) -> Transitions:
        """Read named cycles from direct domain imports, preferring open buffers."""
        transitions: Transitions = {}
        code = list(code_lines(text.splitlines()))
        for line in code[:header_line_count(code)]:
            match = re.fullmatch(r"import\s+((?:ComputerScience|StandardModel|Langlands)(?:\.\w+)+)", line.strip())
            if not match:
                continue
            path = pathlib.Path(self.host_root, *match[1].split(".")).with_suffix(".lean")
            source = self._get_doc_text(path.as_uri())
            if source:
                lines = list(code_lines(source.splitlines()))
                for header, first, stop in dynamize_blocks(lines):
                    if header["initial"] is None:
                        record_cycle(lines[first + 1:stop], transitions)
        return transitions

    def on_server_message(self, obj: Any) -> Any:
        if not isinstance(obj, dict) or "id" not in obj or "method" in obj:
            return obj
        req_id = obj["id"]
        with self.lock:
            host_uri = self.pending_folding.pop(req_id, None)
            feature = self.pending_features.pop(req_id, None)
        if feature:
            method, params, snapshot = feature
            if method == "initialize":
                if isinstance(obj.get("result"), dict):
                    caps = obj["result"].setdefault("capabilities", {})
                    caps.pop("inlayHintProvider", None)
                    caps["codeActionProvider"] = True
                return obj
            # Leave cancellations and stale requests alone. A Lean version with
            # no provider may reply MethodNotFound, in which case serve locally.
            if "error" in obj:
                if obj["error"].get("code") != -32601:
                    return obj
                del obj["error"]
            if method == "textDocument/inlayHint":
                obj["result"] = []
                return obj
            existing = obj.get("result") or []
            local = []
            if snapshot is not None:
                uri = params["textDocument"]["uri"]
                with self.lock:
                    current = self.docs.get(uri)
                if current == snapshot:
                    local = code_actions(snapshot, params, self._imported_transitions(snapshot))
            obj["result"] = [*local, *existing]
            return obj
        if host_uri is None or "result" not in obj:
            return obj
        text = self._get_doc_text(host_uri)
        if text is None:
            return obj
        end_line = compute_header_fold_end_line(text)
        if end_line is None:
            return obj
        existing = obj.get("result")
        ranges = list(existing) if isinstance(existing, list) else []
        # Replace Lean's partial `imports` fold (which can stop at `prelude` and
        # miss `meta import ...`) with a single fold spanning the whole header.
        filtered = [
            r
            for r in ranges
            if not (isinstance(r, dict) and r.get("kind") == "imports")
        ]
        header_fold = {
            "startLine": 0,
            "endLine": end_line,
            "kind": "imports",
        }
        obj["result"] = [header_fold, *filtered]
        return obj


def read_lsp_message(stream: BinaryIO) -> bytes | None:
    content_length: int | None = None
    while True:
        line = stream.readline()
        if not line:
            return None
        if line in (b"\r\n", b"\n"):
            break
        lower = line.lower()
        if lower.startswith(b"content-length:"):
            try:
                content_length = int(line.split(b":", 1)[1].strip())
            except ValueError as exc:
                raise ValueError(f"Invalid Content-Length header: {line!r}") from exc
    if content_length is None:
        return None
    body = stream.read(content_length)
    if len(body) < content_length:
        return None
    return body


def write_lsp_message(stream: BinaryIO, payload: bytes) -> None:
    header = f"Content-Length: {len(payload)}\r\n\r\n".encode("ascii")
    stream.write(header)
    stream.write(payload)
    stream.flush()


def transform_payload(
    payload: bytes,
    pairs: list[tuple[str, str]],
    state: BridgeState,
    direction: str,
) -> bytes:
    try:
        obj = json.loads(payload.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError):
        return payload
    if direction == "client_to_server":
        state.on_client_message(obj)
        rewritten = rewrite_value(obj, pairs)
    else:
        rewritten = rewrite_value(obj, pairs)
        rewritten = state.on_server_message(rewritten)
    return json.dumps(rewritten, ensure_ascii=False, separators=(",", ":")).encode(
        "utf-8"
    )


def pump(
    src: BinaryIO,
    dst: BinaryIO,
    pairs: list[tuple[str, str]],
    state: BridgeState,
    direction: str,
    close_dst_on_eof: bool = False,
) -> None:
    try:
        while True:
            payload = read_lsp_message(src)
            if payload is None:
                break
            transformed = transform_payload(payload, pairs, state, direction)
            write_lsp_message(dst, transformed)
    except (BrokenPipeError, OSError):
        pass
    finally:
        if close_dst_on_eof:
            try:
                dst.close()
            except OSError:
                pass


def main() -> None:
    # N/Zed/bin/lean-lsp-docker.py -> parents[3] is repo root N.
    default_host_root = str(pathlib.Path(__file__).resolve().parents[3])
    host_root = os.environ.get("N_HOST_ROOT", default_host_root)
    container_name = os.environ.get("N_DOCKER_CONTAINER", "n-dev")
    container_root = os.environ.get("N_CONTAINER_ROOT", "/workspace/N")
    lake_mode = os.environ.get("N_LAKE_MODE", "problems").strip().lower()

    # Standard 114-byte IANA TZif2 UTC zoneinfo payload. The minimal Nix Docker
    # image (`n-dev`) has no `/etc/localtime` or `/usr/share/zoneinfo`, which
    # otherwise causes Lean 4.37.1's watchdog to crash on first file open.
    utc_tzif_b64 = (
        "VFppZjIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQAAAAQAAAAAAABVVEM"
        "AVFppZjIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQAAAAQAAAAAAABVVE"
        "MAClVUQzAK"
    )
    ensure_tz = (
        "mkdir -p /tmp/n-zoneinfo && "
        f"[ -s /tmp/n-zoneinfo/UTC ] || printf '%s' '{utc_tzif_b64}' | base64 -d > /tmp/n-zoneinfo/UTC"
    )

    workdir = f"{container_root}/Flake/Lean"
    # Use the same Lake workspace when Lean starts a new file worker.
    lake_exec = (
        'exec env TZDIR=/tmp/n-zoneinfo TZ=UTC '
        'N_LAKE_MODE="$1" "$PWD/../../N/Zed/bin/lake-zed.sh" env '
        'env LAKE="$PWD/../../N/Zed/bin/lake-zed.sh" lean --server'
    )

    # The same harness also runs inside n-dev without a nested Docker daemon.
    cmd = ["env", "-u", "GIT_DIR", "-u", "GIT_WORK_TREE",
           "bash", "-c", f"{ensure_tz}; {lake_exec}", "n-lsp", lake_mode]
    local = host_root == container_root and pathlib.Path("/.dockerenv").exists()
    if not local:
        cmd = [find_docker(), "exec", "-i", "-w", workdir, container_name, *cmd]

    proc = subprocess.Popen(
        cmd,
        cwd=workdir if local else None,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=sys.stderr.buffer,
    )
    assert proc.stdin is not None and proc.stdout is not None

    def handle_signal(_signum: int, _frame: Any) -> None:
        if proc.poll() is None:
            proc.terminate()

    signal.signal(signal.SIGTERM, handle_signal)
    signal.signal(signal.SIGINT, handle_signal)

    state = BridgeState(host_root, container_root)
    to_container = build_replacements(host_root, container_root)
    to_host = build_replacements(container_root, host_root)

    t_in = threading.Thread(
        target=pump,
        args=(
            sys.stdin.buffer,
            proc.stdin,
            to_container,
            state,
            "client_to_server",
            True,
        ),
        daemon=True,
    )
    t_out = threading.Thread(
        target=pump,
        args=(
            proc.stdout,
            sys.stdout.buffer,
            to_host,
            state,
            "server_to_client",
            False,
        ),
        daemon=True,
    )
    t_in.start()
    t_out.start()

    try:
        rc = proc.wait()
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                proc.kill()
        t_out.join(timeout=2)
        try:
            sys.stdout.buffer.flush()
        except OSError:
            pass
    # Exit without waiting on the daemon stdin reader thread (avoids Python
    # _enter_buffered_busy abort when stdin is still open at shutdown).
    os._exit(rc)


if __name__ == "__main__":
    main()
