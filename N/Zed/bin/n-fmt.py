#!/usr/bin/env python3
"""Align encode, enumerate, structure and dynamize blocks on stdin."""

from __future__ import annotations

import re
import sys
import unicodedata

from lean_source import code_lines, header_line_count

PREFIX = r"(?P<indent>[ \t]*)(?:(?:@\[[^\]]*\]|public|private|protected)\s+)*"
KEYWORD = r"(?P<keyword>enumerate|structure)"
COLON_HEADER = re.compile(PREFIX + KEYWORD + r"\s+\S+(?:\s+as\s+\S+)?\s*:")
RIVER_HEADER = re.compile(
    PREFIX + r"(?P<keyword>encode|enumerate|structure)\s+(?P<name>[^\s:]+)(?:\s+as\s+(?P<symbol>[^\s:]+))?"
)
# Stop at the first 'as' so a line containing several fields stays intact.
FIELD = (
    r"(?P<name>[\w'!?]+(?:(?:-|[ \t]+)(?!as\s)[\w'!?]+)*)"
    r"[ \t]+as[ \t]+(?P<symbol>\S+)"
)
COLON_ENTRY = re.compile(r"(?P<indent>[ \t]+)" + FIELD)
RIVER_ENTRY = re.compile(
    r"[ \t]*(?P<keyword>with|or|and)[ \t]+(?:" + FIELD + r"|(?P<bare>\S+))"
)
AXIS_ENTRY = re.compile(
    r"[ \t]*(?P<keyword>loop|then)[ \t]+(?:" + FIELD + r"|(?P<bare>\S+))"
)
BYTE_ENTRY = re.compile(
    r"[ \t]*(?P<keyword>with|or|and)\s+(?P<name>\S+)\s+as\s+(?P<symbol>[↑↓](?:\s+[↑↓]){7})"
)
DYNAMIZE_HEADER = re.compile(
    PREFIX + r"(?P<keyword>dynamize)\s+"
    r"(?:(?P<axis1>[^\s:]+)\s+and\s+(?P<axis2>[^\s:]+)\s+as\s+)?(?P<name>[^\s:]+)"
    r"(?:\s+as\s+(?P<symbol>[^\s:]+))?(?P<colon>\s*:)?"
)
DYNAMIZE_ENTRY = re.compile(
    r"\s*(?P<keyword>with|loop|then|and)\s+"
    r"(?P<lhs>─+(?:\s+─+)*|[^\s,]+(?:\s+␣\s+[^\s,]+)*)\s+and\s+(?P<rhs>[^\s,]+)"
    r"(?:\s*,\s*(?P<second>[^\s,]+\s+and\s+[^\s,]+)"
    r"(?:\s+as\s+(?P<result>[^\s,]+(?:\s+(?:and\s+)?[^\s,]+)?))?"
    r"|\s+as\s+(?:(?P<label>[^\s,]+)\s+as\s+)?(?P<alias>[^\s,]+))?"
)


def display_width(text: str) -> int:
    return sum(2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1
               for ch in text.expandtabs(4) if not unicodedata.combining(ch))


def padding(text: str, width: int) -> str:
    return " " * (width - display_width(text))


def align_dynamize(
    lines: list[str], codes: list[str], start: int, header: re.Match
) -> None:
    rows = []
    for i in range(start + 1, len(codes)):
        code = codes[i]
        if not code:
            continue
        row = DYNAMIZE_ENTRY.fullmatch(code)
        if not row:
            # Leave mixed inline/vertical blocks intact.
            if code.split(maxsplit=1)[0] in ("with", "loop", "then", "and"):
                return
            break
        rows.append((i, row))

    if not rows or rows[0][1]["keyword"] not in ("with", "loop"):
        return
    first = rows[0][1]
    # A static row is complete on its own, even under a colon header.
    if header["colon"] and len(rows) == 1 and first["rhs"] != "∅":
        return
    paired = bool(first["second"])
    if any(bool(row["second"]) != paired for _, row in rows):
        return

    prefix = re.sub(r"\S", " ", codes[start][:header.start("keyword")])
    keyword_width = display_width(header["keyword"])
    name = header["name"]
    if header["axis1"]:
        if paired or first["keyword"] != "loop" or not header["symbol"]:
            return
        name = header["axis1"]
    if not paired and first["lhs"].startswith("↑") and len(first["lhs"]) > 1:
        for i, row in rows:
            left = prefix + row["keyword"].rjust(keyword_width) + " " + " ".join(row["lhs"].split())
            lines[i] = left + " and " + row["rhs"] + lines[i][row.end():]
        return
    if paired:
        pairs = [
            row["lhs"] + " and " + row["rhs"] + ", " + " ".join(row["second"].split())
            for _, row in rows
        ]
        width = max(map(display_width, pairs))
        for (i, row), pair in zip(rows, pairs):
            if row["result"]:
                pair = pair + padding(pair, width) + " as " + " ".join(row["result"].split())
            lines[i] = prefix + row["keyword"].rjust(keyword_width) + " " + pair + lines[i][row.end():]
        separator = " as "
    else:
        width = max(display_width(name), max(display_width(row["lhs"]) for _, row in rows))
        right_width = max(display_width(header["axis2"] or ""),
                          *(display_width(row["rhs"]) for _, row in rows))
        label_width = max(display_width(header["name"] if header["axis1"] else ""),
                          *(display_width(row["label"] or "") for _, row in rows))
        if header["axis1"]:
            right = header["axis2"]
            name = (padding(name, width) + name + " and " + right + padding(right, right_width)
                    + " as " + header["name"] + padding(header["name"], label_width))
            separator = " as "
        else:
            name += padding(name, width)
            separator = " as " + padding("as", display_width("and"))
        for i, row in rows:
            left = prefix + row["keyword"].rjust(keyword_width) + " " + padding(row["lhs"], width) + row["lhs"]
            right = row["rhs"]
            if row["alias"]:
                right += padding(right, right_width) + " as "
                if label := row["label"]:
                    right += label + padding(label, label_width) + " as "
                right += row["alias"]
            lines[i] = left + " and " + right + lines[i][row.end():]
    if header["symbol"]:
        lines[start] = (
            codes[start][:header.end("keyword")] + " " + name + separator
            + lines[start][header.start("symbol"):]
        )


def format_source(text: str) -> str:
    lines = text.splitlines(keepends=True)
    entries: list[tuple[int, str, int]] = []
    colon_indent = None
    river_prefix = None

    def align() -> None:
        if not entries:
            return
        width = max(display_width(left) for _, left, _ in entries)
        for i, left, symbol_start in entries:
            # Keep the symbol, trailing comments and line ending verbatim.
            lines[i] = left + padding(left, width) + " as " + lines[i][symbol_start:]
        entries.clear()

    codes = list(code_lines(lines))
    for i in range(header_line_count(codes), len(codes)):
        code = codes[i]
        if not code:
            continue
        if river_prefix is not None:
            if entry := river_entry.fullmatch(code):
                left = river_prefix + entry["keyword"].rjust(keyword_width) + " "
                if entry.groupdict().get("bare"):
                    lines[i] = left + lines[i][entry.start("bare"):]
                else:
                    entries.append((i, left + entry["name"], entry.start("symbol")))
                continue
            align()
            river_prefix = None
        if colon_indent is not None:
            indent = len(code[:len(code) - len(code.lstrip(" \t"))].expandtabs(4))
            if indent > colon_indent:
                if entry := COLON_ENTRY.fullmatch(code):
                    entries.append((i, code[:entry.end("name")], entry.start("symbol")))
                continue
            align()
            colon_indent = None
        if header := COLON_HEADER.fullmatch(code):
            colon_indent = len(header["indent"].expandtabs(4))
        elif header := RIVER_HEADER.fullmatch(code):
            # Keep modifiers on the header only, reserving their columns below.
            prefix = code[:header.start("keyword")]
            keyword_width = len(header["keyword"])
            river_entry = BYTE_ENTRY if header["keyword"] == "encode" else RIVER_ENTRY
            river_prefix = re.sub(r"\S", " ", prefix)
            left = code[:header.end("keyword")] + " " + header["name"]
            # A structure can pin fields even without a header alias.
            if header["symbol"]:
                entries.append((i, left, header.start("symbol")))
        elif header := DYNAMIZE_HEADER.fullmatch(code):
            first = next((row for row in codes[i + 1:] if row), "")
            axis = AXIS_ENTRY.fullmatch(first)
            if not header["axis1"] and axis and axis["keyword"] == "loop":
                keyword_width = len(header["keyword"])
                river_prefix = re.sub(r"\S", " ", code[:header.start("keyword")])
                river_entry = AXIS_ENTRY
                if header["symbol"]:
                    left = code[:header.end("keyword")] + " " + header["name"]
                    entries.append((i, left, header.start("symbol")))
            else:
                align_dynamize(lines, codes, i, header)
    align()
    return "".join(lines)


if __name__ == "__main__":
    source = sys.stdin.buffer.read().decode("utf-8")
    sys.stdout.buffer.write(format_source(source).encode("utf-8"))
