"""Lean comment and header handling shared by the formatter and LSP bridge."""

import re
from collections.abc import Iterable

BLOCK_TOKENS = re.compile(r"/-|-/")
TOKENS = re.compile(r'--|/-|-/|"(?:\\.|[^"\\])*"')


HEADER_DIRECTIVE_RE = re.compile(
    r"^(?:module|prelude|(?:public\s+)?(?:meta\s+)?import(?:\s+all)?\b.*)$"
)


def header_line_count(codes: Iterable[str]) -> int:
    """Count through the last directive, including gaps between imports."""
    count = 0
    for index, code in enumerate(codes):
        if not code and count:
            continue
        if not HEADER_DIRECTIVE_RE.fullmatch(code.strip()):
            break
        count = index + 1
    return count


def code_lines(lines: list[str]):
    """Ignore comments, including nested block comments and commented examples."""
    depth = 0
    for line in lines:
        end = 0 if depth else len(line)
        pos = 0
        while True:
            # Within a block comment, quotes and line comments have no effect.
            token = (BLOCK_TOKENS if depth else TOKENS).search(line, pos)
            if not token:
                break
            pos = token.end()
            if token[0] == "--":
                end = min(end, token.start())
                break
            if token[0] == "/-":
                depth += 1
                end = min(end, token.start())
            elif token[0] == "-/" and depth:
                depth -= 1
        yield line[:end].rstrip()
