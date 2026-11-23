"""Bootstrap interpreter for N's structural program AST.

The compiler runs as an N program here. The native executable it generates
runs the same compiler directly.
"""
from __future__ import annotations

from collections import ChainMap
from dataclasses import dataclass
from pathlib import Path
from bisect import bisect_right
import json
import os
import re
import struct
import subprocess
import tempfile

from src.canonical.native import build_native


@dataclass
class Node:
    kind: int
    value: bytes | list[Node]


def atom(value):
    return Node(0, value)


def string(value):
    return Node(1, value)


def form():
    return Node(2, [])


def append(node, value):
    node.value.append(value)
    return node


def at(node, index):
    if node.kind != 2 or not 0 <= index < len(node.value):
        raise ValueError("AST index out of range.")
    return node.value[index]


def size(node):
    if node.kind != 2:
        raise ValueError("Expected an AST form.")
    return len(node.value)


def text(node):
    if node.kind == 2:
        raise ValueError("Expected an AST atom or string.")
    return node.value


def fail(message):
    raise ValueError(message.decode("utf-8", errors="replace"))


def read(path):
    with Path(path.decode("utf-8")).open("rb") as source:
        data = source.read(1024 * 1024 + 1)
    if len(data) > 1024 * 1024 or b"\0" in data:
        raise ValueError("Expected a text file of at most 1 MiB without NUL bytes.")
    data.decode("utf-8")
    return data


OBJECT_FAMILY = b"NOBJ\0"
OBJECT_HEADER = OBJECT_FAMILY + b"\r\n\x01"
OBJECT_LIMIT = 4 * 1024 * 1024
OBJECT_DEPTH = 256


def is_blob(path):
    with Path(os.fsdecode(path)).open("rb") as source:
        return source.read(len(OBJECT_FAMILY)) == OBJECT_FAMILY


def read_blob(path):
    with Path(os.fsdecode(path)).open("rb") as source:
        data = source.read(OBJECT_LIMIT + 1)
    if not data.startswith(OBJECT_HEADER) or len(data) > OBJECT_LIMIT:
        raise ValueError("Expected a supported N object of at most 4 MiB.")

    def node(offset, depth):
        if depth > OBJECT_DEPTH or len(data) - offset < 5:
            raise ValueError("Truncated or overly deep N object.")
        kind, extent = struct.unpack_from("<BI", data, offset)
        offset += 5
        if kind == 2:
            if extent > (len(data) - offset) // 5:
                raise ValueError("Invalid form extent in N object.")
            children = []
            for _ in range(extent):
                child, offset = node(offset, depth + 1)
                children.append(child)
            return Node(kind, children), offset
        if kind not in {0, 1} or extent > len(data) - offset:
            raise ValueError("Invalid text record in N object.")
        value = data[offset:offset + extent]
        value.decode("utf-8")
        if b"\0" in value:
            raise ValueError("N object text contains a NUL byte.")
        return Node(kind, value), offset + extent

    result, end = node(len(OBJECT_HEADER), 0)
    if end != len(data):
        raise ValueError("Trailing data in N object.")
    return result


def write(path, data):
    target = Path(path.decode("utf-8"))
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(dir=target.parent, prefix=".n-c-", delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(data)
        temporary.replace(target)
        return True
    except OSError:
        return False
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def checked(value):
    if not -(1 << 63) <= value < (1 << 63):
        raise ValueError("Integer outside the signed 64-bit range.")
    return value


def integer(value):
    if not re.fullmatch(rb"-?[0-9]+", value):
        raise ValueError("Expected a base-ten integer.")
    return checked(int(value))


def char(x):
    if not 1 <= x <= 255:
        raise ValueError("Expected a nonzero byte.")
    return bytes([x])


def quote(value):
    return b'"' + b"".join(f"\\{byte:03o}".encode("ascii") for byte in value) + b'"'


def slice_text(value, start, end):
    if not 0 <= start <= end <= len(value):
        raise ValueError("String slice out of range.")
    return value[start:end]


DIRECTORY = Path(__file__).parent
COMPILER_OBJECT = DIRECTORY.parent.parent / "src/programs" / "compiler.n"
_LETTERS = [(int(a), int(b)) for a, b in re.findall(
    rb"\{([0-9]+), ([0-9]+)\}", (DIRECTORY / "n_letters.inc").read_bytes()
)]
_LETTER_STARTS = [a for a, _ in _LETTERS]


def next_glyph(text, start):
    if not 0 <= start < len(text):
        return start
    end = start + 1
    while end < len(text) and text[end] & 0xc0 == 0x80:
        end += 1
    return end


def letter(glyph):
    try:
        char = glyph.decode("utf-8")
    except UnicodeError:
        return False
    if len(char) != 1:
        return False
    point = ord(char)
    i = bisect_right(_LETTER_STARTS, point) - 1
    return i >= 0 and point <= _LETTERS[i][1]


def same_file(first, second):
    try:
        return os.path.samefile(first, second)
    except OSError:
        return first == second


def compiler_source():
    return COMPILER_OBJECT if COMPILER_OBJECT.exists() else DIRECTORY / "compiler.n"


PRIMITIVES = {
    b"read": read, b"write": write, b"len": len, b"byte": lambda s, i: s[i] if 0 <= i < len(s) else -1,
    b"is_blob": is_blob, b"read_blob": read_blob,
    b"slice": slice_text, b"join": lambda a, b: a + b, b"quote": quote, b"same": lambda a, b: a == b,
    b"form": form, b"atom": atom, b"string": string, b"append": append, b"kind": lambda n: n.kind,
    b"size": size, b"at": at, b"text": text, b"fail": fail, b"decimal": lambda x: str(x).encode("ascii"),
    b"integer": integer, b"char": char, b"add": lambda a, b: checked(a + b),
    b"sub": lambda a, b: checked(a - b), b"mul": lambda a, b: checked(a * b),
    b"eq": lambda a, b: a == b, b"ne": lambda a, b: a != b, b"lt": lambda a, b: a < b,
    b"le": lambda a, b: a <= b, b"gt": lambda a, b: a > b, b"ge": lambda a, b: a >= b,
    b"not": lambda a: not a, b"next": next_glyph, b"letter": letter,
    b"concat": lambda node: b"".join(text(item) for item in node.value), b"same_file": same_file,
    b"print": lambda value: print(value.decode("utf-8")) or 0,
}
_TOKEN = re.compile(rb'\s+|;[^\n]*|[()]|"(?:[^"\\]|\\["\\nrt])*"|[^\s();"\x00]+')
_ESCAPE = {b'"': b'"', b"\\": b"\\", b"n": b"\n", b"r": b"\r", b"t": b"\t"}


def parse_seed(source):
    """Read the trusted compiler source into N's ordinary AST values."""
    nodes = [form()]
    i = 0
    while i < len(source):
        match = _TOKEN.match(source, i)
        if not match:
            raise ValueError(f"Invalid program token at byte {i}.")
        token = match[0]
        i = match.end()
        if token.isspace() or token.startswith(b";"):
            continue
        if token == b"(":
            node = form()
            append(nodes[-1], node)
            nodes.append(node)
        elif token == b")":
            if len(nodes) == 1:
                raise ValueError("Unexpected closing parenthesis.")
            nodes.pop()
        elif token.startswith(b'"'):
            append(nodes[-1], string(re.sub(rb'\\(.)', lambda m: _ESCAPE[m[1]], token[1:-1])))
        else:
            append(nodes[-1], atom(token))
    if len(nodes) != 1 or size(nodes[0]) != 1:
        raise ValueError("Expected one complete N program.")
    return at(nodes[0], 0)


class Return(Exception):
    pass


class Seed:
    def __init__(self, program):
        if text(at(program, 0)) != b"program":
            raise ValueError("Expected (program ...).")
        self.functions = {text(at(fn, 1)): fn for fn in program.value[1:]}

    def call(self, name, args):
        if name in PRIMITIVES:
            return PRIMITIVES[name](*args)
        fn = self.functions[name]
        parameters = [text(at(param, 1)) for param in at(fn, 3).value]
        if len(parameters) != len(args):
            raise ValueError(f'Wrong number of arguments for {name.decode()}.')
        frame = ChainMap(dict(zip(parameters, args)))
        try:
            self.statements(fn.value[4:], frame)
        except Return as returned:
            return returned.args[0]
        raise ValueError(f"No return from {name.decode()}.")

    def expression(self, node, frame):
        if node.kind == 1:
            return node.value
        if node.kind == 0:
            value = node.value
            if value == b"true":
                return True
            if value == b"false":
                return False
            if value in frame:
                return frame[value]
            return integer(value)
        operator = text(at(node, 0))
        if operator == b"and":
            return self.expression(at(node, 1), frame) and self.expression(at(node, 2), frame)
        if operator == b"or":
            return self.expression(at(node, 1), frame) or self.expression(at(node, 2), frame)
        return self.call(operator, [self.expression(term, frame) for term in node.value[1:]])

    def statements(self, statements, frame):
        for node in statements:
            op = text(at(node, 0))
            if op == b"var":
                frame[text(at(node, 2))] = self.expression(at(node, 3), frame)
            elif op == b"set":
                name = text(at(node, 1))
                value = self.expression(at(node, 2), frame)
                next(scope for scope in frame.maps if name in scope)[name] = value
            elif op == b"if":
                branch = 2 if self.expression(at(node, 1), frame) else 3
                if branch < size(node):
                    self.statements(at(node, branch).value[1:], frame.new_child())
            elif op == b"while":
                while self.expression(at(node, 1), frame):
                    self.statements(at(node, 2).value[1:], frame.new_child())
            elif op == b"return":
                raise Return(self.expression(at(node, 1), frame))
            elif op == b"expr":
                self.expression(at(node, 1), frame)
            else:
                raise ValueError(f"Unknown N statement {op!r}.")


def _compiler_output(source, *, mode=None, options=(), compiler=None):
    """Run compiler.n in the seed or use an already built compiler."""
    with tempfile.TemporaryDirectory(prefix="n-program-") as stage:
        output = Path(stage) / "output"
        args = [str(Path(source).absolute()), str(output)]
        if mode:
            args = [mode, *args, *options]
        if compiler is None:
            compiler_input = os.fsencode(compiler_source())
            program = read_blob(compiler_input) if is_blob(compiler_input) else parse_seed(read(compiler_input))
            seed = Seed(program)
            if seed.call(b"main", [Node(2, [string(os.fsencode(value)) for value in args])]):
                raise ValueError("N program compilation failed.")
        else:
            try:
                result = subprocess.run([str(compiler.resolve()), *args], capture_output=True,
                                        text=True, timeout=120)
            except subprocess.TimeoutExpired as exc:
                raise ValueError("N compiler exceeded 120 seconds.") from exc
            if result.returncode:
                raise ValueError(result.stderr.strip() or "N program compilation failed.")
            if not output.is_file():
                raise ValueError("N compiler returned without writing its output.")
        return output.read_text(encoding="utf-8")


def emit_program(source, *, options=(), compiler=None):
    return _compiler_output(source, mode="--native" if options else None,
                            options=options, compiler=compiler)


def emit_arm64(source, *, compiler=None):
    return _compiler_output(source, mode="--arm64", compiler=compiler)


def compile_ir(source, *, compiler=None):
    return json.loads(_compiler_output(source, mode="--ir", compiler=compiler))


def compile_desktop(source, *, compiler=None):
    return json.loads(_compiler_output(source, mode="--desktop", compiler=compiler))


def compile_project(source, *, compiler=None):
    return json.loads(_compiler_output(source, mode="--project", compiler=compiler))


def build_program(source, output, *, options=(), cc=None, compiler=None):
    include = DIRECTORY.parent / "canonical" if options else DIRECTORY
    build_native(emit_program(source, options=options, compiler=compiler),
                 output, cc=cc, include=include)
