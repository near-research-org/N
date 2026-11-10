"""`n search`: structural search over N1 packages.

Every declaration's statement (its kernel type, read from the package's `terms.n`) gets two
fingerprints:

- **alpha**: the statement up to renaming. Bound variables are de Bruijn indices already, so
  binder names, binder annotations (explicit, implicit, strict, instance) and metadata are
  dropped, and universe parameters are numbered by first occurrence. Two statements share it
  exactly when they are the same term up to those renamings.
- **perm**: also up to reordering the leading hypotheses (the outer ∀/→ telescope), in any
  order their dependencies allow. It is the least serialization over the telescope orders that
  colour refinement leaves open, so it is exact; when the tied colour classes would allow more
  than `PERM_ORDERS` orders, the colour-refinement hash is used instead, which never separates
  reorderings but may merge distinct statements (`perm_exact: false`).

Hashes combine children Merkle-style; free variables (loose bound variables and universe
parameters) are numbered locally by first occurrence and each child carries the map into its
parent's numbering, so a subterm's hash does not depend on where it occurs.

Indexes are SQLite files keyed by package digest under `<registry>/search/<SCHEME>/`. Building
one streams `terms.n` once and checks its digest against the manifest along the way.

A fingerprint match says two statements are the same term up to these renamings. It is not a
proof of anything; the declarations it points to carry their own receipts and axioms.
"""
from __future__ import annotations

import gzip
import hashlib
import json
import math
import os
import re
import sqlite3
import tempfile
import time
from array import array
from collections import Counter
from enum import Enum
from pathlib import Path
from typing import Annotated, Optional

import typer

from . import lean, packages, registry
from .jsonio import read

SCHEME = "n1.search.v1"
PERM_ORDERS = 5040  # 7!: the most telescope orders the exact `perm` search may enumerate
WL_ROUNDS = 12
STATEMENT_CHARS = 320

# The exporter's expression tags (registry `tables.expressions`).
BVAR, FVAR, MVAR, SORT, CONST, APP, LAM, PI, LET, LIT, MDATA, PROJ = range(12)
EXPRESSIONS = {
    "Lean.Expr.bvar": BVAR, "Lean.Expr.fvar": FVAR, "Lean.Expr.mvar": MVAR, "Lean.Expr.sort": SORT,
    "Lean.Expr.const": CONST, "Lean.Expr.app": APP, "Lean.Expr.lam": LAM, "Lean.Expr.forallE": PI,
    "Lean.Expr.letE": LET, "Lean.Expr.lit": LIT, "Lean.Expr.mdata": MDATA, "Lean.Expr.proj": PROJ,
}
LEVELS = {"Lean.Level.zero": 0, "Lean.Level.succ": 1, "Lean.Level.max": 2, "Lean.Level.imax": 3,
          "Lean.Level.param": 4, "Lean.Level.mvar": 5}
BINDERS = {"Lean.BinderInfo.default": 0, "Lean.BinderInfo.implicit": 1,
           "Lean.BinderInfo.strictImplicit": 2, "Lean.BinderInfo.instImplicit": 3}
DECLARATIONS = {
    "Lean.ConstantInfo.axiomInfo": 0, "Lean.ConstantInfo.defnInfo": 1, "Lean.ConstantInfo.thmInfo": 2,
    "Lean.ConstantInfo.opaqueInfo": 3, "Lean.ConstantInfo.quotInfo": 4, "Lean.ConstantInfo.inductInfo": 5,
    "Lean.ConstantInfo.ctorInfo": 6, "Lean.ConstantInfo.recInfo": 7,
}
KIND_NAMES = ["axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"]
INFIX = {  # display only: symbol, precedence, associativity (as in Lean's notation)
    "Iff": ("↔", 20, "none"), "Or": ("∨", 30, "right"), "And": ("∧", 35, "right"),
    "Eq": ("=", 50, "none"), "Ne": ("≠", 50, "none"), "HEq": ("≍", 50, "none"), "LT.lt": ("<", 50, "none"),
    "LE.le": ("≤", 50, "none"), "GT.gt": (">", 50, "none"), "GE.ge": ("≥", 50, "none"),
    "Dvd.dvd": ("∣", 50, "none"), "HasSubset.Subset": ("⊆", 50, "none"),
    "HAppend.hAppend": ("++", 65, "left"), "HAdd.hAdd": ("+", 65, "left"), "HSub.hSub": ("-", 65, "left"),
    "Union.union": ("∪", 65, "left"), "HMul.hMul": ("*", 70, "left"), "HDiv.hDiv": ("/", 70, "left"),
    "HMod.hMod": ("%", 70, "left"), "Inter.inter": ("∩", 70, "left"), "SDiff.sdiff": ("\\", 70, "left"),
    "HSMul.hSMul": ("•", 73, "right"), "HPow.hPow": ("^", 75, "right"), "Function.comp": ("∘", 90, "right"),
}
MDATA_RE = re.compile(rb'^\{"index":(\d+),"kind":"node","value":\{"arguments":\{"body":\{"ref":"expressions/(\d+)"\}')
MDATA_END = b'"constructor":"Lean.Expr.mdata"}}'


def _h(*parts: bytes) -> bytes:
    return hashlib.blake2b(b"".join(parts), digest_size=16).digest()


def _pack(values) -> bytes:
    return len(values).to_bytes(4, "little") + array("i", values).tobytes()


EMPTY = _pack(())
H_BVAR = _h(b"v")


def _ref(value) -> int:
    return int(value["ref"].rpartition("/")[2])


class Terms:
    """A compact, columnar copy of kernel terms: names, levels, expressions, declarations.

    Expression rows keep only what statements need: binder names and annotations (for display),
    children, constants and literals. Metadata is dropped (`mdata` keeps only its body)."""

    def __init__(self):
        self.names: list[str] = []
        self.name_keys: list[bytes] = []
        self.levels: list[tuple[int, int, int]] = []
        self.tag = bytearray()
        self.x, self.y, self.z, self.w = array("i"), array("i"), array("i"), array("i")
        self.const_levels = array("i")
        self.literals: list = []
        self.declarations: list[tuple[int, int, tuple[int, ...], int]] = []
        self.expression_names: dict[int, tuple[int, ...]] = {}

    # Rows in the exporter's own layout (lean-kernel-environment-v1).
    def add_name(self, tag: int, parent: int = 0, segment=None):
        if tag == 0:
            self.names.append("")
            self.name_keys.append(_h(b"N"))
            return
        text = str(segment)
        prefix = self.names[parent]
        self.names.append(f"{prefix}.{text}" if prefix else text)
        self.name_keys.append(_h(b"s" if tag == 1 else b"n", self.name_keys[parent], text.encode()))

    def add_level(self, tag: int, a: int = 0, b: int = 0):
        self.levels.append((tag, a, b))

    def add_expression(self, tag: int, x: int = 0, y: int = 0, z: int = 0, w: int = 0):
        self.tag.append(tag)
        self.x.append(x)
        self.y.append(y)
        self.z.append(z)
        self.w.append(w)

    def add_raw_expression(self, row: list):
        tag = row[0]
        if tag == BVAR:
            self.add_expression(BVAR, row[1])
        elif tag in (FVAR, MVAR, SORT):
            self.add_expression(tag, row[1])
        elif tag == CONST:
            self.add_expression(CONST, row[1], len(self.const_levels), len(row[2]))
            self.const_levels.extend(row[2])
        elif tag == APP:
            self.add_expression(APP, row[1], row[2])
        elif tag in (LAM, PI):
            self.add_expression(tag, row[2], row[3], row[4], row[1])
        elif tag == LET:
            self.add_expression(LET, row[2], row[3], row[4], row[1])
        elif tag == LIT:
            self.add_expression(LIT, len(self.literals))
            self.literals.append(int(row[2]) if row[1] == 0 else str(row[2]))
        elif tag == MDATA:
            self.add_expression(MDATA, row[2])
        elif tag == PROJ:
            self.add_expression(PROJ, row[1], int(row[2]), row[3])
        else:
            raise ValueError(f"Unknown expression tag {tag}")

    @classmethod
    def from_rows(cls, names: list, levels: list, expressions: list) -> "Terms":
        terms = cls()
        for row in names:
            terms.add_name(row[0], *row[1:])
        for row in levels:
            terms.add_level(row[0], *row[1:])
        for row in expressions:
            terms.add_raw_expression(row)
        return terms

    # Rows as named library constructors (terms.n).
    def add_encoded(self, table: str, value: dict):
        arguments = value.get("arguments")
        constructor = value.get("constructor")
        if table == "expressions":
            tag = EXPRESSIONS[constructor]
            if tag == BVAR:
                self.add_expression(BVAR, int(arguments["index"]))
            elif tag in (FVAR, MVAR):
                self.add_expression(tag, _ref(arguments["name"]))
            elif tag == SORT:
                self.add_expression(SORT, _ref(arguments["level"]))
            elif tag == CONST:
                levels = [_ref(level) for level in arguments["levels"]]
                self.add_expression(CONST, _ref(arguments["name"]), len(self.const_levels), len(levels))
                self.const_levels.extend(levels)
            elif tag == APP:
                self.add_expression(APP, _ref(arguments["fn"]), _ref(arguments["arg"]))
            elif tag in (LAM, PI):
                self.add_expression(tag, _ref(arguments["type"]), _ref(arguments["body"]),
                                    BINDERS[arguments["binderInfo"]], _ref(arguments["name"]))
            elif tag == LET:
                self.add_expression(LET, _ref(arguments["type"]), _ref(arguments["value"]),
                                    _ref(arguments["body"]), _ref(arguments["name"]))
            elif tag == LIT:
                self.add_expression(LIT, len(self.literals))
                literal = arguments["value"]
                self.literals.append(int(literal) if arguments["literalKind"] == "Lean.Literal.natVal" else str(literal))
            elif tag == MDATA:
                self.add_expression(MDATA, _ref(arguments["body"]))
            else:
                self.add_expression(PROJ, _ref(arguments["typeName"]), int(arguments["index"]), _ref(arguments["body"]))
        elif table == "names":
            if constructor == "Lean.Name.anonymous":
                self.add_name(0)
            else:
                self.add_name(1 if constructor == "Lean.Name.str" else 2, _ref(arguments["parent"]),
                              arguments["segment"])
        elif table == "levels":
            tag = LEVELS[constructor]
            if tag in (1, 4, 5):
                self.add_level(tag, _ref(arguments["level" if tag == 1 else "name"]))
            elif tag in (2, 3):
                self.add_level(tag, _ref(arguments["left"]), _ref(arguments["right"]))
            else:
                self.add_level(0)
        elif table == "declarations":
            self.declarations.append((_ref(arguments["name"]), DECLARATIONS[constructor],
                                      tuple(_ref(p) for p in arguments["levelParams"]), _ref(arguments["type"])))
        elif table == "dependency_edges":
            self.expression_names[_ref(value["declaration"])] = tuple(_ref(n) for n in value["expressionNames"])

    @classmethod
    def from_package(cls, package: Path, manifest: dict, progress=lambda message: None) -> "Terms":
        """Stream a package's terms.n once, checking its digest against the manifest."""
        terms = cls()
        table = None
        expected = 0
        counted = {}
        sha = hashlib.sha256()
        path, compressed = packages.artifact_path(package, "terms.n")
        with (gzip.open(path, "rb") if compressed else path.open("rb")) as stream:
            for line in stream:
                sha.update(line)
                if line.startswith(b'{"index"'):
                    if table == "expressions" and line.rstrip().endswith(MDATA_END):
                        match = MDATA_RE.match(line)
                        if match is None or int(match.group(1)) != expected:
                            raise ValueError("Malformed metadata row in terms.n")
                        terms.add_expression(MDATA, int(match.group(2)))
                    else:
                        record = json.loads(line)
                        if record["index"] != expected:
                            raise ValueError(f"Out-of-order row {record['index']} in {table}")
                        terms.add_encoded(table, record["value"])
                    expected += 1
                    if table == "expressions" and expected % 1_000_000 == 0:
                        progress(f"read {expected:,} expressions")
                    continue
                record = json.loads(line)
                if record["kind"] == "table":
                    table, expected = record["name"], 0
                elif record["kind"] == "end":
                    if record["count"] != expected:
                        raise ValueError(f"Table {table} ends at {expected}, recorded {record['count']}")
                    counted[table] = expected
                    table = None
        if sha.hexdigest() != manifest["files"]["terms.n"]:
            raise ValueError(f"terms.n of {package} does not match its manifest digest")
        if counted != {name: manifest["counts"][name] for name in packages.TABLES}:
            raise ValueError("terms.n table counts differ from the manifest")
        return terms


class Canon:
    """Canonical hashes of statements, computed lazily over a `Terms`.

    For each expression row: H (structure hash with free variables numbered locally), F (its
    loose bound-variable indices in first-occurrence order) and U (its universe parameters, by
    name reference, in first-occurrence order)."""

    def __init__(self, terms: Terms):
        self.t = terms
        size = len(terms.tag)
        self.H = bytearray(16 * size)
        self.done = bytearray(size)
        self.F: dict[int, tuple[int, ...]] = {}
        self.U: dict[int, tuple[int, ...]] = {}
        self.level_memo: dict[int, tuple[bytes, tuple[int, ...]]] = {}
        self.masks: dict[int, tuple[int, ...] | None] = {}
        self.by_name: dict[int, int] | None = None

    @staticmethod
    def combine(tag: bytes, extra: bytes, children) -> tuple[bytes, tuple, tuple]:
        parts = [tag, extra]
        free: list[int] = []
        free_at: dict[int, int] = {}
        universes: list[int] = []
        universe_at: dict[int, int] = {}
        for child_hash, child_free, child_universes, shift in children:
            parts.append(child_hash)
            if child_free:
                mapping = []
                for index in child_free:
                    if index < shift:
                        mapping.append(-1 - index)
                        continue
                    index -= shift
                    position = free_at.get(index)
                    if position is None:
                        position = free_at[index] = len(free)
                        free.append(index)
                    mapping.append(position)
                parts.append(_pack(mapping))
            else:
                parts.append(EMPTY)
            if child_universes:
                mapping = []
                for name in child_universes:
                    position = universe_at.get(name)
                    if position is None:
                        position = universe_at[name] = len(universes)
                        universes.append(name)
                    mapping.append(position)
                parts.append(_pack(mapping))
            else:
                parts.append(EMPTY)
        return _h(*parts), tuple(free), tuple(universes)

    def level(self, ref: int) -> tuple[bytes, tuple[int, ...]]:
        memo = self.level_memo.get(ref)
        if memo is not None:
            return memo
        tag, a, b = self.t.levels[ref]
        if tag == 0:
            result = (_h(b"0"), ())
        elif tag == 1:
            inner, universes = self.level(a)
            result = (_h(b"S", inner), universes)
        elif tag in (2, 3):
            (left, lu), (right, ru) = self.level(a), self.level(b)
            value, _, universes = self.combine(b"M" if tag == 2 else b"I", b"", [(left, (), lu, 0), (right, (), ru, 0)])
            result = (value, universes)
        elif tag == 4:
            result = (_h(b"P"), (a,))
        else:
            result = (_h(b"?", self.t.name_keys[a]), ())
        self.level_memo[ref] = result
        return result

    def children(self, row: int) -> tuple[int, ...]:
        tag = self.t.tag[row]
        if tag in (APP, LAM, PI):
            return self.t.x[row], self.t.y[row]
        if tag == LET:
            return self.t.x[row], self.t.y[row], self.t.z[row]
        if tag == MDATA:
            return (self.t.x[row],)
        if tag == PROJ:
            return (self.t.z[row],)
        return ()

    def get(self, row: int) -> tuple[bytes, tuple, tuple]:
        return bytes(self.H[16 * row:16 * row + 16]), self.F.get(row, ()), self.U.get(row, ())

    def ensure(self, root: int):
        done = self.done
        if done[root]:
            return
        stack = [root]
        while stack:
            row = stack[-1]
            if done[row]:
                stack.pop()
                continue
            pending = [child for child in self.children(row) if not done[child]]
            if pending:
                stack.extend(pending)
                continue
            stack.pop()
            self._compute(row)
            done[row] = 1

    def _compute(self, row: int):
        t = self.t
        tag = t.tag[row]
        if tag == BVAR:
            value, free, universes = H_BVAR, (t.x[row],), ()
        elif tag == SORT:
            level, lu = self.level(t.x[row])
            value, free, universes = self.combine(b"s", b"", [(level, (), lu, 0)])
        elif tag == CONST:
            start, count = t.y[row], t.z[row]
            levels = [self.level(ref) for ref in t.const_levels[start:start + count]]
            value, free, universes = self.combine(b"c", t.name_keys[t.x[row]],
                                                  [(level, (), lu, 0) for level, lu in levels])
        elif tag == APP:
            value, free, universes = self.combine(b"a", b"", [(*self.get(t.x[row]), 0), (*self.get(t.y[row]), 0)])
        elif tag in (LAM, PI):
            value, free, universes = self.combine(b"L" if tag == LAM else b"A", b"",
                                                  [(*self.get(t.x[row]), 0), (*self.get(t.y[row]), 1)])
        elif tag == LET:
            value, free, universes = self.combine(b"E", b"", [(*self.get(t.x[row]), 0), (*self.get(t.y[row]), 0),
                                                              (*self.get(t.z[row]), 1)])
        elif tag == LIT:
            literal = t.literals[t.x[row]]
            value = _h(b"n" if isinstance(literal, int) else b"t", str(literal).encode())
            free, universes = (), ()
        elif tag == MDATA:
            value, free, universes = self.get(t.x[row])
        elif tag == PROJ:
            value, free, universes = self.combine(b"j", t.name_keys[t.x[row]] + _pack([t.y[row]]),
                                                  [(*self.get(t.z[row]), 0)])
        else:
            value, free, universes = _h(b"f" if tag == FVAR else b"m", t.name_keys[t.x[row]]), (), ()
        self.H[16 * row:16 * row + 16] = value
        if free:
            self.F[row] = free
        if universes:
            self.U[row] = universes

    def telescope(self, root: int) -> tuple[list[int], int]:
        """The leading ∀ binders' types and the conclusion (metadata is transparent)."""
        binders = []
        row = root
        while True:
            tag = self.t.tag[row]
            if tag == MDATA:
                row = self.t.x[row]
            elif tag == PI:
                binders.append(self.t.x[row])
                row = self.t.y[row]
            else:
                return binders, row

    def statement(self, root: int) -> dict:
        self.ensure(root)
        value, free, universes = self.get(root)
        alpha = _h(b"T", value, _pack(free)) if free else value
        binders, conclusion = self.telescope(root)
        perm, exact = self._perm(binders, conclusion)
        return {"alpha": alpha.hex(), "perm": perm.hex(), "perm_exact": exact, "binders": len(binders),
                "universes": len(universes)}

    def _perm(self, binders: list[int], conclusion: int) -> tuple[bytes, bool]:
        n = len(binders)
        components = []
        for i, row in enumerate(binders):
            value, free, universes = self.get(row)
            components.append((value, tuple(i - 1 - k for k in free), universes))
        c_value, c_free, c_universes = self.get(conclusion)
        c_refs = tuple(n - 1 - k for k in c_free)
        if any(ref < 0 for _, refs, _ in components for ref in refs) or any(ref < 0 for ref in c_refs):
            raise ValueError("A statement with loose bound variables has no telescope fingerprint")
        color = [_h(b"B", value) for value, _, _ in components]
        classes = len(set(color))
        for _ in range(min(WL_ROUNDS, n + 1)):
            concluded = _h(b"C", c_value, *(color[j] for j in c_refs))
            users: list[list[bytes]] = [[] for _ in range(n)]
            for m, (_, refs, _) in enumerate(components):
                for p, j in enumerate(refs):
                    users[j].append(color[m] + p.to_bytes(4, "little"))
            for p, j in enumerate(c_refs):
                users[j].append(concluded + p.to_bytes(4, "little"))
            color = [_h(color[i], *(color[j] for j in components[i][1]), b"|", *sorted(users[i]))
                     for i in range(n)]
            refined = len(set(color))
            if refined == classes:
                break
            classes = refined
        orders = 1
        for size in Counter(color).values():
            orders *= math.factorial(size)
            if orders > PERM_ORDERS:
                concluded = _h(b"C", c_value, *(color[j] for j in c_refs))
                return _h(b"W", *sorted(color), concluded), False
        dependencies = [set(refs) for _, refs, _ in components]
        best: list = [None]

        def item(value, refs, universes, position, levels):
            levels = dict(levels)
            numbered = []
            for name in universes:
                if name not in levels:
                    levels[name] = len(levels)
                numbered.append(levels[name])
            return (value, tuple(position[j] for j in refs), tuple(numbered)), levels

        def search(position: dict, levels: dict, prefix: tuple):
            if len(position) == n:
                last, _ = item(c_value, c_refs, c_universes, position, levels)
                full = prefix + (last,)
                if best[0] is None or full < best[0]:
                    best[0] = full
                return
            available = [i for i in range(n) if i not in position and dependencies[i] <= position.keys()]
            least = min(color[i] for i in available)
            for i in available:
                if color[i] != least:
                    continue
                entry, after = item(*components[i], position, levels)
                extended = prefix + (entry,)
                if best[0] is not None and extended > best[0][:len(extended)]:
                    continue
                position[i] = len(position)
                search(position, after, extended)
                del position[i]

        if n > 900:
            concluded = _h(b"C", c_value, *(color[j] for j in c_refs))
            return _h(b"W", *sorted(color), concluded), False
        search({}, {}, ())
        parts = [b"Q"]
        for value, refs, universes in best[0]:
            parts += [value, _pack(refs), _pack(universes)]
        return _h(*parts), True

    def constants(self, root: int) -> set[int]:
        """Name references of the constants a statement mentions (and projections' structures)."""
        t = self.t
        seen, found, stack = set(), set(), [root]
        while stack:
            row = stack.pop()
            if row in seen:
                continue
            seen.add(row)
            tag = t.tag[row]
            if tag == CONST or tag == PROJ:
                found.add(t.x[row])
            stack.extend(self.children(row))
        return found

    # Display: a compact rendering of kernel terms, hiding implicit arguments of constants whose
    # types are in the same package. Display only; fingerprints never depend on it.
    def _mask(self, name: int) -> tuple[int, ...] | None:
        if name in self.masks:
            return self.masks[name]
        if self.by_name is None:
            self.by_name = {declaration[0]: declaration[3] for declaration in self.t.declarations}
        root = self.by_name.get(name)
        mask = None
        if root is not None:
            mask, row = [], root
            while True:
                tag = self.t.tag[row]
                if tag == MDATA:
                    row = self.t.x[row]
                elif tag == PI:
                    mask.append(self.t.z[row])
                    row = self.t.y[row]
                else:
                    break
            mask = tuple(mask)
        self.masks[name] = mask
        return mask

    def render(self, root: int, budget: int = STATEMENT_CHARS) -> str:
        t = self.t
        out: list[str] = []
        left = [budget]
        top = 10_000

        def put(text: str) -> bool:
            if left[0] <= 0:
                return False
            if len(text) > left[0]:
                text = text[:left[0]] + "…"
            out.append(text)
            left[0] -= len(text)
            return left[0] > 0

        def binder_name(ref: int) -> str:
            name = t.names[ref] or "x"
            if "._@." in name:
                name = name.split("._@.")[0] + "✝"
            return name

        def level(ref: int, nested: bool = False) -> str:
            tag, a, b = t.levels[ref]
            offset = 0
            while tag == 1:
                offset += 1
                tag, a, b = t.levels[a]
            if tag == 0:
                return str(offset)
            if tag in (4, 5):
                text = t.names[a] + (f" + {offset}" if offset else "")
                return f"({text})" if nested and offset else text
            text = f"{'max' if tag == 2 else 'imax'} {level(a, True)} {level(b, True)}"
            if offset:
                text = f"({text}) + {offset}"
            return f"({text})" if nested else text

        def strip(row: int) -> int:
            while t.tag[row] == MDATA:
                row = t.x[row]
            return row

        def spine(row: int):
            arguments = []
            row = strip(row)
            while t.tag[row] == APP:
                arguments.append(t.y[row])
                row = strip(t.x[row])
            return row, arguments[::-1]

        def visible(head: int, arguments: list[int]) -> list[int]:
            mask = self._mask(t.x[head]) if t.tag[head] == CONST else None
            if mask is None:
                return arguments
            return [a for i, a in enumerate(arguments) if i >= len(mask) or mask[i] == 0]

        def uses_zero(row: int) -> bool:
            self.ensure(row)
            return 0 in self.F.get(row, ())

        def closed(row: int) -> bool:
            self.ensure(row)
            return not self.F.get(row)

        def shape(row: int):
            row = strip(row)
            tag = t.tag[row]
            if tag == APP:
                head, arguments = spine(row)
                shown = visible(head, arguments)
                name = t.names[t.x[head]] if t.tag[head] == CONST else None
                if name in INFIX and len(shown) == 2:
                    return "infix", row, (name, shown), INFIX[name][1]
                if name == "Not" and len(shown) == 1:
                    return "not", row, shown, 40
                if name == "OfNat.ofNat" and len(shown) == 1 and t.tag[strip(shown[0])] == LIT:
                    return "atom", strip(shown[0]), None, top
                if not shown:
                    return "atom", head, None, top
                return "app", row, (head, shown), 1024
            if tag == PI:
                if t.z[row] == 0 and not uses_zero(t.y[row]):
                    return "arrow", row, None, 25
                return "forall", row, None, 0
            if tag in (LAM, LET):
                return "binder", row, None, 0
            if tag == SORT and t.levels[t.x[row]][0] not in (0, 1):
                return "sort", row, None, 1024
            if tag == SORT and t.levels[t.x[row]][0] == 1 and t.levels[t.levels[t.x[row]][1]][0] != 0:
                return "sort", row, None, 1024
            return "atom", row, None, top

        def go(row: int, scope: list[str], depth: int, need: int) -> bool:
            if depth > 200:
                return put("…")
            kind, row, data, precedence = shape(row)
            if precedence < need:
                return put("(") and body(kind, row, data, scope, depth) and put(")")
            return body(kind, row, data, scope, depth)

        def body(kind: str, row: int, data, scope: list[str], depth: int) -> bool:
            tag = t.tag[row]
            if kind == "infix":
                name, (lhs, rhs) = data
                symbol, precedence, associativity = INFIX[name][0], INFIX[name][1], INFIX[name][2]
                return (go(lhs, scope, depth + 1, precedence if associativity == "left" else precedence + 1)
                        and put(f" {symbol} ")
                        and go(rhs, scope, depth + 1, precedence if associativity == "right" else precedence + 1))
            if kind == "not":
                return put("¬") and go(data[0], scope, depth + 1, 40)
            if kind == "app":
                head, shown = data
                if not go(head, scope, depth + 1, 1024):
                    return False
                return all(put(" ") and go(argument, scope, depth + 1, 1025) for argument in shown)
            if kind == "arrow":
                return (go(t.x[row], scope, depth + 1, 26) and put(" → ")
                        and go(t.y[row], scope + ["_"], depth + 1, 0))
            if kind == "forall":
                if not put("∀"):
                    return False
                while True:
                    info, first, names = t.z[row], t.x[row], []
                    while True:
                        names.append(binder_name(t.w[row]))
                        following = strip(t.y[row])
                        if not (t.tag[following] == PI and t.z[following] == info and t.x[following] == first
                                and closed(first) and (info != 0 or uses_zero(t.y[following]))):
                            break
                        row = following
                    opening, closing = {0: "()", 1: "{}", 2: "⦃⦄", 3: "[]"}[info]
                    label = "" if info == 3 and all(n.startswith("inst") for n in names) else " ".join(names) + " : "
                    if not (put(f" {opening}{label}") and go(first, scope + names[:-1], depth + 1, 0) and put(closing)):
                        return False
                    scope = scope + names
                    following = strip(t.y[row])
                    if t.tag[following] == PI and not (t.z[following] == 0 and not uses_zero(t.y[following])):
                        row = following
                        continue
                    return put(", ") and go(t.y[row], scope, depth + 1, 0)
            if kind == "binder":
                name = binder_name(t.w[row])
                if tag == LAM:
                    return (put(f"fun ({name} : ") and go(t.x[row], scope, depth + 1, 0) and put(") ↦ ")
                            and go(t.y[row], scope + [name], depth + 1, 0))
                return (put(f"let {name} := ") and go(t.y[row], scope, depth + 1, 0) and put("; ")
                        and go(t.z[row], scope + [name], depth + 1, 0))
            if kind == "sort":
                level_tag, a, _ = t.levels[t.x[row]]
                if level_tag == 1:
                    return put(f"Type {level(a, True)}")
                return put(f"Sort {level(t.x[row], True)}")
            if tag == BVAR:
                k = t.x[row]
                return put(scope[-1 - k] if k < len(scope) else f"#{k}")
            if tag == CONST:
                return put(t.names[t.x[row]])
            if tag == SORT:
                return put("Prop" if t.levels[t.x[row]][0] == 0 else "Type")
            if tag == LIT:
                literal = t.literals[t.x[row]]
                return put(str(literal) if isinstance(literal, int) else json.dumps(literal, ensure_ascii=False))
            if tag in (FVAR, MVAR):
                return put(("?" if tag == MVAR else "") + t.names[t.x[row]])
            if tag == PROJ:
                return go(t.z[row], scope, depth + 1, top) and put(f".{t.y[row] + 1}")
            return put("?")

        go(root, [], 0, 0)
        return "".join(out)


SCHEMA = """
CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT NOT NULL);
CREATE TABLE decls(id INTEGER PRIMARY KEY, name TEXT NOT NULL, kind TEXT NOT NULL, alpha TEXT NOT NULL,
                   perm TEXT NOT NULL, perm_exact INTEGER NOT NULL, binders INTEGER NOT NULL,
                   universes INTEGER NOT NULL, constants INTEGER NOT NULL, type_sha256 TEXT,
                   axioms TEXT NOT NULL, statement TEXT NOT NULL);
CREATE TABLE consts(id INTEGER PRIMARY KEY, name TEXT NOT NULL UNIQUE);
CREATE TABLE stmt_uses(decl INTEGER NOT NULL, const INTEGER NOT NULL);
CREATE TABLE any_uses(decl INTEGER NOT NULL, const INTEGER NOT NULL);
"""
INDEXES = """
CREATE INDEX decls_name ON decls(name);
CREATE INDEX decls_alpha ON decls(alpha);
CREATE INDEX decls_perm ON decls(perm);
CREATE INDEX stmt_uses_const ON stmt_uses(const, decl);
CREATE INDEX any_uses_const ON any_uses(const, decl);
"""


def cache_root(registry_dir: Path | None = None) -> Path:
    return registry._checked_path(registry.root(registry_dir), f"search/{SCHEME}")


def _manifest(package: Path) -> dict:
    manifest = packages.read_manifest(package)
    for name in ("constructors.json", "declarations.jsonl"):
        if packages.artifact_digest(package, name) != manifest["files"][name]:
            raise ValueError(f"Immutable package artifact changed: {name}")
    return manifest


def build_index(package: Path, destination: Path, progress=lambda message: None) -> dict:
    """Index one package: fingerprints, constants and a rendering of every statement."""
    started = time.monotonic()
    manifest = _manifest(package)
    progress(f"reading {package} ({manifest['counts']['expressions']:,} expressions)")
    terms = Terms.from_package(package, manifest, progress)
    rows = list(packages.declarations(package))
    if len(rows) != len(terms.declarations):
        raise ValueError("declarations.jsonl and terms.n disagree on the declaration count")
    canon = Canon(terms)
    destination.parent.mkdir(parents=True, exist_ok=True)
    handle, temporary = tempfile.mkstemp(prefix=".index-", suffix=".sqlite", dir=destination.parent)
    os.close(handle)
    try:
        connection = sqlite3.connect(temporary)
        connection.executescript(SCHEMA)
        const_ids: dict[int, int] = {}

        def const_id(ref: int) -> int:
            found = const_ids.get(ref)
            if found is None:
                found = const_ids[ref] = len(const_ids)
            return found

        decls, stmt_uses, any_uses = [], [], []
        exact = 0
        for index, ((name_ref, kind, _, type_ref), row) in enumerate(zip(terms.declarations, rows)):
            if row["name_ref"] != name_ref:
                raise ValueError("declarations.jsonl and terms.n disagree on declaration order")
            keys = canon.statement(type_ref)
            exact += keys["perm_exact"]
            constants = canon.constants(type_ref)
            stmt_uses.extend((index, const_id(ref)) for ref in constants)
            any_uses.extend((index, const_id(ref)) for ref in terms.expression_names.get(name_ref, ()))
            decls.append((index, terms.names[name_ref], KIND_NAMES[kind], keys["alpha"], keys["perm"],
                          int(keys["perm_exact"]), keys["binders"], keys["universes"], len(constants),
                          row.get("type_sha256"), json.dumps(row.get("axioms", [])), canon.render(type_ref)))
            if (index + 1) % 20000 == 0:
                progress(f"fingerprinted {index + 1:,} of {len(rows):,} statements")
        connection.executemany("INSERT INTO decls VALUES (?,?,?,?,?,?,?,?,?,?,?,?)", decls)
        connection.executemany("INSERT INTO consts VALUES (?,?)",
                               ((cid, terms.names[ref]) for ref, cid in const_ids.items()))
        connection.executemany("INSERT INTO stmt_uses VALUES (?,?)", stmt_uses)
        connection.executemany("INSERT INTO any_uses VALUES (?,?)", any_uses)
        connection.executescript(INDEXES)
        meta = {"scheme": SCHEME, "package": manifest["name"], "package_sha256": manifest["package_sha256"],
                "declarations": str(len(decls)), "perm_exact": str(exact), "built": lean.now(),
                "elapsed_seconds": str(round(time.monotonic() - started, 2))}
        connection.executemany("INSERT INTO meta VALUES (?,?)", meta.items())
        connection.commit()
        connection.close()
        os.chmod(temporary, 0o644)
        os.replace(temporary, destination)
    except BaseException:
        Path(temporary).unlink(missing_ok=True)
        raise
    return {**meta, "index": str(destination), "declarations": len(decls), "perm_exact": exact,
            "elapsed_seconds": round(time.monotonic() - started, 2)}


def _sources(registry_dir: Path | None, package_dirs: list[Path] | None) -> list[dict]:
    """The packages to search: given package directories, or every installed package."""
    if package_dirs:
        found = []
        for path in package_dirs:
            manifest = packages.read_manifest(path)
            found.append({"name": manifest["name"], "package_sha256": manifest["package_sha256"], "path": path})
        return found
    root = registry.root(registry_dir)
    return [{"name": entry["name"], "package_sha256": entry["package_sha256"], "path": root / entry["path"]}
            for entry in registry.entries(registry_dir)]


def ensure_index(source: dict, registry_dir: Path | None = None, *, rebuild: bool = False,
                 progress=lambda message: None) -> tuple[Path, dict | None]:
    package = Path(source["path"])
    manifest = packages.read_manifest(package)
    if any(source.get(key) != manifest[key] for key in ("name", "package_sha256")):
        raise ValueError("Search source identity differs from its package manifest")
    path = registry._checked_path(registry.root(registry_dir),
                                  f"search/{SCHEME}/{manifest['package_sha256']}.sqlite")
    if path.exists() and not path.is_file():
        raise ValueError(f"Search index is not a regular file: {path}")
    if path.is_file() and not rebuild:
        meta = _meta(path)
        if meta.get("scheme") == SCHEME and meta.get("package_sha256") == source["package_sha256"]:
            return path, None
    built = build_index(package, path, progress)
    return path, built


def _meta(path: Path) -> dict:
    connection = sqlite3.connect(f"{path.resolve().as_uri()}?mode=ro", uri=True)
    try:
        return dict(connection.execute("SELECT key, value FROM meta"))
    finally:
        connection.close()


COLUMNS = "id, name, kind, alpha, perm, perm_exact, binders, universes, constants, axioms, statement"


def _result(package: str, row) -> dict:
    (_, name, kind, alpha, perm, perm_exact, binders, universes, constants, axioms, statement) = row
    return {"package": package, "name": name, "kind": kind, "statement": statement,
            "alpha": alpha, "perm": perm, "perm_exact": bool(perm_exact), "binders": binders,
            "axioms": json.loads(axioms)}


def _query(sources, registry_dir, build_progress, run) -> list[dict]:
    results = []
    for source in sources:
        path, _ = ensure_index(source, registry_dir, progress=build_progress)
        connection = sqlite3.connect(f"{path.resolve().as_uri()}?mode=ro", uri=True)
        connection.create_function("REGEXP", 2, lambda pattern, text: re.search(pattern, text) is not None,
                                   deterministic=True)
        try:
            results += [_result(source["name"], row) for row in run(connection)]
        finally:
            connection.close()
    return results


def by_name(query: str, *, mode: str = "substring", kind: str | None = None, limit: int = 30,
            registry_dir=None, package_dirs=None, progress=lambda message: None) -> list[dict]:
    if mode == "exact":
        where, value = "name = ?", query
    elif mode == "prefix":
        where, value = "name LIKE ? ESCAPE '\\'", query.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_") + "%"
    elif mode == "regex":
        re.compile(query)
        where, value = "name REGEXP ?", query
    else:
        where, value = "instr(lower(name), lower(?)) > 0", query
    clause, arguments = _kind(kind)

    def run(connection):
        return connection.execute(f"SELECT {COLUMNS} FROM decls WHERE {where}{clause} ORDER BY length(name), name "
                                  "LIMIT ?", (value, *arguments, limit)).fetchall()
    found = _query(_sources(registry_dir, package_dirs), registry_dir, progress, run)
    found.sort(key=lambda item: (len(item["name"]), item["name"], item["package"]))
    return found[:limit]


def _kind(kind: str | None) -> tuple[str, tuple]:
    if kind is None:
        return "", ()
    if kind not in KIND_NAMES:
        raise ValueError(f"Unknown kind {kind!r}; one of {', '.join(KIND_NAMES)}")
    return " AND kind = ?", (kind,)


def by_fingerprint(alpha: str | None, perm: str | None, *, kind=None, limit=100, registry_dir=None,
                   package_dirs=None, exclude: tuple[str, str] | None = None, progress=lambda message: None) -> list[dict]:
    """Declarations whose statement has this alpha fingerprint, or this perm fingerprint."""
    clause, arguments = _kind(kind)

    def run(connection):
        return connection.execute(f"SELECT {COLUMNS} FROM decls WHERE (alpha = ? OR perm = ?){clause} "
                                  "ORDER BY name LIMIT ?", (alpha or "", perm or "", *arguments, limit)).fetchall()
    found = _query(_sources(registry_dir, package_dirs), registry_dir, progress, run)
    for item in found:
        item["match"] = "alpha" if item["alpha"] == alpha else "perm"
    if exclude is not None:
        found = [item for item in found if (item["package"], item["name"]) != exclude]
    found.sort(key=lambda item: (item["match"] != "alpha", item["name"], item["package"]))
    return found[:limit]


def by_constants(constants: list[str], *, within: str = "statement", kind=None, limit=30, registry_dir=None,
                 package_dirs=None, progress=lambda message: None) -> list[dict]:
    """Declarations whose statement (or, with within="any", statement or proof) mentions every
    given constant; smallest statements first."""
    if not constants:
        raise ValueError("Give at least one constant name")
    table = "stmt_uses" if within == "statement" else "any_uses"
    clause, arguments = _kind(kind)
    names = sorted(set(constants))

    def run(connection):
        ids = [row[0] for row in connection.execute(
            f"SELECT id FROM consts WHERE name IN ({','.join('?' * len(names))})", names)]
        if len(ids) != len(names):
            return []
        return connection.execute(
            f"SELECT {COLUMNS} FROM decls WHERE id IN (SELECT decl FROM {table} WHERE const IN "
            f"({','.join('?' * len(ids))}) GROUP BY decl HAVING COUNT(DISTINCT const) = ?){clause} "
            "ORDER BY constants, length(statement), name LIMIT ?", (*ids, len(ids), *arguments, limit)).fetchall()
    found = _query(_sources(registry_dir, package_dirs), registry_dir, progress, run)
    found.sort(key=lambda item: (len(item["statement"]), item["name"]))
    return found[:limit]


def fingerprints_of(name: str, *, registry_dir=None, package_dirs=None, progress=lambda message: None) -> list[dict]:
    return by_name(name, mode="exact", limit=1000, registry_dir=registry_dir, package_dirs=package_dirs,
                   progress=progress)


# Statements typed by an agent: elaborated by Lean, fingerprinted by the same code.
QUERY = r"""
section
set_option relaxedAutoImplicit false
{opens}
axiom _n1_query {signature}
end

namespace N1Query
open Lean

structure Tables where
  nameIds : Std.HashMap Name Nat := {{}}
  names : Array Json := #[]
  levelIds : Std.HashMap Level Nat := {{}}
  levels : Array Json := #[]
  exprIds : ExprStructMap Nat := {{}}
  expressions : Array Json := #[]

abbrev M := StateRefT Tables IO

partial def nameId (name : Name) : M Nat := do
  if let some id := (← get).nameIds[name]? then return id
  let row ← match name with
    | .anonymous => pure <| Json.arr #[toJson (0 : Nat)]
    | .str parent segment => do pure <| .arr #[toJson (1 : Nat), toJson (← nameId parent), toJson segment]
    | .num parent segment => do pure <| .arr #[toJson (2 : Nat), toJson (← nameId parent), toJson segment]
  let id := (← get).names.size
  modify fun s => {{ s with nameIds := s.nameIds.insert name id, names := s.names.push row }}
  return id

partial def levelId (level : Level) : M Nat := do
  if let some id := (← get).levelIds[level]? then return id
  let row ← match level with
    | .zero => pure <| Json.arr #[toJson (0 : Nat)]
    | .succ u => do pure <| .arr #[toJson (1 : Nat), toJson (← levelId u)]
    | .max u v => do pure <| .arr #[toJson (2 : Nat), toJson (← levelId u), toJson (← levelId v)]
    | .imax u v => do pure <| .arr #[toJson (3 : Nat), toJson (← levelId u), toJson (← levelId v)]
    | .param n => do pure <| .arr #[toJson (4 : Nat), toJson (← nameId n)]
    | .mvar n => do pure <| .arr #[toJson (5 : Nat), toJson (← nameId n.name)]
  let id := (← get).levels.size
  modify fun s => {{ s with levelIds := s.levelIds.insert level id, levels := s.levels.push row }}
  return id

def binderTag : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

partial def exprId (e : Expr) : M Nat := do
  let key : ExprStructEq := ⟨e⟩
  if let some id := (← get).exprIds[key]? then return id
  let row ← match e with
    | .bvar i => pure <| Json.arr #[toJson (0 : Nat), toJson i]
    | .fvar i => do pure <| .arr #[toJson (1 : Nat), toJson (← nameId i.name)]
    | .mvar i => do pure <| .arr #[toJson (2 : Nat), toJson (← nameId i.name)]
    | .sort u => do pure <| .arr #[toJson (3 : Nat), toJson (← levelId u)]
    | .const n us => do pure <| .arr #[toJson (4 : Nat), toJson (← nameId n), toJson (← us.mapM levelId)]
    | .app f a => do pure <| .arr #[toJson (5 : Nat), toJson (← exprId f), toJson (← exprId a)]
    | .lam n t b i => do pure <| .arr #[toJson (6 : Nat), toJson (← nameId n), toJson (← exprId t),
        toJson (← exprId b), toJson (binderTag i)]
    | .forallE n t b i => do pure <| .arr #[toJson (7 : Nat), toJson (← nameId n), toJson (← exprId t),
        toJson (← exprId b), toJson (binderTag i)]
    | .letE n t v b nd => do pure <| .arr #[toJson (8 : Nat), toJson (← nameId n), toJson (← exprId t),
        toJson (← exprId v), toJson (← exprId b), toJson nd]
    | .lit (.natVal v) => pure <| .arr #[toJson (9 : Nat), toJson (0 : Nat), toJson v]
    | .lit (.strVal v) => pure <| .arr #[toJson (9 : Nat), toJson (1 : Nat), toJson v]
    | .mdata _ b => do pure <| .arr #[toJson (10 : Nat), Json.arr #[], toJson (← exprId b)]
    | .proj n i b => do pure <| .arr #[toJson (11 : Nat), toJson (← nameId n), toJson i, toJson (← exprId b)]
  let id := (← get).expressions.size
  modify fun s => {{ s with exprIds := s.exprIds.insert key id, expressions := s.expressions.push row }}
  return id

def run : CoreM Unit := do
  let some info := (← getEnv).find? `_n1_query | throwError "n1: the statement did not elaborate"
  let ((type, params), tables) ← (do
      let type ← exprId info.type
      let params ← info.levelParams.mapM nameId
      return (type, params) : M (Nat × List Nat)).run {{}}
  let pretty ← Meta.MetaM.run' do return toString (← Meta.ppExpr info.type)
  IO.println ("N1QUERY " ++ (Json.mkObj [("type", toJson type), ("levelParams", toJson params),
    ("pretty", toJson pretty),
    ("names", .arr tables.names), ("levels", .arr tables.levels),
    ("expressions", .arr tables.expressions)]).compress)

end N1Query

#eval N1Query.run
"""


def query_source(statement: str, imports: list[str], opens: list[str]) -> str:
    """Lean source that elaborates `statement` as `axiom _n1_query …` and prints its kernel rows.
    A statement starting with a binder or `:` is a signature; anything else is a type."""
    text = statement.strip()
    signature = text if text[:1] in "({[⦃:" else f": {text}"
    header = "".join(f"import {module}\n" for module in ["Lean", *imports])
    opened = f"open {' '.join(opens)}" if opens else ""
    return header + QUERY.format(opens=opened, signature=signature)


def fingerprint_statement(statement: str, imports: list[str], opens: list[str], env, *, memory_mb: int = 8192,
                          threads: int = 2, timeout: float | None = 600) -> dict:
    from . import goals
    source = query_source(statement, imports, opens)
    result = goals.run_lean_source(env, source, memory_mb=memory_mb, threads=threads, timeout=timeout)
    payload = None
    for message in result["messages"]:
        data = message.get("data", "")
        if message.get("severity") == "information" and data.startswith("N1QUERY "):
            payload = json.loads(data[len("N1QUERY "):])
    errors = [m for m in result["messages"] if m.get("severity") == "error"]
    if payload is None or errors:
        details = "; ".join(f"{m.get('pos', {}).get('line')}:{m.get('pos', {}).get('column')}: {m.get('data')}"
                            for m in errors[:5]) or (result.get("stderr") or "no output")
        raise ValueError(f"Lean did not elaborate the statement: {details}")
    terms = Terms.from_rows(payload["names"], payload["levels"], payload["expressions"])
    canon = Canon(terms)
    keys = canon.statement(payload["type"])
    return {"statement": statement, "elaborated": payload.get("pretty") or canon.render(payload["type"]), **keys,
            "constants": sorted(terms.names[ref] for ref in canon.constants(payload["type"])),
            "imports": imports, "lean_seconds": result["elapsed_seconds"]}


# The command group.
app = typer.Typer(help="Structural search over installed N1 packages: by name, by statement fingerprint "
                       "(up to renaming bound variables, and up to reordering hypotheses) and by the "
                       "constants a statement uses.", no_args_is_help=True)

RegistryOption = Annotated[Optional[Path], typer.Option("--registry", envvar="N1_REGISTRY", file_okay=False,
                                                        help="Local registry (default src/.build/registry).")]
PackageOption = Annotated[Optional[list[Path]], typer.Option(
    "--package", "-p", exists=True, file_okay=False,
    help="Search this package directory instead of the registry (repeatable).")]
KindOption = Annotated[Optional[str], typer.Option("--kind", help="Only this kind: theorem, definition, axiom, …")]
LimitOption = Annotated[int, typer.Option("--limit", min=1)]


class Modulo(str, Enum):
    alpha = "alpha"
    perm = "perm"


class Within(str, Enum):
    statement = "statement"
    any = "any"


def _cli():
    from . import cli
    return cli


@app.command("index")
def index_command(package_dirs: PackageOption = None, registry_dir: RegistryOption = None,
                  rebuild: Annotated[bool, typer.Option(help="Rebuild even if a current index exists.")] = False):
    """Build (or confirm) the search index of every installed package, or of the given packages."""
    cli = _cli()

    def run():
        report = []
        for source in _sources(registry_dir, package_dirs):
            path, built = ensure_index(source, registry_dir, rebuild=rebuild, progress=cli.progress)
            meta = built or _meta(path)
            report.append({"package": source["name"], "package_sha256": source["package_sha256"],
                           "index": str(path), "status": "built" if built else "current",
                           "declarations": int(meta["declarations"]), "perm_exact": int(meta["perm_exact"]),
                           "elapsed_seconds": float(meta["elapsed_seconds"]), "scheme": SCHEME})
        cli.emit(report)
    cli.guarded(run)


@app.command("name")
def name_command(query: str,
                 exact: Annotated[bool, typer.Option(help="The whole name.")] = False,
                 prefix: Annotated[bool, typer.Option(help="Names starting with QUERY.")] = False,
                 regex: Annotated[bool, typer.Option(help="QUERY is a regular expression.")] = False,
                 kind: KindOption = None, limit: LimitOption = 30, package_dirs: PackageOption = None,
                 registry_dir: RegistryOption = None):
    """Declarations by name (case-insensitive substring by default)."""
    cli = _cli()
    mode = "exact" if exact else "prefix" if prefix else "regex" if regex else "substring"
    cli.guarded(lambda: cli.emit(by_name(query, mode=mode, kind=kind, limit=limit, registry_dir=registry_dir,
                                         package_dirs=package_dirs, progress=cli.progress)))


def _matches(keys: dict, modulo: Modulo, **options) -> list[dict]:
    return by_fingerprint(keys["alpha"], keys["perm"] if modulo == Modulo.perm else None, **options)


@app.command("like")
def like_command(name: str,
                 modulo: Annotated[Modulo, typer.Option(help="alpha: same statement up to renaming; perm: "
                                                             "also up to reordering hypotheses.")] = Modulo.perm,
                 kind: KindOption = None, limit: LimitOption = 100, package_dirs: PackageOption = None,
                 registry_dir: RegistryOption = None):
    """Other declarations with the same statement as the declaration NAME."""
    cli = _cli()

    def run():
        found = fingerprints_of(name, registry_dir=registry_dir, package_dirs=package_dirs, progress=cli.progress)
        if not found:
            raise ValueError(f"No declaration named {name} in the searched packages")
        query = found[0]
        same = _matches(query, modulo, kind=kind, limit=limit, registry_dir=registry_dir, package_dirs=package_dirs,
                        exclude=(query["package"], name), progress=cli.progress)
        cli.emit({"query": query, "modulo": modulo.value, "matches": same})
    cli.guarded(run)


@app.command("fingerprint")
def fingerprint_command(fingerprint: str, kind: KindOption = None, limit: LimitOption = 100,
                        package_dirs: PackageOption = None, registry_dir: RegistryOption = None):
    """Declarations whose statement has this alpha or perm fingerprint (hex)."""
    cli = _cli()

    def run():
        if not re.fullmatch(r"[0-9a-f]{32}", fingerprint):
            raise ValueError("A fingerprint is 32 lowercase hex digits")
        cli.emit(by_fingerprint(fingerprint, fingerprint, kind=kind, limit=limit, registry_dir=registry_dir,
                                package_dirs=package_dirs, progress=cli.progress))
    cli.guarded(run)


@app.command("uses")
def uses_command(constants: Annotated[list[str], typer.Argument(help="Constant names, all of which must occur.")],
                 within: Annotated[Within, typer.Option("--in", help="statement: in the statement; any: in the "
                                                                    "statement or the proof/value.")] = Within.statement,
                 kind: KindOption = None, limit: LimitOption = 30, package_dirs: PackageOption = None,
                 registry_dir: RegistryOption = None):
    """Declarations whose statement mentions every given constant, smallest statements first."""
    cli = _cli()
    cli.guarded(lambda: cli.emit(by_constants(constants, within=within.value, kind=kind, limit=limit,
                                              registry_dir=registry_dir, package_dirs=package_dirs,
                                              progress=cli.progress)))


@app.command("statement")
def statement_command(
    statement: Annotated[str, typer.Argument(help="A Lean type, such as '∀ (a b : Nat), a + b = b + a', or a "
                                                  "signature, such as '(a b : Nat) : a + b = b + a'.")],
    imports: Annotated[Optional[list[str]], typer.Option("--import", help="Modules to elaborate it in "
                                                                          "(repeatable; Init is always there).")] = None,
    opens: Annotated[Optional[list[str]], typer.Option("--open", help="Namespaces to open (repeatable).")] = None,
    modulo: Annotated[Modulo, typer.Option(help="alpha: up to renaming; perm: also up to reordering "
                                                "hypotheses.")] = Modulo.perm,
    environment: Annotated[Optional[Path], typer.Option("--environment", "-e", envvar="N1_ENVIRONMENT",
                                                        dir_okay=False, help="Environment record (`n env -o`).")] = None,
    memory_mb: Annotated[int, typer.Option("--memory-mb", envvar="N1_LEAN_MEMORY_MB", min=512)] = 8192,
    threads: Annotated[int, typer.Option("--threads", envvar="N1_LEAN_THREADS", min=1)] = 2,
    kind: KindOption = None, limit: LimitOption = 100, package_dirs: PackageOption = None,
    registry_dir: RegistryOption = None,
):
    """Elaborate a statement with Lean, fingerprint it, and find every declaration with the same
    statement up to renaming (and, by default, reordering of hypotheses)."""
    cli = _cli()

    def run():
        env = lean.resolve_environment(environment)
        keys = fingerprint_statement(statement, imports or [], opens or [], env, memory_mb=memory_mb, threads=threads)
        found = _matches(keys, modulo, kind=kind, limit=limit, registry_dir=registry_dir, package_dirs=package_dirs,
                         progress=cli.progress)
        cli.emit({"query": keys, "modulo": modulo.value, "matches": found})
    cli.guarded(run)
