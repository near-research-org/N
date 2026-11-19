"""Storage and indexed retrieval of compiled N scopes."""
from contextlib import closing
import os
from pathlib import Path
import sqlite3
import tempfile
import zlib


def index_path(catalog):
    return Path(str(catalog) + ".typed.sqlite3")


def build_index(catalog, records, arithmetic, coverage):
    target = index_path(catalog)
    target.parent.mkdir(parents=True, exist_ok=True)
    count = mathlib_count = 0
    extra = []
    with tempfile.TemporaryDirectory(dir=target.parent, prefix=".n-library-") as temp:
        new = Path(temp) / "index"
        with closing(sqlite3.connect(new)) as db, db, records.open(encoding="utf-8") as stream:
            db.execute("CREATE TABLE rules (name TEXT PRIMARY KEY, lhs TEXT, rhs TEXT, "
                       "scope BLOB) WITHOUT ROWID")
            db.execute("CREATE TABLE exact(name TEXT PRIMARY KEY, scope TEXT) WITHOUT ROWID")
            for line in stream:
                module, scope = line.rstrip("\n").split("\t", 1)
                if module in {"E", "e"}:
                    name = scope.split("\t", 1)[0]
                    db.execute("INSERT INTO exact VALUES (?,?)", (name, scope))
                    if module == "E":
                        extra.append(name)
                    continue
                name, mode, _, _, _, lhs, rhs, *_ = scope.split("\t")
                if mode != "typed":
                    raise ValueError(f"Unexpected scope interpretation for {name}.")
                db.execute("INSERT INTO rules VALUES (?, ?, ?, ?)",
                           (name, lhs, rhs, zlib.compress(scope.encode(), 1)))
                count += 1
                if module == "M":
                    mathlib_count += 1

            typed_names = "SELECT 1 FROM rules WHERE name=?"
            additional_exact = sum(db.execute(typed_names, (name,)).fetchone() is None for name in extra)
            unique = mathlib_count + additional_exact
            db.execute("CREATE INDEX conclusions ON rules(lhs, rhs)")
            db.execute("CREATE TABLE arithmetic(name TEXT PRIMARY KEY, scope TEXT) WITHOUT ROWID")
            db.executemany("INSERT INTO arithmetic VALUES (?, ?)",
                           ((row.split("\t", 1)[0], row) for row in arithmetic))
            if (count, mathlib_count) != (coverage.environment_typed, coverage.typed):
                raise ValueError("Typed catalog entry count differs from the Lean scan.")
            if len(extra) != coverage.exact:
                raise ValueError("Exact arithmetic catalog entry count differs from the Lean scan.")
        os.replace(new, target)
    return unique


def scope_fields(path):
    with path.open(encoding="utf-8") as stream:
        if stream.readline() != "N scope 1\n":
            return None
        fields = stream.readline().rstrip("\n").split("\t")
        if fields[1:2] == ["typed"]:
            if len(fields) not in (5, 11):
                raise ValueError(f"Incomplete typed scope metadata in {path}")
            return fields
    return None


def value_scope(fields):
    # The exporter uses a reserved packed reflexive row to bind a *value*
    # caption. Such a declaration is an operand, never a proof-search rule.
    if not fields or len(fields) != 5 or fields[1:3] != ["typed", "value"] or not fields[4].startswith("~"):
        return False
    root = fields[4].rsplit("|", 1)[-1].split()
    return (len(root) >= 7 and root[:2] == ["A", "I"] and root[-4] == "#0"
            and root[-1] == "U" and root[-2] == root[-3])


def has_stored_scopes(db):
    # The prototype search index only held patterns, so it cannot supply an N scope.
    return db.execute("SELECT 1 FROM sqlite_schema WHERE type='table' AND name='exact'").fetchone() is not None


def stored_scope(scope):
    return zlib.decompress(scope).decode() if isinstance(scope, bytes) else scope


def candidates(source, fields, legacy):
    left, right = fields[:2]
    database = index_path(source.parent / ".n-lean-catalog")
    for sibling in sorted(source.parent.glob("*.n.scope")):
        native = Path(str(sibling)[:-6])
        if native == source or not native.is_file():
            continue
        row = scope_fields(sibling)
        if row and not value_scope(row):
            metadata = row[5:] or legacy(native, row[0])
            yield tuple(metadata[2:])
    if database.is_file():
        with closing(sqlite3.connect(database.resolve().as_uri() + "?mode=ro", uri=True)) as db:
            if not has_stored_scopes(db):
                return
            for lhs, rhs in dict.fromkeys(((left, right), (right, left))):
                for a, b in dict.fromkeys(((lhs, rhs), (lhs, "*"), ("*", rhs), ("*", "*"))):
                    for (scope,) in db.execute(
                            "SELECT scope FROM rules WHERE lhs = ? AND rhs = ? ORDER BY name", (a, b)):
                        yield tuple(stored_scope(scope).split("\t")[7:])


def write_search_input(path, source, fields, legacy):
    with path.open("w", encoding="utf-8") as stream:
        stream.write("\t".join(fields[2:]) + "\n")
        seen = set()
        for row in candidates(source, fields, legacy):
            if row[-1] not in seen:
                stream.write("\t".join(row) + "\n")
                seen.add(row[-1])


def imported_scope(catalog, name):
    """Read the serialized N scope without consulting the Lean environment."""
    database = index_path(catalog)
    if not database.is_file():
        return None
    with closing(sqlite3.connect(database.resolve().as_uri() + "?mode=ro", uri=True)) as db:
        if not has_stored_scopes(db):
            return None
        preferred = db.execute("SELECT scope FROM exact WHERE name = ?", (name,)).fetchone()
        if preferred:
            return preferred[0]
        record = db.execute("SELECT scope FROM rules WHERE name = ?", (name,)).fetchone()
        if record:
            row = stored_scope(record[0])
            program = row.split("\t")[4]
            if program.startswith("~"):
                for index, node in enumerate(program[1:].split("|")):
                    for token in node.split():
                        if token.startswith("#") and (not token[1:].isdigit() or int(token[1:]) >= index):
                            raise ValueError(f"Invalid subterm reference in the stored scope for {name}.")
            return row
    return None
