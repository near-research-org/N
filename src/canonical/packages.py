"""Resolve installed N modules and stage their declarations for Bend."""
from __future__ import annotations

from contextlib import contextmanager
from dataclasses import dataclass, field
from functools import lru_cache
from hashlib import sha256
import fcntl
import json
import os
from pathlib import Path
import subprocess
import tempfile

from .compiler import CompileError, ROOT, find_bend, proof_source
from .typed_library import value_scope


@dataclass(frozen=True, order=True)
class Import:
    module: str
    name: str

    @property
    def qualified(self):
        return f"{self.module}.{self.name}"

    def line(self):
        return f"from {self.module} import {self.name}"


@dataclass
class PackageBuild:
    source: Path
    direct: list = field(default_factory=list)
    records: dict = field(default_factory=dict)
    files: dict = field(default_factory=dict)
    dependencies: dict = field(default_factory=dict)

    def used(self, lean, steps=(), replay_log=""):
        applied = {line.strip()[len("-- N applied "):] for line in lean.splitlines()
                   if line.strip().startswith("-- N applied ")}
        constants = {step.split(":")[-1] for step in steps}
        constants.update(line.removeprefix("Lean theorem ") for line in applied if line.startswith("Lean theorem "))
        constants.update(line.split("N applied ", 1)[1].strip() for line in replay_log.splitlines()
                         if "N applied " in line)
        used = set(self.direct)
        for key, filename in self.files.items():
            if (filename in applied or f"-- {filename} defines " in lean
                    or self.records[key].get("origin") in constants):
                used.add(key)
        inherited = {d for key in used for d in self.dependencies[key]}
        return sorted((used - inherited) | set(self.direct))

    def annotate(self, text, steps=(), replay_log=""):
        used = self.used(text, steps, replay_log)
        if not used:
            return text
        return text + "\n" + "".join(f"-- {key.line()}\n" for key in used) + "".join(
            f"-- N package pin {name} {record['sha256']}\n"
            for name, record in self.closure(used).items())

    def closure(self, keys):
        seen = set()
        def visit(key):
            if key not in seen:
                seen.add(key)
                for dep in self.dependencies[key]:
                    visit(dep)
        for key in keys:
            visit(key)
        return {key.qualified: self.records[key] for key in sorted(seen)}


def roots(root):
    paths = [root / "stdlib", *(Path(p).expanduser() for p in
                                os.environ.get("N_PATH", "").split(os.pathsep) if p)]
    return list(dict.fromkeys(p.resolve() for p in paths))


def header_binary(root, bend):
    return frontend_binary(root, bend, "ModuleHeader.bend")


def frontend_binary(root, bend, entrypoint):
    executable = Path(find_bend(bend)).resolve()
    sources = sorted((Path(root) / "src/bend").glob("*.bend"))
    # Reuse a checked Bend executable for the current compiler and source tree.
    return _frontend_binary(entrypoint, str(executable), executable.stat().st_mtime_ns,
                          tuple((str(p), p.stat().st_mtime_ns) for p in sources))


@lru_cache(maxsize=8)
def _frontend_binary(entrypoint, executable, mtime, sources):
    digest = sha256(Path(executable).read_bytes())
    for path, _ in sources:
        digest.update(Path(path).read_bytes())
    if entrypoint != "ModuleHeader.bend":
        digest.update(entrypoint.encode())
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "n-modules"
    cache.mkdir(parents=True, exist_ok=True)
    driver = Path(sources[0][0]).parent / entrypoint
    target = cache / digest.hexdigest()
    if not target.is_file():
        with tempfile.TemporaryDirectory(dir=cache) as tmp:
            binary = Path(tmp) / "frontend"
            result = subprocess.run([executable, driver, "-o", binary], capture_output=True,
                                    text=True, timeout=120)
            if result.returncode:
                raise CompileError(result.stderr.strip() or result.stdout.strip())
            os.replace(binary, target)
    return target


def split_header(source, output, root, bend):
    original = source.read_bytes()
    if not original.lstrip().startswith(b"from"):
        return [], original, original
    snapshot = output.with_suffix(".input")
    snapshot.write_bytes(original)
    result = subprocess.run([header_binary(root, bend), snapshot, output], capture_output=True, text=True, timeout=120)
    if result.returncode:
        raise CompileError(result.stderr.strip() or result.stdout.strip())
    lines = Path(str(output) + ".imports").read_text().splitlines()
    return [Import(*line.split("\t")) for line in lines], output.read_bytes(), original


def discover(directories):
    found = {}
    for root in directories:
        for path in sorted(root.rglob("*.n")):
            if not path.is_file():
                continue
            rel = path.relative_to(root)
            if len(rel.parts) < 2 or not all(p.isascii() and p.isidentifier() for p in rel.parts[:-1]):
                continue
            name = rel.name.removesuffix(".n").removesuffix(".conjecture")
            if name.isidentifier():
                key = Import(".".join(rel.parts[:-1]), name)
                found.setdefault(key, []).append(path)
    return found


def companions(path):
    result = {}
    for suffix in (".scope", ".order"):
        companion = Path(str(path) + suffix)
        if companion.is_file():
            result[suffix] = companion.read_bytes()
    return result


def package_revision(body, sidecars):
    digest = sha256()
    for suffix, data in [("", body), *sidecars.items()]:
        digest.update(suffix.encode() + b"\0" + len(data).to_bytes(8, "big") + data)
    return digest.hexdigest()


def read_pins(lockfile):
    if not lockfile.is_file():
        return {}
    pins = json.loads(lockfile.read_text())
    if not isinstance(pins, dict) or any(not isinstance(v, str) or len(v) != 64
                                         for v in pins.values()):
        raise CompileError(f"Invalid package pins in {lockfile}")
    return pins


@contextmanager
def package_build(source, *, root=ROOT, bend=None, discover_proofs=False):
    source = Path(source).resolve(strict=True)
    directories = roots(Path(root))
    with tempfile.TemporaryDirectory(prefix="n-modules-") as tmp:
        work = Path(tmp)
        direct, body, _ = split_header(source, work / "header", root, bend)
        result = PackageBuild(source, direct)
        index = discover(directories) if discover_proofs else {}
        pins = read_pins(source.parent / "n.lock") if direct or index else {}
        choices = list(direct)
        explicit_names = {key.name for key in direct}
        if discover_proofs:
            for key, matches in index.items():
                # A qualified spelling still needs to select exactly one installed revision.
                if key.name not in explicit_names and len(matches) == 1 and matches[0].resolve() != source:
                    choices.append(key)
        if not choices:
            yield result
            return
        stage = work / "library"
        stage.mkdir()
        entry = stage / source.name
        entry.write_bytes(body)
        result.source = entry
        for suffix in (".scope", ".order"):
            companion = Path(str(source) + suffix)
            if companion.is_file():
                Path(str(entry) + suffix).symlink_to(companion)
        for sibling in source.parent.iterdir():
            candidate = sibling.name
            if sibling == source or (stage / candidate).exists() or not sibling.is_file():
                continue
            if candidate.startswith(".n-lean-catalog") or candidate.endswith((".n", ".n.scope", ".n.order")):
                (stage / candidate).symlink_to(sibling)
        amounts = {}
        comparison_rules = {}
        value_rows = {}

        def add(key, ancestors, created, *, proof_only=False):
            if key in ancestors:
                raise CompileError("Cyclic import: " + " -> ".join(k.qualified for k in (*ancestors, key)))
            if key in result.records:
                return
            if key in index:
                matches = index[key]
            else:
                folder = Path(*key.module.split("."))
                matches = [p for rootdir in directories for suffix in (".n", ".conjecture.n")
                           if (p := rootdir / folder / (key.name + suffix)).is_file()]
            pin = pins.get(key.qualified)
            if len(matches) > 1 and pin:
                matches = [p for p in matches if package_revision(p.read_bytes(), companions(p)) == pin]
                if not matches:
                    raise CompileError(f"Locked N import changed: {key.qualified}")
                matches = matches[:1]
            if len(matches) != 1:
                raise CompileError(f"{'Ambiguous' if matches else 'Unknown'} N import {key.qualified}: "
                                   + ", ".join(map(str, matches)))
            path = matches[0]
            if path.resolve() == source:
                raise CompileError(f"Self import {key.qualified}")
            deps, inner, original = split_header(path, work / "header", root, bend)
            sidecars = companions(path)
            scope = sidecars.get(".scope", b"").decode("utf-8").splitlines()
            value_fields = scope[1].split("\t") if len(scope) == 2 else []
            value_export = value_scope(value_fields)
            if proof_only and value_export:
                return
            amount = False
            filename = key.module + "." + path.name
            if not sidecars and not path.name.endswith(".conjecture.n"):
                kind_input = work / "export"
                kind_input.write_bytes(inner)
                kind = subprocess.run([header_binary(root, bend), "kind", kind_input],
                                      capture_output=True, text=True, timeout=120)
                if kind.returncode:
                    raise CompileError(f"Invalid exported declaration {key.qualified}")
                if kind.stdout.strip() == "comparison":
                    if not proof_source(path, inner):
                        filename = filename.removesuffix(".n") + ".conjecture.n"
                else:
                    if kind.stdout.strip() != f"amount {key.name}":
                        raise CompileError(f"{key.qualified} does not export the amount {key.name}")
                    if proof_only:
                        return
                    amount = True
            for dep in deps:
                add(dep, (*ancestors, key), created)
            target = stage / filename
            if target.exists() or target.is_symlink():
                raise CompileError(f"Package filename collision: {filename}")
            created.append(target)
            target.write_bytes(inner)
            record = {"sha256": package_revision(original, sidecars)}
            for suffix, contents in sidecars.items():
                companion = Path(str(target) + suffix)
                if companion.exists():
                    raise CompileError(f"Package metadata collision: {companion.name}")
                created.append(companion)
                companion.write_bytes(contents)
            metadata = sidecars.get(".scope", sidecars.get(".order"))
            rule = None
            if metadata is not None:
                rows = metadata.decode("utf-8").splitlines()
                if len(rows) != 2 or rows[0] not in ("N scope 1", "N order 1"):
                    raise CompileError(f"Invalid scope metadata for {key.qualified}")
                fields = rows[1].split("\t")
                if len(fields) < 2:
                    raise CompileError(f"Incomplete scope metadata for {key.qualified}")
                record["origin"] = fields[0]
                if fields[1] != "typed":
                    rule = rows[1]
            if value_export:
                check = subprocess.run([header_binary(root, bend), "value", target, key.name],
                                       capture_output=True, text=True, timeout=120)
                if check.returncode:
                    raise CompileError(f"Invalid typed value {key.qualified}: {check.stderr.strip()}")
                value_rows[key] = scope[1]
            if key.qualified in pins and pins[key.qualified] != record["sha256"]:
                raise CompileError(f"Locked N import changed: {key.qualified}")
            if amount:
                if key.name in amounts and amounts[key.name] != key:
                    raise CompileError(f"Conflicting amount imports for {key.name}")
                amounts[key.name] = key
            if rule is not None:
                comparison_rules[key] = rule
            result.records[key] = record
            result.dependencies[key] = deps
            result.files[key] = filename

        for key in direct:
            add(key, (), [])
        for key in choices:
            if key in result.records:
                continue
            # Discovery may encounter an incomplete package. Only complete
            # import closures enter the candidate pool. Explicit imports fail loudly.
            created = []
            size_before = len(result.records)
            try:
                add(key, (), created, proof_only=True)
            except CompileError:
                for item in created:
                    item.unlink(missing_ok=True)
                while len(result.records) > size_before:
                    added, _ = result.records.popitem()
                    del result.dependencies[added], result.files[added]
                    comparison_rules.pop(added, None)
                    value_rows.pop(added, None)
                    if amounts.get(added.name) == added:
                        del amounts[added.name]
        if amounts:
            (stage / ".n-amount-imports").write_text("".join(
                f"{name}\t{result.files[key]}\n" for name, key in sorted(amounts.items())))
        if comparison_rules:
            catalog = stage / ".n-lean-catalog"
            previous = catalog.read_text() if catalog.is_file() else ""
            catalog.unlink(missing_ok=True)
            catalog.write_text("\n".join(comparison_rules.values()) + "\n" + previous)
        values = [key for key in direct if key in value_rows]
        if values:
            if len({key.name for key in values}) != len(set(values)):
                raise CompileError("Ambiguous imported typed value name")
            if Path(str(entry) + ".scope").exists() or Path(str(entry) + ".order").exists():
                raise CompileError("A typed value comparison takes its meaning from its imports")
            manifest = work / "value-scopes"
            manifest.write_text("\n".join(value_rows[key] for key in values) + "\n")
            linked = subprocess.run([header_binary(root, bend), "link-values", entry, manifest],
                                    capture_output=True, text=True, timeout=120)
            if linked.returncode:
                raise CompileError(linked.stderr.strip() or linked.stdout.strip())
        if not result.records:
            result.source = source
        yield result


def save_imports(source, original, build, used):
    """Write the checked dependency closure before making the new header visible."""
    from n import write_text
    source = Path(source).resolve()
    if not used:
        return
    additions = [key.line() for key in used if key not in build.direct]
    lockfile = source.parent / "n.lock"
    directory = os.open(source.parent, os.O_RDONLY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        if source.read_bytes() != original:
            raise CompileError("The N source changed while its proof was being checked.")
        pins = read_pins(lockfile)
        for name, record in build.closure(used).items():
            if name in pins and pins[name] != record["sha256"]:
                raise CompileError(f"Conflicting locked revision for {name}")
            pins[name] = record["sha256"]
        write_text(json.dumps(pins, indent=2, sort_keys=True) + "\n", lockfile)
        if additions:
            write_text("\n".join(additions) + "\n" + original.decode("utf-8"), source)
    finally:
        os.close(directory)
