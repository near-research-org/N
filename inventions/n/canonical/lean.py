"""Launch the Bend Lean emitter and optionally check its output with Lean."""

from __future__ import annotations

from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import NamedTuple

from .compiler import ROOT, CompileError, CompilerUnavailable, _cached_bend_main, check_pure_n_path, find_bend, render_statement, proof_source


class LeanEmitError(ValueError):
    """Bend rejected the source or the requested interpretation."""


class LeanUnavailable(RuntimeError):
    """Lean or the pinned Mathlib build cannot be run."""


class MathlibCoverage(NamedTuple):
    reusable: int
    exact: int
    total: int
    typed: int
    environment_typed: int
    public_typed: int
    addressable: int


DOMAINS = ("positive", "nonnegative", "negative", "nonpositive", "nonzero", "natural", "prime")
LINKED_AMOUNTS_HEADER = "-- N linked amount definitions\n"


def namespace_for(source):
    stem = re.sub(r"[^0-9A-Za-z]+", " ", Path(source).stem).title().replace(" ", "")
    if not stem or not stem[0].isalpha():
        stem = "Source" + stem
    return "NCanonical." + stem


def typed_scope(source):
    check_pure_n_path(source)
    return False


def emit_source(source, *, reading="real", namespace=None, inputs=(), results=(), bindings=None,
                domains=None, shrink=(), differentiate=(), integrate=(), ode_state=(), ode_slope=(), ode_time=(),
                scope=None, bend=None, root=ROOT, _search=True):
    """Ask Bend to read N source and write Lean to a private temporary path."""
    root = Path(root).resolve()
    source = Path(source).resolve(strict=True)
    check_pure_n_path(source)
    from .packages import package_build
    with package_build(source, root=root, bend=bend,
                       discover_proofs=_search and proof_source(source)) as build:
        text = _emit_resolved(build.source, reading=reading, namespace=namespace, inputs=inputs,
            results=results, bindings=bindings, domains=domains, shrink=shrink,
            differentiate=differentiate, integrate=integrate, ode_state=ode_state,
            ode_slope=ode_slope, ode_time=ode_time, scope=scope, bend=bend, root=root, _search=_search)
        return build.annotate(text)


def _emit_resolved(source, *, reading="real", namespace=None, inputs=(), results=(), bindings=None,
                   domains=None, shrink=(), differentiate=(), integrate=(), ode_state=(), ode_slope=(),
                   ode_time=(), scope=None, bend=None, root=ROOT, _search=True, _statement_only=False):
    check_pure_n_path(source)
    if _statement_only:
        raise LeanEmitError("Typed Lean-bytecode statement-only replay is forbidden.")
    args = ["--interpretation", reading]
    if namespace is not None:
        args.extend(("--namespace", namespace))
    if scope is not None:
        args.extend(("--scope", str(scope)))
    for symbol in inputs:
        args.extend(("--input", symbol))
    for symbol in results:
        args.extend(("--then", symbol))
    for symbol in shrink:
        args.extend(("--shrink", symbol))
    for symbol in differentiate:
        args.extend(("--differentiate", symbol))
    for symbol in integrate:
        args.extend(("--integrate", symbol))
    for symbol in ode_state:
        args.extend(("--ode-state", symbol))
    for symbol in ode_slope:
        args.extend(("--ode-slope", symbol))
    for symbol in ode_time:
        args.extend(("--ode-time", symbol))
    for symbol, value in (bindings or {}).items():
        if not isinstance(value, (Fraction, int)) and value not in ("e", "pi"):
            raise LeanEmitError("bindings must be exact numbers, fractions, e, or pi")
        args.extend(("--bind", f"{symbol}={value}"))
    for symbol, facts in (domains or {}).items():
        for fact in facts:
            args.extend(("--" + fact, symbol))
    typed = typed_scope(source)
    if typed:
        if any((inputs, results, bindings, domains, shrink, differentiate, integrate,
                ode_state, ode_slope, ode_time, scope)) or reading != "real":
            raise LeanEmitError("Typed scopes preserve their input domains and accept only a namespace override.")
        args = [namespace] if namespace is not None else []
    if _statement_only:
        if not typed:
            raise LeanEmitError("Statement-only emission requires a typed N scope.")
        args = [namespace or namespace_for(source).removeprefix("NCanonical."), "--statement-only"]
    driver = root / "inventions/n/bend" / ("TypedMain.bend" if typed else "main.bend")
    executable = find_bend(bend)
    frontend = _cached_bend_main(root, executable)
    lean_cmd = [*frontend, "lean"] if len(frontend) == 1 else [*frontend, "--", "lean"]
    with tempfile.TemporaryDirectory(prefix="n-bend-lean-") as temp:
        output = Path(temp) / "Generated.lean"
        try:
            result = subprocess.run(
                [*lean_cmd, str(source), str(output), *args],
                cwd=root, capture_output=True, text=True, timeout=120, check=False,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise CompilerUnavailable(f"Unable to run the Bend Lean emitter: {exc}") from exc
        if result.returncode:
            message = result.stderr.strip() or result.stdout.strip() or "Bend rejected the Lean request."
            if result.returncode == 1:
                raise CompileError(message)
            raise LeanEmitError(message)
        if not output.is_file():
            raise CompilerUnavailable("Bend returned success without producing Lean output.")
        emitted = output.read_text(encoding="utf-8")
        if typed and _search and source.name.endswith((".conjecture.n", ".proof.n")):
            from .typed_library import scope_fields, write_search_input
            data = scope_fields(Path(str(source) + ".scope"))
            def legacy(native, origin):
                text = emit_source(native, bend=bend, root=root, _search=False)
                return legacy_search_fields(text, root, origin)
            fields = data[5:] or legacy_search_fields(emitted, root, data[0])
            input_path = Path(temp) / "search.tsv"
            write_search_input(input_path, source, fields, legacy)
            certificate = Path(temp) / "Application.lean"
            invocation = [executable, str(root / "inventions/n/bend/TypedSearch.bend"), "--", str(input_path),
                          str(certificate), str(root / "inventions/n/lean/CheckTypedApplication.lean"), str(source), *args]
            result = subprocess.run(invocation, cwd=root, text=True, capture_output=True, timeout=180)
            if result.returncode or not certificate.is_file():
                raise LeanEmitError(result.stderr.strip() or "Bend typed search failed.")
            emitted += "\n" + certificate.read_text(encoding="utf-8")
        return emitted


def legacy_search_fields(emitted, root, origin):
    """Reindex pre-search scopes from the independently reconstructed statement."""
    namespace = re.search(r"^namespace (NCanonical\.[^\n]+)$", emitted, re.MULTILINE).group(1)
    extractor = (root / "inventions/n/lean/TypedExtract.lean").read_text(encoding="utf-8")
    cmd = "#n_search_value " + json.dumps(namespace + ".Scope1.statement") + " " + json.dumps(origin, ensure_ascii=False)
    ok, output = check_lean(emitted + "\n" + extractor + "\n" + cmd, root=root)
    records = [line.split("\t")[1:] for line in output.splitlines() if line.startswith("NSEARCH\t")]
    if not ok or len(records) != 1:
        raise LeanEmitError("Unable to index the legacy typed scope. " + output)
    return records[0]


def _restore_linked_sources(ir, directory):
    try:
        (scope,) = ir["scopes"]
        filenames = [record["file"] for record in ir["sources"]]
        comparisons = [render_statement(item) for item in scope["statements"]]
        if not filenames or len(filenames) != len(comparisons):
            raise ValueError("expected one source for each linked comparison")
        if len(set(filenames)) != len(filenames) or any(
            Path(name).name != name or Path(name).suffix != ".n" for name in filenames
        ):
            raise ValueError("linked sources must have distinct local N filenames")
        for name, comparison in zip(filenames, comparisons):
            (directory / name).write_text(comparison + "\n", encoding="utf-8")
        return directory / filenames[-1]
    except (KeyError, TypeError, ValueError, OSError) as exc:
        raise LeanEmitError(f"invalid linked N sources: {exc}") from exc


def emit_lean(ir, *, source_name="", namespace="NCanonical.Source", **options):
    """Compatibility adapter for callers that already have the canonical JSON IR."""
    if not isinstance(ir, dict) or ir.get("version") != 1 or not ir.get("scopes"):
        raise LeanEmitError("unsupported or empty canonical IR")
    if "sources" in ir:
        with tempfile.TemporaryDirectory(prefix="n-linked-ir-") as temp:
            source = _restore_linked_sources(ir, Path(temp))
            return emit_source(source, namespace=namespace, **options)
    lines = []
    try:
        marked = ir.get("goal_scopes", [])
        for index, scope in enumerate(ir["scopes"], start=1):
            goal = None
            if marked == "all" or index in marked:
                goal = next((item for item in reversed(scope["statements"]) if item.get("rhs")), None)
            if lines:
                lines.append("")
            for item in scope["statements"]:
                while len(lines) + 1 < item["line"]:
                    lines.append("")
                text = render_statement(item)
                lines.append(text.replace("≅", "≅?", 1) if item is goal else text)
    except (KeyError, TypeError) as exc:
        raise LeanEmitError("invalid scope or statement") from exc
    with tempfile.TemporaryDirectory(prefix="n-ir-source-") as temp:
        source = Path(temp) / (Path(source_name).name or "Source.n")
        if source.name.endswith(".conjecture.n"):
            source = source.with_name(source.name.removesuffix(".conjecture.n") + ".n")
        source.write_text("\n".join(lines) + "\n", encoding="utf-8")
        if "typed_scope" in ir:
            Path(str(source) + ".scope").write_text(SCOPE_HEADER + ir["typed_scope"] + "\n", encoding="utf-8")
        return emit_source(source, namespace=namespace, **options)


def lean_environment(root: str | Path) -> tuple[str, list[Path]]:
    """Locate Lean and the built Mathlib search path without modifying the checkout."""
    root = Path(root).resolve()
    lean = os.environ.get("FTN_LEAN") or shutil.which("lean")
    if not lean:
        raise LeanUnavailable("Lean is not on PATH; set FTN_LEAN to the pinned Lean executable.")
    lake = root / "inventions/n/lean" if (root / "inventions/n/lean/lakefile.toml").is_file() else root
    selected = os.environ.get("FTN_MATHLIB") or lake / ".lake/packages/mathlib"
    library = Path(selected).expanduser().resolve()
    first = library / ".lake/build/lib/lean"
    if not (first / "Mathlib.olean").exists():
        raise LeanUnavailable("Mathlib.olean is missing; fetch or build the Mathlib cache, or set FTN_MATHLIB.")
    try:
        toolchain = (lake / "lean-toolchain").read_text().strip()
        version = subprocess.run([lean, "--version"], cwd=root, text=True, capture_output=True,
                                 timeout=120, check=True).stdout.strip()
    except (OSError, subprocess.SubprocessError) as exc:
        raise LeanUnavailable(f"Unable to identify the Lean toolchain: {exc}") from exc
    if toolchain.rsplit(":v", 1)[-1] not in version:
        raise LeanUnavailable(f"Wrong Lean version for {toolchain}: {version}")
    pin = re.search(r'rev\s*=\s*"([0-9a-f]{40})"', (lake / "lakefile.toml").read_text())
    try:
        revision = subprocess.run(["git", "-C", str(library), "rev-parse", "HEAD"], text=True,
                                  capture_output=True, timeout=120, check=True).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        revision = None
    if pin and revision and revision != pin.group(1):
        raise LeanUnavailable(f"Mathlib revision {revision} differs from the pinned {pin.group(1)}.")
    paths = [first]
    manifest = library / "lake-manifest.json"
    if manifest.exists():
        for package in json.loads(manifest.read_text())["packages"]:
            for parent in (library / ".lake/packages", library.parent):
                candidate = parent / package["name"] / ".lake/build/lib/lean"
                if candidate.is_dir():
                    paths.append(candidate)
                    break
    return lean, paths


def _extract_comparisons(declaration=None, *, source=None, root=ROOT, typed_records=None):
    """Return typed records, environment counts and Mathlib module counts."""
    root = Path(root).resolve()
    lean, paths = lean_environment(root)
    extractor = "\n".join((root / "inventions/n/lean" / file).read_text(encoding="utf-8")
                          for file in ("NativeExtract.lean", "Extract.lean"))
    if declaration is None:
        command = "#n_extract_mathlib"
        if typed_records is not None:
            command += " " + json.dumps(str(typed_records))
    else:
        if not declaration or any(ord(c) < 32 or ord(c) == 127 for c in declaration):
            raise LeanEmitError("Use a qualified Lean declaration name.")
        command = "#n_extract " + json.dumps(declaration, ensure_ascii=False)
    with tempfile.TemporaryDirectory(prefix="n-lean-extract-") as temp:
        directory = Path(temp)
        driver = directory / "Extract.lean"
        imports = "import Mathlib"
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [directory, *paths])))
        try:
            if source is not None:
                # Elaborate the input under its own imports. Loading Mathlib
                # into the inspector must not change the source's semantics.
                original = Path(source).resolve(strict=True)
                package = next((base for base in original.parents if
                                (base / "lakefile.toml").is_file() or (base / "lakefile.lean").is_file()), None)
                source_root = package or original.parent
                compiled_paths = [original.parent]
                if package:
                    build = package / ".lake/build/lib/lean"
                    compiled_paths.append(build)
                    compiled_paths.extend(sorted((package / ".lake/packages").glob("*/.lake/build/lib/lean")))
                    # A package can use a custom source directory. Its already
                    # built module gives the qualified name in that case.
                    for base in original.parents:
                        relative = original.relative_to(base).with_suffix(".olean")
                        if (build / relative).is_file():
                            source_root = base
                            break
                        if base == package:
                            break
                relative = original.relative_to(source_root).with_suffix("")
                if any(any(ch in part for ch in "«»\r\n") for part in relative.parts):
                    raise LeanEmitError(f"Invalid Lean module name for {original}")
                module_name = ".".join(f"«{part}»" for part in relative.parts)
                object_file = directory / relative.parent / (relative.name + ".olean")
                object_file.parent.mkdir(parents=True, exist_ok=True)
                env["LEAN_PATH"] = os.pathsep.join(map(str, [directory, *compiled_paths, *paths]))
                result = subprocess.run([lean, "-R", str(source_root), "-o", str(object_file),
                                         str(original)], cwd=root, env=env, text=True, capture_output=True, timeout=900)
                if result.returncode:
                    raise LeanEmitError((result.stdout + result.stderr).strip() or "Lean rejected the source module.")
                imports += "\nimport " + module_name
            driver.write_text(f"{imports}\n\n{extractor}\n\n{command}\n", encoding="utf-8")
            process = subprocess.run([lean, str(driver)], cwd=root, env=env, text=True,
                                     capture_output=True, timeout=None if typed_records else 900, check=False)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise LeanUnavailable(f"Unable to run the Lean statement extractor: {exc}") from exc
    if process.returncode:
        messages = (process.stdout + process.stderr).replace(str(driver), "Extract.lean").strip()
        raise LeanEmitError(messages)
    data = process.stdout.splitlines()
    rows = [line.removeprefix("NEXTRACT\t") for line in data if line.startswith("NEXTRACT\t")]
    counts = [line.removeprefix("NEXTRACT_COUNT\t") for line in data if line.startswith("NEXTRACT_COUNT\t")]
    exact = [line.removeprefix("NEXTRACT_EXACT\t") for line in data if line.startswith("NEXTRACT_EXACT\t")]
    origins = [m.groups() for line in data if (m := re.fullmatch(r"NEXTRACT_MATHLIB\t(\d+)\t(\d+)\t(\d+)", line))]
    typed = [m.groups() for line in data if (m := re.fullmatch(r"NEXTRACT_TYPED\t(\d+)\t(\d+)\t(\d+)\t(\d+)", line))]
    if declaration is None and len(counts) == len(exact) == len(origins) == len(typed) == 1:
        environment_typed, mathlib_typed, public_typed, addressable = map(int, typed[0])
        coverage = MathlibCoverage(*map(int, origins[0]), mathlib_typed, environment_typed, public_typed, addressable)
        return rows, int(counts[0]), int(exact[0]), coverage
    if declaration is not None and len(rows) == 1:
        return rows, 1, 1, None
    raise LeanEmitError("Lean did not produce the expected comparison records.")


def extract_comparisons(declaration=None, *, source=None, root=ROOT):
    """Return typed comparison records and the number of declarations scanned."""
    rows, total, _, _ = _extract_comparisons(declaration, source=source, root=root)
    return rows, total


def scan_mathlib(*, root=ROOT):
    return _extract_comparisons(root=root)[:3]


def scan_mathlib_with_origins(*, root=ROOT, typed_records=None):
    return _extract_comparisons(root=root, typed_records=typed_records)


def _mark_goal_in_n(text: str) -> str:
    scopes = text.strip().split("\n\n")
    out = []
    for sc in scopes:
        lines = sc.splitlines()
        for i in range(len(lines) - 1, -1, -1):
            if "≅" in lines[i] and "≅?" not in lines[i]:
                lines[i] = lines[i].replace("≅", "≅?", 1)
                break
        out.append("\n".join(lines))
    return "\n\n".join(out) + "\n"


def lean_to_n_bundle(declaration, *, source=None, bend=None, root=ROOT, catalog=None, conjecture=False):
    """Extract the Lean mathematical claim and have Bend render pure canonical .n with no sidecars."""
    root = Path(root).resolve()
    rows = extract_comparisons(declaration, source=source, root=root)[0]
    reading = rows[0].split("\t", 2)[1]
    if reading == "typed":
        raise LeanEmitError("Typed Lean-bytecode .scope sidecars are forbidden.")
    frontend = _cached_bend_main(root, find_bend(bend))
    import_cmd = [*frontend, "from-lean"] if len(frontend) == 1 else [*frontend, "--", "from-lean"]
    with tempfile.TemporaryDirectory(prefix="n-lean-to-n-") as temp:
        record = Path(temp) / "statement.tsv"
        output = Path(temp) / "Statement.n"
        record.write_text(rows[0] + "\n", encoding="utf-8")
        try:
            result = subprocess.run([*import_cmd, str(record), str(output)], cwd=root, text=True,
                                    capture_output=True, timeout=120, check=False)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise CompilerUnavailable(f"Unable to run the Bend statement importer: {exc}") from exc
        if result.returncode or not output.is_file():
            raise LeanEmitError(result.stderr.strip() or "Bend rejected the extracted statement.")
        if Path(str(output) + ".scope").exists():
            raise LeanEmitError("Sidecar .scope metadata is forbidden.")
        text = output.read_text(encoding="utf-8")
        if conjecture:
            text = _mark_goal_in_n(text)
        return text, reading, None


def lean_to_n(declaration, *, source=None, bend=None, root=ROOT, conjecture=False):
    text, reading, _ = lean_to_n_bundle(declaration, source=source, bend=bend, root=root, conjecture=conjecture)
    return text, reading


def check_lean(text: str, *, root: str | Path, timeout: float = 900) -> tuple[bool, str]:
    """Compile Lean text with the pinned toolchain. Returns success and the messages.

    Lean runs with the checkout as its working directory so that the toolchain
    named in `lean-toolchain` is the one selected; the file itself stays in a
    temporary directory and nothing is written into the checkout.
    """
    root = Path(root).resolve()
    lean, paths = lean_environment(root)
    with tempfile.TemporaryDirectory(prefix="n-lean-") as temp:
        path = Path(temp) / "Generated.lean"
        path.write_text(text, encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
        try:
            process = subprocess.run([lean, str(path)], cwd=root, env=env, text=True,
                                     capture_output=True, timeout=timeout, check=False)
        except subprocess.TimeoutExpired as exc:
            raise LeanUnavailable(f"Lean exceeded {timeout:g} seconds.") from exc
        except OSError as exc:
            raise LeanUnavailable(f"Unable to run Lean: {exc}") from exc
    messages = (process.stdout + process.stderr).replace(str(path), "Generated.lean").strip()
    return process.returncode == 0, messages
