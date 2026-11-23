"""Invoke the actual Bend frontend; there is no alternate N parser here."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[3]


class CompileError(ValueError):
    """The Bend frontend rejected a source file or emitted invalid IR."""


class CompilerUnavailable(RuntimeError):
    """The requested compiler cannot be run."""


def find_bend(bend: str | Path | None = None) -> str:
    selected = str(bend) if bend is not None else os.environ.get("FTN_BEND")
    selected = selected or shutil.which("bend") or str(Path.home() / ".bend/bin/bend")
    resolved = shutil.which(selected)
    if resolved is None:
        raise CompilerUnavailable(
            "Bend 2 was not found; install it or select it with --bend / FTN_BEND."
        )
    return resolved


def check_pure_n_path(path):
    """Forbid .conjecture.n and .scope/.order sidecar files."""
    path = Path(path)
    if path.name.endswith(".conjecture.n"):
        raise CompileError(f"Forbidden file suffix (.conjecture.n): {path}. Use .n with ≅? instead.")
    for suffix in (".scope", ".order"):
        sidecar = Path(str(path) + suffix)
        if sidecar.exists():
            raise CompileError(f"Forbidden sidecar file: {sidecar}. .n alone must carry the mathematical claim.")


def proof_source(path, contents=None):
    """Select the proof backend when the .n file contains a ≅? goal marker."""
    path = Path(path)
    check_pure_n_path(path)
    return "≅?".encode() in (path.read_bytes() if contents is None else contents)


def compile_file(
    source: str | Path,
    *,
    root: str | Path | None = None,
    bend: str | Path | None = None,
    timeout: float = 120,
) -> dict:
    """Compile UTF-8 N with Bend and return its JSON intermediate representation.

    Output is written by Bend to a fresh temporary file, keeping informational
    compiler messages out of the JSON channel. Source bytes are never parsed or
    rewritten in Python. Temporary outputs are discarded on every exit path.
    """
    root = Path(root).resolve() if root is not None else ROOT
    source = Path(source).resolve(strict=True)
    check_pure_n_path(source)
    if not source.is_file():
        raise OSError(f"Not a source file: {source}")
    from .packages import package_build
    with package_build(source, root=root, bend=bend) as build:
        ir = _compile_resolved(build.source, root, bend, timeout)
        if build.direct:
            ir["imports"] = build.closure(build.direct)
        return ir


def _cached_bend_main(root: Path, executable: str) -> list[str]:
    return [executable, str(root / "inventions/n/bend/main.bend")]


def _cached_bend_parser(root: Path, executable: str) -> list[str]:
    builder = root / "inventions/n/bin/n-build"
    if builder.is_file() and (root / "inventions/n/bend/ParseMain.bend").is_file() and os.access(builder, os.X_OK):
        env = dict(os.environ, N_ROOT=str(root), FTN_BEND=executable)
        res = subprocess.run(
            [str(builder), "ParseMain.bend"],
            cwd=root,
            env=env,
            text=True,
            capture_output=True,
            timeout=120,
            check=False,
        )
        if res.returncode == 0 and res.stdout.strip() and Path(res.stdout.strip()).is_file():
            return [res.stdout.strip()]
    return [executable, str(root / "inventions/n/bend/main.bend")]


def _compile_resolved(source, root, bend, timeout):
    main = root / "inventions/n/bend/main.bend"
    if not main.is_file():
        raise CompilerUnavailable(f"Missing Bend compiler entrypoint: {main}")
    executable = find_bend(bend)
    frontend = _cached_bend_parser(root, executable)
    with tempfile.TemporaryDirectory(prefix="n-compile-") as temp:
        output = Path(temp) / "compiled.json"
        try:
            result = subprocess.run(
                [*frontend, "transpile", str(source), str(output)],
                cwd=root,
                text=True,
                encoding="utf-8",
                errors="replace",
                capture_output=True,
                timeout=timeout,
                check=False,
            )
        except subprocess.TimeoutExpired as exc:
            raise CompilerUnavailable(f"Bend compilation exceeded {timeout:g} seconds.") from exc
        except OSError as exc:
            raise CompilerUnavailable(f"Unable to run Bend: {exc}") from exc
        if result.returncode:
            details = (result.stderr.strip() or result.stdout.strip())[-8000:]
            raise CompileError(details or f"Bend rejected the source (exit {result.returncode}).")
        if not output.is_file():
            raise CompileError("Bend returned success without producing JSON IR.")
        try:
            ir = json.loads(output.read_text(encoding="utf-8"))
        except (ValueError, UnicodeError) as exc:
            raise CompileError("Bend did not emit valid UTF-8 JSON IR.") from exc
        if not isinstance(ir, dict) or type(ir.get("version")) is not int or ir["version"] != 1 or not isinstance(ir.get("scopes"), list):
            raise CompileError("Bend emitted an unsupported IR format.")
        if not ir["scopes"]:
            raise CompileError("Bend emitted an empty program.")
        return ir


def compile_text(source: str, **options) -> dict:
    """Compile a supplied source string by passing a real UTF-8 file to Bend."""
    with tempfile.TemporaryDirectory(prefix="n-source-") as temp:
        path = Path(temp) / "source.n"
        path.write_text(source, encoding="utf-8")
        return compile_file(path, **options)


def render_statement(statement: dict) -> str:
    """Display the parsed statement using only the frontend's structured terms."""
    def side(terms):
        rendered = []
        for term in terms:
            amount = term["amount"]
            arrow = "↑" if term["direction"] == 1 else "↓"
            gap = " " if len(amount) > 1 or len(term["base"]) > 1 else ""
            if term.get("unit") == "τ":
                amount = f"({amount}·τ)"
            rendered.append(gap.join((term["base"], arrow, amount)))
        return " ".join(rendered)

    lhs = side(statement["lhs"])
    return lhs if statement.get("rhs") is None else lhs + " ≅ " + side(statement["rhs"])
