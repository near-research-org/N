"""`n goals`: proof states from Lean's language server (`lean --server`), as JSON, for agents.

Positions follow Lean's own messages: lines count from 1, columns from 0, in Unicode
characters. The language server speaks LSP (lines from 0, columns in UTF-16 code units);
`lsp_position` and `lean_position` convert.

Also here: `run_lean_source`, which runs `lean --json --stdin` once with an environment's
`LEAN_PATH` and the usual memory and thread limits. `n search statement` and `n hammer` use it.
"""
from __future__ import annotations

import json
import math
import os
import queue
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path
from typing import Annotated, Optional

import typer

from . import lean
from .jsonio import file_digest

SEVERITIES = {1: "error", 2: "warning", 3: "information", 4: "hint"}
IDENTIFIER_EXTRA = set("_'!?.₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₔₕₖₗₘₙₚₛₜᵢᵣᵤᵥⱼ")


class ServerError(RuntimeError):
    pass


def process_environment(env: lean.Environment) -> dict[str, str]:
    """The child environment for Lean: nothing inherited from Lean, Lake or Elan, and the
    environment record's LEAN_PATH."""
    clean = {key: value for key, value in os.environ.items()
             if not key.startswith(("LEAN_", "LAKE_", "ELAN_")) and key not in ("LEAN", "LAKE", "ELAN")}
    return clean | {"LEAN_PATH": env.lean_path, "LEAN_SYSROOT": env.prefix}


def _descendants_rss_mb(pid: int) -> int:
    """Resident memory of a process and all its descendants (the server's file workers)."""
    result = subprocess.run(["ps", "-A", "-o", "pid=,ppid=,rss="], capture_output=True, text=True)
    children: dict[int, list[int]] = {}
    rss: dict[int, int] = {}
    for line in result.stdout.splitlines():
        parts = line.split()
        if len(parts) == 3 and all(part.isdigit() for part in parts):
            child, parent, size = map(int, parts)
            children.setdefault(parent, []).append(child)
            rss[child] = size
    total, stack = 0, [pid]
    while stack:
        current = stack.pop()
        total += rss.get(current, 0)
        stack.extend(children.get(current, []))
    return total // 1024


def validate_run_limits(memory_mb: int, threads: int, timeout: float | None,
                        max_rss_mb: int | None) -> None:
    """Check resource controls before creating files or starting a child."""
    if isinstance(memory_mb, bool) or not isinstance(memory_mb, int) or memory_mb < 512:
        raise ValueError("memory_mb must be an integer of at least 512")
    if isinstance(threads, bool) or not isinstance(threads, int) or threads < 1:
        raise ValueError("threads must be a positive integer")
    if timeout is not None and (not math.isfinite(timeout) or timeout <= 0):
        raise ValueError("timeout must be finite and positive")
    if max_rss_mb is not None and (isinstance(max_rss_mb, bool)
                                   or not isinstance(max_rss_mb, int) or max_rss_mb < 1):
        raise ValueError("max_rss_mb must be a positive integer")


def _group_rss_mb(group: int) -> int:
    result = subprocess.run(["ps", "-A", "-o", "pgid=,rss="], capture_output=True, text=True,
                            timeout=5, check=True)
    return sum(int(parts[1]) for line in result.stdout.splitlines()
               if len(parts := line.split()) == 2 and parts[0] == str(group)) // 1024


def _kill_group(group: int) -> None:
    try:
        os.killpg(group, signal.SIGKILL)
    except ProcessLookupError:
        pass


def run_lean_process(env: lean.Environment, arguments: list[str], output: Path, errors: Path, *,
                     cwd: Path | None = None, stdin_path: Path | None = None,
                     memory_mb: int = 8192, threads: int = 2, timeout: float | None = 600,
                     max_rss_mb: int | None = None,
                     process_env: dict[str, str] | None = None) -> dict:
    """Run Lean with retained logs and a monitored process group, without a shell.

    RSS is sampled for the whole group; the parent's kernel high-water mark is also recorded.
    This is a polling limit, not a cgroup allocation cap. Descendants are killed even when
    the parent exits normally. A file supplies stdin so a blocked pipe cannot evade timeout.
    Explicit environment overrides affect only this child, for example its solver log path.
    """
    validate_run_limits(memory_mb, threads, timeout, max_rss_mb)
    command = [env.lean, "--json", "-M", str(memory_mb), "-j", str(threads), *arguments]
    started_at, started = lean.now(), time.monotonic()
    killed, launch_error, process = None, None, None
    interrupted = False
    peak, peak_parent = 0, 0
    with output.open("wb") as stdout, errors.open("wb") as stderr, \
            (stdin_path or Path(os.devnull)).open("rb") as stdin:
        try:
            process = subprocess.Popen(command, stdin=stdin, stdout=stdout, stderr=stderr,
                                       env=process_environment(env) | (process_env or {}),
                                       cwd=cwd, start_new_session=True)
            last_poll = -1.0
            while True:
                pid, status, usage = os.wait4(process.pid, os.WNOHANG)
                if pid:
                    process.returncode = os.waitstatus_to_exitcode(status)
                    peak_parent = usage.ru_maxrss // (1024 * 1024 if sys.platform == "darwin" else 1024)
                    break
                elapsed = time.monotonic() - started
                if elapsed - last_poll >= 0.5:
                    last_poll = elapsed
                    try:
                        rss = _group_rss_mb(process.pid)
                    except (OSError, subprocess.SubprocessError) as error:
                        killed = f"RSS monitoring failed: {error}"
                    else:
                        peak = max(peak, rss)
                        if max_rss_mb is not None and rss > max_rss_mb:
                            killed = f"resident memory {rss} MB exceeded the {max_rss_mb} MB limit"
                if timeout is not None and elapsed > timeout:
                    killed = f"time limit of {timeout} s exceeded"
                if killed:
                    _kill_group(process.pid)
                time.sleep(0.05)
        except KeyboardInterrupt:
            killed, interrupted = "interrupted by user", True
        except OSError as error:
            if process is not None:
                raise
            launch_error = f"{type(error).__name__}: {error}"
        finally:
            if process is not None:
                _kill_group(process.pid)
                if process.returncode is None:
                    process.wait()
    return {"command": command, "cwd": str(cwd.resolve()) if cwd is not None else str(Path.cwd()),
            "exit_code": process.returncode if process is not None else None,
            "killed": killed, "launch_error": launch_error, "interrupted": interrupted, "started": started_at,
            "elapsed_seconds": round(time.monotonic() - started, 2),
            "peak_rss_mb": max(peak, peak_parent), "rss_measurement": "polled process group and parent rusage",
            "stdout": str(output), "stdout_sha256": file_digest(output),
            "stderr_log": str(errors), "stderr_sha256": file_digest(errors)}


def read_lean_output(output: Path, errors: Path) -> dict:
    messages, other = [], []
    for line in output.read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            other.append(line)
            continue
        messages.append(value) if isinstance(value, dict) else other.append(line)
    return {"messages": messages, "other_output": "\n".join(other),
            "stderr": errors.read_text(encoding="utf-8", errors="replace")}


def run_lean_source(env: lean.Environment, source: str, *, memory_mb: int = 8192, threads: int = 2,
                    timeout: float | None = 600, max_rss_mb: int | None = None,
                    extra_arguments: list[str] | None = None,
                    process_env: dict[str, str] | None = None) -> dict:
    """Elaborate Lean source text in one fresh `lean --json --stdin` process."""
    with tempfile.TemporaryDirectory(prefix="n1-lean-source-") as temporary:
        directory = Path(temporary)
        source_path, output, errors = (directory / name for name in ("source.lean", "stdout.log", "stderr.log"))
        source_path.write_text(source, encoding="utf-8")
        result = run_lean_process(env, ["--stdin", *(extra_arguments or [])], output, errors,
                                  stdin_path=source_path, memory_mb=memory_mb, threads=threads,
                                  timeout=timeout, max_rss_mb=max_rss_mb, process_env=process_env)
        # These temporary log paths do not survive the call; the complete diagnostics do.
        for key in ("stdout", "stderr_log"):
            result.pop(key)
        return result | read_lean_output(output, errors)


def message_summary(message: dict) -> dict:
    """A `lean --json` message in the same shape as `n goals` diagnostics."""
    position, end = message.get("pos") or {}, message.get("endPos") or {}
    return {"severity": message.get("severity"), "line": position.get("line"), "column": position.get("column"),
            "end_line": end.get("line"), "end_column": end.get("column"), "message": message.get("data")}


# Positions.
def utf16_column(line_text: str, column: int) -> int:
    return len(line_text[:column].encode("utf-16-le")) // 2


def codepoint_column(line_text: str, character: int) -> int:
    units = 0
    for index, char in enumerate(line_text):
        if units >= character:
            return index
        units += 2 if ord(char) > 0xFFFF else 1
    return len(line_text)


def lsp_position(lines: list[str], line: int, column: int) -> dict:
    """Lean's (line from 1, column from 0 in characters) as an LSP position."""
    if not 1 <= line <= max(len(lines), 1):
        raise ValueError(f"Line {line} is outside the file (1–{len(lines)})")
    text = lines[line - 1] if lines else ""
    if not 0 <= column <= len(text):
        raise ValueError(f"Column {column} is outside line {line} (0–{len(text)})")
    return {"line": line - 1, "character": utf16_column(text, column)}


def lean_position(lines: list[str], position: dict) -> tuple[int, int]:
    line = position["line"]
    text = lines[line] if 0 <= line < len(lines) else ""
    return line + 1, codepoint_column(text, position["character"])


def parse_position(text: str) -> tuple[int, int | None]:
    """`LINE:COLUMN` or `LINE` (Lean's convention: lines from 1, columns from 0)."""
    parts = text.split(":")
    if len(parts) > 2 or not all(part.strip().isdigit() for part in parts):
        raise ValueError(f"A position is LINE:COLUMN or LINE, got {text!r}")
    return int(parts[0]), (int(parts[1]) if len(parts) == 2 else None)


def _identifier(char: str) -> bool:
    return char.isalnum() or char in IDENTIFIER_EXTRA


def sorries(text: str) -> list[tuple[int, int, int]]:
    """Every `sorry` token outside comments and string literals: (line, column, offset)."""
    found = []
    i, n = 0, len(text)
    line, line_start = 1, 0
    while i < n:
        char = text[i]
        if char == "\n":
            line, line_start = line + 1, i + 1
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = n if end < 0 else end
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    if text[i] == "\n":
                        line, line_start = line + 1, i + 1
                    i += 1
        elif char == '"':
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\":
                    i += 1
                elif text[i] == "\n":
                    line, line_start = line + 1, i + 1
                i += 1
            i += 1
        elif char == "«":
            end = text.find("»", i)
            i = n if end < 0 else end + 1
        elif char == "'" and (i == 0 or not _identifier(text[i - 1])):
            end = i + 3 if i + 2 < n and text[i + 2] == "'" else (i + 4 if i + 3 < n and text[i + 1] == "\\" else i + 1)
            i = end
        elif text.startswith("sorry", i) and (i == 0 or not _identifier(text[i - 1])) and \
                (i + 5 >= n or not _identifier(text[i + 5])):
            found.append((line, i - line_start, i))
            i += 5
        elif _identifier(char):
            while i < n and _identifier(text[i]):
                i += 1
        else:
            i += 1
    return found


def split_goal(goal: str) -> dict:
    """A rendered goal as its case, hypotheses and target."""
    lines = goal.split("\n")
    case = None
    if lines and lines[0].startswith("case "):
        case, lines = lines[0][5:], lines[1:]
    hypotheses: list[str] = []
    target_lines: list[str] | None = None
    for text in lines:
        if target_lines is not None:
            target_lines.append(text)
        elif text.startswith("⊢ "):
            target_lines = [text[2:]]
        elif text.startswith((" ", "\t")) and hypotheses:
            hypotheses[-1] += "\n" + text
        else:
            hypotheses.append(text)
    return {"case": case, "hypotheses": hypotheses,
            "target": "\n".join(target_lines) if target_lines is not None else None}


class LeanServer:
    """A minimal LSP client for `lean --server` over stdio."""

    def __init__(self, env: lean.Environment, *, memory_mb: int = 8192, threads: int = 2,
                 max_rss_mb: int | None = None, cwd: Path | None = None):
        self.env = env
        self.max_rss_mb = max_rss_mb
        self._temporary = None
        if cwd is None:
            self._temporary = tempfile.TemporaryDirectory(prefix="n1-lean-server-")
            cwd = Path(self._temporary.name)
        self.command = [env.lean, "--server", f"-M{memory_mb}", f"-j{threads}"]
        self.process = subprocess.Popen(self.command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        stderr=subprocess.PIPE, env=process_environment(env), cwd=cwd)
        self.messages: queue.Queue = queue.Queue()
        self.diagnostics: dict[str, tuple[int | None, list]] = {}
        self.versions: dict[str, int] = {}
        self.texts: dict[str, str] = {}
        self.peak_rss_mb = 0
        self._id = 0
        self._last_poll = 0.0
        self._stderr: list[bytes] = []
        threading.Thread(target=self._read, daemon=True).start()
        threading.Thread(target=lambda: self._stderr.extend(self.process.stderr), daemon=True).start()
        self.request("initialize", {"processId": os.getpid(), "rootUri": None, "capabilities": {}}, timeout=60)
        self.notify("initialized", {})

    def _read(self):
        stream = self.process.stdout
        while True:
            headers = {}
            while True:
                line = stream.readline()
                if not line:
                    self.messages.put(None)
                    return
                line = line.decode("ascii", "replace").strip()
                if not line:
                    break
                key, _, value = line.partition(":")
                headers[key.strip().lower()] = value.strip()
            body = stream.read(int(headers.get("content-length", 0)))
            try:
                self.messages.put(json.loads(body))
            except json.JSONDecodeError:
                continue

    def _send(self, message: dict):
        data = json.dumps({"jsonrpc": "2.0", **message}).encode()
        try:
            self.process.stdin.write(b"Content-Length: %d\r\n\r\n" % len(data) + data)
            self.process.stdin.flush()
        except (BrokenPipeError, OSError) as error:
            raise ServerError(f"The Lean server exited: {self.stderr_tail()}") from error

    def notify(self, method: str, params):
        self._send({"method": method, "params": params})

    def stderr_tail(self) -> str:
        return b"".join(self._stderr).decode("utf-8", "replace")[-2000:]

    def _watch(self):
        now = time.monotonic()
        if now - self._last_poll < 2:
            return
        self._last_poll = now
        rss = _descendants_rss_mb(self.process.pid)
        self.peak_rss_mb = max(self.peak_rss_mb, rss)
        if self.max_rss_mb is not None and rss > self.max_rss_mb:
            self.kill()
            raise ServerError(f"The Lean server's resident memory {rss} MB exceeded the {self.max_rss_mb} MB limit")

    def _handle(self, message: dict):
        method = message.get("method")
        if method is None:
            return
        if "id" in message:  # a request from the server
            result = [None] * len(message.get("params", {}).get("items", [])) if method == "workspace/configuration" else None
            self._send({"id": message["id"], "result": result})
        elif method == "textDocument/publishDiagnostics":
            params = message["params"]
            self.diagnostics[params["uri"]] = (params.get("version"), params.get("diagnostics", []))

    def request(self, method: str, params, *, timeout: float = 600):
        self._id += 1
        ident = self._id
        self._send({"id": ident, "method": method, "params": params})
        deadline = time.monotonic() + timeout
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise ServerError(f"No answer to {method} within {timeout} s")
            try:
                message = self.messages.get(timeout=min(remaining, 1.0))
            except queue.Empty:
                self._watch()
                continue
            if message is None:
                raise ServerError(f"The Lean server exited: {self.stderr_tail()}")
            if message.get("id") == ident and "method" not in message:
                if "error" in message:
                    raise ServerError(f"{method}: {message['error'].get('message')}")
                return message.get("result")
            self._handle(message)
            self._watch()

    def open(self, path: Path, text: str) -> str:
        uri = path.resolve().as_uri()
        self.versions[uri], self.texts[uri] = 1, text
        self.notify("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "lean4", "version": 1,
                                                              "text": text}})
        return uri

    def change(self, uri: str, text: str) -> int:
        version = self.versions[uri] + 1
        self.versions[uri], self.texts[uri] = version, text
        self.notify("textDocument/didChange", {"textDocument": {"uri": uri, "version": version},
                                               "contentChanges": [{"text": text}]})
        return version

    def wait(self, uri: str, *, timeout: float = 600) -> list[dict]:
        """Wait until the current version is fully elaborated; return its diagnostics."""
        version = self.versions[uri]
        started = time.monotonic()
        self.request("textDocument/waitForDiagnostics", {"uri": uri, "version": version}, timeout=timeout)
        # The diagnostics must be the ones published for this version, not an earlier one's.
        deadline = started + timeout
        while True:
            published, diagnostics = self.diagnostics.get(uri, (None, []))
            if published == version:
                return diagnostics
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise ServerError(f"No diagnostics for version {version} within {timeout} s "
                                  f"(last published: version {published})")
            try:
                message = self.messages.get(timeout=min(remaining, 0.5))
            except queue.Empty:
                continue
            if message is None:
                raise ServerError(f"The Lean server exited: {self.stderr_tail()}")
            self._handle(message)

    def goal(self, uri: str, position: dict, *, timeout: float = 120) -> dict | None:
        return self.request("$/lean/plainGoal", {"textDocument": {"uri": uri}, "position": position}, timeout=timeout)

    def term_goal(self, uri: str, position: dict, *, timeout: float = 120) -> dict | None:
        return self.request("$/lean/plainTermGoal", {"textDocument": {"uri": uri}, "position": position},
                            timeout=timeout)

    def symbols(self, uri: str, *, timeout: float = 120) -> list:
        return self.request("textDocument/documentSymbol", {"textDocument": {"uri": uri}}, timeout=timeout) or []

    def kill(self):
        if self.process.poll() is None:
            self.process.kill()
            self.process.wait()

    def close(self):
        if self.process.poll() is None:
            try:
                self.request("shutdown", None, timeout=10)
                self.notify("exit", None)
                self.process.wait(timeout=10)
            except (ServerError, subprocess.TimeoutExpired):
                self.kill()
        if self._temporary is not None:
            self._temporary.cleanup()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


def diagnostics_summary(lines: list[str], diagnostics: list[dict]) -> list[dict]:
    result = []
    for item in diagnostics:
        start, end = item["range"]["start"], item["range"]["end"]
        line, column = lean_position(lines, start)
        end_line, end_column = lean_position(lines, end)
        result.append({"severity": SEVERITIES.get(item.get("severity"), str(item.get("severity"))),
                       "line": line, "column": column, "end_line": end_line, "end_column": end_column,
                       "message": item.get("message")})
    result.sort(key=lambda d: (d["line"], d["column"]))
    return result


def goals_at(server: LeanServer, uri: str, lines: list[str], line: int, column: int) -> dict:
    position = lsp_position(lines, line, column)
    tactic = server.goal(uri, position)
    term = server.term_goal(uri, position)
    goals = (tactic or {}).get("goals")
    entry = {"line": line, "column": column,
             "mode": "tactic" if goals is not None else "term" if term else None,
             "goals": [{"text": goal, **split_goal(goal)} for goal in goals or []]}
    if goals is not None and not goals:
        entry["solved"] = True
    if term:
        start, end = term["range"]["start"], term["range"]["end"]
        entry["term_goal"] = {"text": term["goal"], **split_goal(term["goal"]),
                              "range": [*lean_position(lines, start), *lean_position(lines, end)]}
    return entry


def report(path: Path, text: str, env: lean.Environment, positions: list[tuple[int, int | None]] | None, *,
           memory_mb: int = 8192, threads: int = 2, timeout: float = 600, max_rss_mb: int | None = None) -> dict:
    """Elaborate a file in Lean's server and report its diagnostics, plus the goals at the given
    positions, or at every `sorry` when no positions are given."""
    started = time.monotonic()
    lines = text.split("\n")
    holes = sorries(text)
    with LeanServer(env, memory_mb=memory_mb, threads=threads, max_rss_mb=max_rss_mb) as server:
        uri = server.open(path, text)
        diagnostics = diagnostics_summary(lines, server.wait(uri, timeout=timeout))
        elaborated = round(time.monotonic() - started, 2)
        wanted = []
        if positions is None:
            wanted = [(line, column) for line, column, _ in holes]
        else:
            for line, column in positions:
                if column is None:
                    text_line = lines[line - 1] if 0 < line <= len(lines) else ""
                    column = len(text_line) - len(text_line.lstrip())
                wanted.append((line, column))
        goals = [goals_at(server, uri, lines, line, column) for line, column in wanted]
        peak = server.peak_rss_mb
    errors = sum(d["severity"] == "error" for d in diagnostics)
    return {"file": str(path), "lean_version": env.version, "environment": env.source,
            "positions": "Lean's: lines from 1, columns from 0 (Unicode characters)",
            "errors": errors, "warnings": sum(d["severity"] == "warning" for d in diagnostics),
            "sorries": len(holes), "complete": errors == 0 and not holes,
            "diagnostics": diagnostics, "goals": goals, "elaborate_seconds": elaborated,
            "elapsed_seconds": round(time.monotonic() - started, 2), "peak_rss_mb": peak}


def read_input(file: str) -> tuple[Path, str]:
    """A file path, or `-` for standard input (elaborated as if at ./stdin.lean)."""
    if file == "-":
        return Path.cwd() / "stdin.lean", sys.stdin.read()
    path = Path(file)
    if not path.is_file():
        raise ValueError(f"No such file: {file}")
    return path.resolve(), path.read_text(encoding="utf-8")


# The command group.
app = typer.Typer(help="Proof states and messages through Lean's language server, as JSON.", no_args_is_help=True)

EnvironmentOption = Annotated[Optional[Path], typer.Option(
    "--environment", "-e", envvar="N1_ENVIRONMENT", dir_okay=False,
    help="Environment record (`n env -o`); its LEAN_PATH resolves the file's imports.")]
MemoryOption = Annotated[int, typer.Option("--memory-mb", envvar="N1_LEAN_MEMORY_MB", min=512)]
ThreadsOption = Annotated[int, typer.Option("--threads", envvar="N1_LEAN_THREADS", min=1)]
TimeoutOption = Annotated[float, typer.Option("--timeout", help="Seconds to wait for elaboration.")]
RssOption = Annotated[Optional[int], typer.Option("--max-rss-mb", envvar="N1_MAX_RSS_MB",
                                                  help="Kill the server if it grows past this.")]
FileArgument = Annotated[str, typer.Argument(help="A .lean file, or - for standard input.")]


def _cli():
    from . import cli
    return cli


@app.command("at")
def at_command(file: FileArgument,
               positions: Annotated[list[str], typer.Argument(help="LINE:COLUMN or LINE (lines from 1, columns "
                                                                   "from 0, as in Lean's messages).")],
               environment: EnvironmentOption = None, memory_mb: MemoryOption = 8192, threads: ThreadsOption = 2,
               timeout: TimeoutOption = 600, max_rss_mb: RssOption = None):
    """The goals (tactic state, or expected type in a term) at the given positions."""
    cli = _cli()

    def run():
        path, text = read_input(file)
        wanted = [parse_position(position) for position in positions]
        cli.emit(report(path, text, lean.resolve_environment(environment), wanted, memory_mb=memory_mb,
                        threads=threads, timeout=timeout, max_rss_mb=max_rss_mb))
    cli.guarded(_server_errors(run))


@app.command("sorries")
def sorries_command(file: FileArgument, environment: EnvironmentOption = None, memory_mb: MemoryOption = 8192,
                    threads: ThreadsOption = 2, timeout: TimeoutOption = 600, max_rss_mb: RssOption = None):
    """The file's messages and the goal at every `sorry`: what is left to prove."""
    cli = _cli()

    def run():
        path, text = read_input(file)
        cli.emit(report(path, text, lean.resolve_environment(environment), None, memory_mb=memory_mb,
                        threads=threads, timeout=timeout, max_rss_mb=max_rss_mb))
    cli.guarded(_server_errors(run))


def _server_errors(action):
    def run():
        try:
            return action()
        except ServerError as error:
            raise ValueError(str(error)) from error
    return run
