#!/usr/bin/env python3
"""
Real Lean 4 Remote Editor Backend (lean_server.py).

Runs a persistent `lean --server` (Lean 4 LSP) process so the web editor
(lean_editor.html) gets real, unmodified Lean 4 diagnostics, `#eval`/`#check`
messages, live cursor Goal Infoview (`$/lean/plainGoal` + `$/lean/plainTermGoal`),
and hover type signatures in milliseconds.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import threading
import time
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

VIEWER_DIR = Path(__file__).parent
DOC_PATH = VIEWER_DIR / "lean_playground.lean"
PORT = int(os.environ.get("LEAN_EDITOR_PORT", "4174"))
HOST = os.environ.get("LEAN_EDITOR_HOST", "0.0.0.0")

DEFAULT_LEAN = """-- Welcome to real Lean 4! Tap any line to inspect the live Goal Infoview below.

-- 1. Pure computation: Lean reduces `2 + 2` to `4`, so `rfl` ("reflexivity") proves it!
example : 2 + 2 = 4 := rfl

-- 2. Same proof in tactic mode — put your cursor on `rfl` to see the goal `⊢ 2 + 2 = 4`:
example : 2 + 2 = 4 := by
  rfl

-- 3. Why `rfl` is subtle: in Lean, `Nat.add` recurses on the RIGHT argument.
--    So `n + 0 = n` is true by definition (`rfl`)...
theorem add_zero_right (n : Nat) : n + 0 = n := rfl

--    ...but `0 + n = n` is NOT `rfl`! Tap lines inside `by` to watch Lean's goals change:
theorem add_zero_left (n : Nat) : 0 + n = n := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    simp [ih]

-- 4. Evaluate and inspect types live:
#eval 2 + 2
#check @rfl

-- 5. Try breaking it! Change `4` to `5` above, or uncomment the line below:
-- example : 2 + 2 = 5 := rfl
"""


def find_lean_binary() -> str | None:
    candidates = [
        os.environ.get("LEAN_BIN"),
        str(Path.home() / ".elan" / "bin" / "lean"),
        shutil.which("lean"),
    ]
    for c in candidates:
        if c and Path(c).is_file():
            return c
    return None


def get_lean_version(lean_bin: str) -> str:
    try:
        out = subprocess.check_output([lean_bin, "--version"], text=True, timeout=5)
        first = out.strip().splitlines()[0]
        # e.g. "Lean (version 4.34.1, ...)"
        if "version " in first:
            return first.split("version ", 1)[1].split(",", 1)[0].strip()
        return first
    except Exception:
        return "4"


def read_doc_state() -> dict[str, Any]:
    if not DOC_PATH.exists():
        DOC_PATH.write_text(DEFAULT_LEAN, encoding="utf-8")
    text = DOC_PATH.read_text(encoding="utf-8")
    mtime = str(DOC_PATH.stat().st_mtime_ns)
    return {"text": text, "mtime": mtime}


def write_doc_text(text: str) -> str:
    if not DOC_PATH.exists() or DOC_PATH.read_text(encoding="utf-8") != text:
        DOC_PATH.write_text(text, encoding="utf-8")
    return str(DOC_PATH.stat().st_mtime_ns)


class LeanLSP:
    """Thread-safe wrapper around a persistent `lean --server` process."""

    def __init__(self, lean_bin: str):
        self.lean_bin = lean_bin
        self.lean_version = get_lean_version(lean_bin)
        self.uri = DOC_PATH.resolve().as_uri()
        self._op_lock = threading.Lock()
        self._write_lock = threading.Lock()
        self._state_cond = threading.Condition()
        self._proc: subprocess.Popen[bytes] | None = None
        self._reader_thread: threading.Thread | None = None
        self._next_id = 1
        self._pending: dict[int, dict[str, Any]] = {}
        self._doc_version = 0
        self._current_text: str | None = None
        self._diagnostics: list[dict[str, Any]] = []
        self._diag_version: int = -1
        self._diag_seq: int = 0
        self._processing: bool = False
        self._progress_seen_for_version: int = -1
        self._start()

    def _start(self):
        self._stop_proc()
        self._proc = subprocess.Popen(
            [self.lean_bin, "--server"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self._next_id = 1
        self._pending.clear()
        self._doc_version = 0
        self._current_text = None
        self._diagnostics = []
        self._diag_version = -1
        self._diag_seq = 0
        self._processing = False
        self._progress_seen_for_version = -1

        self._reader_thread = threading.Thread(target=self._read_loop, daemon=True)
        self._reader_thread.start()

        self._request(
            "initialize",
            {
                "processId": os.getpid(),
                "rootUri": VIEWER_DIR.resolve().as_uri(),
                "capabilities": {
                    "textDocument": {
                        "hover": {"contentFormat": ["markdown", "plaintext"]},
                        "publishDiagnostics": {"relatedInformation": True},
                    }
                },
            },
            timeout=15.0,
        )
        self._notify("initialized", {})

    def _stop_proc(self):
        if self._proc is not None:
            try:
                self._proc.terminate()
                self._proc.wait(timeout=2)
            except Exception:
                try:
                    self._proc.kill()
                except Exception:
                    pass
            self._proc = None

    def _ensure_alive(self):
        if self._proc is None or self._proc.poll() is not None:
            self._start()

    def _send_raw(self, msg: dict[str, Any]):
        assert self._proc is not None and self._proc.stdin is not None
        body = json.dumps(msg).encode("utf-8")
        header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
        with self._write_lock:
            self._proc.stdin.write(header + body)
            self._proc.stdin.flush()

    def _notify(self, method: str, params: dict[str, Any]):
        self._send_raw({"jsonrpc": "2.0", "method": method, "params": params})

    def _request(self, method: str, params: dict[str, Any], timeout: float = 10.0) -> Any:
        with self._state_cond:
            req_id = self._next_id
            self._next_id += 1
        self._send_raw({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
        deadline = time.monotonic() + timeout
        with self._state_cond:
            while req_id not in self._pending:
                rem = deadline - time.monotonic()
                if rem <= 0:
                    return None
                self._state_cond.wait(timeout=rem)
            resp = self._pending.pop(req_id)
        if "error" in resp:
            return None
        return resp.get("result")

    def _read_loop(self):
        proc = self._proc
        if proc is None or proc.stdout is None:
            return
        stdout = proc.stdout
        while True:
            try:
                headers: dict[str, str] = {}
                while True:
                    line = stdout.readline()
                    if not line:
                        return
                    s = line.decode("ascii", errors="ignore")
                    if s in ("\r\n", "\n"):
                        break
                    if ":" in s:
                        k, v = s.split(":", 1)
                        headers[k.strip().lower()] = v.strip()
                length = int(headers.get("content-length", "0"))
                if length <= 0:
                    continue
                raw = stdout.read(length)
                if not raw:
                    return
                msg = json.loads(raw.decode("utf-8", errors="replace"))
            except Exception:
                return

            with self._state_cond:
                if "id" in msg and "method" not in msg:
                    self._pending[msg["id"]] = msg
                    self._state_cond.notify_all()
                else:
                    method = msg.get("method")
                    params = msg.get("params") or {}
                    if method == "textDocument/publishDiagnostics":
                        if params.get("uri") == self.uri:
                            self._diagnostics = params.get("diagnostics", [])
                            if "version" in params and params["version"] is not None:
                                self._diag_version = int(params["version"])
                            self._diag_seq += 1
                            self._state_cond.notify_all()
                    elif method == "$/lean/fileProgress":
                        td = params.get("textDocument") or {}
                        if td.get("uri") == self.uri:
                            processing = params.get("processing") or []
                            ver = td.get("version")
                            self._processing = len(processing) > 0
                            if not self._processing and ver is not None:
                                self._progress_seen_for_version = int(ver)
                            self._state_cond.notify_all()

    def _sync_document(self, text: str, timeout: float = 15.0) -> int:
        """Send didOpen/didChange if text changed and wait until Lean finishes elaborating."""
        self._ensure_alive()
        if self._current_text == text:
            return self._doc_version

        with self._state_cond:
            prev_diag_seq = self._diag_seq
            self._doc_version += 1
            ver = self._doc_version
            is_first = self._current_text is None
            self._current_text = text
            self._processing = True

        if is_first:
            self._notify(
                "textDocument/didOpen",
                {
                    "textDocument": {
                        "uri": self.uri,
                        "languageId": "lean4",
                        "version": ver,
                        "text": text,
                    }
                },
            )
        else:
            self._notify(
                "textDocument/didChange",
                {
                    "textDocument": {"uri": self.uri, "version": ver},
                    "contentChanges": [{"text": text}],
                },
            )

        deadline = time.monotonic() + timeout
        with self._state_cond:
            while self._progress_seen_for_version < ver:
                rem = deadline - time.monotonic()
                if rem <= 0:
                    break
                self._state_cond.wait(timeout=rem)
            # Give publishDiagnostics a tiny window (up to 60ms) if it trails fileProgress
            if self._diag_seq == prev_diag_seq:
                self._state_cond.wait(timeout=0.06)
        return ver

    def _inspect_cursor(self, line: int, character: int) -> dict[str, Any]:
        pos = {"line": max(0, line), "character": max(0, character)}
        td = {"uri": self.uri}
        plain_goal = self._request("$/lean/plainGoal", {"textDocument": td, "position": pos}, timeout=5.0)
        term_goal = self._request("$/lean/plainTermGoal", {"textDocument": td, "position": pos}, timeout=3.0)
        hover = self._request("textDocument/hover", {"textDocument": td, "position": pos}, timeout=3.0)

        hover_text = ""
        if isinstance(hover, dict):
            contents = hover.get("contents")
            if isinstance(contents, dict):
                hover_text = contents.get("value", "")
            elif isinstance(contents, str):
                hover_text = contents
            elif isinstance(contents, list):
                hover_text = "\n".join(
                    c.get("value", "") if isinstance(c, dict) else str(c) for c in contents
                )

        return {
            "goals": (plain_goal or {}).get("goals") if isinstance(plain_goal, dict) else None,
            "goalRendered": (plain_goal or {}).get("rendered") if isinstance(plain_goal, dict) else None,
            "termGoal": (term_goal or {}).get("goal") if isinstance(term_goal, dict) else None,
            "hover": hover_text.strip() or None,
        }

    def check(self, text: str, line: int, character: int) -> dict[str, Any]:
        with self._op_lock:
            t0 = time.perf_counter()
            try:
                ver = self._sync_document(text)
                cursor_info = self._inspect_cursor(line, character)
                with self._state_cond:
                    diags = list(self._diagnostics)
            except Exception:
                # Auto-recover LSP once if pipe broke
                self._start()
                ver = self._sync_document(text)
                cursor_info = self._inspect_cursor(line, character)
                with self._state_cond:
                    diags = list(self._diagnostics)

            elapsed_ms = round((time.perf_counter() - t0) * 1000)
            return {
                "ok": True,
                "leanVersion": self.lean_version,
                "version": ver,
                "elapsedMs": elapsed_ms,
                "diagnostics": format_diagnostics(diags),
                **cursor_info,
            }

    def cursor(self, line: int, character: int, text: str | None = None) -> dict[str, Any]:
        with self._op_lock:
            t0 = time.perf_counter()
            if text is not None and text != self._current_text:
                self._sync_document(text)
            elif self._current_text is None:
                self._sync_document(read_doc_state()["text"])
            cursor_info = self._inspect_cursor(line, character)
            with self._state_cond:
                diags = list(self._diagnostics)
            elapsed_ms = round((time.perf_counter() - t0) * 1000)
            return {
                "ok": True,
                "leanVersion": self.lean_version,
                "elapsedMs": elapsed_ms,
                "diagnostics": format_diagnostics(diags),
                **cursor_info,
            }


def format_diagnostics(raw_diags: list[dict[str, Any]]) -> list[dict[str, Any]]:
    sev_map = {1: "error", 2: "warning", 3: "info", 4: "hint"}
    out = []
    for d in raw_diags:
        rng = d.get("range") or {}
        st = rng.get("start") or {}
        en = rng.get("end") or {}
        out.append(
            {
                "severity": sev_map.get(d.get("severity", 1), "info"),
                "line": int(st.get("line", 0)),
                "col": int(st.get("character", 0)),
                "endLine": int(en.get("line", st.get("line", 0))),
                "endCol": int(en.get("character", st.get("character", 0))),
                "message": (d.get("message") or "").strip(),
            }
        )
    out.sort(key=lambda x: (x["line"], x["col"]))
    return out


LSP: LeanLSP | None = None


class LeanEditorHandler(SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=str(VIEWER_DIR), **kwargs)

    def log_message(self, format, *args):
        pass

    def _send_json(self, status: int, obj: Any):
        raw = json.dumps(obj).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)

    def do_GET(self):
        path = self.path.split("?", 1)[0]
        if path in ("/", "/index.html"):
            self.path = "/lean_editor.html"
            super().do_GET()
            return
        if path == "/api/doc":
            self._send_json(200, read_doc_state())
            return
        if path == "/api/health":
            self._send_json(
                200,
                {
                    "ok": LSP is not None,
                    "leanVersion": LSP.lean_version if LSP else None,
                    "doc": str(DOC_PATH),
                },
            )
            return
        super().do_GET()

    def do_POST(self):
        if LSP is None:
            self._send_json(503, {"ok": False, "error": "Lean 4 binary not found"})
            return
        length = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(length).decode("utf-8")
        try:
            payload = json.loads(body) if body else {}
        except Exception as exc:
            self._send_json(400, {"ok": False, "error": f"Invalid JSON: {exc}"})
            return

        path = self.path.split("?", 1)[0]
        try:
            if path == "/api/check":
                text = str(payload.get("text", ""))
                line = int(payload.get("line", 0))
                character = int(payload.get("character", 0))
                save = bool(payload.get("save", True))
                mtime = write_doc_text(text) if save else read_doc_state()["mtime"]
                res = LSP.check(text, line, character)
                res["mtime"] = mtime
                self._send_json(200, res)
                return
            if path == "/api/cursor":
                line = int(payload.get("line", 0))
                character = int(payload.get("character", 0))
                text = payload.get("text")
                res = LSP.cursor(line, character, text if isinstance(text, str) else None)
                self._send_json(200, res)
                return
            self.send_error(404)
        except Exception as exc:
            self._send_json(500, {"ok": False, "error": str(exc)})


def main():
    global LSP
    read_doc_state()
    lean_bin = find_lean_binary()
    if not lean_bin:
        raise SystemExit("Lean 4 binary not found (expected ~/.elan/bin/lean)")
    LSP = LeanLSP(lean_bin)
    # Warm up the LSP with the initial document so the first browser load is instant
    state = read_doc_state()
    LSP.check(state["text"], 6, 2)
    server = ThreadingHTTPServer((HOST, PORT), LeanEditorHandler)
    print(
        f"Lean 4 Remote Editor (Lean {LSP.lean_version}) listening on http://{HOST}:{PORT}/ (doc: {DOC_PATH})",
        flush=True,
    )
    server.serve_forever()


if __name__ == "__main__":
    main()
