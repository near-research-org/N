#!/usr/bin/env python3
"""
Lean 4 Backend for the Pure Math Editor (studio.html).

Transpiles readable ordinary math lines (starting with the Energy Law) into
real Lean 4 (Core Init, zero Mathlib startup overhead), runs `lean --stdin`,
maps Lean 4 kernel diagnostics back to the exact editor lines, and reports
real verification latency in milliseconds.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import time
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

VIEWER_DIR = Path(__file__).parent
DOC_PATH = VIEWER_DIR / "studio_doc.math"
PORT = int(os.environ.get("STUDIO_PORT", "4173"))
HOST = os.environ.get("STUDIO_HOST", "0.0.0.0")

DEFAULT_DOC = """-- Chapter 1: Pure Ordinary Math (verified live by real Lean 4)
-- Shortcuts: \\N -> ℕ, \\Z -> ℤ, \\H -> ℍ, \\norm -> ‖‖, \\dot -> ⟨,⟩, ^2 -> ², <-> -> ↔

-- 1. Concrete arithmetic & bindings
2 + 2 = 4
let a : ℕ = 2
let b : ℕ = 3
a + b = 5

-- 2. Universal laws (proved for ALL numbers by Lean 4's kernel — no tactic boilerplate needed)
theorem add_zero (n : ℕ) : n + 0 = n
theorem add_comm (a b : ℕ) : a + b = b + a
theorem add_assoc (a b c : ℕ) : (a + b) + c = a + (b + c)
theorem sq_sum (a b : ℤ) : (a + b)² = a² + 2·a·b + b²

-- 3. Break things on purpose to see real Lean 4 feedback:
2 + "hi"
theorem false_claim (a b : ℤ) : (a + b)² = a² + b²
"""


def read_doc_state() -> dict[str, Any]:
    if not DOC_PATH.exists():
        DOC_PATH.write_text(DEFAULT_DOC, encoding="utf-8")
    text = DOC_PATH.read_text(encoding="utf-8")
    mtime = DOC_PATH.stat().st_mtime_ns
    return {"lines": text.splitlines(), "mtime": str(mtime)}


def write_doc_lines(lines: list[str]) -> str:
    content = "\n".join(lines) + "\n"
    if not DOC_PATH.exists() or DOC_PATH.read_text(encoding="utf-8") != content:
        DOC_PATH.write_text(content, encoding="utf-8")
    return str(DOC_PATH.stat().st_mtime_ns)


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


# Minimal Core Lean 4 prelude: exact 4D quaternions / vectors + Energy Law primitives
# Compiles in Core Init (~150-300ms) with zero Mathlib dependency.
LEAN_PRELUDE = r"""
structure Quat where
  w : Int
  x : Int
  y : Int
  z : Int
deriving Repr, DecidableEq

namespace Quat

@[simp] def add (a b : Quat) : Quat :=
  ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩

@[simp] def sub (a b : Quat) : Quat :=
  ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩

@[simp] def neg (a : Quat) : Quat :=
  ⟨-a.w, -a.x, -a.y, -a.z⟩

@[simp] def mul (a b : Quat) : Quat :=
  ⟨ a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z
  , a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y
  , a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x
  , a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w ⟩

@[simp] def conj (a : Quat) : Quat :=
  ⟨a.w, -a.x, -a.y, -a.z⟩

@[simp] def dot (a b : Quat) : Int :=
  a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z

@[simp] def normSq (a : Quat) : Int :=
  a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z

end Quat

instance : Add Quat := ⟨Quat.add⟩
instance : Sub Quat := ⟨Quat.sub⟩
instance : Neg Quat := ⟨Quat.neg⟩
instance : Mul Quat := ⟨Quat.mul⟩

@[simp] theorem Quat.add_def (a b : Quat) : a + b = Quat.add a b := rfl
@[simp] theorem Quat.sub_def (a b : Quat) : a - b = Quat.sub a b := rfl
@[simp] theorem Quat.neg_def (a : Quat) : -a = Quat.neg a := rfl
@[simp] theorem Quat.mul_def (a b : Quat) : a * b = Quat.mul a b := rfl

abbrev ℍ := Quat
abbrev ℤ := Int
abbrev ℕ := Nat

@[simp] def quat (w x y z : Int) : Quat := ⟨w, x, y, z⟩
@[simp] def dot (a b : Quat) : Int := Quat.dot a b
@[simp] def normSq (a : Quat) : Int := Quat.normSq a
@[simp] def conj (a : Quat) : Quat := Quat.conj a
@[simp] def excess (Q : Quat) (S : Int) : Int := normSq Q - S
@[simp] def energy_shell_delta (Q q : Quat) : Int := normSq (Q + q) - normSq Q

@[simp] def qi : Quat := ⟨0, 1, 0, 0⟩
@[simp] def qj : Quat := ⟨0, 0, 1, 0⟩
@[simp] def qk : Quat := ⟨0, 0, 0, 1⟩
""".strip()

AUTO_TACTIC = (
    "by (try simp only [normSq, dot, excess, energy_shell_delta, conj, quat, qi, qj, qk, "
    "Quat.add_def, Quat.sub_def, Quat.neg_def, Quat.mul_def, "
    "Quat.add, Quat.sub, Quat.neg, Quat.mul, Quat.conj, Quat.dot, Quat.normSq]); "
    "first | done | rfl | decide | omega | grind"
)

PRELUDE_LINE_COUNT = len(LEAN_PRELUDE.splitlines())


def normalize_math_to_lean(expr: str) -> str:
    """Translate readable math notation into valid Lean 4 syntax."""
    s = expr.strip()
    s = s.replace("−", "-").replace("–", "-").replace("·", " * ").replace("×", " * ")
    # ‖expr‖² -> normSq (expr)
    s = re.sub(r"‖([^‖]+)‖²", r"normSq (\1)", s)
    s = re.sub(r"‖([^‖]+)‖\^2", r"normSq (\1)", s)
    # ⟨a, b⟩ -> dot (a) (b)
    s = re.sub(r"⟨\s*([^,⟩]+?)\s*,\s*([^⟩]+?)\s*⟩", r"dot (\1) (\2)", s)
    # Superscript ² -> ^ 2, ³ -> ^ 3
    s = s.replace("²", "^2").replace("³", "^3")
    # Clean whitespace
    return s


def transpile_document(lines: list[str]) -> tuple[str, dict[int, int], list[dict[str, Any]]]:
    """
    Build a Lean 4 file from editor lines.
    Returns (lean_source, lean_line_to_editor_idx, line_meta).
    """
    out_lines: list[str] = LEAN_PRELUDE.splitlines()
    out_lines.append("")  # blank separator

    lean_to_editor: dict[int, int] = {}
    meta: list[dict[str, Any]] = []

    def emit(editor_idx: int, lean_line: str):
        lean_line_no = len(out_lines) + 1  # 1-indexed
        out_lines.append(lean_line)
        lean_to_editor[lean_line_no] = editor_idx

    for idx, raw in enumerate(lines):
        s = raw.strip()
        if not s:
            meta.append({"kind": "empty", "lean": ""})
            continue
        if s.startswith("--") or s.startswith("//"):
            meta.append({"kind": "comment", "lean": ""})
            continue

        # 1. Raw Lean passthrough (#eval, #check, open, etc.)
        if s.startswith("#") or s.startswith("open ") or s.startswith("structure ") or s.startswith("abbrev "):
            lean_line = normalize_math_to_lean(s)
            emit(idx, lean_line)
            meta.append({"kind": "raw", "lean": lean_line})
            continue

        # 2. theorem name (binders) : statement [by tactic]
        m_thm = re.match(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\s*(.*?)\s*:\s*(.+)$", s)
        if m_thm:
            name, binders, rest = m_thm.groups()
            tactic = None
            m_by = re.search(r"\s+by\s+(.+)$", rest)
            if m_by:
                stmt = rest[: m_by.start()].strip()
                tactic = m_by.group(1).strip()
            else:
                stmt = rest.strip()
            stmt_lean = normalize_math_to_lean(stmt)
            binders_lean = normalize_math_to_lean(binders)
            if tactic:
                proof = tactic
            else:
                proof = AUTO_TACTIC
            lean_line = f"theorem {name} {binders_lean} : {stmt_lean} := {proof}"
            emit(idx, lean_line)
            meta.append({
                "kind": "theorem",
                "name": name,
                "autoProof": tactic is None,
                "lean": lean_line,
            })
            continue

        # 3. def name ... := / = body
        m_def = re.match(r"^def\s+([A-Za-z_][A-Za-z0-9_']*)\s*(.*?)\s*:?=\s*(.+)$", s)
        if m_def:
            name, sig, body = m_def.groups()
            lean_line = f"def {name} {normalize_math_to_lean(sig)} := {normalize_math_to_lean(body)}"
            emit(idx, lean_line)
            meta.append({"kind": "def", "name": name, "lean": lean_line})
            continue

        # 4. let x [: T] = expr  (top-level def in Lean + tagged eval so user sees value!)
        m_let = re.match(r"^let\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::\s*([^=]+?))?\s*=\s*(.+)$", s)
        if m_let:
            name, ty, rhs = m_let.groups()
            ty_part = f" : {normalize_math_to_lean(ty)}" if ty else ""
            lean_def = f"def {name}{ty_part} := {normalize_math_to_lean(rhs)}"
            emit(idx, lean_def)
            emit(idx, f'#eval IO.println (s!"__VAL:{idx}:" ++ reprStr {name})')
            meta.append({"kind": "let", "name": name, "lean": lean_def})
            continue

        # 5. Direct equation check: lhs = rhs (not <=, >=, !=)
        if "=" in s and not any(op in s for op in ("<=", ">=", "!=", "≤", "≥", "≠", ":=")):
            parts = s.split("=", 1)
            lhs_l = normalize_math_to_lean(parts[0])
            rhs_l = normalize_math_to_lean(parts[1])
            lean_line = f"example : ({lhs_l}) = ({rhs_l}) := {AUTO_TACTIC}"
            emit(idx, lean_line)
            meta.append({"kind": "eq", "lean": lean_line})
            continue

        # 6. Bare expression -> #eval in Lean 4
        expr_lean = normalize_math_to_lean(s)
        lean_line = f'#eval IO.println (s!"__VAL:{idx}:" ++ reprStr ({expr_lean}))'
        emit(idx, lean_line)
        meta.append({"kind": "eval", "lean": f"#eval {expr_lean}"})

    return "\n".join(out_lines) + "\n", lean_to_editor, meta


# Parse Lean 4 CLI output lines: `<stdin>:LINE:COL: (error|warning|info)[(tag)]: message`
LEAN_MSG_RE = re.compile(r"^<stdin>:(\d+):(\d+):\s*(error|warning|info)(?:\([^)]*\))?:\s*(.*)$")
VAL_RE = re.compile(r"^__VAL:(\d+):(.*)$")


def parse_lean_output(stdout: str, stderr: str) -> tuple[list[dict[str, Any]], dict[int, str]]:
    combined = (stdout + "\n" + stderr).splitlines()
    messages: list[dict[str, Any]] = []
    values: dict[int, str] = {}
    cur: dict[str, Any] | None = None
    for line in combined:
        vm = VAL_RE.match(line)
        if vm:
            if cur:
                messages.append(cur)
                cur = None
            values[int(vm.group(1))] = vm.group(2).strip()
            continue
        m = LEAN_MSG_RE.match(line)
        if m:
            if cur:
                messages.append(cur)
            cur = {
                "leanLine": int(m.group(1)),
                "col": int(m.group(2)),
                "severity": m.group(3),
                "text": m.group(4),
            }
        elif cur is not None:
            cur["text"] += "\n" + line
    if cur:
        messages.append(cur)
    for msg in messages:
        msg["text"] = msg["text"].strip()
    return messages, values


def check_with_lean(lines: list[str]) -> dict[str, Any]:
    lean_bin = find_lean_binary()
    if not lean_bin:
        return {
            "ok": False,
            "leanAvailable": False,
            "error": "Lean 4 binary not found yet (installing via elan...)",
            "elapsedMs": 0,
            "lines": [],
        }

    lean_src, lean_to_editor, meta = transpile_document(lines)
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [lean_bin, "--stdin"],
            input=lean_src,
            text=True,
            capture_output=True,
            timeout=15,
        )
    except subprocess.TimeoutExpired:
        return {
            "ok": False,
            "leanAvailable": True,
            "error": "Lean 4 timed out (>15s)",
            "elapsedMs": 15000,
            "lines": [],
        }
    elapsed_ms = round((time.perf_counter() - t0) * 1000)

    raw_msgs, eval_values = parse_lean_output(proc.stdout, proc.stderr)
    by_editor_line: dict[int, list[dict[str, Any]]] = {}
    unmapped_errors: list[str] = []

    for msg in raw_msgs:
        ed_idx = lean_to_editor.get(msg["leanLine"])
        if ed_idx is not None:
            by_editor_line.setdefault(ed_idx, []).append(msg)
        elif msg["severity"] == "error":
            unmapped_errors.append(f"L{msg['leanLine']}: {msg['text']}")

    line_results: list[dict[str, Any]] = []
    for idx, m in enumerate(meta):
        kind = m["kind"]
        if kind in ("empty", "comment"):
            line_results.append({"kind": kind})
            continue

        msgs = by_editor_line.get(idx, [])
        errs = [x for x in msgs if x["severity"] == "error"]
        warns = [x for x in msgs if x["severity"] == "warning"]
        infos = [x for x in msgs if x["severity"] == "info"]

        if errs:
            raw_err = errs[0]["text"]
            low = raw_err.lower()
            short_badge = (
                "✗ type error"
                if ("type mismatch" in low or "failed to synthesize instance" in low)
                else (
                    "✗ unknown"
                    if "unknown identifier" in low
                    else (
                        "✗ unproved / false"
                        if ("grind" in low or "omega" in low or "unsolved goals" in low or "tactic" in low)
                        else "✗ Lean error"
                    )
                )
            )
            line_results.append({
                "kind": "err",
                "badge": short_badge,
                "diag": raw_err,
                "lean": m["lean"],
            })
            continue

        if warns:
            line_results.append({
                "kind": "warn",
                "badge": "⚠ warning",
                "diag": warns[0]["text"],
                "lean": m["lean"],
            })
            continue

        # Success!
        val_txt = eval_values.get(idx) or (infos[0]["text"] if infos else "ok")
        if kind == "theorem":
            badge = "✓ proved (Lean 4)"
            diag = f"✓ Verified by Lean 4 kernel ({'auto: grind/omega' if m.get('autoProof') else 'custom proof'})"
        elif kind == "eq":
            badge = "✓ true (Lean 4)"
            diag = "✓ Equality verified by Lean 4 kernel"
        elif kind == "let":
            badge = f"{m['name']} = {val_txt}"
            diag = f"Bound {m['name']} = {val_txt} (verified in Lean 4)"
        elif kind == "def":
            badge = f"def {m['name']} ✓"
            diag = f"Defined {m['name']} in Lean 4"
        elif kind == "eval":
            badge = f"= {val_txt}"
            diag = f"Lean 4 #eval → {val_txt}"
        else:
            badge = val_txt.splitlines()[0][:40]
            diag = val_txt

        line_results.append({
            "kind": "ok",
            "badge": badge,
            "diag": diag,
            "lean": m["lean"],
            "expandOnActive": kind in ("theorem", "eq", "let", "def"),
        })

    return {
        "ok": True,
        "leanAvailable": True,
        "leanVersion": Path(lean_bin).resolve().parent.parent.name,
        "elapsedMs": elapsed_ms,
        "unmappedErrors": unmapped_errors,
        "lines": line_results,
    }


class StudioHandler(SimpleHTTPRequestHandler):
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
        if self.path.startswith("/api/doc"):
            self._send_json(200, read_doc_state())
            return
        super().do_GET()

    def do_POST(self):
        if self.path != "/api/check":
            self.send_error(404)
            return
        length = int(self.headers.get("Content-Length", "0"))
        body = self.rfile.read(length).decode("utf-8")
        try:
            payload = json.loads(body)
            lines = payload.get("lines", [])
            mtime = write_doc_lines(lines) if payload.get("save", True) else read_doc_state()["mtime"]
            result = check_with_lean(lines)
            result["mtime"] = mtime
            self._send_json(200, result)
        except Exception as exc:
            self._send_json(500, {"ok": False, "error": str(exc)})


def main():
    read_doc_state()
    server = ThreadingHTTPServer((HOST, PORT), StudioHandler)
    print(f"Math Editor (Lean 4) listening on http://{HOST}:{PORT}/studio.html (doc: {DOC_PATH})", flush=True)
    server.serve_forever()


if __name__ == "__main__":
    main()
