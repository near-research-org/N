"""Legacy binary N3D controls, isolated from the canonical text compiler."""
import contextlib
import io
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from inventions.checker import check


# ==============================================================================
# Canonical N3D v1 Binary Encoder / Decoder Helper (~60 lines)
# ==============================================================================
N3D_MAGIC = b"\x89N3D\x01"
DIR_TO_AXES = {
    "+I": (1, 2),
    "-I": (2, 1),
    "+J": (2, 0),
    "-J": (0, 2),
    "+K": (0, 1),
    "-K": (1, 0),
}
AXES_TO_DIR = {v: k for k, v in DIR_TO_AXES.items()}
DIR_TO_TAG = DIR_TO_AXES


def encode_varint(n: int) -> bytes:
    if n < 0 or n > 0x0FFFFFFF:
        raise ValueError(f"varint out of canonical 28-bit range: {n}")
    out = bytearray()
    while True:
        chunk = n & 0x7F
        n >>= 7
        if n:
            out.append(chunk | 0x80)
        else:
            out.append(chunk)
            return bytes(out)


def decode_varint(buf: bytes, pos: int = 0) -> tuple[int, int]:
    val = 0
    for shift_idx in range(4):
        if pos + shift_idx >= len(buf):
            raise ValueError("truncated varint")
        b = buf[pos + shift_idx]
        val |= (b & 0x7F) << (7 * shift_idx)
        if (b & 0x80) == 0:
            if shift_idx > 0 and b == 0:
                raise ValueError("non-canonical overlong varint")
            return val, pos + shift_idx + 1
    raise ValueError(">4-byte overflow varint")


def encode_n3d(runs: list) -> bytes:
    if not runs:
        raise ValueError("num_runs must be >= 1")
    out = bytearray(N3D_MAGIC)
    out.extend(encode_varint(len(runs)))
    for ticks in runs:
        if not ticks:
            raise ValueError("num_ticks must be >= 1")
        out.extend(encode_varint(len(ticks)))
        for lhs, rhs in ticks:
            if not lhs or not rhs:
                raise ValueError("chain lengths must be >= 1")
            for side in (lhs, rhs):
                out.extend(encode_varint(len(side)))
                for step in side:
                    if len(step) == 3:
                        d, l_atom, r_atom = step
                        if d not in DIR_TO_AXES:
                            raise ValueError(f"unknown direction {d}")
                        ax1, ax2 = DIR_TO_AXES[d]
                    elif len(step) == 4:
                        ax1, ax2, l_atom, r_atom = step
                    else:
                        raise ValueError(f"invalid step tuple length: {len(step)}")
                    if ax1 > 2 or ax2 > 2 or ax1 < 0 or ax2 < 0:
                        raise ValueError(f"invalid axis: {ax1}, {ax2}")
                    out.append(ax1)
                    out.append(ax2)
                    out.extend(encode_varint(l_atom))
                    out.extend(encode_varint(r_atom))
    return bytes(out)


def decode_n3d(buf: bytes) -> list[list[tuple[list[tuple[int, int, int, int]], list[tuple[int, int, int, int]]]]]:
    if len(buf) < 5 or buf[:5] != N3D_MAGIC:
        raise ValueError("invalid N3D v1 magic/version")
    num_runs, pos = decode_varint(buf, 5)
    if num_runs < 1:
        raise ValueError("num_runs must be >= 1")
    runs = []
    for _ in range(num_runs):
        num_ticks, pos = decode_varint(buf, pos)
        if num_ticks < 1:
            raise ValueError("num_ticks must be >= 1")
        ticks = []
        for _ in range(num_ticks):
            sides = []
            for _ in range(2):
                slen, pos = decode_varint(buf, pos)
                if slen < 1:
                    raise ValueError("chain length must be >= 1")
                chain = []
                for _ in range(slen):
                    if pos + 1 >= len(buf):
                        raise ValueError("invalid or truncated axis bytes")
                    ax1 = buf[pos]
                    ax2 = buf[pos + 1]
                    if ax1 > 2 or ax2 > 2:
                        raise ValueError(f"invalid axis: {ax1}, {ax2}")
                    pos += 2
                    l_atom, pos = decode_varint(buf, pos)
                    r_atom, pos = decode_varint(buf, pos)
                    chain.append((ax1, ax2, l_atom, r_atom))
                sides.append(chain)
            ticks.append((sides[0], sides[1]))
        runs.append(ticks)
    if pos != len(buf):
        raise ValueError("trailing bytes after N3D stream")
    return runs


class BendTranspilerControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bend = check.find_bend_binary()
        cls.root = check.ROOT

    def _sandbox_root(self, tmp_dir: str) -> Path:
        sandbox = Path(tmp_dir)
        shutil.copytree(self.root / "inventions/n/bend", sandbox / "inventions/n/bend")
        (sandbox / "inventions/n/lean").mkdir(parents=True, exist_ok=True)
        shutil.copy2(self.root / "inventions/n/lean/FTN.n", sandbox / "inventions/n/lean/FTN.n")
        shutil.copy2(self.root / "inventions/n/lean/FTN.lean", sandbox / "inventions/n/lean/FTN.lean")
        return sandbox

    def test_repo_ftn_n_is_binary_n3d_v1_non_utf8_and_synced_with_ftn_lean(self):
        sync = check.verify_ftn_transpile(self.root, self.bend)
        self.assertEqual(sync["status"], "checked")
        self.assertFalse((self.root / "RH.n").exists())

        for rel_path, min_runs in (
            ("FTN.n", 30),
            ("inventions/n/bend/test/holds.n", 40),
            ("inventions/n/bend/test/fails.n", 25),
        ):
            with self.subTest(rel_path=rel_path):
                raw = (self.root / rel_path).read_bytes()
                self.assertEqual(raw[:5], N3D_MAGIC)
                with self.assertRaises(UnicodeDecodeError):
                    raw.decode("utf-8")
                decoded = decode_n3d(raw)
                self.assertGreaterEqual(len(decoded), min_runs)
                # Canonical minimal LEB128 round-trip & zero stored (x, y, z) coordinates
                self.assertEqual(encode_n3d(decoded), raw)
                for run in decoded:
                    for lhs, rhs in run:
                        for step in (*lhs, *rhs):
                            self.assertEqual(len(step), 4)
                            ax1, ax2, l_id, r_id = step
                            self.assertIn(ax1, (0, 1, 2))
                            self.assertIn(ax2, (0, 1, 2))
                            self.assertIsInstance(l_id, int)
                            self.assertIsInstance(r_id, int)
                            self.assertGreaterEqual(l_id, 0)
                            self.assertGreaterEqual(r_id, 0)

        ftn_lean = (self.root / "inventions/n/lean/FTN.lean").read_text(encoding="utf-8")
        for forbidden in ("HasFDerivAt", "DifferentiableOn", "DifferentiableAt", "mellin", "∫"):
            with self.subTest(forbidden=forbidden):
                self.assertNotIn(forbidden, ftn_lean)
        transpiled_marker = "/-! ## Statements & Scoped Systems Transpiled & Proved from `FTN.n` -/"
        self.assertIn(transpiled_marker, ftn_lean)
        transpiled_tail = ftn_lean.split(transpiled_marker, 1)[1]
        self.assertNotIn("τ", transpiled_tail)
        for required in (
            "| var (b : ForwardAmount)",
            "eps_eps_up_amount",
            "eps_eps_down_amount",
            "var_eps_up_amount",
            "var_eps_down_amount",
            "var_glyph_up_amount",
            "var_glyph_down_amount",
            "def Expression.grown",
            "epsilon_eps_grown",
            "var_eps_grown",
            "hasDerivAt_atom_epsilon_up_grown",
            "hasDerivAt_epsilon_grown",
            "hasDerivAt_var_grown",
            "inductive Axis3D where",
            "noncomputable def Axis3D.step",
            "theorem Axis3D.step_zero",
            "theorem Axis3D.step_add",
            "theorem Axis3D.step_i_j_noncomm",
            "noncomputable def evalChain3D",
        ):
            with self.subTest(required=required):
                self.assertIn(required, ftn_lean)

    def test_utf8_text_files_and_legacy_syntax_strictly_rejected(self):
        main_bend = str(self.root / "inventions/n/bend/main.bend")
        text_payloads = [
            "",
            "\n",
            "-- comments only\n\n",
            "α↑ε = ε↑α\n",
            "α↑ε𝒩ε↑α\n",
            "α↑τ = ε↑α\n",
            "2↑ε = ε↑ε ε↑ε\n",
            "0↑ε = ε↑ε\n",
            "ε↑(0·τ) = ε↑(0·τ)\n",
            '{"runs": []}\n',
            "N3D\x01\x01\x01\x01\x00\x00\x00\x01\x00\x00\x00",
            (self.root / "inventions/n/bend/test/unread.n").read_text(encoding="utf-8"),
        ]
        for text_case in text_payloads:
            with self.subTest(text_case=repr(text_case[:32])):
                with tempfile.TemporaryDirectory(prefix="ftn-text-") as tmp_dir:
                    sandbox = self._sandbox_root(tmp_dir)
                    n_file = sandbox / "inventions/n/lean/FTN.n"
                    n_file.write_bytes(text_case.encode("utf-8"))
                    chk = subprocess.run(
                        [self.bend, main_bend, "legacy-check", str(n_file)],
                        cwd=self.root,
                        text=True,
                        capture_output=True,
                    )
                    self.assertNotEqual(chk.returncode, 0)
                    self.assertIn("?", chk.stdout)
                    self.assertNotIn("✓", chk.stdout)
                    self.assertNotIn("✗", chk.stdout)
                    sync = check.verify_ftn_transpile(sandbox, self.bend)
                    self.assertEqual(sync["status"], "build_error")
                    self.assertNotEqual(sync["exit_code"], 0)

    def test_binary_corruption_cases_strictly_rejected(self):
        main_bend = str(self.root / "inventions/n/bend/main.bend")
        valid_minimal = encode_n3d([[([("+I", 1, 0)], [("+I", 0, 1)])]])
        corrupt_cases = [
            ("empty_bytes", b""),
            ("truncated_magic_1", b"\x89"),
            ("truncated_magic_4", b"\x89N3D"),
            ("header_only_eof", N3D_MAGIC),
            ("bad_magic_byte0", b"\x88N3D\x01" + valid_minimal[5:]),
            ("bad_magic_ascii", b"N3Dv\x01" + valid_minimal[5:]),
            ("bad_version_0", b"\x89N3D\x00" + valid_minimal[5:]),
            ("bad_version_2", b"\x89N3D\x02" + valid_minimal[5:]),
            ("zero_runs", N3D_MAGIC + b"\x00"),
            ("zero_ticks", N3D_MAGIC + b"\x01\x00"),
            ("zero_lhs_len", N3D_MAGIC + b"\x01\x01\x00\x01\x00\x00\x00"),
            ("zero_rhs_len", N3D_MAGIC + b"\x01\x01\x01\x00\x00\x00\x00"),
            ("noncanonical_varint_zero", N3D_MAGIC + b"\x01\x01\x01\x00\x80\x00\x00\x01\x00\x00\x00"),
            ("noncanonical_varint_one", N3D_MAGIC + b"\x81\x00" + valid_minimal[6:]),
            ("noncanonical_varint_3byte", N3D_MAGIC + b"\x01\x01\x01\x00\x81\x80\x00\x00\x01\x00\x01\x00"),
            ("overflow_5byte_varint", N3D_MAGIC + b"\x01\x01\x01\x00\x80\x80\x80\x80\x01\x00\x01\x00\x00\x00"),
            ("truncated_multibyte_varint", N3D_MAGIC + b"\x01\x01\x01\x00\x81"),
            ("dir_tag_6", N3D_MAGIC + b"\x01\x01\x01\x06\x00\x00\x01\x00\x00\x00"),
            ("dir_tag_255", N3D_MAGIC + b"\x01\x01\x01\xff\x00\x00\x01\x00\x00\x00"),
            ("truncated_step_record", valid_minimal[:-1]),
            ("trailing_garbage_byte", valid_minimal + b"\x00"),
        ]
        for label, payload in corrupt_cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory(prefix="ftn-corrupt-") as tmp_dir:
                    sandbox = self._sandbox_root(tmp_dir)
                    n_file = sandbox / "inventions/n/lean/FTN.n"
                    n_file.write_bytes(payload)
                    chk = subprocess.run(
                        [self.bend, main_bend, "legacy-check", str(n_file)],
                        cwd=self.root,
                        text=True,
                        capture_output=True,
                    )
                    self.assertNotEqual(chk.returncode, 0, msg=f"{label}: {chk.stdout}")
                    self.assertIn("?", chk.stdout)
                    self.assertNotIn("✓", chk.stdout)
                    self.assertNotIn("✗", chk.stdout)
                    sync = check.verify_ftn_transpile(sandbox, self.bend)
                    self.assertEqual(sync["status"], "build_error")
                    self.assertNotEqual(sync["exit_code"], 0)

    def test_manual_drift_in_ftn_lean_is_rejected(self):
        with tempfile.TemporaryDirectory(prefix="ftn-drift-") as tmp_dir:
            sandbox = self._sandbox_root(tmp_dir)
            (sandbox / "inventions/n/lean/FTN.lean").write_text(
                (sandbox / "inventions/n/lean/FTN.lean").read_text(encoding="utf-8") + "\n-- unauthorized manual edit\n",
                encoding="utf-8",
            )
            sync = check.verify_ftn_transpile(sandbox, self.bend)
            self.assertEqual(sync["status"], "build_error")
            self.assertIn("out of sync", sync["error"])

    def test_3d_noncommutativity_vacuous_and_scope_isolation_rejected(self):
        main_bend = str(self.root / "inventions/n/bend/main.bend")
        bad_runs = [
            ("orth_noncomm_IJ", [[([("+I", 1, 2), ("+J", 3, 4)], [("+J", 3, 4), ("+I", 1, 2)])]]),
            ("orth_noncomm_JK_unit", [[([("+J", 0, 0), ("+K", 0, 0)], [("+K", 0, 0), ("+J", 0, 0)])]]),
            ("distinct_axis_I_vs_J", [[([("+I", 1, 0)], [("+J", 1, 0)])]]),
            ("uncancelled_middle_J_blocks_I_merge", [[([("+I", 1, 0), ("+J", 2, 0), ("+I", 3, 0)], [("+I", 1, 0), ("+I", 3, 0)])]]),
            ("vacuous_cross_axis_premise", [[([("+I", 1, 0)], [("+J", 2, 0)]), ([("+K", 3, 0)], [("+K", 4, 0)])]]),
            ("vacuous_noncomm_premise", [[([("+I", 1, 2), ("+J", 3, 4)], [("+J", 3, 4), ("+I", 1, 2)]), ([("+K", 0, 0)], [("-K", 0, 0)])]]),
            ("unconstrained_mint_eq_2", [[([("+I", 1, 0)], [("+I", 0, 0), ("+I", 0, 0)])]]),
            ("sense_mismatch", [[([("+J", 1, 0)], [("-J", 1, 0)])]]),
            ("vacuous_t_eq_2t", [[([("+I", 0, 1)], [("+I", 0, 1), ("+I", 0, 1)]), ([("+J", 2, 0)], [("+J", 3, 0)])]]),
            ("vacuous_neg_square", [[([("+J", 1, 1)], [("-J", 0, 0)]), ([("+K", 0, 0)], [("-K", 0, 0)])]]),
            ("contradictory_bases_2_and_3", [[
                ([("+I", 1, 0)], [("+I", 0, 0), ("+I", 0, 0)]),
                ([("+J", 1, 0)], [("+J", 0, 0), ("+J", 0, 0), ("+J", 0, 0)]),
                ([("+K", 0, 0)], [("-K", 0, 0)]),
            ]]),
            ("vacuous_singular_sqrt2", [[
                ([("+I", 1, 1)], [("+I", 0, 0), ("+I", 0, 0)]),
                ([("+J", 1, 2), ("+J", 0, 5)], [("+J", 1, 3), ("+J", 0, 4), ("+J", 0, 0)]),
                ([("+K", 0, 2), ("+K", 0, 2), ("+K", 1, 5)], [("+K", 0, 3), ("+K", 0, 3), ("+K", 1, 4)]),
                ([("+I", 6, 0)], [("+I", 7, 0)]),
            ]]),
            ("vacuous_neg_sqrt2_witness", [[
                ([("+I", 1, 1)], [("+I", 0, 0), ("+I", 0, 0)]),
                ([("+J", 0, 0)], [("+J", 1, 0), ("+J", 0, 2)]),
                ([("+K", 3, 0)], [("+K", 4, 0)]),
            ]]),
            ("contradictory_fractional_power", [[
                ([("+I", 1, 1)], [("+I", 0, 2)]),
                ([("+J", 1, 2)], [("+J", 0, 0), ("+J", 0, 0)]),
                ([("+K", 1, 2)], [("+K", 0, 0), ("+K", 0, 0), ("+K", 0, 0)]),
                ([("+I", 3, 0)], [("+I", 4, 0)]),
            ]]),
            # Cross-run scope isolation: Run 1 locks #1 = 2, Run 2 cannot inherit #1 = 2!
            ("cross_run_scope_leak_blocked", [
                [([("+I", 1, 0)], [("+I", 0, 0), ("+I", 0, 0)]), ([("+J", 1, 2)], [("+J", 0, 2), ("+J", 0, 2)])],
                [([("+J", 1, 2)], [("+J", 0, 2), ("+J", 0, 2)])],
            ]),
        ]
        for label, runs in bad_runs:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory(prefix="ftn-false-") as tmp_dir:
                    sandbox = self._sandbox_root(tmp_dir)
                    n_file = sandbox / "inventions/n/lean/FTN.n"
                    n_file.write_bytes(encode_n3d(runs))
                    chk = subprocess.run(
                        [self.bend, main_bend, "legacy-check", str(n_file)],
                        cwd=self.root,
                        text=True,
                        capture_output=True,
                        timeout=12,
                    )
                    self.assertEqual(chk.returncode, 1, msg=f"{label}: {chk.stdout + chk.stderr}")
                    self.assertIn("✗", chk.stdout)
                    self.assertNotIn("?", chk.stdout)
                    sync = check.verify_ftn_transpile(sandbox, self.bend)
                    self.assertEqual(sync["status"], "build_error")
                    self.assertNotEqual(sync["exit_code"], 0)

    def test_cli_rejects_invalid_or_extra_arguments(self):
        main_bend = str(self.root / "inventions/n/bend/main.bend")
        ftn_n = str(self.root / "inventions/n/lean/FTN.n")
        for bad_args in (
            [],
            ["check"],
            ["transpile"],
            ["transpiler", ftn_n, "Out.lean"],
            ["check", ftn_n, "extra"],
            ["transpile", ftn_n, "Out.lean", "extra"],
            ["legacy-check"],
            ["legacy-transpile"],
            ["legacy-check", ftn_n, "extra"],
            ["legacy-transpile", ftn_n, "Out.lean", "extra"],
            ["--", "--help"],
        ):
            with self.subTest(bad_args=bad_args):
                proc = subprocess.run(
                    [self.bend, main_bend, *bad_args],
                    cwd=self.root,
                    text=True,
                    capture_output=True,
                )
                self.assertEqual(proc.returncode, 2, msg=proc.stdout + proc.stderr)
                self.assertIn("usage:", proc.stderr)

    def test_bend_kernel_check_script_passes(self):
        proc = subprocess.run(
            [str(self.root / "inventions/n/bend/check.sh")],
            cwd=self.root,
            text=True,
            capture_output=True,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)

    def test_check_main_returns_build_error_when_bend_sync_fails(self):
        with tempfile.TemporaryDirectory(prefix="ftn-report-") as tmp_dir:
            fake_build = Path(tmp_dir)
            with mock.patch.object(check, "BUILD", fake_build), \
                 mock.patch.object(check, "environment", return_value=("lean", "4.27.0", [])), \
                 mock.patch.object(check, "verify_ftn_transpile",
                                   return_value={"status": "build_error", "error": "simulated drift"}), \
                 mock.patch.object(sys, "argv", ["check.py", "--foundation-only"]), \
                 contextlib.redirect_stdout(io.StringIO()):
                rc = check.main()
            self.assertEqual(rc, 2)

    def test_adversarial_3d_and_time_runs_prove_in_lean(self):
        lean, _, paths = check.environment()
        holds_runs = decode_n3d((self.root / "inventions/n/bend/test/holds.n").read_bytes())
        with tempfile.TemporaryDirectory(prefix="ftn-edge-", dir=check.BUILD) as tmp_dir:
            work = Path(tmp_dir)
            n_path = work / "Edge.n"
            lean_path = work / "Edge.lean"
            n_path.write_bytes(encode_n3d(holds_runs))
            proc = subprocess.run(
                [self.bend, str(self.root / "inventions/n/bend/main.bend"), "legacy-transpile", str(n_path), str(lean_path)],
                cwd=self.root,
                text=True,
                capture_output=True,
                timeout=20,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
            result = check.compile_file(lean, [check.BUILD, *paths], work, "Edge", False)
            self.assertEqual(result["status"], "checked", msg=str(result["errors"]))
            self.assertEqual(len(result["axiom_audits"]), len(holds_runs))
            self.assertEqual(result["unexpected_axioms"], [])

            # Also verify Lean-side 3D non-commutativity & groupoid laws directly against FTN.lean
            model_lean = """import FTN
open FTN

example (ax : Axis3D) (p : Space3D) : Axis3D.step ax 0 p = p :=
  Axis3D.step_zero ax p

example (ax : Axis3D) (w₁ w₂ : ℝ) (p : Space3D) :
    Axis3D.step ax w₂ (Axis3D.step ax w₁ p) = Axis3D.step ax (w₁ + w₂) p :=
  Axis3D.step_add ax w₁ w₂ p

example (t u : ForwardAmount) :
    evalChain3D [Step3D.mk .ax1 .ax2 t.val 1, Step3D.mk .ax2 .ax0 u.val 1] (0, 0, 0) ≠
      evalChain3D [Step3D.mk .ax2 .ax0 u.val 1, Step3D.mk .ax1 .ax2 t.val 1] (0, 0, 0) := by
  simpa [evalChain3D, Step3D.apply, Step3D.weight, Axis3D.crossAxis, Axis3D.crossSign] using
    Axis3D.step_i_j_noncomm t.property u.property
"""
            (work / "Model3DCheck.lean").write_text(model_lean, encoding="utf-8")
            mres = check.compile_file(lean, [check.BUILD, *paths], work, "Model3DCheck", False)
            self.assertEqual(mres["status"], "checked", msg=str(mres["errors"]))

    def test_threejs_viewer_binary_preset_and_decoder(self):
        viewer_path = self.root / "inventions/n/viewer/index.html"
        self.assertTrue(viewer_path.is_file())
        html = viewer_path.read_text(encoding="utf-8")
        self.assertIn('"three":', html)
        self.assertIn("OrbitControls", html)
        self.assertIn("timeSlider", html)
        m = re.search(r"FTN_N_PRESET\s*=\s*new\s+Uint8Array\(\[([0-9,\s]+)\]\)", html)
        self.assertIsNotNone(m)
        embedded_bytes = bytes(int(tok) for tok in re.findall(r"\d+", m.group(1)))
        self.assertEqual(embedded_bytes, (self.root / "inventions/n/lean/FTN.n").read_bytes())

        node_bin = shutil.which("node")
        if node_bin:
            script = re.findall(r'<script type="module">(.*?)</script>', html, re.S)[0]
            core_js = (
                script.split("window.N3DViewer = {", 1)[0]
                .replace('import * as THREE from "three";', "")
                .replace('import { OrbitControls } from "three/addons/controls/OrbitControls.js";', "")
            )
            harness = core_js + """
const runs = parseN3D(FTN_N_PRESET);
if (runs.length !== 36) throw new Error("expected 36 runs");
for (const run of runs) {
  const w = solveRunWeights(run);
  const tk = run.ticks[run.ticks.length - 1];
  const l = evalChain3D(tk.lhs, w, [0, 0, 0]);
  const r = evalChain3D(tk.rhs, w, [0, 0, 0]);
  if (Math.hypot(l[0] - r[0], l[1] - r[1], l[2] - r[2]) > 1e-4) {
    throw new Error("Run " + run.index + " unlocked");
  }
}
"""
            with tempfile.NamedTemporaryFile(suffix=".mjs", mode="w", encoding="utf-8") as tmp_js:
                tmp_js.write(harness)
                tmp_js.flush()
                proc = subprocess.run([node_bin, tmp_js.name], text=True, capture_output=True, timeout=10)
                self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)

    def test_ftn_lean_surface_syntax_accepts_confirmed_and_rejects_unapproved(self):
        lean, _, paths = check.environment()
        valid_lean = """import FTN
open FTN
open scoped FTN.Syntax FTN.DistanceEquality

theorem surface_priorless_spin (α β t : ForwardAmount) :
    α↑t α↓t = β↑ε β↓ε := by
  show DistanceEq _ _
  change (Expression.seq (α↑t) (α↓t)).epsilonAmount =
      (Expression.seq (β↑ε) (β↓ε)).epsilonAmount
  rw [seq_epsilonAmount, seq_epsilonAmount]
  simp [var_glyph_up_amount, var_glyph_down_amount, var_eps_up_amount, var_eps_down_amount]

theorem surface_eps_sole_constant (α : ForwardAmount) :
    α↑ε ε↑ε ε↓ε = ε↑α := by
  show DistanceEq _ _
  change (Expression.seq (Expression.seq (α↑ε) (ε↑ε)) (ε↓ε)).epsilonAmount = (ε↑α).epsilonAmount
  rw [seq_epsilonAmount, seq_epsilonAmount]
  simp [var_eps_up_amount, eps_eps_up_amount, eps_eps_down_amount, eps_glyph_up_amount]

theorem surface_shared_time (p q : PrimeBase) (t : ForwardAmount) :
    p↑(t.val/p.val·τ) = q↑(t.val/q.val·τ) := by
  show DistanceEq _ _
  have hp : (p.val : ℝ) ≠ 0 := PrimeBase.cast_ne_zero p
  have hq : (q.val : ℝ) ≠ 0 := PrimeBase.cast_ne_zero q
  simp [DistanceEq, prime_amount]
  field_simp

theorem surface_seq_and_down (t : ForwardAmount) :
    2↑(t.val·τ) 2↓(t.val·τ) = ε↑(0·τ) := by
  show DistanceEq _ _
  change (Expression.seq (2↑(t.val·τ)) (2↓(t.val·τ))).epsilonAmount = (ε↑(0·τ)).epsilonAmount
  rw [seq_epsilonAmount]
  simp [prime_amount, prime_down_amount, epsilon_amount]
"""
        with tempfile.TemporaryDirectory(prefix="ftn-surface-", dir=check.BUILD) as tmp_dir:
            work = Path(tmp_dir)
            (work / "SurfaceValid.lean").write_text(valid_lean, encoding="utf-8")
            res = check.compile_file(lean, [check.BUILD, *paths], work, "SurfaceValid", False)
            self.assertEqual(res["status"], "checked", msg=str(res["errors"]))

            for bad_expr, expected_msg in (
                ("variable (a b : ℝ)\n#check (ε↑((a b)·τ) : Expression)\n", "Juxtaposing coefficients is banned"),
                ("variable (p : PrimeBase) (t : ℝ)\n#check (ε↑((p.val t)·τ) : Expression)\n", "Juxtaposing coefficients is banned"),
                ("#check (ε↑((2 3)·τ) : Expression)\n", "Adjacent integer literals"),
                ("#check (2^τ : Expression)\n", "failed to synthesize"),
            ):
                with self.subTest(bad_expr=bad_expr.strip()):
                    (work / "SurfaceBad.lean").write_text(
                        "import FTN\nopen FTN\nopen scoped FTN.Syntax\nsection\n" + bad_expr + "end\n",
                        encoding="utf-8",
                    )
                    bad_res = check.compile_file(lean, [check.BUILD, *paths], work, "SurfaceBad", False)
                    self.assertEqual(bad_res["status"], "build_error")
                    joined = "\n".join(e.get("data", "") for e in bad_res["errors"])
                    self.assertIn(expected_msg, joined)

    def test_ftn_grown_smooth_growth_and_rh_scale_bridge(self):
        lean, _, paths = check.environment()
        grown_lean = """import FTN
open FTN
open scoped FTN.Syntax

example : (⟨[]⟩ : Expression).grown = 1 := by simp [Expression.grown, Expression.epsilonAmount]
example : (ε↑ε).grown = Real.exp 1 := epsilon_eps_grown
example : (ε↓ε).grown = (Real.exp 1)⁻¹ := epsilon_down_eps_grown
example (b : ForwardAmount) : (b↑ε).grown = Real.exp b.val := var_eps_grown b
example (b : ForwardAmount) : (b↓ε).grown = (Real.exp b.val)⁻¹ := var_down_eps_grown b
example : (ε↑(0·τ)).grown = 1 := epsilon_zero_grown
example : (ε↑(3·τ)).grown = Real.exp 3 := epsilon_grown 3
example (t : ℝ) : (ε↑(t·τ)).grown = Real.exp t := epsilon_grown t
example (t : ℝ) : (ε↓(t·τ)).grown = (Real.exp t)⁻¹ := epsilon_down_grown t
example (x y : Expression) : (x.seq y).grown = x.grown * y.grown := seq_grown x y
example (p : PrimeBase) (t : ℝ) : (p↑(t·τ) p↓(t·τ)).grown = 1 := by
  change ((p↑(t·τ)).seq (p↓(t·τ))).grown = 1
  rw [seq_grown, prime_grown, prime_down_grown, mul_inv_cancel₀ (Real.exp_ne_zero _)]
example (x y : Expression) : DistanceEq x y ↔ x.grown = y.grown := distanceEq_iff_grown_eq x y
example (x : Expression) (b : Base) : (x.inBase b).grown = x.grown := inBase_grown x b
example (x : Expression) : 0 < x.grown := x.grown_pos
example (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Expression.atom .epsilon .up s).grown)
      (Expression.atom .epsilon .up t).grown t :=
  hasDerivAt_atom_epsilon_up_grown t
example (t : ℝ) :
    HasDerivAt (fun s : ℝ => (ε↑(s·τ)).grown) (ε↑(t·τ)).grown t :=
  hasDerivAt_epsilon_grown t
example (t : ℝ) :
    HasDerivAt (fun s : ℝ => (ε↓(s·τ)).grown) (-(ε↓(t·τ)).grown) t :=
  hasDerivAt_epsilon_down_grown t
example (p : PrimeBase) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (p↑(s·τ)).grown) ((p.val : ℝ) * (p↑(t·τ)).grown) t :=
  hasDerivAt_prime_grown p t
#print axioms FTN.hasDerivAt_atom_epsilon_up_grown
#print axioms FTN.hasDerivAt_epsilon_grown
#print axioms FTN.hasDerivAt_epsilon_down_grown
#print axioms FTN.hasDerivAt_prime_grown
"""
        with tempfile.TemporaryDirectory(prefix="ftn-grown-", dir=check.BUILD) as tmp_dir:
            work = Path(tmp_dir)
            (work / "GrownCheck.lean").write_text(grown_lean, encoding="utf-8")
            res = check.compile_file(lean, [check.BUILD, *paths], work, "GrownCheck", False)
            self.assertEqual(res["status"], "checked", msg=str(res["errors"]))

        rh_lean = (self.root / "experiments/math/GRH/RH.lean").read_text(encoding="utf-8")
        self.assertNotIn("HasFDerivAt", rh_lean)
        self.assertIn("DifferentiableOn ℂ", rh_lean)
        rh_res = check.compile_file(
            lean,
            [check.BUILD, self.root / "experiments/math/GRH/.build", *paths],
            self.root / "experiments/math/GRH",
            "RH",
            True,
            "riemann_hypothesis",
        )
        self.assertEqual(rh_res["status"], "open")
        self.assertEqual(len(rh_res["errors"]), 1, msg=str(rh_res["errors"]))
        self.assertEqual(rh_res["unexpected_axioms"], [])
        expected_proved = (
            "exists_forward_spin_amount",
            "rh_of_ftn_spin_horizon_bounded",
            "rh_of_ftn_spin_horizon_convergence",
            "J_two_limit_eq_zero",
            "J_two_limit_distanceEq",
            "zeta_sigma_mul_J_limit_eq_one",
            "ftn_spin_horizon_convergence_of_spin_bound",
            "FTNDynamics.exists_isomorphism_ruleDistance",
            "FTNDynamics.J_eq_tallyHorizon_bornBy",
            "FTNDynamics.tallyHorizon_insert_eq_shift",
            "FTNDynamics.tallyHorizon_insert_eq_damped_add_tail",
            "FTNDynamics.tallyHorizon_bornBy_eq_damped_empty_add_tails",
            "FTNDynamics.tendsto_eulerDamping_mul_tallyHorizon_empty",
            "FTNDynamics.walk_eq_tally_sqrt_sub_two_sum",
            "FTNDynamics.J_eq_tallyHorizon_sqrt_sub_two_sum",
            "FTNDynamics.sum_moebius_mul_div_eq_one",
            "FTNDynamics.sum_ruleDistance_div_eq_one",
            "FTNDynamics.sum_decay_mul_J_shift",
            "FTNDynamics.tendsto_sum_decay_mul_J_shift",
            "FTNDynamics.J_eq_spin_sum_sub_boundary",
            "FTNDynamics.J_two_eq_harmonic_spin_sub_boundary",
            "FTNDynamics.bornBy_one_eq_empty",
            "FTNDynamics.J_eq_zero_of_nonpos",
        )
        for thm_name in expected_proved:
            with self.subTest(thm=thm_name):
                self.assertIn(thm_name, rh_res["axiom_audits"])
                self.assertTrue(
                    set(rh_res["axiom_audits"][thm_name]).issubset(check.ALLOWED_AXIOMS),
                    msg=f"{thm_name}: {rh_res['axiom_audits']}",
                )
        goal_text = rh_res["errors"][0]["data"]
        self.assertNotIn("ℂ", goal_text)
        self.assertNotIn("DifferentiableOn", goal_text)
        self.assertNotIn("Ioi", goal_text)
        self.assertIn("Q ≤", goal_text)
        self.assertIn("∀ (U : ℝ)", goal_text)
        self.assertIn("0..U", goal_text)
        self.assertIn(".grown", goal_text)
        self.assertIn(".epsilonAmount", goal_text)
        self.assertNotIn("t ^ (-(x + 1))", goal_text)


if __name__ == "__main__":
    unittest.main()
