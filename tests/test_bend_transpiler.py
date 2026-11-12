"""Controls for the Bend 2 FTN.n -> FTN.lean checker, transpiler, and sync gate."""
import contextlib
import io
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check


class BendTranspilerControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bend = check.find_bend_binary()
        cls.root = check.ROOT

    def _sandbox_root(self, tmp_dir: str) -> Path:
        sandbox = Path(tmp_dir)
        shutil.copytree(self.root / "src/bend", sandbox / "src/bend")
        shutil.copy2(self.root / "FTN.n", sandbox / "FTN.n")
        shutil.copy2(self.root / "FTN.lean", sandbox / "FTN.lean")
        return sandbox

    def test_repo_ftn_n_sync_and_no_classical_pde_in_ftn_lean(self):
        sync = check.verify_ftn_transpile(self.root, self.bend)
        self.assertEqual(sync["status"], "checked")
        self.assertFalse((self.root / "RH.n").exists())
        ftn_n = (self.root / "FTN.n").read_text(encoding="utf-8")
        self.assertNotIn("^", ftn_n)
        ftn_lean = (self.root / "FTN.lean").read_text(encoding="utf-8")
        for forbidden in ("HasFDerivAt", "DifferentiableOn", "DifferentiableAt", "mellin", "∫"):
            with self.subTest(forbidden=forbidden):
                self.assertNotIn(forbidden, ftn_lean)
        for required in ("def Expression.grown", "hasDerivAt_atom_epsilon_up_grown", "hasDerivAt_epsilon_grown"):
            with self.subTest(required=required):
                self.assertIn(required, ftn_lean)

    def test_manual_drift_in_ftn_lean_is_rejected(self):
        with tempfile.TemporaryDirectory(prefix="ftn-drift-") as tmp_dir:
            sandbox = self._sandbox_root(tmp_dir)
            (sandbox / "FTN.lean").write_text(
                (sandbox / "FTN.lean").read_text(encoding="utf-8") + "\n-- unauthorized manual edit\n",
                encoding="utf-8",
            )
            sync = check.verify_ftn_transpile(sandbox, self.bend)
            self.assertEqual(sync["status"], "build_error")
            self.assertIn("out of sync", sync["error"])

    def test_false_statement_in_ftn_n_blocks_transpilation(self):
        false_or_vacuous_blocks = (
            "2↑τ = ε↑(3·τ)\n",
            "p↑(t·τ) = ε↑(t·τ)\n",
            "2↑τ = 2↓τ\n",
            "2↑(t·τ) = ε↑(u·τ)\n2↑(u·τ) = ε↑(v·τ)\n2↑(t·τ) = ε↑(v·τ)\n",
            "p↑(t·τ) = q↑(t·τ)\nε↑(t·τ) = ε↑(0·τ)\n",
            "2↑τ = ε↑(3·τ)\n5↑τ = ε↑(7·τ)\n",
            "ε↑(t·τ) = ε↑(0·τ)\n2↑(t·τ) = ε↑(0·τ)\n",
            "ε↑(t·τ) = ε↓(u·τ)\n2↑(t·τ) = 2↓(u·τ)\n",
            "p↑τ = ε↑(4·τ)\np↑(2·τ) = ε↑(8·τ)\n",
            "p↑τ q↑τ = ε↑(3·τ)\np↑(2·τ) q↑(2·τ) = ε↑(6·τ)\n",
            "ε↑(t·τ) ε↑(u·τ) = ε↑(v·τ)\nε↑(v·τ) ε↑(x·τ) = ε↑(t·τ)\nε↑(u·τ) = ε↓(x·τ)\n",
        )
        for bad_block in false_or_vacuous_blocks:
            with self.subTest(bad_block=bad_block.strip()):
                with tempfile.TemporaryDirectory(prefix="ftn-false-") as tmp_dir:
                    sandbox = self._sandbox_root(tmp_dir)
                    (sandbox / "FTN.n").write_text(bad_block, encoding="utf-8")
                    sync = check.verify_ftn_transpile(sandbox, self.bend)
                    self.assertEqual(sync["status"], "build_error")
                    self.assertNotEqual(sync["exit_code"], 0)

    def test_blank_and_comment_lines_delimit_variable_scope(self):
        main_bend = str(self.root / "src/bend/main.bend")
        with tempfile.TemporaryDirectory(prefix="ftn-scope-") as tmp_dir:
            work = Path(tmp_dir)
            contiguous = work / "contiguous.n"
            contiguous.write_text(
                "2↑(t·τ) = ε↑(u·τ)\n2↑(u·τ) = ε↑(v·τ)\n2↑(t·τ) 2↑(t·τ) = ε↑(v·τ)\n\n"
                "3↑(t·τ) = ε↑(u·τ)\n3↑(u·τ) = ε↑(v·τ)\n3↑(t·τ) 3↑(t·τ) 3↑(t·τ) = ε↑(v·τ)\n",
                encoding="utf-8",
            )
            ok_proc = subprocess.run(
                [self.bend, main_bend, "check", str(contiguous)],
                cwd=self.root,
                text=True,
                capture_output=True,
            )
            self.assertEqual(ok_proc.returncode, 0, msg=ok_proc.stdout + ok_proc.stderr)

            for sep in ("\n\n", "\n-- comment delimiter breaks shared variable scope\n"):
                with self.subTest(sep=repr(sep)):
                    broken = work / "broken.n"
                    broken.write_text(
                        "2↑(t·τ) = ε↑(u·τ)" + sep + "2↑(u·τ) = ε↑(v·τ)\n2↑(t·τ) 2↑(t·τ) = ε↑(v·τ)\n",
                        encoding="utf-8",
                    )
                    bad_proc = subprocess.run(
                        [self.bend, main_bend, "check", str(broken)],
                        cwd=self.root,
                        text=True,
                        capture_output=True,
                    )
                    self.assertEqual(bad_proc.returncode, 1, msg=bad_proc.stdout + bad_proc.stderr)

    def test_rejected_non_ftn_syntax_blocks_transpilation(self):
        for bad_line in (
            "2^τ = ε^(2·τ)\n",
            "4↑τ = ε↑(4·τ)\n",
            "1↑τ = ε↑τ\n",
            "0↑τ = ε↑(0·τ)\n",
            "ε↑(-τ) = ε↓τ\n",
            "ε↑((t - t)·τ) = ε↑(0·τ)\n",
            "ε↑(t + u·τ) = ε↑(u + t·τ)\n",
            "ε↑((a b)·τ) = ε↑((b a)·τ)\n",
            "ε↑(a·b·τ) = ε↑(b·a·τ)\n",
            "ε↑(2t·τ) = ε↑(t·τ) ε↑(t·τ)\n",
            "ε↑(2·t·τ) = ε↑(t·τ) ε↑(t·τ)\n",
            "ε↑(p·t·τ) = p↑(t·τ)\n",
            "ε↑(q·r·τ) = q↑(r·τ)\n",
            "ε↑((2 3)·τ) = ε↑(6·τ)\n",
            "ε↑((t)·τ) = ε↑(t·τ)\n",
            "ε↑(t/0·τ) = ε↑(0·τ)\n",
            "ε↑(p/t·τ) = ε↑(p/t·τ)\n",
            "ε↑(d·τ) = ε↑(d·τ)\n",
            "2↑τ · 3↑τ = ε↑(5·τ)\n",
            "2↑τ3↑τ = ε↑(5·τ)\n",
            "∂[t] ε↑(t·τ) = ε↑τ\n",
            "ε↑(t·τ) ≤ ε↑(u·τ)\n",
            "at origin: 2↑(3·τ), 3↑(2·τ)\n",
            "not at origin: ε↑(1/2·τ)\n",
            "with spins 2, at ε↑(10·τ): 2\n",
            "2↑(t·τ) = ε↑(u·τ)\n2↑(u·τ) = ε^(v·τ)\n2↑(t·τ) 2↑(t·τ) = ε↑(v·τ)\n",
        ):
            with self.subTest(bad_line=bad_line.strip()):
                with tempfile.TemporaryDirectory(prefix="ftn-syntax-") as tmp_dir:
                    sandbox = self._sandbox_root(tmp_dir)
                    (sandbox / "FTN.n").write_text(bad_line, encoding="utf-8")
                    sync = check.verify_ftn_transpile(sandbox, self.bend)
                    self.assertEqual(sync["status"], "build_error")
                    self.assertNotEqual(sync["exit_code"], 0)

    def test_cli_rejects_invalid_or_extra_arguments(self):
        main_bend = str(self.root / "src/bend/main.bend")
        ftn_n = str(self.root / "FTN.n")
        for bad_args in (
            [],
            ["check"],
            ["transpile"],
            ["transpiler", ftn_n, "Out.lean"],
            ["check", ftn_n, "extra"],
            ["transpile", ftn_n, "Out.lean", "extra"],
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

    def test_empty_ftn_n_is_rejected(self):
        with tempfile.TemporaryDirectory(prefix="ftn-empty-") as tmp_dir:
            sandbox = self._sandbox_root(tmp_dir)
            (sandbox / "FTN.n").write_text("-- comments only\n\n", encoding="utf-8")
            sync = check.verify_ftn_transpile(sandbox, self.bend)
            self.assertEqual(sync["status"], "build_error")
            self.assertNotEqual(sync["exit_code"], 0)

    def test_bend_kernel_check_script_passes(self):
        proc = subprocess.run(
            [str(self.root / "src/bend/check.sh")],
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

    def test_adversarial_accepted_ftn_n_statements_prove_in_lean(self):
        lean, _, paths = check.environment()
        edge_cases = "\n\n".join([
            "p↑(t/p·τ) q↓(u/q·τ) 2↑(3/2·τ) = ε↑(t·τ) 3↑τ ε↓(u·τ)",
            "ε↑(t·τ) ε↑(u·τ) ε↑(v·τ) ε↑(x·τ) ε↑(y·τ) ε↑(a·τ) ε↑(b·τ) ε↑(c·τ) = ε↑(c·τ) ε↑(b·τ) ε↑(a·τ) ε↑(y·τ) ε↑(x·τ) ε↑(v·τ) ε↑(u·τ) ε↑(t·τ)",
            "2↑(t·τ) = ε↑(u·τ)\n2↑(u·τ) = ε↑(v·τ)\n2↑(t·τ) 2↑(t·τ) = ε↑(v·τ)",
            "p↑(t·τ) = ε↑(u·τ)\np↑(t·τ) = q↑(u/q·τ)",
            "q↑(r·τ) = ε↑(u·τ)\np↑(r·τ) = ε↑(v·τ)\np↑(u·τ) = q↑(v·τ)",
            "p↑(t·τ) = ε↑(u·τ)\nq↑(t·τ) = ε↑(u·τ)\nq↑τ = 2↑τ\np↑(x·τ) = 2↑(x·τ)",
            "p↑τ q↑τ = ε↑(16·τ)\np↑(2·τ) q↑(2·τ) = ε↑(32·τ)",
            "p↑(q·τ) = ε↑(221·τ)\nq↑(p·τ) = ε↑(221·τ)",
            "p↑(t·τ) = q↑(t·τ)\np↑τ = q↑τ",
            "3↑(t·τ) = ε↑(u·τ) -- step 1\n3↑(u·τ) = ε↑(v·τ) -- step 2\n3↑(t·τ) 3↑(t·τ) 3↑(t·τ) = ε↑(v·τ)",
        ]) + "\n"
        with tempfile.TemporaryDirectory(prefix="ftn-edge-", dir=check.BUILD) as tmp_dir:
            work = Path(tmp_dir)
            n_path = work / "Edge.n"
            lean_path = work / "Edge.lean"
            n_path.write_text(edge_cases, encoding="utf-8")
            proc = subprocess.run(
                [self.bend, str(self.root / "src/bend/main.bend"), "transpile", str(n_path), str(lean_path)],
                cwd=self.root,
                text=True,
                capture_output=True,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
            result = check.compile_file(lean, [*paths], work, "Edge", False)
            self.assertEqual(result["status"], "checked", msg=str(result["errors"]))
            self.assertEqual(len(result["axiom_audits"]), 10)
            self.assertEqual(result["unexpected_axioms"], [])

    def test_ftn_lean_surface_syntax_accepts_confirmed_and_rejects_unapproved(self):
        lean, _, paths = check.environment()
        valid_lean = """import FTN
open FTN
open scoped FTN.Syntax FTN.DistanceEquality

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

        rh_lean = (self.root / "math/GRH/RH.lean").read_text(encoding="utf-8")
        self.assertNotIn("HasFDerivAt", rh_lean)
        self.assertIn("DifferentiableOn ℂ", rh_lean)
        rh_res = check.compile_file(
            lean,
            [check.BUILD, self.root / "math/GRH/.build", *paths],
            self.root / "math/GRH",
            "RH",
            True,
            "riemann_hypothesis",
        )
        self.assertEqual(rh_res["status"], "open")
        self.assertEqual(len(rh_res["errors"]), 1, msg=str(rh_res["errors"]))
        self.assertEqual(rh_res["unexpected_axioms"], [])
        expected_proved = (
            "exists_forward_spin_amount",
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
        self.assertIn("0..U", goal_text)
        self.assertIn(".grown", goal_text)
        self.assertIn(".epsilonAmount", goal_text)
        self.assertNotIn("t ^ (-(x + 1))", goal_text)


if __name__ == "__main__":
    unittest.main()
