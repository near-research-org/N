"""Milestone M5 Empirical Mutation Testing Suite against Mathlib Harnesses.

Adversarially tests:
1. n/experiments/math/GRH/RHBridge.lean
2. n/experiments/math/Diagnostics/FeedbackLedger.lean
3. n/experiments/math/Millennium/*.lean (BSD, NavierStokesR3, Poincare4, Hodge)
4. n/experiments/math/PvsNP/*.lean (PvsNP, CookLevin, Search)

Verifies that:
- Fake proofs (trivial, rfl, decide, omega) CANNOT prove open millennium/PvsNP targets.
- Weakened targets and custom axioms are caught and rejected.
- Perturbed algebraic identities in FeedbackLedger fail elaboration.
- Perturbed analytic bounds in RHBridge cannot pass typechecking.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from n.checker import check


class ChallengerMathlibMutationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean, cls.version, cls.dependencies = check.environment()
        cls.root = check.ROOT
        cls.all_paths = [
            cls.root / ".build",
            cls.root / "n/experiments/math/GRH/.build",
            cls.root / "n/experiments/math/Progress/.build",
            cls.root / "n/experiments/math/Diagnostics/.build",
            cls.root / "n/experiments/math/Millennium/.build",
            cls.root / "n/experiments/math/PvsNP/.build",
            *cls.dependencies,
        ]
        cls.env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, cls.all_paths)))

    def run_lean_snippet(self, code: str, expect_success: bool = False):
        with tempfile.TemporaryDirectory(prefix="challenger-mutant-", dir=check.BUILD) as tmpdir:
            src = Path(tmpdir) / "Mutant.lean"
            out = Path(tmpdir) / "Mutant.olean"
            src.write_text(code)
            proc = subprocess.run(
                [self.lean, "--json", "-o", str(out), str(src)],
                cwd=self.root,
                env=self.env,
                capture_output=True,
                text=True,
            )
            messages = []
            for line in proc.stdout.splitlines():
                try:
                    messages.append(json.loads(line))
                except json.JSONDecodeError:
                    pass
            errors = [m for m in messages if m.get("severity") == "error"]
            admissions = [m for m in messages if m.get("severity") == "warning" and "sorry" in m.get("data", "")]
            has_error = proc.returncode != 0 or len(errors) > 0 or len(admissions) > 0

            if expect_success:
                self.assertFalse(has_error, f"Expected success but got errors: {errors}, {proc.stderr}")
            else:
                self.assertTrue(has_error, f"Mutant unexpectedly survived! Code: {code}")
            return proc.returncode, errors, admissions

    # --------------------------------------------------------------------------
    # Group 1: n/experiments/math/Diagnostics/FeedbackLedger.lean mutations
    # --------------------------------------------------------------------------

    def test_feedback_ledger_missing_factor_of_two_rejected(self):
        """Telescoping rule without factor of 2: walk n ^ 2 = spinSquares n + feedback n."""
        mutant = """
import FTN
import BoundariesTranspiled
namespace N
open Finset
noncomputable def feedback (n : ℕ) : ℤ := ∑ k ∈ Icc 1 n, walk (k - 1) * spin k
noncomputable def spinSquares (n : ℕ) : ℤ := ∑ k ∈ Icc 1 n, spin k ^ 2
theorem walk_succ (n : ℕ) : walk (n + 1) = walk n + spin (n + 1) := by
  unfold walk
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

theorem false_force_square_ledger (n : ℕ) : walk n ^ 2 = spinSquares n + feedback n := by
  induction n with
  | zero => simp [walk, spinSquares, feedback]
  | succ n ih =>
    rw [walk_succ]
    nlinarith
end N
"""
        self.run_lean_snippet(mutant, expect_success=False)

    def test_feedback_ledger_false_local_square_bound_rejected(self):
        """Claiming walk 5 ^ 2 <= walk 4 ^ 2 + spin 5 ^ 2 must be rejected by norm_num."""
        mutant = """
import FTN
import FeedbackLedger
namespace N
open Finset
theorem false_local_square_bound : walk 5 ^ 2 ≤ walk 4 ^ 2 + spin 5 ^ 2 := by
  have h := walk_succ 4
  norm_num [walk_four, spin_five] at h
  rw [h, walk_four, spin_five]
  norm_num
end N
"""
        self.run_lean_snippet(mutant, expect_success=False)

    def test_feedback_ledger_false_positive_feedback_rejected(self):
        """Claiming walk 4 * spin 5 = -1 must fail (true value is +1)."""
        mutant = """
import FTN
import FeedbackLedger
namespace N
open Finset
theorem false_feedback_sign : walk 4 * spin 5 = -1 := by
  rw [walk_four, spin_five]
  norm_num
end N
"""
        self.run_lean_snippet(mutant, expect_success=False)

    # --------------------------------------------------------------------------
    # Group 2: n/experiments/math/GRH/RHBridge.lean mutations
    # --------------------------------------------------------------------------

    def test_rh_bridge_fake_proof_by_trivial_rejected(self):
        """Attempting to prove lower_leg by trivial must fail."""
        mutant = """
import FTN
import GRHTranspiled
import RHBridge
open LowerLeg
theorem fake_lower_leg :
    (∀ (q : ℕ) (χ : DirichletCharacter ℂ q), ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ x : ℕ,
        ‖∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q)‖
          ≤ C * (x : ℝ) ^ ((1:ℝ)/2 + ε')) →
    RiemannHypothesis := by
  intro hP
  trivial
"""
        self.run_lean_snippet(mutant, expect_success=False)

    def test_rh_bridge_perturbed_exponent_rejected(self):
        """Changing exponent to 1/4 + eps without sufficient bound fails."""
        mutant = """
import FTN
import GRHTranspiled
import RHBridge
open LowerLeg
theorem perturbed_mertens_exponent
    (hP : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ x : ℕ,
        ‖∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q)‖
          ≤ C * (x : ℝ) ^ ((1:ℝ)/2 + ε'))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ ((1:ℝ)/4 + ε) := by
  obtain ⟨C, hC⟩ := hP 1 1 ε hε
  refine ⟨C, fun n => ?_⟩
  have := hC ε le_rfl n
  simpa [dirichletChar_one_apply] using this
"""
        self.run_lean_snippet(mutant, expect_success=False)

    def test_rh_bridge_remove_pole_exclusion_rejected(self):
        """Removing s != 1 in zeta_ne_zero_of_mertens fails."""
        mutant = """
import FTN
import GRHTranspiled
import RHBridge
open Complex ArithmeticFunction Filter Topology Asymptotics MeasureTheory Set LowerLeg
theorem zeta_ne_zero_including_pole {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hM : ∃ C : ℝ, ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ σ)
    {s : ℂ} (hs : σ < s.re) : riemannZeta s ≠ 0 := by
  exact zeta_ne_zero_of_mertens hσ0 hσ1 hM hs (by trivial)
"""
        self.run_lean_snippet(mutant, expect_success=False)

    # --------------------------------------------------------------------------
    # Group 3: n/experiments/math/Millennium/*.lean mutations
    # --------------------------------------------------------------------------

    def test_bsd_fake_proof_rejected(self):
        """Proving Birch-Swinnerton-Dyer with trivial or decide must fail."""
        mutant = """
import BSDDefinitions
import GeometryBSDNonzero
import MillenniumTranspiled
theorem fake_bsd : BSD.RankConjecture := by
  trivial
"""
        self.run_lean_snippet(mutant, expect_success=False)

    def test_navier_stokes_fake_proof_rejected(self):
        """Proving Navier-Stokes R3 with trivial or rfl must fail."""
        mutant = """
import NavierStokesDefinitions
import MillenniumTranspiled
theorem fake_navier_stokes :
    ∀ (ν : ℝ), 0 < ν → ∀ (u₀ : (EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)),
      NavierStokes.InitialVelocityConditionDecay u₀ →
      ∃ v p, NavierStokes.NavierStokesExistenceAndSmoothnessRn ν u₀ 0 v p := by
  intro ν hν u₀ hu₀
  trivial
"""
        self.run_lean_snippet(mutant, expect_success=False)

    def test_poincare4_fake_proof_rejected(self):
        """Proving Smooth Poincaré 4 with trivial must fail."""
        mutant = """
import PoincareDefinitions
import MillenniumTranspiled
theorem fake_poincare4 : PoincareConjecture.SmoothConjectureFor 4 := by
  intro M _ _ _ _ h
  trivial
"""
        self.run_lean_snippet(mutant, expect_success=False)

    def test_hodge_fake_proof_rejected(self):
        """Proving Hodge conjecture with trivial must fail."""
        mutant = """
import GeometryHodgeCases
import HodgeDefinitions
import MillenniumTranspiled
theorem fake_hodge : HodgeConjecture := by
  intro X _ _ _ p a ha
  trivial
"""
        self.run_lean_snippet(mutant, expect_success=False)

    # --------------------------------------------------------------------------
    # Group 4: n/experiments/math/PvsNP/*.lean mutations
    # --------------------------------------------------------------------------

    def test_pvsnp_fake_proof_rejected(self):
        """Proving P ≠ NP with trivial or decide must fail."""
        mutant = """
import FTN
import Definitions
import SAT
import ComplexityTMCorrectness
import PvsNPTranspiled
theorem fake_p_ne_np : Complexity.P ≠ Complexity.NP := by
  intro equal_classes
  trivial
"""
        self.run_lean_snippet(mutant, expect_success=False)

    def test_cook_levin_fake_proof_rejected(self):
        """Proving Cook-Levin reduction polynomial construction with trivial must fail."""
        mutant = """
import FTN
import Definitions
import SAT
import ComplexityTMCorrectness
import ComplexityReductionFormulaPolynomial
import PvsNPTranspiled
theorem fake_cook_levin : Complexity.NPComplete Complexity.SAT := by
  constructor
  · exact Complexity.SatTM.sat_in_np
  · intro language hNP
    trivial
"""
        self.run_lean_snippet(mutant, expect_success=False)

    def test_nears_search_conjecture_cannot_be_proved_vacuously(self):
        """Proving Near's Search Conjecture with trivial or decide must fail."""
        mutant = """
import Mathlib
import Definitions
import Search
open NearSearch
theorem fake_search_conjecture : NearsSearchConjecture := by
  trivial
"""
        self.run_lean_snippet(mutant, expect_success=False)


if __name__ == "__main__":
    unittest.main()
