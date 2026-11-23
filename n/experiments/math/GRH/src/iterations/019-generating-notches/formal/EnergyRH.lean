import RingEnergy
import RH.MertensBridge

/-!
# Ring energy bound ⇒ Mathlib's `RiemannHypothesis`

Connector between Codex's `FTM.RingEnergy` (canonical n1 `FTM/RingEnergy.lean`, imported from the
canonical `FTM/.build`) and the Mertens bridge `RH.Bridge.riemannHypothesis_of_mertensNative`.

* `M_eq` : Codex's real `M` (sum over `Ioc 0 N`) is the cast of the integer `RH.F001Bwd.M`
  (sum over `Icc 1 N`).
* `riemannHypothesis_of_energy` : if for every `ε > 0` there is `C ≥ 0` with
  `energy N ≤ C · N^(1+ε)` for all `N > 0`, then `RiemannHypothesis`.
-/

open Finset

namespace EnergyRH

theorem M_eq (N : ℕ) : FTM.MertensTransform.M N = ((RH.F001Bwd.M N : ℤ) : ℝ) := by
  have hI : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [FTM.MertensTransform.M, FTM.MertensTransform.partialSum, RH.F001Bwd.M, hI]
  push_cast
  rfl

/-- **Energy bound ⇒ RH.** -/
theorem riemannHypothesis_of_energy
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      FTM.RingEnergy.energy N ≤ C * (N : ℝ) ^ (1 + ε)) :
    RiemannHypothesis := by
  apply RH.Bridge.riemannHypothesis_of_mertensNative
  rw [RH.F001Bwd.mertensNative_iff_real]
  intro ε hε
  obtain ⟨C, hC, hb⟩ := h ε hε
  have hPB : FTM.MertensTransform.PowerBound FTM.RingEnergy.energy (2 * (1 / 2 + ε / 2)) := by
    refine ⟨C, hC, fun N hN => ?_⟩
    rw [abs_of_nonneg (FTM.RingEnergy.energy_nonneg N)]
    have hexp : 2 * (1 / 2 + ε / 2) = 1 + ε := by ring
    rw [hexp]
    exact hb N hN
  obtain ⟨C', hC'0, hM⟩ :=
    (FTM.RingEnergy.powerBound_iff (α := 1 / 2 + ε / 2) (by linarith)).mpr hPB
  refine ⟨C', fun x hx => ?_⟩
  have hx0 : 0 < x := hx
  have h1 := hM x hx0
  rw [M_eq] at h1
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx
  calc |((RH.F001Bwd.M x : ℤ) : ℝ)| ≤ C' * (x : ℝ) ^ (1 / 2 + ε / 2) := h1
    _ ≤ C' * (x : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        apply mul_le_mul_of_nonneg_left _ hC'0
        exact Real.rpow_le_rpow_of_exponent_le hxr (by linarith)

#print axioms riemannHypothesis_of_energy
#print axioms M_eq

end EnergyRH
