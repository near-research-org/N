import ReadoutDerivation

/-!
The mixture law for averaged channel ENERGY is derivable from the existing
Parseval algebra. This does not assume that measured outcome frequencies are
those energy shares. The finite ensemble and its weights are explicit inputs.

It also distinguishes incoherent preparation mixing (average channel energies)
from coherent amplitude addition (take energy of the averaged amplitude).
-/
namespace Physics.ReadoutDerivationEnsemble
open Finset Physics.ReadoutDerivation
variable {I : Type*} [Fintype I]

noncomputable def meanPhase (w : I → ℝ) (z : I → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * z i

noncomputable def averagedPlus (w : I → ℝ) (z : I → ℂ) : ℝ :=
  ∑ i, w i * plusEnergy (z i)

noncomputable def averagedMinus (w : I → ℝ) (z : I → ℂ) : ℝ :=
  ∑ i, w i * minusEnergy (z i)

noncomputable def energyFraction (w : I → ℝ) (z : I → ℂ) : ℝ :=
  averagedPlus w z / (averagedPlus w z + averagedMinus w z)

theorem meanPhase_re (w : I → ℝ) (z : I → ℂ) :
    (meanPhase w z).re = ∑ i, w i * (z i).re := by
  simp [meanPhase]

theorem averaged_total (w : I → ℝ) (z : I → ℂ) (hw : ∑ i, w i = 1)
    (hz : ∀ i, ‖z i‖ = 1) : averagedPlus w z + averagedMinus w z = 4 := by
  unfold averagedPlus averagedMinus
  rw [← sum_add_distrib]
  calc
    ∑ i, (w i * plusEnergy (z i) + w i * minusEnergy (z i)) = ∑ i, 4*w i := by
      apply sum_congr rfl
      intro i hi
      rw [← mul_add, energy_total, hz]
      ring
    _ = 4 := by rw [← mul_sum, hw]; ring

theorem averaged_plus (w : I → ℝ) (z : I → ℂ) (hw : ∑ i, w i = 1)
    (hz : ∀ i, ‖z i‖ = 1) :
    averagedPlus w z = 2 + 2*(meanPhase w z).re := by
  unfold averagedPlus
  rw [meanPhase_re]
  calc
    ∑ i, w i * plusEnergy (z i) = ∑ i, (2*w i + 2*(w i*(z i).re)) := by
      apply sum_congr rfl
      intro i hi
      rw [plus_energy, hz]
      ring
    _ = 2 + 2*∑ i, w i*(z i).re := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw]
      ring

/-- Affinity of the normalized averaged energy follows from the pure-clock
energy algebra; it is not a newly assumed measurement axiom. -/
theorem averaged_energy_fraction (w : I → ℝ) (z : I → ℂ) (hw : ∑ i, w i = 1)
    (hz : ∀ i, ‖z i‖ = 1) :
    energyFraction w z = (1+(meanPhase w z).re)/2 := by
  unfold energyFraction
  rw [averaged_total w z hw hz, averaged_plus w z hw hz]
  ring

theorem meanPhase_in_disk (w : I → ℝ) (z : I → ℂ) (hw : ∑ i, w i = 1)
    (hpos : ∀ i, 0 ≤ w i) (hz : ∀ i, ‖z i‖ = 1) : ‖meanPhase w z‖ ≤ 1 := by
  unfold meanPhase
  calc
    ‖∑ i, (w i : ℂ)*z i‖ ≤ ∑ i, ‖(w i : ℂ)*z i‖ := norm_sum_le _ _
    _ = ∑ i, w i := by
      apply sum_congr rfl
      intro i hi
      simp [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos i)]
    _ = 1 := hw

/-- Actual FTN clocks provide the required pure unit amplitudes. The weights
are supplied ensemble data, not a probability distribution inferred from FTN. -/
theorem clock_ensemble_energy (w : I → ℝ) (t : I → ℝ) (hw : ∑ i, w i = 1) :
    energyFraction w (fun i => N.ball 1 (t i)) =
      ∑ i, w i * Real.cos (Real.pi*t i)^2 := by
  unfold energyFraction
  rw [averaged_total w _ hw (fun i => N.norm_ball _ _)]
  unfold averagedPlus
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  have he := Physics.ReadoutDerivation.clock_energy_fraction (t i)
  unfold Physics.ReadoutDerivation.energyFraction at he
  rw [energy_total, N.norm_ball] at he
  norm_num at he
  rw [← he]
  ring

/-- Same endpoint phases and weights, two different operations. Energy of a
coherent amplitude average differs from average channel energy. -/
theorem coherent_vs_incoherent :
    Physics.ReadoutDerivation.energyFraction (amplitudeMix (3/4) 1 (-1)) = 9/10 ∧
    (3/4 : ℝ)*Physics.ReadoutDerivation.energyFraction 1 +
      (1/4 : ℝ)*Physics.ReadoutDerivation.energyFraction (-1) = 3/4 := by
  norm_num [Physics.ReadoutDerivation.energyFraction, amplitudeMix,
    plusEnergy, minusEnergy, Complex.sq_norm, Complex.normSq_apply]

end Physics.ReadoutDerivationEnsemble
#print axioms Physics.ReadoutDerivationEnsemble.averaged_total
#print axioms Physics.ReadoutDerivationEnsemble.averaged_plus
#print axioms Physics.ReadoutDerivationEnsemble.averaged_energy_fraction
#print axioms Physics.ReadoutDerivationEnsemble.meanPhase_in_disk
#print axioms Physics.ReadoutDerivationEnsemble.clock_ensemble_energy
#print axioms Physics.ReadoutDerivationEnsemble.coherent_vs_incoherent
