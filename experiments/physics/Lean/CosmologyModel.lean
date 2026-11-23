import FTN
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Exact global-model calculations from `physics/ToE/src/suite/cosmology.py` and
`lock_cosmology.py`. Coasting expansion, density scaling, the light propagation
formula and the physical clock interpretation are visible model choices, not
new axioms of FTN. Numerical fits are executed separately in CosmologyData.
-/
namespace Physics.Cosmology
open scoped BigOperators
open Finset

noncomputable def coastingScale (t₀ t : ℝ) : ℝ := t / t₀
noncomputable def coastingRedshift (t₀ tₑ : ℝ) : ℝ := t₀ / tₑ - 1
noncomputable def luminosityUnit (z : ℝ) : ℝ := (1+z)*Real.log (1+z)

/-- The coasting scale has H(t)=1/t. Choosing that scale is a model premise. -/
theorem coasting_hubble (t₀ t : ℝ) (h₀ : t₀ ≠ 0) (ht : t ≠ 0) :
    deriv (coastingScale t₀) t / coastingScale t₀ t = 1/t := by
  have hd : deriv (coastingScale t₀) t = 1/t₀ := by
    change deriv (fun x : ℝ => x/t₀) t = 1/t₀
    simp
  rw [hd]
  unfold coastingScale
  field_simp

/-- The actual redshift integral in the coasting distance formula. -/
theorem coasting_distance_integral (z : ℝ) (hz : -1 < z) :
    (1+z)*(∫ x : ℝ in 0..z, 1/(1+x)) = luminosityUnit z := by
  have hshift : (∫ x : ℝ in 0..z, 1/(1+x)) = ∫ x : ℝ in 1..(1+z), 1/x := by
    simpa [add_comm] using
      (intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x) (a := 0) (b := z) 1)
  rw [hshift, integral_one_div_of_pos (by norm_num) (by linarith)]
  simp [luminosityUnit]

theorem earlier_emission_redshift (t₀ tₑ : ℝ) (he : 0 < tₑ) (h : tₑ < t₀) :
    0 < coastingRedshift t₀ tₑ := by
  unfold coastingRedshift
  have hdiv : 1 < t₀/tₑ := (lt_div_iff₀ he).2 (by simpa using h)
  linarith

noncomputable def distanceModulus (d : ℝ) : ℝ := 5*(Real.log d/Real.log 10)+25

/-- H0 enters as precisely the additive offset fitted by the existing script. -/
theorem hubble_offset (d H : ℝ) (hd : 0 < d) (hH : 0 < H) :
    distanceModulus (d/H) = distanceModulus d - 5*Real.log H/Real.log 10 := by
  unfold distanceModulus
  rw [Real.log_div hd.ne' hH.ne']
  ring

noncomputable def weightedMean {ι : Type*} (S : Finset ι) (w y : ι → ℝ) : ℝ :=
  (∑ i ∈ S, w i*y i)/(∑ i ∈ S, w i)

noncomputable def loss {ι : Type*} (S : Finset ι) (w y : ι → ℝ) (b : ℝ) : ℝ :=
  ∑ i ∈ S, w i*(y i-b)^2

theorem weightedMean_centers {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (hw : (∑ i ∈ S, w i) ≠ 0) :
    ∑ i ∈ S, w i*(y i-weightedMean S w y) = 0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul]
  unfold weightedMean
  field_simp
  ring

/-- Exact square completion, not a numerical optimization claim. -/
theorem loss_square_completion {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (hw : (∑ i ∈ S, w i) ≠ 0) (b : ℝ) :
    loss S w y b = loss S w y (weightedMean S w y) +
      (∑ i ∈ S, w i)*(b-weightedMean S w y)^2 := by
  let m := weightedMean S w y
  have hcenter : ∑ i ∈ S, w i*(y i-m) = 0 := weightedMean_centers S w y hw
  calc
    loss S w y b = ∑ i ∈ S,
        (w i*(y i-m)^2+w i*(b-m)^2-2*(b-m)*(w i*(y i-m))) := by
      apply sum_congr rfl
      intro i hi
      ring
    _ = loss S w y m + (∑ i ∈ S, w i)*(b-m)^2 := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hcenter]
      simp [loss]

/-- The fitted offset is the unique minimizer for positive total weight.
This validates the fit; it does not infer H0 from the isomorphism. -/
theorem weightedMean_minimizes {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (hw : 0 < ∑ i ∈ S, w i) (b : ℝ) :
    loss S w y (weightedMean S w y) ≤ loss S w y b := by
  rw [loss_square_completion S w y hw.ne' b]
  nlinarith [sq_nonneg (b-weightedMean S w y)]

theorem weightedMean_unique {ι : Type*} (S : Finset ι) (w y : ι → ℝ)
    (hw : 0 < ∑ i ∈ S, w i) (b : ℝ) :
    loss S w y b = loss S w y (weightedMean S w y) ↔ b = weightedMean S w y := by
  rw [loss_square_completion S w y hw.ne' b]
  constructor
  · intro h
    have : (b-weightedMean S w y)^2 = 0 := by nlinarith [sq_nonneg (b-weightedMean S w y)]
    nlinarith [sq_nonneg (b-weightedMean S w y)]
  · intro h
    rw [h]
    simp

noncomputable def matterDensity (ρ a : ℝ) : ℝ := ρ/a^3
noncomputable def radiationDensity (ρ a : ℝ) : ℝ := ρ/a^4

/-- Equality epoch follows from the supplied present densities and dilution laws. -/
theorem density_equality_iff (ρm ρr a : ℝ) (ha : a ≠ 0) (hm : ρm ≠ 0) :
    matterDensity ρm a = radiationDensity ρr a ↔ a = ρr/ρm := by
  unfold matterDensity radiationDensity
  constructor
  · intro h
    apply (eq_div_iff hm).2
    field_simp at h
    simpa [mul_comm] using h
  · intro h
    have h' := (eq_div_iff hm).1 h
    field_simp <;> nlinarith

/-- The scalar literal clock phase is fixed-frequency; births do not stretch it. -/
noncomputable def clockPhase (p : ℕ) (t : ℝ) : ℝ := N.τ*t/p

theorem literal_clock_frequency (p : ℕ) (t : ℝ) :
    deriv (clockPhase p) t = N.τ/p := by
  have h : clockPhase p = fun t : ℝ => (N.τ/p)*t := by
    funext t
    unfold clockPhase
    ring
  rw [h]
  simp

/-- A fixed already-born clock does not obey the raw-frequency stretching law
used by the coasting interpretation. An alternative observational time/phase
reading is not excluded by this theorem. -/
theorem literal_clock_not_age_stretched :
    ¬ ∀ t : ℝ, 2 ≤ t → deriv (clockPhase 2) t =
      deriv (clockPhase 2) 2 * (2/t) := by
  intro h
  have h4 := h 4 (by norm_num)
  rw [literal_clock_frequency, literal_clock_frequency] at h4
  norm_num [N.τ] at h4 <;> nlinarith [Real.pi_pos]

end Physics.Cosmology
#print axioms Physics.Cosmology.coasting_distance_integral
#print axioms Physics.Cosmology.hubble_offset
#print axioms Physics.Cosmology.weightedMean_minimizes
#print axioms Physics.Cosmology.weightedMean_unique
#print axioms Physics.Cosmology.density_equality_iff
#print axioms Physics.Cosmology.literal_clock_not_age_stretched
