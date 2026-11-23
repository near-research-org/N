import NavierStokesDefinitions
import GeometryNonlinearEnergyCube

/-!
A precise obstruction to obtaining spatial regularity from an energy bound
alone. These are smooth, divergence-free, periodic initial data with genuine
nonzero nonlinear transport. They have a uniform pointwise bound, and hence a
uniform energy bound on every unit-mass domain, but their first spatial
derivatives are unbounded across the family. They are not claimed to be a
single Navier–Stokes trajectory or a blow-up example.
-/

open ContDiff Set MeasureTheory

namespace Benchmarks.NSRegularity

abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def basis (i : Fin 3) : Space := EuclideanSpace.single i 1
noncomputable def coordinate (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

noncomputable def mode (i j : Fin 3) (k : ℝ) (x : Space) : Space :=
  Real.sin (k * x j) • basis i

theorem mode_smooth (i j : Fin 3) (k : ℝ) : ContDiff ℝ ∞ (mode i j k) := by
  exact ((contDiff_const.mul (coordinate j).contDiff).sin).smul contDiff_const

theorem mode_fderiv (i j : Fin 3) (k : ℝ) (x : Space) :
    fderiv ℝ (mode i j k) x =
      (Real.cos (k * x j) • (k • coordinate j)).smulRight (basis i) := by
  exact ((((coordinate j).hasFDerivAt).const_mul k).sin.smul_const (basis i)).fderiv

theorem mode_divergence (i j : Fin 3) (hij : i ≠ j) (k : ℝ) (x : Space) :
    NavierStokes.divergence (mode i j k) x = 0 := by
  rw [NavierStokes.divergence, mode_fderiv]
  change LinearMap.trace ℝ Space
    (((Real.cos (k*x j) • (k • coordinate j)).toLinearMap).smulRight (basis i)) = 0
  rw [LinearMap.trace_smulRight]
  simp [coordinate, basis, hij, Ne.symm hij]

noncomputable def field (k : ℝ) (x : Space) : Space :=
  mode 0 1 k x + mode 1 0 k x

theorem field_smooth (k : ℝ) : ContDiff ℝ ∞ (field k) :=
  (mode_smooth 0 1 k).add (mode_smooth 1 0 k)

theorem field_fderiv (k : ℝ) (x : Space) :
    fderiv ℝ (field k) x =
      (Real.cos (k*x 1) • (k • coordinate 1)).smulRight (basis 0) +
      (Real.cos (k*x 0) • (k • coordinate 0)).smulRight (basis 1) := by
  change fderiv ℝ (fun y => mode 0 1 k y + mode 1 0 k y) x = _
  rw [fderiv_fun_add
    ((mode_smooth 0 1 k).differentiable (by norm_num) x)
    ((mode_smooth 1 0 k).differentiable (by norm_num) x), mode_fderiv, mode_fderiv]

theorem field_divergence (k : ℝ) (x : Space) :
    NavierStokes.divergence (field k) x = 0 := by
  change NavierStokes.divergence (fun y => mode 0 1 k y + mode 1 0 k y) x = 0
  rw [NavierStokes.divergence_add
    ((mode_smooth 0 1 k).differentiable (by norm_num) x)
    ((mode_smooth 1 0 k).differentiable (by norm_num) x),
    mode_divergence 0 1 (by decide), mode_divergence 1 0 (by decide), add_zero]

theorem mode_norm_le_one (i j : Fin 3) (k : ℝ) (x : Space) :
    ‖mode i j k x‖ ≤ 1 := by
  simpa [mode, basis, norm_smul, EuclideanSpace.norm_single, Real.norm_eq_abs]
    using Real.abs_sin_le_one (k * x j)

theorem field_norm_le_two (k : ℝ) (x : Space) : ‖field k x‖ ≤ 2 := by
  exact (norm_add_le _ _).trans (by
    linarith [mode_norm_le_one 0 1 k x, mode_norm_le_one 1 0 k x])

theorem derivative_component (k : ℝ) :
    (fderiv ℝ (field k) 0 (basis 1)) 0 = k := by
  rw [field_fderiv]
  simp [coordinate, basis]

noncomputable def frequency (n : ℕ) : ℝ := n * (2 * Real.pi)

theorem mode_periodic (i j : Fin 3) (n : ℕ) :
    NavierStokes.IsOnePeriodic (mode i j (frequency n)) := by
  intro x a
  by_cases ha : a = j
  · subst a
    simp [mode, frequency, mul_add, Real.sin_add_nat_mul_two_pi]
  · simp [mode, ha, Ne.symm ha]

theorem field_periodic (n : ℕ) :
    NavierStokes.IsOnePeriodic (field (frequency n)) := by
  intro x a
  simp only [field, mode_periodic 0 1 n x a, mode_periodic 1 0 n x a]

theorem field_admissible (n : ℕ) :
    NavierStokes.InitialVelocityConditionPeriodic (field (frequency n)) where
  div_free := field_divergence _
  smooth := field_smooth _
  isOnePeriodic := field_periodic n

noncomputable def probe (k : ℝ) : Space :=
  EuclideanSpace.single 1 (Real.pi / (2*k))

theorem probe_mem_cube {n : ℕ} (hn : 0 < n) :
    probe (frequency n) ∈ NSEnergyCube.cube := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : 0 < frequency n := by unfold frequency; positivity
  have h0 : 0 ≤ Real.pi / (2 * frequency n) := by positivity
  have h1 : Real.pi / (2 * frequency n) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * frequency n)]
    unfold frequency
    nlinarith [Real.pi_pos]
  constructor
  · intro i
    by_cases hi : i = 1
    · simpa [NSEnergyCube.coords, probe, hi] using h0
    · simp [NSEnergyCube.coords, probe, hi]
  · intro i
    by_cases hi : i = 1
    · simpa [NSEnergyCube.coords, probe, hi] using h1
    · simp [NSEnergyCube.coords, probe, hi]

/-- The interaction term itself grows at the same frequency as the gradient,
at a concrete point where one velocity component is one. -/
theorem transport_component {k : ℝ} (hk : k ≠ 0) :
    (fderiv ℝ (field k) (probe k) (field k (probe k))) 1 = k := by
  have hp : k * (Real.pi / (2*k)) = Real.pi / 2 := by field_simp
  rw [field_fderiv]
  simp [probe, field, mode, coordinate, basis, hp]

/-- The nonlinear transport is nonzero at a concrete point whenever k≠0. -/
theorem field_transport_nonzero {k : ℝ} (hk : k ≠ 0) :
    ∃ x : Space, fderiv ℝ (field k) x (field k x) ≠ 0 := by
  refine ⟨probe k, ?_⟩
  intro h
  have he := congrArg (fun v : Space => v 1) h
  rw [transport_component hk] at he
  exact hk he

/-- In particular, these admissible fields have no uniform first-derivative
bound, despite the common pointwise bound 2. -/
theorem no_uniform_derivative_bound :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
      |(fderiv ℝ (field (frequency n)) 0 (basis 1)) 0| ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (2 * Real.pi))
  have hpos : 0 < 2 * Real.pi := by positivity
  have hn' : C < frequency n := by
    rw [div_lt_iff₀ hpos] at hn
    exact hn
  have h := hC n
  rw [derivative_component, abs_of_nonneg (by unfold frequency; positivity)] at h
  linarith

theorem energy_integrable (μ : Measure Space) [IsProbabilityMeasure μ] (n : ℕ) :
    Integrable (fun x => ‖field (frequency n) x‖ ^ 2) μ := by
  apply (integrable_const (4 : ℝ)).mono'
    (((field_smooth _).continuous.norm.pow 2).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖field (frequency n) x‖ ^ 2 ≤ 4
  nlinarith [field_norm_le_two (frequency n) x, norm_nonneg (field (frequency n) x)]

/-- This includes normalized volume on a unit periodic cell. No energy bound
is assumed: it follows from the exact explicit field. -/
theorem energy_le_four (μ : Measure Space) [IsProbabilityMeasure μ] (n : ℕ) :
    (∫ x, ‖field (frequency n) x‖ ^ 2 ∂μ) ≤ 4 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := (4 : ℝ))
    (f := fun x => ‖field (frequency n) x‖ ^ 2) (by
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [field_norm_le_two (frequency n) x, norm_nonneg (field (frequency n) x)])
  have h' : |∫ x, ‖field (frequency n) x‖ ^ 2 ∂μ| ≤ 4 := by simpa using h
  exact (le_abs_self _).trans h'

/-- An energy bound by itself cannot supply a uniform bound on first spatial
derivatives, even within the exact smooth periodic divergence-free admissible
class and with nonzero convection. This is a family of different initial
data, not a claim of singularity formation in one solution. -/
theorem energy_does_not_control_first_derivative
    (μ : Measure Space) [IsProbabilityMeasure μ] (C : ℝ) :
    ∃ u : Space → Space,
      NavierStokes.InitialVelocityConditionPeriodic u ∧
      Integrable (fun x => ‖u x‖ ^ 2) μ ∧
      (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ 4 ∧
      C < |(fderiv ℝ u 0 (basis 1)) 0| ∧
      ∃ x, fderiv ℝ u x (u x) ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C / (2 * Real.pi)))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hk : 0 < frequency n := mul_pos hn0 hpi
  have hbig : C < frequency n :=
    (div_lt_iff₀ hpi).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  refine ⟨field (frequency n), field_admissible n, energy_integrable μ n,
    energy_le_four μ n, ?_, field_transport_nonzero hk.ne'⟩
  rw [derivative_component, abs_of_pos hk]
  exact hbig

/-- The same bounded-energy admissible class has unbounded pointwise nonlinear
transport. Integrated cancellation is therefore a different assertion from
pointwise control of the nonlinear term. -/
theorem energy_does_not_control_transport
    (μ : Measure Space) [IsProbabilityMeasure μ] (C : ℝ) :
    ∃ u : Space → Space,
      NavierStokes.InitialVelocityConditionPeriodic u ∧
      Integrable (fun x => ‖u x‖ ^ 2) μ ∧
      (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ 4 ∧
      ∃ x ∈ NSEnergyCube.cube, C < |(fderiv ℝ u x (u x)) 1| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C / (2 * Real.pi)))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hk : 0 < frequency n := mul_pos hn0 hpi
  have hbig : C < frequency n :=
    (div_lt_iff₀ hpi).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  refine ⟨field (frequency n), field_admissible n, energy_integrable μ n,
    energy_le_four μ n, probe (frequency n), probe_mem_cube (by exact_mod_cast hn0), ?_⟩
  rw [transport_component hk.ne', abs_of_pos hk]
  exact hbig

/-- The derivative obstruction on the actual Lebesgue unit periodic cell,
using its proved volume-one property. There is no assumed energy estimate or
abstract probability measure in this final statement. -/
theorem periodic_cell_energy_does_not_control_derivative (C : ℝ) :
    ∃ u : Space → Space,
      NavierStokes.InitialVelocityConditionPeriodic u ∧
      IntegrableOn (fun x => ‖u x‖ ^ 2) NSEnergyCube.cube ∧
      (∫ x in NSEnergyCube.cube, ‖u x‖ ^ 2) ≤ 4 ∧
      C < |(fderiv ℝ u 0 (basis 1)) 0| ∧
      ∃ x, fderiv ℝ u x (u x) ≠ 0 :=
  energy_does_not_control_first_derivative (volume.restrict NSEnergyCube.cube) C

/-- Likewise for the nonlinear transport on the actual unit cell. -/
theorem periodic_cell_energy_does_not_control_transport (C : ℝ) :
    ∃ u : Space → Space,
      NavierStokes.InitialVelocityConditionPeriodic u ∧
      IntegrableOn (fun x => ‖u x‖ ^ 2) NSEnergyCube.cube ∧
      (∫ x in NSEnergyCube.cube, ‖u x‖ ^ 2) ≤ 4 ∧
      ∃ x ∈ NSEnergyCube.cube, C < |(fderiv ℝ u x (u x)) 1| :=
  energy_does_not_control_transport (volume.restrict NSEnergyCube.cube) C

end Benchmarks.NSRegularity

#print axioms Benchmarks.NSRegularity.field_admissible
#print axioms Benchmarks.NSRegularity.field_transport_nonzero
#print axioms Benchmarks.NSRegularity.no_uniform_derivative_bound
#print axioms Benchmarks.NSRegularity.energy_integrable
#print axioms Benchmarks.NSRegularity.energy_le_four
#print axioms Benchmarks.NSRegularity.energy_does_not_control_first_derivative
#print axioms Benchmarks.NSRegularity.energy_does_not_control_transport
#print axioms Benchmarks.NSRegularity.periodic_cell_energy_does_not_control_derivative
#print axioms Benchmarks.NSRegularity.periodic_cell_energy_does_not_control_transport
