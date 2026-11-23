import CosmologyClockReading

/-!
Exact identities behind the full-universe `lock_cosmology.py` calculation.
The shell acceleration, matter/radiation dilution, constant vacuum term, cosmic
scale and isotropic angular distribution are explicit model assumptions. These
identities do not add them to FTN. In particular, conservation fixes an energy
constant but does not itself select the zero constant used by the flat solver.
-/
namespace Physics.CosmologyBackground

/-- With an isotropic direction, its polar cosine has uniform law on [-1,1].
The distributional identification is a model premise; this evaluates its moment. -/
theorem isotropic_pull_mean :
    (∫ u : ℝ in (-1)..1, (4-6*u^2))/2 = 2 := by
  rw [intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun u : ℝ => 6*u^2)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul]
  norm_num

/-- K denotes 8*pi*G/3; L denotes Lambda*c^2/3. -/
noncomputable def acceleration (K ρm ρr L a : ℝ) : ℝ :=
  -(K/2)*(ρm/a^2+2*ρr/a^3)+L*a

/-- This is twice the usual mechanical energy, matching the source convention. -/
noncomputable def shellEnergy (K ρm ρr L a v : ℝ) : ℝ :=
  v^2-K*(ρm/a+ρr/a^2)-L*a^2

/-- The general first integral contains an arbitrary energy/curvature term. -/
theorem energy_hubble_identity (K ρm ρr L a v : ℝ) (ha : a ≠ 0) :
    shellEnergy K ρm ρr L a v =
      a^2*((v/a)^2-(K*(ρm/a^3+ρr/a^4)+L)) := by
  unfold shellEnergy
  field_simp
  ring

/-- The numerical solver's Friedmann formula is exactly the zero-energy choice. -/
theorem flat_expansion_iff_zero_energy (K ρm ρr L a v : ℝ) (ha : a ≠ 0) :
    (v/a)^2 = K*(ρm/a^3+ρr/a^4)+L ↔ shellEnergy K ρm ρr L a v = 0 := by
  rw [energy_hubble_identity K ρm ρr L a v ha]
  rw [mul_eq_zero]
  simp [pow_ne_zero 2 ha, sub_eq_zero]

/-- The acceleration law implies E'=-L' a^2. A constant L conserves E,
while a changing vacuum term generally does not. -/
theorem shell_energy_derivative (K ρm ρr : ℝ) (a v L : ℝ → ℝ) (t L' : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (acceleration K ρm ρr (L t) (a t)) t)
    (hL : HasDerivAt L L' t) (hpos : a t ≠ 0) :
    HasDerivAt (fun s => shellEnergy K ρm ρr (L s) (a s) (v s))
      (-L'*(a t)^2) t := by
  have hm := (hasDerivAt_const t ρm).div ha hpos
  have hr := (hasDerivAt_const t ρr).div (ha.pow 2) (pow_ne_zero 2 hpos)
  have h := ((hv.pow 2).sub ((hm.add hr).const_mul K)).sub (hL.mul (ha.pow 2))
  convert h using 1
  · rfl
  · unfold acceleration
    simp only [Pi.pow_apply]
    field_simp
    ring

/-- The current matter/radiation acceleration conserves whichever constant is
set by the initial data. Flatness requires choosing that constant to be zero. -/
theorem constant_vacuum_conserves_energy (K ρm ρr L : ℝ) (a v : ℝ → ℝ) (t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (acceleration K ρm ρr L (a t)) t) (hpos : a t ≠ 0) :
    deriv (fun s => shellEnergy K ρm ρr L (a s) (v s)) t = 0 := by
  have h := shell_energy_derivative K ρm ρr a v (fun _ => L) t 0
    ha hv (hasDerivAt_const t L) hpos
  simpa using h.deriv

/-- The suggested age-dependent vacuum term is an additional function choice. -/
noncomputable def ageVacuum (k t : ℝ) : ℝ := k/t^2

theorem age_vacuum_derivative (k t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (ageVacuum k) (-2*k/t^3) t := by
  have h := (hasDerivAt_const t k).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht)
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq]
    field_simp
    ring

/-- Replacing the constant vacuum term by k/t^2 changes the conserved-energy
calculation. It cannot silently retain the source's constant-energy premise. -/
theorem age_vacuum_feeds_energy (K ρm ρr k : ℝ) (a v : ℝ → ℝ) (t : ℝ)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (acceleration K ρm ρr (ageVacuum k t) (a t)) t)
    (hpos : a t ≠ 0) (ht : t ≠ 0) :
    deriv (fun s => shellEnergy K ρm ρr (ageVacuum k s) (a s) (v s)) t =
      2*k*(a t)^2/t^3 := by
  have h := shell_energy_derivative K ρm ρr a v (ageVacuum k) t (-2*k/t^3)
    ha hv (age_vacuum_derivative k t ht) hpos
  rw [h.deriv]
  ring

theorem age_vacuum_energy_increases (K ρm ρr k : ℝ) (a v : ℝ → ℝ) (t : ℝ)
    (hk : 0 < k) (ht : 0 < t) (hpos : a t ≠ 0)
    (ha : HasDerivAt a (v t) t)
    (hv : HasDerivAt v (acceleration K ρm ρr (ageVacuum k t) (a t)) t) :
    0 < deriv (fun s => shellEnergy K ρm ρr (ageVacuum k s) (a s) (v s)) t := by
  rw [age_vacuum_feeds_energy K ρm ρr k a v t ha hv hpos ht.ne']
  exact div_pos (mul_pos (mul_pos (by norm_num) hk) (sq_pos_of_ne_zero hpos))
    (pow_pos ht 3)

/-- Positive matter/radiation with no vacuum term decelerates at every positive
scale. Hence this background does not implement the earlier coasting choice. -/
theorem matter_radiation_decelerates (K ρm ρr a : ℝ)
    (hK : 0 < K) (hm : 0 < ρm) (hr : 0 ≤ ρr) (ha : 0 < a) :
    acceleration K ρm ρr 0 a < 0 := by
  unfold acceleration
  have hp : 0 < ρm/a^2 := div_pos hm (pow_pos ha 2)
  have hq : 0 ≤ 2*ρr/a^3 := div_nonneg (by positivity) (by positivity)
  have h : 0 < K/2*(ρm/a^2+2*ρr/a^3) := mul_pos (by positivity) (by linarith)
  nlinarith

/-- Zero acceleration fixes the vacuum term at each scale once the matter and
radiation contents have been chosen. It is not an independent free clock fact. -/
theorem coasting_vacuum_required (K ρm ρr L a : ℝ) (ha : a ≠ 0) :
    acceleration K ρm ρr L a = 0 ↔
      L = K/2*(ρm/a^3+2*ρr/a^4) := by
  unfold acceleration
  constructor
  · intro h
    field_simp at *
    nlinarith
  · intro h
    rw [h]
    field_simp
    ring

/-- The earlier coasting model and this fixed-content constant-vacuum model
cannot both describe all epochs when matter is positive. Two scales suffice. -/
theorem constant_vacuum_not_coasting (K ρm ρr : ℝ)
    (hK : 0 < K) (hm : 0 < ρm) (hr : 0 ≤ ρr) :
    ¬ ∃ L : ℝ, acceleration K ρm ρr L 1 = 0 ∧
      acceleration K ρm ρr L 2 = 0 := by
  rintro ⟨L,h₁,h₂⟩
  rw [coasting_vacuum_required K ρm ρr L 1 (by norm_num)] at h₁
  rw [coasting_vacuum_required K ρm ρr L 2 (by norm_num)] at h₂
  norm_num at h₁ h₂
  nlinarith [mul_pos hK hm, mul_nonneg hK.le hr]

/-- The solver integrates dt/d(log a)=1/H. Here is the forward chain-rule
identity; identifying t with physical clock time remains an input. -/
theorem log_scale_derivative (a : ℝ → ℝ) (v t : ℝ)
    (ha : HasDerivAt a v t) (hpos : 0 < a t) :
    HasDerivAt (fun s => Real.log (a s)) (v/a t) t := by
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
    (Real.hasDerivAt_log hpos.ne').comp t ha

end Physics.CosmologyBackground
#print axioms Physics.CosmologyBackground.isotropic_pull_mean
#print axioms Physics.CosmologyBackground.flat_expansion_iff_zero_energy
#print axioms Physics.CosmologyBackground.shell_energy_derivative
#print axioms Physics.CosmologyBackground.constant_vacuum_conserves_energy
#print axioms Physics.CosmologyBackground.age_vacuum_energy_increases
#print axioms Physics.CosmologyBackground.matter_radiation_decelerates
#print axioms Physics.CosmologyBackground.coasting_vacuum_required
#print axioms Physics.CosmologyBackground.constant_vacuum_not_coasting
#print axioms Physics.CosmologyBackground.log_scale_derivative
