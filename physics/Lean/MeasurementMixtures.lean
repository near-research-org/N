import ClockReadoutStrong

/-!
A candidate measurement principle for review, NOT an addition to FTN.

Interpret a preparation by a complex coordinate z in the closed unit disk.
Choosing preparation z with probability w and preparation v with probability
1-w is proposed to be represented by the coordinate w*z+(1-w)*v. The candidate
readout f must then give the same weighted mixture of outcome probabilities.
Reflection across the measured axis (complex conjugation) must not change f.
The aligned and opposite preparations have outcomes 1 and 0 respectively.

Those are explicit interpretation/operational hypotheses. In particular,
FTN.Isomorphism has not been proved to represent preparation mixtures by
complex convex combinations. Probability is NOT assumed affine in clock time.
-/
namespace Physics.MeasurementMixtures

abbrev InDisk (z : ℂ) : Prop := ‖z‖ ≤ 1

noncomputable def mix (w : ℝ) (z v : ℂ) : ℂ :=
  (w : ℂ)*z + ((1-w : ℝ) : ℂ)*v

def PreservesMixtures (f : ℂ → ℝ) : Prop :=
  ∀ z v, InDisk z → InDisk v → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
    f (mix w z v) = w * f z + (1-w) * f v

def ReflectionSymmetric (f : ℂ → ℝ) : Prop :=
  ∀ z, InDisk z → f (star z) = f z

noncomputable def linearReadout (z : ℂ) : ℝ := (1+z.re)/2

private theorem re_bounds (z : ℂ) (hz : InDisk z) : -1 ≤ z.re ∧ z.re ≤ 1 :=
  abs_le.mp ((Complex.abs_re_le_norm z).trans hz)

/-- These proposed operational rules uniquely determine the disk readout.
No hypothesis says that this f is already the physical observable of FTN. -/
theorem readout_unique (f : ℂ → ℝ) (hm : PreservesMixtures f)
    (hs : ReflectionSymmetric f) (hpos : f 1 = 1) (hneg : f (-1) = 0)
    (z : ℂ) (hz : InDisk z) : f z = linearReadout z := by
  have hmid := hm z (star z) hz (by simpa using hz) (1/2) (by norm_num) (by norm_num)
  have hmix : mix (1/2) z (star z) = (z.re : ℂ) := by
    apply Complex.ext <;> simp [mix] <;> ring
  rw [hmix, hs z hz] at hmid
  have hproj : f (z.re : ℂ) = f z := by linarith
  obtain ⟨hl,hu⟩ := re_bounds z hz
  have hlo : 0 ≤ (1+z.re)/2 := by linarith
  have hhi : (1+z.re)/2 ≤ 1 := by linarith
  have hend := hm 1 (-1) (by norm_num) (by norm_num) ((1+z.re)/2) hlo hhi
  have hmixend : mix ((1+z.re)/2) 1 (-1) = (z.re : ℂ) := by
    apply Complex.ext <;> simp [mix] <;> ring
  rw [hmixend, hpos, hneg, hproj] at hend
  simpa [linearReadout] using hend

/-- The candidate is consistent: the selected affine map satisfies the rules. -/
theorem linear_preserves_mixtures : PreservesMixtures linearReadout := by
  intro z v hz hv w hw hw'
  simp [linearReadout, mix]
  ring

theorem linear_reflection_symmetric : ReflectionSymmetric linearReadout := by
  intro z hz
  simp [linearReadout]

theorem linear_endpoints : linearReadout 1 = 1 ∧ linearReadout (-1) = 0 := by
  norm_num [linearReadout]

theorem linear_bounds (z : ℂ) (hz : InDisk z) :
    0 ≤ linearReadout z ∧ linearReadout z ≤ 1 := by
  obtain ⟨hl,hu⟩ := re_bounds z hz
  constructor <;> unfold linearReadout <;> linarith

/-- On FTN's existing circle this candidate principle yields exactly the
single-spin half-angle formula. The hypotheses remain visible. -/
theorem clock_readout_of_mixtures (f : ℂ → ℝ) (hm : PreservesMixtures f)
    (hs : ReflectionSymmetric f) (hpos : f 1 = 1) (hneg : f (-1) = 0) (t : ℝ) :
    f (N.ball 1 t) = Real.cos (Real.pi*t)^2 := by
  rw [readout_unique f hm hs hpos hneg (N.ball 1 t) (by simp [InDisk, N.norm_ball])]
  exact Physics.ClockReadout.chance_half_angle t

/-- An extension of the previous alternative readout to the full disk. -/
noncomputable def cubicReadout (z : ℂ) : ℝ := (1+z.re^3)/2

theorem cubic_restricts_to_blend (t : ℝ) :
    cubicReadout (N.ball 1 t) = Physics.ClockReadoutStrong.blend t := by
  have hr : (N.ball 1 t).re = 2*Physics.ClockReadout.chance t-1 := by
    unfold Physics.ClockReadout.chance
    ring
  unfold cubicReadout Physics.ClockReadoutStrong.blend Physics.ClockReadout.thirdHarmonic
  rw [hr, Physics.ClockReadout.chance_half_angle, Physics.ClockReadout.chance_half_angle]
  rw [show Real.pi*(3*t) = 3*(Real.pi*t) by ring, Real.cos_three_mul]
  ring

/-- The old alternative passes clock normalization/symmetry/least-period tests,
but fails this additional mixture principle already on two endpoint states. -/
theorem cubic_violates_mixtures : ¬ PreservesMixtures cubicReadout := by
  intro h
  have hh := h 1 (-1) (by norm_num) (by norm_num) (3/4) (by norm_num) (by norm_num)
  norm_num [cubicReadout, mix] at hh

end Physics.MeasurementMixtures
#print axioms Physics.MeasurementMixtures.readout_unique
#print axioms Physics.MeasurementMixtures.linear_preserves_mixtures
#print axioms Physics.MeasurementMixtures.linear_reflection_symmetric
#print axioms Physics.MeasurementMixtures.linear_endpoints
#print axioms Physics.MeasurementMixtures.linear_bounds
#print axioms Physics.MeasurementMixtures.clock_readout_of_mixtures
#print axioms Physics.MeasurementMixtures.cubic_restricts_to_blend
#print axioms Physics.MeasurementMixtures.cubic_violates_mixtures
