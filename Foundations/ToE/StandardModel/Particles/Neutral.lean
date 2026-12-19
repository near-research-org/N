module

public import ToE.Constants
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp

/-!
# Free electroweak modes

Use the Standard Model tree-level mass form and radial potential as inputs.
The vacuum scale v is in Planck units. The dimensionless coefficients g, g'
and lam are free. The clock does not select their values. We extract the
spectrum at the vacuum, without evolving any coupled fields.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Neutral

noncomputable section

/-- Positive branch for the charged vector, for positive v and g. -/
def wMass (v g : ℝ) : ℝ := v * g / 2

/-- Positive branch for the massive neutral vector, for positive v. -/
def zMass (v g g' : ℝ) : ℝ := v * Real.sqrt (g^2 + g'^2) / 2

/-- Positive branch for the radial scalar, for positive v and lam. -/
def higgsMass (v lam : ℝ) : ℝ := v * Real.sqrt (2 * lam)

variable {v g lam : ℝ}

/-- A nonzero charged scale gives a massive W. -/
theorem wMass_pos (hv : 0 < v) (hg : 0 < g) : 0 < wMass v g := by
  unfold wMass
  positivity

/-- The neutral massive mode persists even when g' vanishes. -/
theorem zMass_pos (hv : 0 < v) (hg : 0 < g) (g' : ℝ) : 0 < zMass v g g' := by
  unfold zMass
  positivity

/-- A positive radial stiffness gives a massive scalar. -/
theorem higgsMass_pos (hv : 0 < v) (hlam : 0 < lam) : 0 < higgsMass v lam := by
  unfold higgsMass
  positivity

/-- The neutral block on the two real field components (W³, B). -/
def massMatrix (v g g' : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let d := v^2 / 4 * (g * p.1 - g' * p.2)
  (g * d, -g' * d)

/-- The photon direction lies in the kernel. -/
theorem photon (v g g' : ℝ) : massMatrix v g g' (g', g) = 0 := by
  simp [massMatrix, mul_comm g g']

/-- The orthogonal direction has eigenvalue mZ². -/
theorem z (v g g' : ℝ) :
    massMatrix v g g' (g, -g') = zMass v g g' ^ 2 • (g, -g') := by
  have h := Real.sq_sqrt (show 0 ≤ g^2 + g'^2 by positivity)
  ext <;> simp [massMatrix, zMass, div_pow, mul_pow, h] <;> ring

/-- Expansion along the two unnormalized eigenvectors recovers every input. -/
theorem decompose (hg : 0 < g) (g' : ℝ) (p : ℝ × ℝ) :
    ((g' * p.1 + g * p.2) / (g^2 + g'^2)) • (g', g) +
      ((g * p.1 - g' * p.2) / (g^2 + g'^2)) • (g, -g') = p := by
  ext <;> simp <;> field_simp <;> ring

/-- Applying the neutral block twice tests every putative squared mass.
Only the photon and Z values can occur on a nonzero state. -/
theorem spectrum (v g g' μ : ℝ) {p : ℝ × ℝ} (hp : p ≠ 0)
    (eigen : massMatrix v g g' p = μ • p) :
    μ = 0 ∨ μ = zMass v g g' ^ 2 := by
  have equiv (a : ℝ) (q : ℝ × ℝ) :
      massMatrix v g g' (a • q) = a • massMatrix v g g' q := by
    ext <;> simp [massMatrix] <;> ring
  have image : massMatrix v g g' p = (v^2 / 4 * (g * p.1 - g' * p.2)) • (g, -g') := by
    ext <;> simp [massMatrix, mul_comm]
  have square : massMatrix v g g' (massMatrix v g g' p) =
      zMass v g g' ^ 2 • massMatrix v g g' p := by
    rw [image, equiv, z, smul_comm]
  rw [eigen, equiv, eigen, ← mul_smul, ← mul_smul] at square
  have zero : ((μ - zMass v g g' ^ 2) * μ) • p = 0 := by
    rw [sub_mul, sub_smul, square, sub_self]
  simpa [hp, or_comm, sub_eq_zero] using zero

/-- Compare the Z eigenvalue to the charged block coefficient v²g²/4. -/
theorem mass_gap (v g g' : ℝ) :
    wMass v g ^ 2 = v^2 * g^2 / 4 ∧
    zMass v g g' ^ 2 - wMass v g ^ 2 = v^2 * g'^2 / 4 := by
  have h := Real.sq_sqrt (show 0 ≤ g^2 + g'^2 by positivity)
  constructor <;> simp [zMass, wMass, div_pow, mul_pow, h] <;> ring

/-- Radial energy density in the canonical field coordinate. -/
def potential (v lam r : ℝ) : ℝ := (r^2 - v^2)^2 * (lam / 4)

/-- The stationary point at v has curvature equal to the squared scalar mass. -/
theorem higgs_curvature (v : ℝ) (hlam : 0 < lam) :
    deriv (potential v lam) v = 0 ∧
    deriv (deriv (potential v lam)) v = higgsMass v lam ^ 2 := by
  have slope : deriv (potential v lam) = fun r => (r^2 - v^2) * r * lam := by
    funext r
    have d := (((((hasDerivAt_id' r).pow 2).sub_const (v^2)).pow 2).mul_const (lam / 4)).deriv
    unfold potential
    simp only [Pi.pow_apply] at d
    rw [d]
    ring
  rw [slope]
  have d := (((((hasDerivAt_id' v).pow 2).sub_const (v^2)).mul
    (hasDerivAt_id' v)).mul_const lam).deriv
  simp only [Pi.pow_apply, Pi.mul_apply] at d
  rw [d, higgsMass, mul_pow, Real.sq_sqrt (by positivity)]
  simp
  ring

/-- The quadratic forms impose a mass ordering, but leave the entire ordered
range open. Any positive W, Z and scalar targets with W below Z fit at every
positive vacuum scale by a suitable choice of the three coefficients. -/
theorem fit_masses {w z h : ℝ} (hv : 0 < v) (hw : 0 < w) (gap : w < z) (hh : 0 < h) :
    ∃ g g' lam : ℝ, 0 < g ∧ 0 < g' ∧ 0 < lam ∧
      wMass v g = w ∧ zMass v g g' = z ∧ higgsMass v lam = h := by
  have hz := hw.trans gap
  have delta : 0 < z ^ 2 - w ^ 2 := by nlinarith
  refine ⟨2 * w / v, 2 * Real.sqrt (z ^ 2 - w ^ 2) / v, (h / v) ^ 2 / 2,
    by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · unfold wMass
    field_simp
  · have eq : (2 * w / v) ^ 2 + (2 * Real.sqrt (z ^ 2 - w ^ 2) / v) ^ 2 =
        (2 * z / v) ^ 2 := by
      rw [div_pow, div_pow, mul_pow 2 (Real.sqrt _), Real.sq_sqrt delta.le]
      ring
    rw [zMass, eq, Real.sqrt_sq (by positivity)]
    field_simp
  · rw [higgsMass, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_sq (by positivity)]
    field_simp

end

end ToE.StandardModel.Particle.Neutral
