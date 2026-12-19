module

public import ToE.StandardModel.Particles.Spin

/-!
# Free spinors in one and three dimensions

In units with c = 1, take the two chiral equations of a free Dirac mode
as input. The sign on the momentum term comes from the signed clock area.
Momentum p is signed along the axis. Positive p points along the chosen ray.
The three-dimensional equations use the Pauli action from the historical
electron model. Restricting that action to the ray recovers both clock signs.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Spinor

open Constants Photon

/-- The two chiral amplitudes at a fixed spin projection. -/
def Dirac (d : Direction) (E p m : ℝ) (L R : ℂ) : Prop :=
  ((E + 2 * Spin.half d * p : ℝ) : ℂ) * L = m * R ∧
  ((E - 2 * Spin.half d * p : ℝ) : ℂ) * R = m * L

private theorem kernel (a b m : ℂ) :
    (∃ L R : ℂ, (L ≠ 0 ∨ R ≠ 0) ∧ a * L = m * R ∧ b * R = m * L) ↔
      a * b = m ^ 2 := by
  constructor
  · rintro ⟨L, R, nz, left, right⟩
    rcases nz with h | h
    · apply mul_right_cancel₀ h
      calc
        _ = b * (a * L) := by ring
        _ = m * (b * R) := by rw [left]; ring
        _ = _ := by rw [right]; ring
    · apply mul_right_cancel₀ h
      calc
        _ = a * (b * R) := by ring
        _ = m * (a * L) := by rw [right]; ring
        _ = _ := by rw [left]; ring
  · intro det
    by_cases zero : b = 0
    · have hm : m = 0 := by simpa [zero] using det.symm
      exact ⟨0, 1, by simp [zero, hm]⟩
    · exact ⟨b, m, Or.inl zero, det.trans (sq m), mul_comm _ _⟩

/-- Both projections admit a nonzero spinor precisely on the same mass shell. -/
theorem exists_iff (d : Direction) (E p m : ℝ) :
    (∃ L R : ℂ, (L ≠ 0 ∨ R ≠ 0) ∧ Dirac d E p m L R) ↔ E ^ 2 = p ^ 2 + m ^ 2 := by
  unfold Dirac
  rw [kernel, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_inj]
  have h : (E + 2 * Spin.half d * p) * (E - 2 * Spin.half d * p) =
      E ^ 2 - p ^ 2 := by
    rcases Spin.half_values d with sign | sign <;> rw [sign] <;> ring
  rw [h, sub_eq_iff_eq_add, add_comm]

/-- On a positive-energy massless ray, the negative spin projection permits
only left chirality and the positive spin projection only right chirality. -/
theorem massless (d : Direction) {p : ℝ} (hp : 0 < p) (L R : ℂ) :
    Dirac d p p 0 L R ↔ match d with
      | .forward => R = 0
      | .backward => L = 0 := by
  have twice : p + p ≠ 0 := (add_pos hp hp).ne'
  cases d <;> norm_num [Dirac, Spin.half_forward, Spin.half_backward,
    sub_neg_eq_add, ← Complex.ofReal_add, twice]

/-- With nonzero mass, either component determines whether the spinor vanishes. -/
theorem coupled {d : Direction} {E p m : ℝ} {L R : ℂ}
    (mode : Dirac d E p m L R) (hm : m ≠ 0) : L = 0 ↔ R = 0 := by
  constructor
  · intro zero
    simpa [zero, hm] using mode.1.symm
  · intro zero
    simpa [zero, hm] using mode.2.symm

/-! ## Pauli factorization in three dimensions

Use the two signed projections as the basis along z. The transverse axes
are related by the imaginary unit, implementing a quarter-turn.
-/

open Complex (I)

noncomputable section

/-- The Weyl operator E + σ·p on the two spin components. -/
def weyl (E x y z : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((E + z : ℂ) * v.1 + (x - I * y) * v.2,
   (x + I * y) * v.1 + (E - z) * v.2)

/-- The two Weyl operators couple left and right components by the mass. -/
def Dirac3 (E x y z m : ℝ) (L R : ℂ × ℂ) : Prop :=
  weyl E x y z L = (m : ℂ) • R ∧ weyl E (-x) (-y) (-z) R = (m : ℂ) • L

/-- Embed a definite projection in the z basis, positive component first. -/
def axial : Direction → ℂ → ℂ × ℂ
  | .forward, a => (0, a)
  | .backward, a => (a, 0)

/-- On the chosen axis the clock sign gives exactly the chiral momentum term. -/
theorem axial_iff (d : Direction) (E p m : ℝ) (L R : ℂ) :
    Dirac3 E 0 0 p m (axial d L) (axial d R) ↔ Dirac d E p m L R := by
  cases d <;> norm_num [axial, Dirac3, Dirac, weyl, Spin.half_forward, Spin.half_backward,
    sub_eq_add_neg]

/-- Reversing all three spatial components cancels the mixed terms. -/
theorem factor (E x y z : ℝ) (v : ℂ × ℂ) :
    weyl E (-x) (-y) (-z) (weyl E x y z v) =
      ((E ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ) • v := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [weyl, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- Changing the common complex scale preserves free propagation. -/
theorem weyl_smul (E x y z : ℝ) (m : ℂ) (v : ℂ × ℂ) :
    weyl E x y z (m • v) = m • weyl E x y z v := by
  apply Prod.ext <;> simp [weyl] <;> ring

private theorem shell {E x y z m : ℝ} {L R : ℂ × ℂ} (mode : Dirac3 E x y z m L R)
    (signal : L ≠ 0) : E ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + m ^ 2 := by
  have h := factor E x y z L
  rw [mode.1, weyl_smul, mode.2, smul_smul, ← Complex.ofReal_mul] at h
  have eq := Complex.ofReal_inj.mp (smul_left_injective ℂ signal h)
  rw [← sq, eq_comm, sub_eq_iff_eq_add, add_comm] at eq
  exact eq

/-- Every direction admits a nonzero free spinor exactly on the mass shell.
At zero mass one chiral amplitude can vanish, so the construction keeps
both possibilities. -/
theorem exists_iff_three (E x y z m : ℝ) :
    (∃ L R : ℂ × ℂ, (L ≠ 0 ∨ R ≠ 0) ∧ Dirac3 E x y z m L R) ↔
      E ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + m ^ 2 := by
  constructor
  · rintro ⟨L, R, nz, mode⟩
    rcases nz with h | h
    · exact shell mode h
    · have rev : Dirac3 E (-x) (-y) (-z) m R L :=
        ⟨mode.2, by simpa only [neg_neg] using mode.1⟩
      simpa only [neg_sq] using shell rev h
  · intro eq
    let v : ℂ × ℂ := (1, 0)
    by_cases zero : weyl E x y z v = 0 ∧ m = 0
    · refine ⟨v, 0, Or.inl (by simp [v]), ?_, ?_⟩
      · simp [zero.1]
      · simp [zero.2, weyl]
    refine ⟨(m : ℂ) • v, weyl E x y z v, ?_, weyl_smul E x y z m v, ?_⟩
    · by_cases hm : m = 0
      · exact Or.inr (fun h => zero ⟨h, hm⟩)
      · exact Or.inl (by simp [v, hm, Prod.smul_mk, Prod.mk_eq_zero])
    · rw [factor, eq, add_sub_cancel_left, Complex.ofReal_pow, sq, smul_smul]

/-- The three Pauli generators multiplied by −i obey the imaginary quaternion
product. The real part is the negative dot product and the axis the cross product. -/
def imaginary (x y z : ℝ) (v : ℂ × ℂ) := -I • weyl 0 x y z v

/-- Recover the quaternion multiplication law by composing spinor actions. -/
theorem imaginary_product (a b c x y z : ℝ) (v : ℂ × ℂ) :
    imaginary a b c (imaginary x y z v) =
      (-(a * x + b * y + c * z : ℝ) : ℂ) • v +
        imaginary (b * z - c * y) (c * x - a * z) (a * y - b * x) v := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [imaginary, weyl, Complex.mul_re, Complex.mul_im] <;> ring

end

end ToE.StandardModel.Particle.Spinor
