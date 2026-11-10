import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
A supporting coordinate equivalence. This is not a serialization of zeta into
native arrows/rings, and no theorem here proves RiemannHypothesis.
Every complex input is covered; no representability restriction is imposed.
-/
namespace RHSerialization

noncomputable section

/-- A pair of arbitrary real coordinates denotes an arbitrary complex input. -/
def point (a b : ℝ) : ℂ := ⟨a,b⟩

@[simp] theorem point_re (a b : ℝ) : (point a b).re = a := rfl
@[simp] theorem point_im (a b : ℝ) : (point a b).im = b := rfl

@[simp] theorem point_eta (z : ℂ) : point z.re z.im = z := by
  cases z
  rfl

theorem point_eq_one (a b : ℝ) : point a b = 1 ↔ a = 1 ∧ b = 0 := by
  rw [Complex.ext_iff]
  simp

theorem point_eq_trivial (a b : ℝ) (n : ℕ) :
    point a b = -2 * ((n : ℂ)+1) ↔ a = -2 * ((n : ℝ)+1) ∧ b = 0 := by
  rw [Complex.ext_iff]
  simp

theorem point_trivial_iff (a b : ℝ) :
    (∃ n : ℕ, point a b = -2 * ((n : ℂ)+1)) ↔
    (∃ n : ℕ, a = -2 * ((n : ℝ)+1) ∧ b = 0) := by
  simp only [point_eq_trivial]

/-- The exact exclusions in mathlib's RH, written in real coordinates. -/
def RealPairRH : Prop :=
  ∀ a b : ℝ, riemannZeta (point a b) = 0 →
    (¬∃ n : ℕ, a = -2 * ((n : ℝ)+1) ∧ b = 0) →
    ¬(a = 1 ∧ b = 0) → a = 1/2

/-- Supporting equivalence to mathlib's named proposition, not an RH proof. -/
theorem realPairRH_iff : RealPairRH ↔ RiemannHypothesis := by
  unfold RealPairRH RiemannHypothesis
  constructor
  · intro h z hz ht hp
    have htz : ¬∃ n : ℕ, z.re = -2 * ((n : ℝ)+1) ∧ z.im = 0 := by
      rw [← point_trivial_iff]
      simpa only [point_eta] using ht
    have hpz : ¬(z.re = 1 ∧ z.im = 0) := by
      rw [← point_eq_one]
      simpa only [point_eta] using hp
    apply h z.re z.im
    · simpa only [point_eta] using hz
    · exact htz
    · exact hpz
  · intro h a b hz ht hp
    have htz : ¬∃ n : ℕ, point a b = -2 * ((n : ℂ)+1) := by
      simpa only [point_trivial_iff] using ht
    have hpz : point a b ≠ 1 := by
      intro he
      exact hp ((point_eq_one a b).mp he)
    exact h (point a b) hz htz hpz

#print axioms realPairRH_iff

end
end RHSerialization
