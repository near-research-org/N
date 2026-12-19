module

public import N
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Reflection of zeta zeros

The completed function identifies s and 1 − s. Conjugating the reflection
keeps the imaginary coordinate, making the critical line its fixed points.
-/

open Complex
open scoped ComplexConjugate

namespace N.FunctionalEquation

/-- Completion makes the two arguments indistinguishable by any predicate on values. -/
public theorem completed_observations :
    ObservationRoundTrips (fun s t ↦ 1 - s = t) completedRiemannZeta :=
  ObservationRoundTrips.ofSound fun s _ same ↦
    same ▸ (completedRiemannZeta_one_sub s).symm

/-- The open critical strip contains every zero left after excluding the trivial ones. -/
public theorem strip {s : ℂ} (zero : riemannZeta s = 0)
    (nontrivial : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 :=
  ⟨lt_of_not_ge fun h ↦ nontrivial ((riemannZeta_eq_zero_iff_of_re_nonpos h).mp zero),
    lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h zero⟩

/-- Reflect horizontally across the critical line. -/
@[expose] public noncomputable def reflect (s : ℂ) := 1 - conj s

/-- The height of a zero is preserved by this reflection. -/
public theorem height (s : ℂ) : (reflect s).im = s.im := by
  simp [reflect]

/-- Two reflections recover the starting point throughout the plane. -/
public theorem reflection_roundTrip : RoundTrip reflect reflect Eq :=
  fun s ↦ by simp [reflect]

/-- A point survives a single reflection unchanged exactly on the critical line. -/
public theorem fixed_iff (s : ℂ) : reflect s = s ↔ s.re = 1 / 2 := by
  rw [Complex.ext_iff, height, eq_self_iff_true, and_true, reflect, sub_re, one_re, conj_re]
  constructor <;> intro h <;> linarith

/-- Zeros strictly inside the critical strip. -/
public abbrev StripZero :=
  {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}

/-- The functional equation sends a zero in the strip to its reflected partner. -/
@[expose] public noncomputable def partner (z : StripZero) : StripZero := by
  obtain ⟨s, zero, pos, lt⟩ := z
  have re : (reflect s).re = 1 - s.re := by simp [reflect]
  refine ⟨reflect s, ?_, by rw [re]; linarith, by rw [re]; linarith⟩
  have ne : conj s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [conj_re, one_re] at this
    exact lt.ne this
  rw [reflect, riemannZeta_one_sub _ ne, riemannZeta_conj, zero, map_zero, mul_zero]
  intro n h
  have bound := congrArg Complex.re h
  rw [conj_re, neg_re, natCast_re] at bound
  exact pos.not_ge (bound.le.trans (neg_nonpos.mpr n.cast_nonneg))

/-- Reflection stays inside the space of zeros and recovers the original zero. -/
public theorem partner_roundTrip : RoundTrip partner partner Eq :=
  fun z ↦ Subtype.ext (reflection_roundTrip z.val)

/-- A strip zero equals its partner precisely on the critical line. -/
public theorem partner_fixed_iff (z : StripZero) : partner z = z ↔ z.val.re = 1 / 2 :=
  Subtype.ext_iff.trans (fixed_iff z.val)

end N.FunctionalEquation
