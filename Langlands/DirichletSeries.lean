module

public import N.NearsHypothesis
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Recovering arithmetic data from a Dirichlet series

Only the values at sufficiently large real arguments are retained. The coefficient
at zero is invisible to the series, and arithmetic functions already fix it to zero.
-/

open Filter Complex

namespace N.DirichletSeries

/-- The magnitude of the weight at positive n depends only on the real coordinate. -/
public theorem term_norm (f : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖LSeries.term f s n‖ = ‖f n‖ / (n : ℝ) ^ s.re := by
  rw [LSeries.term_of_ne_zero hn.ne', norm_div, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]

/-- The imaginary coordinate rotates each coefficient at angular speed log n. -/
public theorem term_phase (f : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : 0 < n) :
    LSeries.term f s n = LSeries.term f (s.re : ℂ) n *
      exp (↑(-s.im * Real.log n) * I) := by
  rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne',
    div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← cpow_neg, ← cpow_neg,
    cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
    cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.exp_add]
  push_cast
  rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (by positivity)]
  congr 2
  conv_lhs => arg 2; arg 1; rw [← re_add_im s]
  ring

/-- Multiplying arithmetic functions becomes multiplication of their observations. -/
public theorem convolution {f g : ArithmeticFunction ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    LSeries ⇑(f * g) s = LSeries f s * LSeries g s :=
  ArithmeticFunction.LSeries_mul' hf hg

/-- Inputs for which the series converges absolutely somewhere. -/
public abbrev Coefficients :=
  {f : ArithmeticFunction ℂ // LSeries.abscissaOfAbsConv f < ⊤}

/-- A germ at infinity forgets any bounded initial interval of real arguments. -/
@[expose] public noncomputable def encode (f : Coefficients) : Germ (atTop : Filter ℝ) ℂ :=
  ↑(fun x : ℝ ↦ LSeries f.val x)

/-- Even after discarding the initial interval, the arithmetic input is unique. -/
public theorem encode_injective : Function.Injective encode := by
  intro f g same
  apply Subtype.ext
  ext n
  by_cases hn : n = 0
  · simp [hn]
  exact LSeries.eq_of_LSeries_eventually_eq f.property g.property (Germ.coe_eq.mp same) hn

/-- Every predicate on the original arithmetic data is invariant under tail agreement. -/
public theorem observations :
    ObservationRoundTrips (fun f g ↦ encode f = encode g) id :=
  ObservationRoundTrips.ofSound fun _ _ same ↦ encode_injective same

/-- Keep just the tails realized by some input, as in N's selection principle. -/
public abbrev Tail := {g // Nonempty {f // (Equal _ (encode f) g : Prop)}}

/-- Retain the tail together with evidence that it is reachable. -/
@[expose] public noncomputable def record (f : Coefficients) : Tail :=
  ⟨encode f, ⟨⟨f, Equal.refl _ _⟩⟩⟩

/-- Every selection that preserves the observed tail also recovers the input. -/
public theorem coefficient_roundTrip (pick : SelectionRoundTrip encode) :
    RoundTrip record pick.val Eq :=
  fun f ↦ encode_injective (pick.property (record f) Eq (fun _ ↦ rfl))

/-- A single reflexive step suffices to select a preimage for every reachable tail. -/
public theorem recover (near : «Near’s Hypothesis».{1, 1} (@Eq Unit)) :
    ∃ read : Tail → Coefficients, RoundTrip record read Eq :=
  let pick := near.selection (Eq.refl ()) encode
  ⟨pick.val, coefficient_roundTrip pick⟩

end N.DirichletSeries
