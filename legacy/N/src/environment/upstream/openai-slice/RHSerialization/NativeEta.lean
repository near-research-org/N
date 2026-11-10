import RHSerialization.NativeArithmetic
import RHSerialization.EtaBounds
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth

/-!
Operation-preserving finite construction of paired eta terms.

Natural bases are constructed by winding unit rings, never by admitting a
nonprime ring label. The full arbitrary complex input remains the exponent
operand, and reciprocation is applied after the power. These trees are semantic
construction witnesses; no disputed flat display or new input glyph is asserted.
-/
namespace RHSerialization.Native
noncomputable section
open scoped Topology

def natural : ℕ → Expr
  | 0 => zero
  | n+1 => .wind unit (natural n)

theorem natural_value (z : ℂ) (n : ℕ) : (natural n).eval z = n := by
  induction n with
  | zero => simp [natural, zero, unit, unitLabel, Expr.eval]
  | succ n ih => simp [natural, Expr.eval, unit, unitLabel, ih, add_comm]

theorem natural_defined (z : ℂ) (n : ℕ) : (natural n).Defined z := by
  induction n with
  | zero => simp [natural, zero, unit, unitLabel, Expr.Defined, Expr.eval]
  | succ n ih => exact ⟨trivial, ih⟩

/-- A reciprocal of a complete power: the input is not split or projected. -/
def reciprocalPower (n : ℕ) : Expr := .click 1 (.power (natural n) .input)

theorem reciprocalPower_value (z : ℂ) (n : ℕ) :
    (reciprocalPower n).eval z = (n : ℂ) ^ (-z) := by
  simp [reciprocalPower, Expr.eval, natural_value, Complex.cpow_neg, one_div]

theorem reciprocalPower_defined (z : ℂ) (n : ℕ) (hn : n ≠ 0) :
    (reciprocalPower n).Defined z := by
  have hb : (natural n).eval z ≠ 0 := by
    simpa only [natural_value, Nat.cast_ne_zero] using hn
  exact ⟨⟨natural_defined z n, trivial, hb⟩,
    Complex.cpow_ne_zero_iff.mpr (Or.inl hb)⟩

def etaPair (n : ℕ) : Expr :=
  .wind (reciprocalPower (2*n+1))
    (.spin (.click (-1) unit) (reciprocalPower (2*n+2)))

theorem etaPair_value (z : ℂ) (n : ℕ) :
    (etaPair n).eval z = pairTerm z n := by
  simp [etaPair, Expr.eval, reciprocalPower_value, unit, unitLabel,
    pairTerm, Nat.cast_add, Nat.cast_mul, sub_eq_add_neg]

theorem etaPair_defined (z : ℂ) (n : ℕ) : (etaPair n).Defined z := by
  refine ⟨reciprocalPower_defined z _ (by omega), ?_,
    reciprocalPower_defined z _ (by omega)⟩
  simp [unit, unitLabel, Expr.Defined, Expr.eval]

def etaPartial (N : ℕ) : Expr := windAll ((List.range N).map etaPair)

theorem etaPartial_value (z : ℂ) (N : ℕ) :
    (etaPartial N).eval z = ∑ n ∈ Finset.range N, pairTerm z n := by
  simp only [etaPartial, windAll_value, List.map_map]
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Finset.sum_range_succ]
    rw [ih]
    simp only [Function.comp_apply, etaPair_value]

theorem etaPartial_defined (z : ℂ) (N : ℕ) : (etaPartial N).Defined z := by
  have hw (xs : List Expr) (hx : ∀ x ∈ xs, x.Defined z) :
      (windAll xs).Defined z := by
    induction xs with
    | nil => simp [windAll, zero, unit, unitLabel, Expr.Defined, Expr.eval]
    | cons a xs ih =>
      exact ⟨hx a (by simp), ih (fun x h => hx x (by simp [h]))⟩
  apply hw
  intro x hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
  exact etaPair_defined z n

/-- Completion is specified by HasSum, so its existence is a theorem with an
explicit domain, rather than an unchecked use of the totalized infinite sum. -/
def EtaCompletion (z value : ℂ) : Prop :=
  HasSum (fun n : ℕ => (etaPair n).eval z) value

theorem etaCompletion_iff {z value : ℂ} (hz : 0 < z.re) :
    EtaCompletion z value ↔ value = pairedEta z := by
  simp only [EtaCompletion, etaPair_value]
  exact ⟨fun h => h.tsum_eq.symm,
    fun h => h ▸ (pairedEta_summable hz).hasSum⟩

theorem etaPartial_tendsto {z : ℂ} (hz : 0 < z.re) :
    Filter.Tendsto (fun N : ℕ => (etaPartial N).eval z)
      Filter.atTop (𝓝 (pairedEta z)) := by
  simp only [etaPartial_value]
  exact (pairedEta_summable hz).hasSum.tendsto_sum_nat

private theorem primes_infinite : (Set.ofPred Nat.Prime).Infinite :=
  Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime

/-- Enumerated prime stages are actual primes, not a redefinition of a lone p. -/
def primeStage (k : ℕ) : ℕ := Nat.nth Nat.Prime k

theorem primeStage_prime (k : ℕ) : (primeStage k).Prime :=
  Nat.nth_mem_of_infinite primes_infinite k

/-- Completion is unchanged when only the cofinal prime stages are observed. -/
theorem etaPrimePartial_tendsto {z : ℂ} (hz : 0 < z.re) :
    Filter.Tendsto (fun k : ℕ => (etaPartial (primeStage k)).eval z)
      Filter.atTop (𝓝 (pairedEta z)) :=
  (etaPartial_tendsto hz).comp (Nat.nth_strictMono primes_infinite).tendsto_atTop

#print axioms etaPair_value
#print axioms etaPair_defined
#print axioms etaPartial_value
#print axioms etaPartial_defined
#print axioms etaCompletion_iff
#print axioms etaPartial_tendsto
#print axioms etaPrimePartial_tendsto

end
end RHSerialization.Native
