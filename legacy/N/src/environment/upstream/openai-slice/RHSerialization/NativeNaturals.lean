import RHSerialization.NativeEta
import Mathlib.Data.Nat.Factors

/-!
Prime-factor constructions for finite natural operands. Composite numbers are
never admitted as primitive ring labels. Empty factorization denotes the unit;
nonempty products have no redundant terminal unit in their construction tree.
-/
namespace RHSerialization.Native
noncomputable section

/-- Compose a list without a redundant unit at the end of a nonempty product. -/
def compactSpin : List Expr → Expr
  | [] => unit
  | [a] => a
  | a :: b :: xs => .spin a (compactSpin (b :: xs))

theorem compactSpin_value (z : ℂ) (xs : List Expr) :
    (compactSpin xs).eval z = (xs.map (Expr.eval z)).prod := by
  induction xs with
  | nil => simp [compactSpin, unit, unitLabel, Expr.eval]
  | cons a xs ih =>
    cases xs with
    | nil => simp [compactSpin]
    | cons b xs => simpa [compactSpin, Expr.eval] using congrArg (a.eval z * ·) ih

theorem compactSpin_defined (z : ℂ) (xs : List Expr)
    (hx : ∀ x ∈ xs, x.Defined z) : (compactSpin xs).Defined z := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => exact hx a (by simp)
    | cons b xs =>
      exact ⟨hx a (by simp), ih (fun x h => hx x (by simp [h]))⟩

/-- Every ring label carries the primality proof supplied by factorization. -/
def primeFactorRings (n : ℕ) : List Expr :=
  n.primeFactorsList.attach.map fun p ↦
    .ring ⟨p.val, Or.inr (Nat.prime_of_mem_primeFactorsList p.property)⟩

theorem primeFactorRings_values (z : ℂ) (n : ℕ) :
    (primeFactorRings n).map (Expr.eval z) =
      n.primeFactorsList.map (fun p : ℕ ↦ (p : ℂ)) := by
  simp [primeFactorRings, List.map_map, Expr.eval]

theorem primeFactorRings_defined (z : ℂ) (n : ℕ) :
    ∀ x ∈ primeFactorRings n, x.Defined z := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  trivial

/-- Zero uses the existing zero construction. Positive naturals use prime
composition, and one uses the unit ring through the empty factorization. -/
def factoredNatural (n : ℕ) : Expr :=
  if n = 0 then zero else compactSpin (primeFactorRings n)

theorem factoredNatural_value (z : ℂ) (n : ℕ) :
    (factoredNatural n).eval z = n := by
  by_cases hn : n = 0
  · simp [factoredNatural, hn, zero, unit, unitLabel, Expr.eval]
  · rw [factoredNatural, ite_eq_right hn, compactSpin_value, primeFactorRings_values]
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hn]

theorem factoredNatural_defined (z : ℂ) (n : ℕ) :
    (factoredNatural n).Defined z := by
  by_cases hn : n = 0
  · simp [factoredNatural, hn, zero, unit, unitLabel, Expr.Defined, Expr.eval]
  · rw [factoredNatural, ite_eq_right hn]
    exact compactSpin_defined z _ (primeFactorRings_defined z n)

/-- Prime composition and the original unit-winding construction agree. -/
theorem factoredNatural_equiv_natural (z : ℂ) (n : ℕ) :
    (factoredNatural n).eval z = (natural n).eval z := by
  rw [factoredNatural_value, natural_value]

@[simp] theorem factoredNatural_zero : factoredNatural 0 = zero := by
  simp [factoredNatural]

@[simp] theorem factoredNatural_one : factoredNatural 1 = unit := by
  have hnil : primeFactorRings 1 = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [primeFactorRings, List.length_map, List.length_attach,
      Nat.primeFactorsList_one, List.length_nil]
  simp [factoredNatural, hnil, compactSpin]

@[simp] theorem factoredNatural_four :
    factoredNatural 4 = .spin (.ring twoLabel) (.ring twoLabel) := by
  have hf : Nat.primeFactorsList 4 = [2, 2] := by
    norm_num [Nat.primeFactorsList]
  have hlen : (primeFactorRings 4).length = 2 := by
    simp only [primeFactorRings, List.length_map, List.length_attach, hf]
    rfl
  have hall : ∀ x ∈ primeFactorRings 4, x = .ring twoLabel := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    apply congrArg Expr.ring
    apply Subtype.ext
    have hp := p.property
    simpa [hf, twoLabel] using hp
  have hr := List.eq_replicate_length.mpr hall
  rw [hlen] at hr
  simp [factoredNatural, hr, compactSpin]

end
end RHSerialization.Native
