import ProofConstruction.Evaluation
import RHSerialization.NativeNaturals
import Mathlib.Data.Rat.Cast.CharZero

/-!
Complete, proof-producing normalization for closed rational construction trees.

The fragment contains prime/unit rings, signed clicks, winding and spinning.
Input variables, roots and general powers are outside this particular normalizer.
Every operand is checked, including an operand multiplied by zero. A zero
denominator returns none; it is never assigned Lean's totalized division value.

Successful computation produces an Evaluation derivation and a shared-value
Equation with a reduced-rational reification. The larger finite-rule arithmetic
Certificate relation receives no asserted-equality or evaluation catchall.
-/
namespace ProofConstruction.RationalNormalization
open RHSerialization.Native
open ProofConstruction.Evaluation

noncomputable section

inductive RationalSyntax : Expr → Prop where
  | ring (r : RingLabel) : RationalSyntax (.ring r)
  | click (k : Int) {operand : Expr} : RationalSyntax operand → RationalSyntax (.click k operand)
  | wind {a b : Expr} : RationalSyntax a → RationalSyntax b → RationalSyntax (.wind a b)
  | spin {a b : Expr} : RationalSyntax a → RationalSyntax b → RationalSyntax (.spin a b)

/-- Exact rational computation, preserving strict evaluation of every subtree. -/
def normalize : Expr → Option ℚ
  | .input => none
  | .ring r => some (r.val : ℚ)
  | .click k operand => do
      let denominator ← normalize operand
      if denominator = 0 then none else some ((k : ℚ) / denominator)
  | .wind a b => do
      let x ← normalize a
      let y ← normalize b
      some (x+y)
  | .spin a b => do
      let x ← normalize a
      let y ← normalize b
      some (x*y)
  | .root _ _ => none
  | .power _ _ => none

/-- Success itself supplies the fragment-membership proof needed below. -/
theorem normalize_implies_rational {expression : Expr} {q : ℚ}
    (normalized : normalize expression = some q) : RationalSyntax expression := by
  induction expression generalizing q with
  | input => simp [normalize] at normalized
  | ring r => exact .ring r
  | click k operand ih =>
    cases hd : normalize operand with
    | none => simp [normalize, hd] at normalized
    | some d => exact .click k (ih hd)
  | wind a b iha ihb =>
    cases ha : normalize a with
    | none => simp [normalize, ha] at normalized
    | some x =>
      cases hb : normalize b with
      | none => simp [normalize, ha, hb] at normalized
      | some y => exact .wind (iha ha) (ihb hb)
  | spin a b iha ihb =>
    cases ha : normalize a with
    | none => simp [normalize, ha] at normalized
    | some x =>
      cases hb : normalize b with
      | none => simp [normalize, ha, hb] at normalized
      | some y => exact .spin (iha ha) (ihb hb)
  | root => simp [normalize] at normalized
  | power => simp [normalize] at normalized

theorem normalize_sound {expression : Expr} (fragment : RationalSyntax expression) :
    ∀ {q : ℚ}, normalize expression = some q →
      ∀ z : ℂ, Derives z expression (q : ℂ) := by
  induction fragment with
  | ring r =>
    intro q hn z
    have heq : (r.val : ℚ) = q := by simpa only [normalize, Option.some.injEq] using hn
    subst q
    simpa only [Rat.cast_natCast] using Derives.ring (z := z) r
  | @click k operand fragment ih =>
    intro q hn z
    cases hd : normalize operand with
    | none => simp [normalize, hd] at hn
    | some d =>
      by_cases hzero : d = 0
      · simp [normalize, hd, hzero] at hn
      · have heq : (k : ℚ) / d = q := by simpa [normalize, hd, hzero] using hn
        subst q
        have hnz : (d : ℂ) ≠ 0 := by exact_mod_cast hzero
        simpa only [Rat.cast_div, Rat.cast_intCast] using
          Derives.click k (ih hd z) hnz
  | @wind a b sa sb iha ihb =>
    intro q hn z
    cases ha : normalize a with
    | none => simp [normalize, ha] at hn
    | some x =>
      cases hb : normalize b with
      | none => simp [normalize, ha, hb] at hn
      | some y =>
        have heq : x+y = q := by simpa [normalize, ha, hb] using hn
        subst q
        simpa only [Rat.cast_add] using Derives.wind (iha ha z) (ihb hb z)
  | @spin a b sa sb iha ihb =>
    intro q hn z
    cases ha : normalize a with
    | none => simp [normalize, ha] at hn
    | some x =>
      cases hb : normalize b with
      | none => simp [normalize, ha, hb] at hn
      | some y =>
        have heq : x*y = q := by simpa [normalize, ha, hb] using hn
        subst q
        simpa only [Rat.cast_mul] using Derives.spin (iha ha z) (ihb hb z)

theorem normalize_complete {expression : Expr} (fragment : RationalSyntax expression) :
    ∀ z : ℂ, expression.Defined z → ∃ q : ℚ, normalize expression = some q := by
  induction fragment with
  | ring r => intro z h; exact ⟨r.val, rfl⟩
  | @click k operand fragment ih =>
    intro z h
    obtain ⟨d, hd⟩ := ih z h.1
    have hnz : d ≠ 0 := by
      intro hzero
      have he := (normalize_sound fragment hd z).sound.2
      exact h.2 (by simpa [hzero] using he)
    exact ⟨(k : ℚ)/d, by simp [normalize, hd, hnz]⟩
  | @wind a b sa sb iha ihb =>
    intro z h
    obtain ⟨x, hx⟩ := iha z h.1
    obtain ⟨y, hy⟩ := ihb z h.2
    exact ⟨x+y, by simp [normalize, hx, hy]⟩
  | @spin a b sa sb iha ihb =>
    intro z h
    obtain ⟨x, hx⟩ := iha z h.1
    obtain ⟨y, hy⟩ := ihb z h.2
    exact ⟨x*y, by simp [normalize, hx, hy]⟩

theorem success_iff_defined {expression : Expr} (fragment : RationalSyntax expression) (z : ℂ) :
    (∃ q : ℚ, normalize expression = some q) ↔ expression.Defined z :=
  ⟨fun ⟨_, hn⟩ => (normalize_sound fragment hn z).sound.1, normalize_complete fragment z⟩

theorem failure_iff_undefined {expression : Expr} (fragment : RationalSyntax expression) (z : ℂ) :
    normalize expression = none ↔ ¬ expression.Defined z := by
  constructor
  · intro hn hd
    obtain ⟨q, hq⟩ := normalize_complete fragment z hd
    rw [hn] at hq
    contradiction
  · intro hu
    cases hn : normalize expression with
    | none => rfl
    | some q => exact False.elim (hu (normalize_sound fragment hn z).sound.1)

theorem normalized_value {expression : Expr} (fragment : RationalSyntax expression)
    {q : ℚ} (normalized : normalize expression = some q) (z : ℂ) :
    expression.eval z = (q : ℂ) :=
  (normalize_sound fragment normalized z).sound.2

/-- Rat stores a reduced numerator and a strictly positive denominator. The
denominator is reified through prime factors, never as a composite ring label. -/
def reify (q : ℚ) : Expr := .click q.num (factoredNatural q.den)

theorem compactSpin_rational (xs : List Expr)
    (hx : ∀ x ∈ xs, RationalSyntax x) : RationalSyntax (compactSpin xs) := by
  induction xs with
  | nil => exact .ring unitLabel
  | cons a xs ih =>
    cases xs with
    | nil => exact hx a (by simp)
    | cons b xs => exact .spin (hx a (by simp)) (ih (fun x h => hx x (by simp [h])))

theorem factoredNatural_rational (n : ℕ) : RationalSyntax (factoredNatural n) := by
  by_cases hn : n = 0
  · rw [factoredNatural, ite_eq_left hn]
    exact .click 0 (.ring unitLabel)
  · rw [factoredNatural, ite_eq_right hn]
    apply compactSpin_rational
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact .ring _

theorem reify_rational (q : ℚ) : RationalSyntax (reify q) :=
  .click q.num (factoredNatural_rational q.den)

theorem reify_derives (q : ℚ) (z : ℂ) : Derives z (reify q) (q : ℂ) := by
  have hd : Derives z (factoredNatural q.den) (q.den : ℂ) := by
    simpa only [factoredNatural_value] using
      complete z (factoredNatural q.den) (factoredNatural_defined z q.den)
  have hnz : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
  simpa only [reify, Rat.cast_def] using Derives.click q.num hd hnz

theorem reify_defined (q : ℚ) (z : ℂ) : (reify q).Defined z :=
  (reify_derives q z).sound.1

theorem reify_value (q : ℚ) (z : ℂ) : (reify q).eval z = (q : ℂ) :=
  (reify_derives q z).sound.2

theorem normalization_equation {expression : Expr} (fragment : RationalSyntax expression)
    {q : ℚ} (normalized : normalize expression = some q) (z : ℂ) :
    Equation z expression (reify q) :=
  .ofDerivations (normalize_sound fragment normalized z) (reify_derives q z)

/-- The returned result carries actual construction and equality derivations. -/
structure NormalForm (expression : Expr) where
  rational : ℚ
  normalized : normalize expression = some rational
  construction : ∀ z : ℂ, Derives z expression (rational : ℂ)
  equation : ∀ z : ℂ, Equation z expression (reify rational)

def certifiedNormalize (expression : Expr) : Option (NormalForm expression) :=
  match hn : normalize expression with
  | none => none
  | some q =>
      let fragment := normalize_implies_rational hn
      some ⟨q, hn, normalize_sound fragment hn, normalization_equation fragment hn⟩

theorem certifiedNormalize_value (expression : Expr) :
    (certifiedNormalize expression).map (fun result => result.rational) = normalize expression := by
  unfold certifiedNormalize
  split <;> simp_all

theorem normalize_reify (q : ℚ) : normalize (reify q) = some q := by
  obtain ⟨r, hr⟩ := normalize_complete (reify_rational q) 0 (reify_defined q 0)
  have hv : (r : ℂ) = (q : ℂ) :=
    (normalize_sound (reify_rational q) hr 0).unique (reify_derives q 0)
  have heq : r = q := Rat.cast_injective hv
  simpa only [heq] using hr

/-- Normalized rationals are canonical: equality is exact, not a numerical tolerance. -/
theorem normalized_eq_iff_values {a b : Expr}
    (sa : RationalSyntax a) (sb : RationalSyntax b) {p q : ℚ}
    (ha : normalize a = some p) (hb : normalize b = some q) (z : ℂ) :
    p = q ↔ a.eval z = b.eval z := by
  rw [normalized_value sa ha z, normalized_value sb hb z]
  exact Rat.cast_inj.symm

/-- None indicates invalid or unsupported input; false indicates two defined,
supported inputs whose exact rational values differ. -/
def decideEquality (a b : Expr) : Option Bool :=
  match normalize a, normalize b with
  | some p, some q => some (decide (p = q))
  | _, _ => none

theorem decideEquality_true_iff_common_value (a b : Expr) :
    decideEquality a b = some true ↔
      ∃ q : ℚ, normalize a = some q ∧ normalize b = some q := by
  cases ha : normalize a with
  | none => simp [decideEquality, ha]
  | some p =>
    cases hb : normalize b with
    | none => simp [decideEquality, ha, hb]
    | some q => simp [decideEquality, ha, hb, eq_comm]

/-- Complete equality decision within the closed rational fragment. Acceptance
produces the shared-value Equation proof; an Equation also forces acceptance. -/
theorem decideEquality_true_iff_equation {a b : Expr}
    (sa : RationalSyntax a) (sb : RationalSyntax b) (z : ℂ) :
    decideEquality a b = some true ↔ Equation z a b := by
  rw [decideEquality_true_iff_common_value]
  constructor
  · intro ⟨q, ha, hb⟩
    exact .ofDerivations (normalize_sound sa ha z) (normalize_sound sb hb z)
  · intro equation
    obtain ⟨p, hp⟩ := normalize_complete sa z equation.sound.1
    obtain ⟨q, hq⟩ := normalize_complete sb z equation.sound.2.1
    have heq := (normalized_eq_iff_values sa sb hp hq z).mpr equation.sound.2.2
    exact ⟨p, hp, heq ▸ hq⟩

theorem decideEquality_none_iff_invalid {a b : Expr}
    (sa : RationalSyntax a) (sb : RationalSyntax b) (z : ℂ) :
    decideEquality a b = none ↔ ¬ (a.Defined z ∧ b.Defined z) := by
  cases ha : normalize a with
  | none =>
    have hu := (failure_iff_undefined sa z).mp ha
    simp [decideEquality, ha, hu]
  | some p =>
    have hda := (normalize_sound sa ha z).sound.1
    cases hb : normalize b with
    | none =>
      have hu := (failure_iff_undefined sb z).mp hb
      simp [decideEquality, ha, hb, hu]
    | some q =>
      have hdb := (normalize_sound sb hb z).sound.1
      simp [decideEquality, ha, hb, hda, hdb]

namespace Examples

def threeLabel : RingLabel := ⟨3, Or.inr Nat.prime_three⟩
def halfPlusThird : Expr := .wind (.click 1 (.ring twoLabel)) (.click 1 (.ring threeLabel))
def signedCancellation : Expr := .wind (.click 3 unit) (.click (-3) unit)
def nestedFraction : Expr := .click 1 halfPlusThird
def invalidDenominator : Expr := .click 1 zero
def invalidZeroProduct : Expr := .spin zero invalidDenominator

theorem halfPlusThird_syntax : RationalSyntax halfPlusThird :=
  .wind (.click 1 (.ring twoLabel)) (.click 1 (.ring threeLabel))

theorem halfPlusThird_normalizes : normalize halfPlusThird = some (5/6 : ℚ) := by
  norm_num [halfPlusThird, normalize, twoLabel, threeLabel]

theorem signedCancellation_normalizes : normalize signedCancellation = some 0 := by
  norm_num [signedCancellation, normalize, unit, unitLabel]

theorem nestedFraction_normalizes : normalize nestedFraction = some (6/5 : ℚ) := by
  simp [nestedFraction, normalize, halfPlusThird_normalizes]

theorem invalidDenominator_rejected : normalize invalidDenominator = none := by
  norm_num [invalidDenominator, zero, normalize, unit, unitLabel]

theorem invalidZeroProduct_rejected : normalize invalidZeroProduct = none := by
  norm_num [invalidZeroProduct, invalidDenominator, zero, normalize, unit, unitLabel]

theorem halfPlusThird_equation (z : ℂ) :
    Equation z halfPlusThird (reify (5/6)) :=
  normalization_equation halfPlusThird_syntax halfPlusThird_normalizes z

#eval normalize halfPlusThird
#eval normalize signedCancellation
#eval normalize nestedFraction
#eval normalize invalidDenominator
#eval normalize invalidZeroProduct

end Examples

#print axioms normalize_sound
#print axioms normalize_complete
#print axioms failure_iff_undefined
#print axioms reify_derives
#print axioms normalization_equation
#print axioms certifiedNormalize_value
#print axioms normalize_reify
#print axioms decideEquality_true_iff_equation
#print axioms decideEquality_none_iff_invalid

end
end ProofConstruction.RationalNormalization

