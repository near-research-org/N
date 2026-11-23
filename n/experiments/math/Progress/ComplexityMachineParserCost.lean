import ComplexityParser

/-!
An instrumented version of the actual SAT parser. The counter records one
unit per recursive parser invocation, including unary-index parsing and
failed calls. It is not a TM2 step count: compiling this computation to a
finite-alphabet machine and charging for its representation operations remain
separate obligations.
-/
namespace Complexity.ParserCost

abbrev Meter (α : Type) := Option (α × Word) × ℕ

def unary : Word → Meter ℕ
  | [] => (none, 1)
  | false :: rest => (some (0, rest), 1)
  | true :: rest =>
      let r := unary rest
      (r.1.map (fun (n, tail) => (n + 1, tail)), r.2 + 1)

def lift (r : Meter α) (f : α → β) : Meter β :=
  (r.1.map (fun (a, tail) => (f a, tail)), r.2 + 1)

def binary (r : Meter Formula) (next : Word → Meter Formula)
    (op : Formula → Formula → Formula) : Meter Formula :=
  match r.1 with
  | none => (none, r.2 + 1)
  | some (f, tail) =>
      let s := next tail
      (s.1.map (fun (g, tail') => (op f g, tail')), r.2 + s.2 + 1)

def formula : ℕ → Word → Meter Formula
  | 0, _ => (none, 1)
  | fuel + 1, false :: false :: rest => lift (unary rest) .var
  | fuel + 1, false :: true :: rest => lift (formula fuel rest) .neg
  | fuel + 1, true :: false :: rest => binary (formula fuel rest) (formula fuel) .conj
  | fuel + 1, true :: true :: rest => binary (formula fuel rest) (formula fuel) .disj
  | _ + 1, _ => (none, 1)

theorem unary_erasure (word : Word) : (unary word).1 = parseUnary word := by
  induction word with
  | nil => rfl
  | cons a tail ih =>
      cases a <;> simp [unary, parseUnary, ih, Option.map_eq_bind]

theorem formula_erasure (fuel : ℕ) (word : Word) :
    (formula fuel word).1 = parseFormula fuel word := by
  induction fuel generalizing word with
  | zero => rfl
  | succ fuel ih =>
      cases word with
      | nil => rfl
      | cons a tail =>
          cases tail with
          | nil => cases a <;> rfl
          | cons b tail =>
              cases a <;> cases b
              · simp [formula, lift, unary_erasure, parseFormula, Option.map_eq_bind]
              · simp [formula, lift, ih, parseFormula, Option.map_eq_bind]
              · simp only [formula, binary, ih]
                cases h : parseFormula fuel tail with
                | none => simp [parseFormula, h]
                | some v =>
                    rcases v with ⟨f, rest⟩
                    simp [parseFormula, h, ih, Option.map_eq_bind]
              · simp only [formula, binary, ih]
                cases h : parseFormula fuel tail with
                | none => simp [parseFormula, h]
                | some v =>
                    rcases v with ⟨f, rest⟩
                    simp [parseFormula, h, ih, Option.map_eq_bind]

/-- Successful calls pay for their own consumed input; failure can pay one
extra terminal call. This potential accounts for the second child of a binary
constructor without an exponential bound in the recursion fuel. -/
def Within (word : Word) (r : Meter α) : Prop :=
  r.2 ≤ word.length + 1 ∧
  ∀ a rest, r.1 = some (a, rest) → r.2 + rest.length ≤ word.length

theorem unary_within (word : Word) : Within word (unary word) := by
  induction word with
  | nil => simp [Within, unary]
  | cons a tail ih =>
      rcases ih with ⟨hi, hs⟩
      cases a with
      | false => simp [Within, unary, Nat.add_comm]
      | true =>
          constructor
          · simpa [unary] using Nat.add_le_add_right hi 1
          · intro n rest h
            cases hp : (unary tail).1 with
            | none => simp [unary, hp] at h
            | some v =>
                rcases v with ⟨k, r⟩
                simp [unary, hp] at h
                rcases h with ⟨rfl, rfl⟩
                have hh := hs k r hp
                simp only [unary, List.length_cons]
                omega

theorem lift_within (a b : Bool) (word : Word) (r : Meter α) (f : α → β)
    (h : Within word r) : Within (a :: b :: word) (lift r f) := by
  rcases h with ⟨hi, hs⟩
  constructor
  · simp only [lift, List.length_cons]
    omega
  · intro y rest he
    cases hp : r.1 with
    | none => simp [lift, hp] at he
    | some v =>
        rcases v with ⟨x, tail⟩
        simp [lift, hp] at he
        rcases he with ⟨he, rfl⟩
        have hh := hs x tail hp
        simp only [lift, List.length_cons]
        omega

theorem binary_within (a b : Bool) (word : Word) (r : Meter Formula)
    (next : Word → Meter Formula) (op : Formula → Formula → Formula)
    (h : Within word r) (hn : ∀ tail, Within tail (next tail)) :
    Within (a :: b :: word) (binary r next op) := by
  rcases h with ⟨hi, hs⟩
  cases hp : r.1 with
  | none =>
      simp only [binary, hp, Within, List.length_cons]
      constructor
      · omega
      · simp
  | some v =>
      rcases v with ⟨f, tail⟩
      have hh := hs f tail hp
      rcases hn tail with ⟨hni, hns⟩
      constructor
      · simp only [binary, hp, List.length_cons]
        omega
      · intro y rest he
        cases hq : (next tail).1 with
        | none => simp [binary, hp, hq] at he
        | some v =>
            rcases v with ⟨g, tail'⟩
            simp [binary, hp, hq] at he
            rcases he with ⟨he, rfl⟩
            have hh' := hns g tail' hq
            simp only [binary, hp, List.length_cons]
            omega

theorem formula_within (fuel : ℕ) (word : Word) : Within word (formula fuel word) := by
  induction fuel generalizing word with
  | zero => simp [Within, formula]
  | succ fuel ih =>
      cases word with
      | nil => simp [Within, formula]
      | cons a tail =>
          cases tail with
          | nil => cases a <;> simp [Within, formula]
          | cons b tail =>
              cases a <;> cases b
              · exact lift_within false false tail (unary tail) Formula.var (unary_within tail)
              · exact lift_within false true tail (formula fuel tail) Formula.neg (ih tail)
              · exact binary_within true false tail (formula fuel tail) (formula fuel) .conj (ih tail) ih
              · exact binary_within true true tail (formula fuel tail) (formula fuel) .disj (ih tail) ih

/-- Linear call count for all inputs, including malformed inputs and all fuel values. -/
theorem formula_calls_le (fuel : ℕ) (word : Word) :
    (formula fuel word).2 ≤ word.length + 1 := (formula_within fuel word).1

end Complexity.ParserCost

#print axioms Complexity.ParserCost.formula_erasure
#print axioms Complexity.ParserCost.formula_calls_le
