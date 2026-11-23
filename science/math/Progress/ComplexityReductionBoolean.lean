import SAT

/-! Constructive Boolean gadgets in the exact SAT syntax used by Cook–Levin.
All bounds concern the actual binary encoding (including unary indices), not
an abstract gate count. These are components of the computation tableau. -/
namespace Complexity.Reduction

def top : Formula := .disj (.var 0) (.neg (.var 0))
def bottom : Formula := .conj (.var 0) (.neg (.var 0))
def implies (p q : Formula) : Formula := .disj (.neg p) q
def iffOf (p q : Formula) : Formula := .conj (implies p q) (implies q p)

@[simp] theorem eval_top (a : ℕ → Bool) : top.eval a = true := by
  cases h : a 0 <;> simp [top, Formula.eval, h]
@[simp] theorem eval_bottom (a : ℕ → Bool) : bottom.eval a = false := by
  cases h : a 0 <;> simp [bottom, Formula.eval, h]

theorem eval_implies (a : ℕ → Bool) (p q : Formula) :
    (implies p q).eval a = true ↔ (p.eval a = true → q.eval a = true) := by
  cases hp : p.eval a <;> cases hq : q.eval a <;> simp [implies, Formula.eval, hp, hq]

theorem eval_iffOf (a : ℕ → Bool) (p q : Formula) :
    (iffOf p q).eval a = true ↔ p.eval a = q.eval a := by
  cases hp : p.eval a <;> cases hq : q.eval a <;> simp [iffOf, implies, Formula.eval, hp, hq]

@[simp] theorem top_encoded_length : top.encode.length = 10 := by decide
@[simp] theorem bottom_encoded_length : bottom.encode.length = 10 := by decide

theorem implies_encoded_length (p q : Formula) :
    (implies p q).encode.length = p.encode.length + q.encode.length + 4 := by
  simp [implies, Formula.encode]

theorem iffOf_encoded_length (p q : Formula) :
    (iffOf p q).encode.length = 2 * p.encode.length + 2 * q.encode.length + 10 := by
  simp [iffOf, implies, Formula.encode]; omega

def allOf : List Formula → Formula
  | [] => top
  | p :: ps => .conj p (allOf ps)

def anyOf : List Formula → Formula
  | [] => bottom
  | p :: ps => .disj p (anyOf ps)

theorem eval_allOf (a : ℕ → Bool) (ps : List Formula) :
    (allOf ps).eval a = true ↔ ∀ p ∈ ps, p.eval a = true := by
  induction ps with
  | nil => simp [allOf]
  | cons p ps ih => simp [allOf, Formula.eval, ih]

theorem eval_anyOf (a : ℕ → Bool) (ps : List Formula) :
    (anyOf ps).eval a = true ↔ ∃ p ∈ ps, p.eval a = true := by
  induction ps with
  | nil => simp [anyOf]
  | cons p ps ih => simp [anyOf, Formula.eval, ih]

theorem eval_anyOf_false (a : ℕ → Bool) (ps : List Formula) :
    (anyOf ps).eval a = false ↔ ∀ p ∈ ps, p.eval a = false := by
  induction ps with
  | nil => simp [anyOf]
  | cons p ps ih => simp [anyOf, Formula.eval, ih]

/-- Sum of the literal encoded lengths; no implicit sharing is assumed. -/
def encodedSum (ps : List Formula) : ℕ := (ps.map (fun p => p.encode.length)).sum

theorem allOf_encoded_length (ps : List Formula) :
    (allOf ps).encode.length = encodedSum ps + 2 * ps.length + 10 := by
  induction ps with
  | nil => simp [allOf, encodedSum]
  | cons p ps ih =>
    simp only [allOf, Formula.encode, List.length_append, List.length_cons, List.length_nil]
    rw [ih]
    simp only [encodedSum, List.map_cons, List.sum_cons]
    omega

theorem anyOf_encoded_length (ps : List Formula) :
    (anyOf ps).encode.length = encodedSum ps + 2 * ps.length + 10 := by
  induction ps with
  | nil => simp [anyOf, encodedSum]
  | cons p ps ih =>
    simp only [anyOf, Formula.encode, List.length_append, List.length_cons, List.length_nil]
    rw [ih]
    simp only [encodedSum, List.map_cons, List.sum_cons]
    omega

theorem encodedSum_le (ps : List Formula) (B : ℕ)
    (h : ∀ p ∈ ps, p.encode.length ≤ B) : encodedSum ps ≤ ps.length * B := by
  induction ps with
  | nil => simp [encodedSum]
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [encodedSum, List.map_cons, List.sum_cons, List.length_cons]
    dsimp only [encodedSum] at ht
    nlinarith

theorem allOf_encoded_bound (ps : List Formula) (B : ℕ)
    (h : ∀ p ∈ ps, p.encode.length ≤ B) :
    (allOf ps).encode.length ≤ ps.length * (B + 2) + 10 := by
  rw [allOf_encoded_length]
  have hh := encodedSum_le ps B h
  nlinarith

theorem anyOf_encoded_bound (ps : List Formula) (B : ℕ)
    (h : ∀ p ∈ ps, p.encode.length ≤ B) :
    (anyOf ps).encode.length ≤ ps.length * (B + 2) + 10 := by
  rw [anyOf_encoded_length]
  have hh := encodedSum_le ps B h
  nlinarith

/-- Exactly one listed formula is true. Each branch contains only one recursive
oneOf call; the repeated disjunction contributes quadratic, not exponential,
encoded size. Repeated variables are counted as repeated occurrences. -/
def oneOf : List Formula → Formula
  | [] => bottom
  | p :: ps => .disj (.conj p (.neg (anyOf ps))) (.conj (.neg p) (oneOf ps))

theorem countP_eval_zero (a : ℕ → Bool) (ps : List Formula) :
    ps.countP (fun p => p.eval a) = 0 ↔ ∀ p ∈ ps, p.eval a = false := by
  induction ps with
  | nil => simp
  | cons p ps ih => cases hp : p.eval a <;> simp [hp, ih]

theorem eval_oneOf (a : ℕ → Bool) (ps : List Formula) :
    (oneOf ps).eval a = true ↔ ps.countP (fun p => p.eval a) = 1 := by
  induction ps with
  | nil => simp [oneOf]
  | cons p ps ih =>
    cases hp : p.eval a
    · simp [oneOf, Formula.eval, hp, ih]
    · simp [oneOf, Formula.eval, hp, eval_anyOf_false]

theorem oneOf_encoded_bound (ps : List Formula) (B : ℕ)
    (h : ∀ p ∈ ps, p.encode.length ≤ B) :
    (oneOf ps).encode.length ≤ (ps.length + 1)^2 * (B + 12) := by
  induction ps with
  | nil => simp [oneOf]
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    have ha := anyOf_encoded_bound ps B (fun q hq => h q (by simp [hq]))
    simp only [oneOf, Formula.encode, List.length_append, List.length_cons, List.length_nil]
    nlinarith [Nat.zero_le (ps.length * B)]

/-- A concrete one-hot constraint over the specified variable indices. -/
def oneHot (indices : List ℕ) : Formula := oneOf (indices.map Formula.var)

theorem eval_oneHot (a : ℕ → Bool) (indices : List ℕ) :
    (oneHot indices).eval a = true ↔ indices.countP a = 1 := by
  simp only [oneHot, eval_oneOf, List.countP_map, Function.comp_def, Formula.eval]

theorem oneHot_encoded_bound (indices : List ℕ) (V : ℕ)
    (h : ∀ i ∈ indices, i ≤ V) :
    (oneHot indices).encode.length ≤ (indices.length + 1)^2 * (V + 15) := by
  have hh := oneOf_encoded_bound (indices.map Formula.var) (V + 3) (by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hb := h i hi
    simp [Formula.encode]
    omega)
  simpa [oneHot, Nat.add_assoc] using hh

def allFin {n : ℕ} (p : Fin n → Formula) : Formula := allOf (List.ofFn p)
def anyFin {n : ℕ} (p : Fin n → Formula) : Formula := anyOf (List.ofFn p)

theorem eval_allFin {n : ℕ} (a : ℕ → Bool) (p : Fin n → Formula) :
    (allFin p).eval a = true ↔ ∀ i, (p i).eval a = true := by
  simp [allFin, eval_allOf]

theorem eval_anyFin {n : ℕ} (a : ℕ → Bool) (p : Fin n → Formula) :
    (anyFin p).eval a = true ↔ ∃ i, (p i).eval a = true := by
  simp [anyFin, eval_anyOf]

theorem allFin_encoded_bound {n : ℕ} (p : Fin n → Formula) (B : ℕ)
    (h : ∀ i, (p i).encode.length ≤ B) :
    (allFin p).encode.length ≤ n * (B + 2) + 10 := by
  simpa [allFin] using allOf_encoded_bound (List.ofFn p) B (by simpa using h)

theorem anyFin_encoded_bound {n : ℕ} (p : Fin n → Formula) (B : ℕ)
    (h : ∀ i, (p i).encode.length ≤ B) :
    (anyFin p).encode.length ≤ n * (B + 2) + 10 := by
  simpa [anyFin] using anyOf_encoded_bound (List.ofFn p) B (by simpa using h)

end Complexity.Reduction

#print axioms Complexity.Reduction.eval_iffOf
#print axioms Complexity.Reduction.eval_allOf
#print axioms Complexity.Reduction.eval_anyOf
#print axioms Complexity.Reduction.eval_oneHot
#print axioms Complexity.Reduction.oneHot_encoded_bound
#print axioms Complexity.Reduction.allFin_encoded_bound
