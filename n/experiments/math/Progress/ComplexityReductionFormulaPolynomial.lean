import ComplexityReductionFormula
import ComplexityReductionFormulaCoreSize

/-! An explicit natural-coefficient polynomial bounds the exact binary word
produced by the verified SAT reduction, including its initial and terminal
constraints and every unary variable address. This is an output-size theorem;
it does not assume or assert the remaining TM2 construction-time bound. -/
namespace Complexity.Reduction
noncomputable section

/-- The full macrostatement capacity from the concrete reduction is polynomial. -/
def reductionHeightPolynomial {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + bound + (verifierTimePolynomial machine bound + 1) *
    Polynomial.C (machinePushes machine.tm) + 1

theorem reductionHeightPolynomial_eval {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (n : ℕ) :
    (reductionHeightPolynomial machine bound).eval n = reductionHeight machine bound n := by
  simp [reductionHeightPolynomial, reductionHeight, verifierTimePolynomial_eval]

/-- The maximum packed variable address is itself an explicit polynomial. -/
def reductionAddressPolynomial {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (v : Vocabulary machine.tm) : Polynomial ℕ :=
  (verifierTimePolynomial machine bound + 1 +
      verifierTimePolynomial machine bound * Polynomial.C (machineSlots machine.tm)) *
    (2 + Polynomial.C v.tapes * reductionHeightPolynomial machine bound) *
    Polynomial.C (vocabularyWidth v)

theorem reductionAddressPolynomial_eval {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (v : Vocabulary machine.tm) (n : ℕ) :
    (reductionAddressPolynomial machine bound v).eval n =
      tableauSlotCount (machine.time.eval (n + bound.eval n)) (machineSlots machine.tm) *
        (2 + v.tapes * reductionHeight machine bound n) * vocabularyWidth v := by
  simp [reductionAddressPolynomial, verifierTimePolynomial_eval,
    reductionHeightPolynomial_eval, tableauSlotCount]

/-- Every coefficient is obtained from the given machine, vocabulary and
certificate polynomial. This is the bound for the actual serialized reduction. -/
def verifierReductionSizePolynomial {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (v : Vocabulary machine.tm) : Polynomial ℕ :=
  let T := verifierTimePolynomial machine bound
  let H := reductionHeightPolynomial machine bound
  let V := reductionAddressPolynomial machine bound v
  Polynomial.C (coreFormulaCoefficient v) * (T + 1)^2 * (H + 1)^2 +
    (Polynomial.C v.tapes * (H * (3 * V + 15) + 12) + 2 * V + 20) +
    (Polynomial.C v.tapes * (H * (V + 5) + 12) + 2 * V + 20) + 4

theorem verifierReductionSizePolynomial_eval {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (v : Vocabulary machine.tm) (n : ℕ) :
    (verifierReductionSizePolynomial machine bound v).eval n =
      let T := machine.time.eval (n + bound.eval n)
      let H := reductionHeight machine bound n
      let V := tableauSlotCount T (machineSlots machine.tm) *
        (2 + v.tapes * H) * vocabularyWidth v
      coreFormulaCoefficient v * (T + 1)^2 * (H + 1)^2 +
        (v.tapes * (H * (3 * V + 15) + 12) + 2 * V + 20) +
        (v.tapes * (H * (V + 5) + 12) + 2 * V + 20) + 4 := by
  simp [verifierReductionSizePolynomial, verifierTimePolynomial_eval,
    reductionHeightPolynomial_eval, reductionAddressPolynomial_eval]

/-- The original verifier's explicit SAT reduction has polynomial output size. -/
theorem verifierReduction_polynomial_size {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (v : Vocabulary machine.tm) (x : Word) :
    (verifierReduction machine bound v x).length ≤
      (verifierReductionSizePolynomial machine bound v).eval x.length := by
  let T := machine.time.eval (x.length + bound.eval x.length)
  let H := reductionHeight machine bound x.length
  let V := tableauSlotCount T (machineSlots machine.tm) *
    (2 + v.tapes * H) * vocabularyWidth v
  have hc := coreFormula_polynomial_size v H T
  have hi := initialFormula_encoded_bound machine v (coreVars v H T 0) x
    (bound.eval x.length) V (coreVars_bound v H T 0)
  have ht := fixedConfigFormula_encoded_bound v (coreVars v H T T)
    (Turing.haltList machine.tm (verifierOutput machine true)) V (coreVars_bound v H T T)
  change (Formula.conj (coreFormula v H T)
    (Formula.conj (initialFormula machine v (coreVars v H T 0) x (bound.eval x.length))
      (fixedConfigFormula v (coreVars v H T T)
        (Turing.haltList machine.tm (verifierOutput machine true))))).encode.length ≤ _
  simp only [conj_encoded_length]
  rw [verifierReductionSizePolynomial_eval]
  change _ ≤ coreFormulaCoefficient v * (T + 1)^2 * (H + 1)^2 +
    (v.tapes * (H * (3 * V + 15) + 12) + 2 * V + 20) +
    (v.tapes * (H * (V + 5) + 12) + 2 * V + 20) + 4
  omega

/-- The standard polynomial-size statement follows with the explicit witness. -/
theorem verifierReduction_has_polynomial_size {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (v : Vocabulary machine.tm) :
    ∃ p : Polynomial ℕ, ∀ x : Word,
      (verifierReduction machine bound v x).length ≤ p.eval x.length :=
  ⟨verifierReductionSizePolynomial machine bound v,
    verifierReduction_polynomial_size machine bound v⟩

end
end Complexity.Reduction

#print axioms Complexity.Reduction.reductionAddressPolynomial_eval
#print axioms Complexity.Reduction.verifierReduction_polynomial_size
#print axioms Complexity.Reduction.verifierReduction_has_polynomial_size
