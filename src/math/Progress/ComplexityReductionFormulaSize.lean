import ComplexityReductionStatement
import ComplexityReductionPrimitiveBounds

/-! The serialized size of the recursive compiler is polynomial in stack
capacity and propositional address bound. Its coefficient depends only on the
fixed machine alphabets and statement syntax. Both branch arms are counted. -/
namespace Complexity.Reduction
open Turing.TM2
noncomputable section

/-- Fixed syntactic weight, counting both arms of every branch. -/
def statementWeight {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → ℕ
  | .push _ _ next => 1 + statementWeight next
  | .peek _ _ next => 1 + statementWeight next
  | .pop _ _ next => 1 + statementWeight next
  | .load _ next => 1 + statementWeight next
  | .branch _ yes no => 1 + statementWeight yes + statementWeight no
  | .goto _ => 1
  | .halt => 1

/-- A deliberately coarse sum of the proved primitive encoding bounds.
This includes the syntax nodes added by the recursive compiler. -/
def primitiveFormulaBound (registers tapes H M V : ℕ) : ℕ :=
  let S := stackFormulaBound H M V
  let R := registerFormulaBound registers V
  let C := copyTapesFormulaBound tapes H M V
  let D := readRegisterFormulaBound registers M V
  (R + registers * (S + 3 * V + 21) + C + 16) +
  (D + C + 4) + (D + S + C + V + 16) + (R + C + 4) +
  (2 * R + C + 4) + (2 * (registers * (V + 17) + 10) + 8)

theorem statementSlots_le_weight {K : Type} {Γ : K → Type} {Λ σ : Type}
    (q : Stmt Γ Λ σ) : statementSlots q ≤ statementWeight q := by
  induction q <;> simp_all only [statementSlots, statementWeight] <;> omega

theorem statementFormula_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (q : Stmt tm.Γ tm.Λ tm.σ)
    (old out base M V : ℕ) (hs : ∀ k, v.symbols k ≤ M)
    (hv : ∀ i, ConfigVarsBound (vars i) V) :
    (statementFormula v vars q old out base).encode.length ≤
      statementWeight q * primitiveFormulaBound v.registers v.tapes H M V := by
  induction q generalizing old out base with
  | push k f next ih =>
    have hb := pushPrimitive_encoded_bound v (vars old) (vars base) k f M V hs (hv old) (hv base)
    have hn := ih base out (base + 1)
    have hc : registerFormulaBound v.registers V +
        v.registers * (stackFormulaBound H M V + 3 * V + 21) +
        copyTapesFormulaBound v.tapes H M V + 16 ≤
        primitiveFormulaBound v.registers v.tapes H M V := by
      dsimp [primitiveFormulaBound]
      omega
    simp only [statementFormula, conj_encoded_length, statementWeight]
    nlinarith
  | peek k f next ih =>
    have hb := peekPrimitive_encoded_bound v (vars old) (vars base) k f M V hs (hv old) (hv base)
    have hn := ih base out (base + 1)
    have hc : readRegisterFormulaBound v.registers M V +
        copyTapesFormulaBound v.tapes H M V + 4 ≤
        primitiveFormulaBound v.registers v.tapes H M V := by
      dsimp [primitiveFormulaBound]
      omega
    simp only [statementFormula, conj_encoded_length, statementWeight]
    nlinarith
  | pop k f next ih =>
    have hb := popPrimitive_encoded_bound v (vars old) (vars base) k f M V hs (hv old) (hv base)
    have hn := ih base out (base + 1)
    have hc : readRegisterFormulaBound v.registers M V + stackFormulaBound H M V +
        copyTapesFormulaBound v.tapes H M V + V + 16 ≤
        primitiveFormulaBound v.registers v.tapes H M V := by
      dsimp [primitiveFormulaBound]
      omega
    simp only [statementFormula, conj_encoded_length, statementWeight]
    nlinarith
  | load f next ih =>
    have hb := loadPrimitive_encoded_bound v (vars old) (vars base) f M V hs (hv old) (hv base)
    have hn := ih base out (base + 1)
    have hc : registerFormulaBound v.registers V + copyTapesFormulaBound v.tapes H M V + 4 ≤
        primitiveFormulaBound v.registers v.tapes H M V := by
      dsimp [primitiveFormulaBound]
      omega
    simp only [statementFormula, conj_encoded_length, statementWeight]
    nlinarith
  | branch test yes no ihy ihn =>
    have hb := branchPrimitive_encoded_bound v (vars old) test V (hv old)
    have hy := ihy old out base
    have hn := ihn old out (base + statementSlots yes)
    have hc : 2 * (v.registers * (V + 17) + 10) + 8 ≤
        primitiveFormulaBound v.registers v.tapes H M V := by
      dsimp [primitiveFormulaBound]
      omega
    simp only [statementFormula, Formula.encode, List.length_append, List.length_cons,
      List.length_nil, statementWeight]
    nlinarith
  | goto target =>
    have hb := terminalPrimitive_encoded_bound v (vars old) (vars out)
      (fun state => some (target state)) M V hs (hv old) (hv out)
    have hc : 2 * registerFormulaBound v.registers V + copyTapesFormulaBound v.tapes H M V + 4 ≤
        primitiveFormulaBound v.registers v.tapes H M V := by
      dsimp [primitiveFormulaBound]
      omega
    simpa only [statementFormula, statementWeight, one_mul] using hb.trans hc
  | halt =>
    have hb := terminalPrimitive_encoded_bound v (vars old) (vars out)
      (fun _ => none) M V hs (hv old) (hv out)
    have hc : 2 * registerFormulaBound v.registers V + copyTapesFormulaBound v.tapes H M V + 4 ≤
        primitiveFormulaBound v.registers v.tapes H M V := by
      dsimp [primitiveFormulaBound]
      omega
    simpa only [statementFormula, statementWeight, one_mul] using hb.trans hc

private theorem polynomial_scale (a b c d H V : ℕ) :
    a * (H * V) + b * H + c * V + d ≤
      (a + b + c + d) * ((H + 1) * (V + 1)) := by
  have hHV : H * V ≤ (H + 1) * (V + 1) := by nlinarith
  have hH : H ≤ (H + 1) * (V + 1) := by nlinarith
  have hV : V ≤ (H + 1) * (V + 1) := by nlinarith
  have h1 : 1 ≤ (H + 1) * (V + 1) := by nlinarith
  calc
    a * (H * V) + b * H + c * V + d ≤
        a * ((H + 1) * (V + 1)) + b * ((H + 1) * (V + 1)) +
          c * ((H + 1) * (V + 1)) + d * ((H + 1) * (V + 1)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left a hHV) (Nat.mul_le_mul_left b hH))
        (Nat.mul_le_mul_left c hV)) (by simpa using Nat.mul_le_mul_left d h1)
    _ = _ := by ring

theorem primitiveFormulaBound_polynomial (registers tapes H M V : ℕ) :
    primitiveFormulaBound registers tapes H M V ≤
      primitiveFormulaBound registers tapes 1 M 1 * ((H + 1) * (V + 1)) := by
  convert polynomial_scale (4 * M * (registers + 1 + 5 * tapes))
    ((24 * M + 12) * (registers + 1 + 5 * tapes))
    (4 * registers * M + 15 * registers + 1)
    (20 * registers * M + 139 * registers + 60 * tapes + 192) H V using 1 <;>
    dsimp [primitiveFormulaBound, stackFormulaBound, registerFormulaBound,
      copyTapesFormulaBound, readRegisterFormulaBound] <;> ring

/-- This coefficient contains no capacity, allocated address, or input length. -/
def statementFormulaCoefficient {tm : Turing.FinTM2} (v : Vocabulary tm) (M : ℕ)
    (q : Stmt tm.Γ tm.Λ tm.σ) : ℕ :=
  statementWeight q * primitiveFormulaBound v.registers v.tapes 1 M 1

/-- Polynomial size of the actual recursive Formula encoding, including unary
variable indices. All fixed program structure is inside the coefficient. -/
theorem statementFormula_polynomial_size {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (q : Stmt tm.Γ tm.Λ tm.σ)
    (old out base M V : ℕ) (hs : ∀ k, v.symbols k ≤ M)
    (hv : ∀ i, ConfigVarsBound (vars i) V) :
    (statementFormula v vars q old out base).encode.length ≤
      statementFormulaCoefficient v M q * ((H + 1) * (V + 1)) := by
  apply (statementFormula_encoded_bound v vars q old out base M V hs hv).trans
  simpa only [statementFormulaCoefficient, Nat.mul_assoc] using
    Nat.mul_le_mul_left (statementWeight q)
      (primitiveFormulaBound_polynomial v.registers v.tapes H M V)

/-- Repeating the compiled transition formula T times adds only the expected
linear factor and the actual conjunction encoding overhead. -/
theorem statementInstances_polynomial_size {tm : Turing.FinTM2} (v : Vocabulary tm) {H T : ℕ}
    (vars : ℕ → ConfigVars v H) (q : Stmt tm.Γ tm.Λ tm.σ)
    (old out base : Fin T → ℕ) (M V : ℕ) (hs : ∀ k, v.symbols k ≤ M)
    (hv : ∀ i, ConfigVarsBound (vars i) V) :
    (allFin (fun t => statementFormula v vars q (old t) (out t) (base t))).encode.length ≤
      T * (statementFormulaCoefficient v M q * ((H + 1) * (V + 1)) + 2) + 10 := by
  exact allFin_encoded_bound _ _
    (fun t => statementFormula_polynomial_size v vars q (old t) (out t) (base t) M V hs hv)

end
end Complexity.Reduction

#print axioms Complexity.Reduction.statementSlots_le_weight
#print axioms Complexity.Reduction.statementFormula_encoded_bound

#print axioms Complexity.Reduction.statementFormula_polynomial_size
#print axioms Complexity.Reduction.statementInstances_polynomial_size
