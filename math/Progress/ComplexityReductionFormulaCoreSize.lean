import ComplexityReductionFormulaCore
import ComplexityReductionFormulaSize

/-! Actual serialized-size bounds for the full computation core. Alphabet and
program coefficients are fixed for the machine. The final theorem substitutes
the concrete packed variable addresses, retaining their unary encoding cost. -/
namespace Complexity.Reduction
noncomputable section

private theorem corePolynomialScale (a b c d H V : ℕ) :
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

def configValidityBound (registers labels tapes H M V : ℕ) : ℕ :=
  ((registers + 1)^2 + (labels + 1)^2) * (V + 15) +
    tapes * (H * ((M + 1)^2 * (V + 15) + 2 * V + 14) + 24) + 14

def configValidityCoefficient {tm : Turing.FinTM2} (v : Vocabulary tm) (M : ℕ) : ℕ :=
  configValidityBound v.registers v.labels v.tapes 1 M 1

theorem configValidity_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (p : ConfigVars v H) (M V : ℕ) (hs : ∀ k, v.symbols k ≤ M)
    (hp : ConfigVarsBound p V) :
    (configValidity v p).encode.length ≤
      configValidityBound v.registers v.labels v.tapes H M V := by
  classical
  have hr := oneHot_encoded_bound (List.ofFn p.register) V (by simpa using hp.1)
  have hl := oneHot_encoded_bound (List.ofFn p.label) V (by simpa using hp.2.1)
  have ht := allFin_encoded_bound
    (fun j => rowValidityGate (v.symbol (v.tape.symm j)) (p.tape (v.tape.symm j)))
    (H * ((M + 1)^2 * (V + 15) + 2 * V + 14) + 22) (by
      intro j
      have hh := rowValidityGate_encoded_bound (v.symbol (v.tape.symm j))
        (p.tape (v.tape.symm j)) V (hp.2.2 (v.tape.symm j))
      apply hh.trans
      gcongr
      exact hs _)
  simp only [List.length_ofFn] at hr hl
  simp only [configValidity, conj_encoded_length]
  dsimp [configValidityBound]
  nlinarith

theorem configValidity_polynomial_size {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (p : ConfigVars v H) (M V : ℕ) (hs : ∀ k, v.symbols k ≤ M)
    (hp : ConfigVarsBound p V) :
    (configValidity v p).encode.length ≤
      configValidityCoefficient v M * ((H + 1) * (V + 1)) := by
  apply (configValidity_encoded_bound v p M V hs hp).trans
  convert corePolynomialScale (v.tapes * ((M + 1)^2 + 2))
    (v.tapes * (15 * (M + 1)^2 + 14))
    ((v.registers + 1)^2 + (v.labels + 1)^2)
    (15 * ((v.registers + 1)^2 + (v.labels + 1)^2) + 24 * v.tapes + 14) H V using 1 <;>
    dsimp [configValidityCoefficient, configValidityBound] <;> ring

/-- The maximum is over the original fixed program labels, never over bounded
configurations or possible stack contents. -/
def machineStatementCoefficient {tm : Turing.FinTM2} (v : Vocabulary tm) (M : ℕ) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => statementFormulaCoefficient v M (tm.m l))

theorem statementCoefficient_le_machine {tm : Turing.FinTM2} (v : Vocabulary tm)
    (M : ℕ) (l : tm.Λ) :
    statementFormulaCoefficient v M (tm.m l) ≤ machineStatementCoefficient v M := by
  letI := tm.ΛFin
  exact Finset.le_sup (f := fun l : tm.Λ => statementFormulaCoefficient v M (tm.m l))
    (Finset.mem_univ l)

def transitionBodyCoefficient {tm : Turing.FinTM2} (v : Vocabulary tm) (M : ℕ) : ℕ :=
  primitiveFormulaBound v.registers v.tapes 1 M 1 + machineStatementCoefficient v M

def transitionFormulaCoefficient {tm : Turing.FinTM2} (v : Vocabulary tm) (M : ℕ) : ℕ :=
  v.labels * (transitionBodyCoefficient v M + 8) + 10

theorem transitionFormula_polynomial_size {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (old out base M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M) (hv : ∀ i, ConfigVarsBound (vars i) V) :
    (transitionFormula v vars old out base).encode.length ≤
      transitionFormulaCoefficient v M * ((H + 1) * (V + 1)) := by
  have hb : ∀ i : Fin v.labels,
      (match v.label.symm i with
      | none => terminalPrimitive v (vars old) (vars out) (fun _ => none)
      | some l => statementFormula v vars (tm.m l) old out base).encode.length ≤
        transitionBodyCoefficient v M * ((H + 1) * (V + 1)) := by
    intro i
    cases hi : v.label.symm i with
    | none =>
      have ht := terminalPrimitive_encoded_bound v (vars old) (vars out)
        (fun _ => none) M V hs (hv old) (hv out)
      have hc : 2 * registerFormulaBound v.registers V + copyTapesFormulaBound v.tapes H M V + 4 ≤
          primitiveFormulaBound v.registers v.tapes H M V := by
        dsimp [primitiveFormulaBound]
        omega
      have hh := (ht.trans hc).trans
        (primitiveFormulaBound_polynomial v.registers v.tapes H M V)
      exact hh.trans (Nat.mul_le_mul_right _ (by dsimp [transitionBodyCoefficient]; omega))
    | some l =>
      have hh := statementFormula_polynomial_size v vars (tm.m l) old out base M V hs hv
      have hc := statementCoefficient_le_machine v M l
      exact hh.trans (Nat.mul_le_mul_right _ (by dsimp [transitionBodyCoefficient]; omega))
  have hh := selectedFormula_encoded_bound (vars old).label _ V
    (transitionBodyCoefficient v M * ((H + 1) * (V + 1))) (hv old).2.1 hb
  have hV : V ≤ (H + 1) * (V + 1) := by nlinarith
  have h1 : 1 ≤ (H + 1) * (V + 1) := by nlinarith
  have hc : V + transitionBodyCoefficient v M * ((H + 1) * (V + 1)) + 7 ≤
      (transitionBodyCoefficient v M + 8) * ((H + 1) * (V + 1)) := by nlinarith
  have hm := Nat.mul_le_mul_left v.labels hc
  change (selectedFormula (vars old).label _).encode.length ≤ _
  calc
    _ ≤ v.labels * (V + transitionBodyCoefficient v M * ((H + 1) * (V + 1)) + 7) + 10 := hh
    _ ≤ v.labels * ((transitionBodyCoefficient v M + 8) * ((H + 1) * (V + 1))) +
        10 * ((H + 1) * (V + 1)) :=
      Nat.add_le_add hm (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 10 h1)
    _ = _ := by dsimp [transitionFormulaCoefficient]; ring

theorem coreFormula_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) (H T M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (hv : ∀ i, ConfigVarsBound (coreVars v H T i) V) :
    (coreFormula v H T).encode.length ≤
      tableauSlotCount T (machineSlots tm) *
        (configValidityCoefficient v M * ((H + 1) * (V + 1)) + 2) +
      T * (transitionFormulaCoefficient v M * ((H + 1) * (V + 1)) + 2) + 22 := by
  have hrows := allFin_encoded_bound
    (fun row : Fin (tableauSlotCount T (machineSlots tm)) => configValidity v
      (packedConfigVars v H (vocabularyWidth v)
        (registers_le_vocabularyWidth v) (labels_le_vocabularyWidth v)
        (symbols_le_vocabularyWidth v) row))
    (configValidityCoefficient v M * ((H + 1) * (V + 1))) (by
      intro row
      apply configValidity_polynomial_size v _ M V hs
      simpa only [coreVars, coreSlot_of_lt tm T row.val row.isLt] using hv row.val)
  have hsteps := allFin_encoded_bound
    (fun t : Fin T => transitionFormula v (coreVars v H T)
      t.val (t.val + 1) ((T + 1) + t.val * machineSlots tm))
    (transitionFormulaCoefficient v M * ((H + 1) * (V + 1)))
    (fun t => transitionFormula_polynomial_size v (coreVars v H T)
      t.val (t.val + 1) ((T + 1) + t.val * machineSlots tm) M V hs hv)
  simp only [coreFormula, conj_encoded_length]
  omega

namespace CoreSizeArithmetic

def rows (T s : ℕ) : ℕ := (T + 1) + T * s
def address (T s H t W : ℕ) : ℕ := rows T s * (2 + t * H) * W
def scale (T s H t W : ℕ) : ℕ := (H + 1) * (address T s H t W + 1)
def total (T s H t W c d : ℕ) : ℕ :=
  rows T s * (c * scale T s H t W + 2) +
    T * (d * scale T s H t W + 2) + 22
def coefficient (s t W c d : ℕ) : ℕ :=
  ((s + 1) * c + d) * ((s + 1) * (t + 2) * W + 1) + 2 * s + 26

theorem totalPolynomialBound (T s H t W c d : ℕ) :
    total T s H t W c d ≤ coefficient s t W c d * (T + 1)^2 * (H + 1)^2 := by
  let L := (s + 1) * (t + 2) * W
  let Z := (T + 1)^2 * (H + 1)^2
  have hn : rows T s ≤ (s + 1) * (T + 1) := by dsimp [rows]; nlinarith
  have hh : 2 + t * H ≤ (t + 2) * (H + 1) := by nlinarith
  have hv : address T s H t W ≤ L * (T + 1) * (H + 1) := by
    have h := Nat.mul_le_mul_right W (Nat.mul_le_mul hn hh)
    simpa only [address] using h.trans_eq (by dsimp [L]; ring)
  have hAB : 1 ≤ (T + 1) * (H + 1) := by nlinarith
  have hv1 : address T s H t W + 1 ≤ (L + 1) * (T + 1) * (H + 1) := by
    nlinarith only [hv, hAB]
  have hk : scale T s H t W ≤ (L + 1) * (T + 1) * (H + 1)^2 := by
    have h := Nat.mul_le_mul_left (H + 1) hv1
    simpa only [scale] using h.trans_eq (by ring)
  have hnk : rows T s * scale T s H t W ≤ (s + 1) * (L + 1) * Z := by
    exact (Nat.mul_le_mul hn hk).trans_eq (by dsimp [Z]; ring)
  have htk : T * scale T s H t W ≤ (L + 1) * Z := by
    exact (Nat.mul_le_mul (Nat.le_succ T) hk).trans_eq (by dsimp [Z]; ring)
  have hA : T + 1 ≤ Z := by
    have h1 : T + 1 ≤ (T + 1)^2 := by nlinarith
    have h2 : 1 ≤ (H + 1)^2 := by nlinarith
    apply h1.trans
    change (T + 1)^2 ≤ (T + 1)^2 * (H + 1)^2
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((T + 1)^2) h2
  have hZ : 1 ≤ Z := by omega
  have hnZ : rows T s ≤ (s + 1) * Z := hn.trans (Nat.mul_le_mul_left (s + 1) hA)
  have htZ : T ≤ Z := (Nat.le_succ T).trans hA
  calc
    total T s H t W c d =
      c * (rows T s * scale T s H t W) + d * (T * scale T s H t W) +
        2 * rows T s + 2 * T + 22 := by dsimp [total]; ring
    _ ≤ c * ((s + 1) * (L + 1) * Z) + d * ((L + 1) * Z) +
        2 * ((s + 1) * Z) + 2 * Z + 22 * Z :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left c hnk) (Nat.mul_le_mul_left d htk))
        (Nat.mul_le_mul_left 2 hnZ)) (Nat.mul_le_mul_left 2 htZ))
        (by simpa using Nat.mul_le_mul_left 22 hZ)
    _ = _ := by dsimp [L, Z, coefficient]; ring

end CoreSizeArithmetic

/-- A constant depending only on the fixed verifier vocabulary and program. -/
def coreFormulaCoefficient {tm : Turing.FinTM2} (v : Vocabulary tm) : ℕ :=
  CoreSizeArithmetic.coefficient (machineSlots tm) v.tapes (vocabularyWidth v)
    (configValidityCoefficient v (vocabularyWidth v))
    (transitionFormulaCoefficient v (vocabularyWidth v))

/-- The actual core Formula has polynomial serialized size after substituting
its real packed addresses; no hypothetical variable-name cost is suppressed. -/
theorem coreFormula_polynomial_size {tm : Turing.FinTM2} (v : Vocabulary tm) (H T : ℕ) :
    (coreFormula v H T).encode.length ≤
      coreFormulaCoefficient v * (T + 1)^2 * (H + 1)^2 := by
  have hh := coreFormula_encoded_bound v H T (vocabularyWidth v)
    (tableauSlotCount T (machineSlots tm) * (2 + v.tapes * H) * vocabularyWidth v)
    (symbols_le_vocabularyWidth v) (coreVars_bound v H T)
  apply hh.trans
  simpa only [CoreSizeArithmetic.total, CoreSizeArithmetic.rows, CoreSizeArithmetic.scale,
    CoreSizeArithmetic.address, coreFormulaCoefficient, tableauSlotCount] using
    CoreSizeArithmetic.totalPolynomialBound T (machineSlots tm) H v.tapes (vocabularyWidth v)
      (configValidityCoefficient v (vocabularyWidth v))
      (transitionFormulaCoefficient v (vocabularyWidth v))

end
end Complexity.Reduction

#print axioms Complexity.Reduction.configValidity_polynomial_size
#print axioms Complexity.Reduction.transitionFormula_polynomial_size
#print axioms Complexity.Reduction.coreFormula_encoded_bound

#print axioms Complexity.Reduction.coreFormula_polynomial_size
