import ComplexityReductionPrimitives

/-! Actual encoded-size bounds for gates on all fields of an original finite
TM2 machine. Machine alphabet sizes are constants; H is stack capacity and V
bounds the allocated propositional addresses, including their unary encoding. -/
namespace Complexity.Reduction
noncomputable section

/-- A measurable allocation bound on all fields of a configuration. -/
def ConfigVarsBound {tm : Turing.FinTM2} {v : Vocabulary tm} {H : ℕ}
    (p : ConfigVars v H) (V : ℕ) : Prop :=
  (∀ i, p.register i ≤ V) ∧ (∀ i, p.label i ≤ V) ∧
    ∀ k i s, p.tape k i s ≤ V

/-- Polynomial bound for the exact encoded copy formula on one stack. -/
def stackFormulaBound (H M V : ℕ) : ℕ := H * (M * (4 * V + 24) + 12) + 10

def registerFormulaBound (registers V : ℕ) : ℕ := registers * (2 * V + 10) + 10

def copyTapesFormulaBound (tapes H M V : ℕ) : ℕ :=
  tapes * (stackFormulaBound H M V + 2) + 10

theorem selectedFormula_encoded_bound {n : ℕ} (p : Fin n → ℕ)
    (body : Fin n → Formula) (V B : ℕ)
    (hp : ∀ i, p i ≤ V) (hb : ∀ i, (body i).encode.length ≤ B) :
    (selectedFormula p body).encode.length ≤ n * (V + B + 7) + 10 := by
  apply anyFin_encoded_bound _ (V + B + 5)
  intro i
  rw [conj_encoded_length]
  have hi := hp i
  have hbi := hb i
  simp only [Formula.encode, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

theorem registerGate_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (f : tm.σ → tm.σ) (V : ℕ)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (registerGate v old new f).encode.length ≤ registerFormulaBound v.registers V := by
  have hh := selectedFormula_encoded_bound old.register
    (fun i => .var (new.register (v.register (f (v.register.symm i))))) V (V + 3)
    ho.1 (by
      intro i
      have hi := hn.1 (v.register (f (v.register.symm i)))
      simp only [Formula.encode, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      omega)
  simpa only [registerGate, registerFormulaBound,
    show V + (V + 3) + 7 = 2 * V + 10 by omega] using hh

theorem config_copyGate_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (copyGate (old.tape k) (new.tape k)).encode.length ≤ stackFormulaBound H M V := by
  have hh := copyGate_encoded_bound (old.tape k) (new.tape k) V (ho.2.2 k) (hn.2.2 k)
  have hm := Nat.mul_le_mul_right (4 * V + 24) (hs k)
  have hm' := Nat.mul_le_mul_left H (Nat.add_le_add_right hm 12)
  dsimp [stackFormulaBound]
  omega

theorem copyTapesGate_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (copyTapesGate v old new).encode.length ≤ copyTapesFormulaBound v.tapes H M V := by
  exact allFin_encoded_bound _ _
    (fun j => config_copyGate_encoded_bound v old new (v.tape.symm j) M V hs ho hn)

theorem otherTapesGate_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (otherTapesGate v old new k).encode.length ≤ copyTapesFormulaBound v.tapes H M V := by
  classical
  apply allFin_encoded_bound _ (stackFormulaBound H M V)
  intro j
  by_cases hj : v.tape.symm j = k
  · simp only [hj, if_true, top_encoded_length]
    simp [stackFormulaBound]
  · simp only [hj, if_false]
    exact config_copyGate_encoded_bound v old new (v.tape.symm j) M V hs ho hn

theorem loadPrimitive_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (f : tm.σ → tm.σ) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (loadPrimitive v old new f).encode.length ≤
      registerFormulaBound v.registers V + copyTapesFormulaBound v.tapes H M V + 2 := by
  have hr := registerGate_encoded_bound v old new f V ho hn
  have ht := copyTapesGate_encoded_bound v old new M V hs ho hn
  simp only [loadPrimitive, conj_encoded_length]
  omega

theorem config_pushGate_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (x : tm.Γ k) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (pushGate (v.symbol k) x (old.tape k) (new.tape k)).encode.length ≤
      stackFormulaBound H M V + 2 * V + 14 := by
  classical
  have hh := pushGate_encoded_bound (v.symbol k) x (old.tape k) (new.tape k)
    V (ho.2.2 k) (hn.2.2 k)
  have hm := Nat.mul_le_mul_right (4 * V + 24) (hs k)
  have hm' := Nat.mul_le_mul_left H (Nat.add_le_add_right hm 12)
  dsimp [stackFormulaBound]
  omega

theorem pushPrimitive_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (f : tm.σ → tm.Γ k) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (pushPrimitive v old new k f).encode.length ≤
      registerFormulaBound v.registers V +
      v.registers * (stackFormulaBound H M V + 3 * V + 21) +
      copyTapesFormulaBound v.tapes H M V + 14 := by
  have hr := registerGate_encoded_bound v old new id V ho hn
  have ht := otherTapesGate_encoded_bound v old new k M V hs ho hn
  have hp := selectedFormula_encoded_bound old.register
    (fun i => pushGate (v.symbol k) (f (v.register.symm i)) (old.tape k) (new.tape k))
    V (stackFormulaBound H M V + 2 * V + 14) ho.1
    (fun i => config_pushGate_encoded_bound v old new k (f (v.register.symm i)) M V hs ho hn)
  simp only [pushPrimitive, conj_encoded_length]
  nlinarith

theorem terminalPrimitive_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (label : tm.σ → Option tm.Λ) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (terminalPrimitive v old new label).encode.length ≤
      2 * registerFormulaBound v.registers V + copyTapesFormulaBound v.tapes H M V + 4 := by
  have hl := loadPrimitive_encoded_bound v old new id M V hs ho hn
  have ht := selectedFormula_encoded_bound old.register
    (fun i => .var (new.label (v.label (label (v.register.symm i))))) V (V + 3)
    ho.1 (by
      intro i
      have hi := hn.2.1 (v.label (label (v.register.symm i)))
      simp only [Formula.encode, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      omega)
  simp only [terminalPrimitive, conj_encoded_length]
  dsimp [registerFormulaBound] at *
  nlinarith

def readRegisterFormulaBound (registers M V : ℕ) : ℕ :=
  registers * (M * (2 * V + 10) + V + 17) + 10

theorem headFormula_encoded_bound {α : Type} {M H : ℕ}
    (e : Option α ≃ Fin M) (body : Option α → Formula)
    (p : Fin H → Fin M → ℕ) (V B : ℕ)
    (hp : ∀ i s, p i s ≤ V) (hb : ∀ x, (body x).encode.length ≤ B) :
    (headFormula e body p).encode.length ≤ M * (V + B + 7) + 10 := by
  cases H with
  | zero =>
    have hM : 1 ≤ M := by have hh := (e none).isLt; omega
    have hh := Nat.mul_le_mul_right (V + B + 7) hM
    have hh' := hb none
    simp only [headFormula]
    omega
  | succ H => exact selectedFormula_encoded_bound _ _ V B (hp 0) (fun s => hb (e.symm s))

theorem readRegisterGate_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (readRegisterGate v old new k f).encode.length ≤
      readRegisterFormulaBound v.registers M V := by
  have ht := selectedFormula_encoded_bound old.register
    (fun i => headFormula (v.symbol k)
      (fun symbol => .var (new.register (v.register (f (v.register.symm i) symbol))))
      (old.tape k)) V (M * (2 * V + 10) + 10) ho.1 (by
        intro i
        have hh := headFormula_encoded_bound (v.symbol k)
          (fun symbol => .var (new.register (v.register (f (v.register.symm i) symbol))))
          (old.tape k) V (V + 3) (ho.2.2 k) (by
            intro x
            have hi := hn.1 (v.register (f (v.register.symm i) x))
            simp only [Formula.encode, List.length_append, List.length_cons, List.length_nil,
              List.length_replicate]
            omega)
        have hm := Nat.mul_le_mul_right (2 * V + 10) (hs k)
        nlinarith)
  simpa only [readRegisterGate, readRegisterFormulaBound,
    show V + (M * (2 * V + 10) + 10) + 7 = M * (2 * V + 10) + V + 17 by omega] using ht

theorem peekPrimitive_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (peekPrimitive v old new k f).encode.length ≤
      readRegisterFormulaBound v.registers M V + copyTapesFormulaBound v.tapes H M V + 2 := by
  have hr := readRegisterGate_encoded_bound v old new k f M V hs ho hn
  have ht := copyTapesGate_encoded_bound v old new M V hs ho hn
  simp only [peekPrimitive, conj_encoded_length]
  omega

theorem config_popGate_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (popGate (v.symbol k) (old.tape k) (new.tape k)).encode.length ≤
      stackFormulaBound H M V + V + 10 := by
  classical
  have hh := popGate_encoded_bound (v.symbol k) (old.tape k) (new.tape k)
    V (ho.2.2 k) (hn.2.2 k)
  have hm := Nat.mul_le_mul_right (4 * V + 24) (hs k)
  have hm' := Nat.mul_le_mul_left H (Nat.add_le_add_right hm 12)
  dsimp [stackFormulaBound]
  omega

theorem popPrimitive_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) (M V : ℕ)
    (hs : ∀ k, v.symbols k ≤ M)
    (ho : ConfigVarsBound old V) (hn : ConfigVarsBound new V) :
    (popPrimitive v old new k f).encode.length ≤
      readRegisterFormulaBound v.registers M V + stackFormulaBound H M V +
        copyTapesFormulaBound v.tapes H M V + V + 14 := by
  have hr := readRegisterGate_encoded_bound v old new k f M V hs ho hn
  have hp := config_popGate_encoded_bound v old new k M V hs ho hn
  have ht := otherTapesGate_encoded_bound v old new k M V hs ho hn
  simp only [popPrimitive, conj_encoded_length]
  omega

theorem branchPrimitive_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old : ConfigVars v H) (test : tm.σ → Bool) (V : ℕ)
    (ho : ConfigVarsBound old V) :
    (branchPrimitive v old test).encode.length ≤ v.registers * (V + 17) + 10 := by
  apply selectedFormula_encoded_bound _ _ V 10 ho.1
  intro i
  cases h : test (v.register.symm i) <;> simp [h]

end
end Complexity.Reduction

#print axioms Complexity.Reduction.selectedFormula_encoded_bound
#print axioms Complexity.Reduction.loadPrimitive_encoded_bound
#print axioms Complexity.Reduction.pushPrimitive_encoded_bound
#print axioms Complexity.Reduction.terminalPrimitive_encoded_bound

#print axioms Complexity.Reduction.peekPrimitive_encoded_bound
#print axioms Complexity.Reduction.popPrimitive_encoded_bound
#print axioms Complexity.Reduction.branchPrimitive_encoded_bound
