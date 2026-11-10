import Definitions

/-! Actual stack-height bounds for arbitrary finite TM2 programs. A macrostep
may execute several primitive statements; the syntax of the fixed program
supplies its push bound. Bounded computation tableaux therefore need only a
linear number of stack cells in input length and machine time. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction

open Turing.TM2

/-- Maximum number of pushes on any branch of a finite macrostatement. -/
def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → ℕ
  | .push _ _ next => pushes next + 1
  | .peek _ _ next => pushes next
  | .pop _ _ next => pushes next
  | .load _ next => pushes next
  | .branch _ yes no => max (pushes yes) (pushes no)
  | .goto _ => 0
  | .halt => 0

/-- This counts real statement execution; pop/peek/load cannot increase stack
height, and a push increases only its own stack by one. -/
theorem stepAux_stack_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Stmt Γ Λ σ) (v : σ) (tapes : ∀ k, List (Γ k)) (k : K) :
    ((stepAux q v tapes).stk k).length ≤ (tapes k).length + pushes q := by
  induction q generalizing v tapes with
  | push j symbol next ih =>
      have h := ih v (Function.update tapes j (symbol v :: tapes j))
      by_cases hk : k = j
      · subst k
        simpa [stepAux, pushes, Nat.add_assoc, Nat.add_comm] using h
      · simpa [stepAux, pushes, hk, Nat.add_assoc] using h.trans (Nat.le_succ _)
  | peek j read next ih =>
      exact ih (read v (tapes j).head?) tapes
  | pop j read next ih =>
      have h := ih (read v (tapes j).head?) (Function.update tapes j (tapes j).tail)
      by_cases hk : k = j
      · subst k
        simp only [Function.update_self, List.length_tail] at h
        change ((stepAux next (read v (tapes j).head?)
          (Function.update tapes j (tapes j).tail)).stk j).length ≤ _
        simp only [pushes]
        omega
      · simpa [stepAux, pushes, hk] using h
  | load read next ih => exact ih (read v) tapes
  | branch test yes no ihy ihn =>
      cases ht : test v with
      | false =>
          have h := ihn v tapes
          simp only [stepAux, ht, Bool.cond_false, pushes]
          omega
      | true =>
          have h := ihy v tapes
          simp only [stepAux, ht, Bool.cond_true, pushes]
          omega
  | goto label => simp [stepAux, pushes]
  | halt => simp [stepAux, pushes]

/-- A machine-specific constant, computed from its finite instruction table. -/
noncomputable def machinePushes (tm : Turing.FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => pushes (tm.m l))

theorem pushes_le_machinePushes (tm : Turing.FinTM2) (label : tm.Λ) :
    pushes (tm.m label) ≤ machinePushes tm := by
  letI := tm.ΛFin
  exact Finset.le_sup (f := fun l : tm.Λ => pushes (tm.m l)) (Finset.mem_univ label)

/-- A single actual TM2 transition grows no stack by more than the fixed
program's maximum push count. -/
theorem step_stack_length (tm : Turing.FinTM2) {a b : tm.Cfg}
    (h : tm.step a = some b) (k : tm.K) :
    (b.stk k).length ≤ (a.stk k).length + machinePushes tm := by
  rcases a with ⟨label, v, tapes⟩
  cases label with
  | none => simp [Turing.FinTM2.step, step] at h
  | some label =>
      change some (stepAux (tm.m label) v tapes) = some b at h
      injection h with hb
      subst b
      exact (stepAux_stack_length (tm.m label) v tapes k).trans
        (Nat.add_le_add_left (pushes_le_machinePushes tm label) _)

private theorem iterate_none (tm : Turing.FinTM2) (n : ℕ) :
    (flip Option.bind tm.step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      change (flip Option.bind tm.step)^[n] none = none
      exact ih

/-- Every configuration actually reached after n transitions satisfies the
linear height bound, not only the terminal configuration. -/
theorem iterate_stack_length (tm : Turing.FinTM2) (n : ℕ) (a b : tm.Cfg)
    (h : (flip Option.bind tm.step)^[n] (some a) = some b) (k : tm.K) :
    (b.stk k).length ≤ (a.stk k).length + n * machinePushes tm := by
  induction n generalizing a b with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst b
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply] at h
      change (flip Option.bind tm.step)^[n] (tm.step a) = some b at h
      cases hs : tm.step a with
      | none => rw [hs, iterate_none] at h; contradiction
      | some mid =>
          have hm : (flip Option.bind tm.step)^[n] (some mid) = some b := by
            simpa only [hs] using h
          have hb := ih mid b hm
          have ha := step_stack_length tm hs k
          rw [Nat.succ_mul]
          omega

/-- Any bounded run has bounded tape heights. No alphabet cardinality,
oracle, or claimed polynomial compiler is used in this proof. -/
theorem run_stack_length (tm : Turing.FinTM2) {a b : tm.Cfg} {time : ℕ}
    (run : StateTransition.EvalsToInTime tm.step a (some b) time) (k : tm.K) :
    (b.stk k).length ≤ (a.stk k).length + time * machinePushes tm := by
  have h := iterate_stack_length tm run.steps a b run.evals_in_steps k
  exact h.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right (machinePushes tm) run.steps_le_m) _)

theorem initial_stack_length (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm input).stk k).length ≤ input.length := by
  by_cases hk : k = tm.k₀
  · subst k
    simp [Turing.initList]
  · simp [Turing.initList, hk]

/-- Uniform allocation bound for every actual tableau row in a T-step run. -/
theorem tableau_height (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    {n time : ℕ} (hn : n ≤ time) (row : tm.Cfg)
    (hrow : (flip Option.bind tm.step)^[n] (some (Turing.initList tm input)) = some row)
    (k : tm.K) :
    (row.stk k).length ≤ input.length + time * machinePushes tm := by
  have h := iterate_stack_length tm n (Turing.initList tm input) row hrow k
  exact h.trans (Nat.add_le_add (initial_stack_length tm input k)
    (Nat.mul_le_mul_right (machinePushes tm) hn))

/-- The height allocation is polynomial whenever the machine time bound is. -/
noncomputable def heightPolynomial (tm : Turing.FinTM2) (time : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + time * Polynomial.C (machinePushes tm)

theorem heightPolynomial_eval (tm : Turing.FinTM2) (time : Polynomial ℕ) (n : ℕ) :
    (heightPolynomial tm time).eval n = n + time.eval n * machinePushes tm := by
  simp [heightPolynomial]

end Complexity.Reduction

#print axioms Complexity.Reduction.stepAux_stack_length
#print axioms Complexity.Reduction.step_stack_length
#print axioms Complexity.Reduction.iterate_stack_length
#print axioms Complexity.Reduction.run_stack_length
#print axioms Complexity.Reduction.tableau_height
#print axioms Complexity.Reduction.heightPolynomial_eval
