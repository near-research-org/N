import ComplexityReductionBounds

/-! A finite tableau for the actual benchmark TM2 semantics. Padding keeps an
already halted configuration fixed. This convention gives exactly a fixed
number of rows while preserving the original bounded execution relation. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction

/-- One genuine macrostep, with halted configurations held fixed. -/
def paddedStep (tm : Turing.FinTM2) (c : tm.Cfg) : tm.Cfg :=
  (tm.step c).getD c

@[simp] theorem paddedStep_of_none (tm : Turing.FinTM2) (c : tm.Cfg)
    (h : tm.step c = none) : paddedStep tm c = c := by
  change (tm.step c).getD c = _
  rw [h]
  rfl

@[simp] theorem paddedStep_of_some (tm : Turing.FinTM2) (c d : tm.Cfg)
    (h : tm.step c = some d) : paddedStep tm c = d := by
  change (tm.step c).getD c = _
  rw [h]
  rfl

@[simp] theorem halt_step (tm : Turing.FinTM2) (output : List (tm.Γ tm.k₁)) :
    tm.step (Turing.haltList tm output) = none := rfl

private theorem bind_iterate_none (tm : Turing.FinTM2) (n : ℕ) :
    (flip Option.bind tm.step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      change (flip Option.bind tm.step)^[n] none = none
      exact ih

/-- Before termination, padded and ordinary executions agree exactly. -/
theorem padded_iterate_of_run (tm : Turing.FinTM2) (n : ℕ) (a b : tm.Cfg)
    (h : (flip Option.bind tm.step)^[n] (some a) = some b) :
    (paddedStep tm)^[n] a = b := by
  induction n generalizing a b with
  | zero => simpa using h
  | succ n ih =>
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip Option.bind tm.step)^[n] (tm.step a) = some b at h
      cases hs : tm.step a with
      | none => rw [hs, bind_iterate_none] at h; contradiction
      | some mid =>
          rw [paddedStep_of_some tm a mid hs]
          exact ih mid b (by simpa only [hs] using h)

/-- Fixed-horizon padded execution is equivalent to actual execution in at
most that many transitions, provided the requested endpoint is halted. -/
theorem padded_iterate_iff_run (tm : Turing.FinTM2) (time : ℕ) (a b : tm.Cfg)
    (halted : tm.step b = none) :
    (paddedStep tm)^[time] a = b ↔
      Nonempty (StateTransition.EvalsToInTime tm.step a (some b) time) := by
  constructor
  · intro h
    induction time generalizing a with
    | zero =>
        have hab : a = b := by simpa using h
        subst a
        exact ⟨StateTransition.EvalsToInTime.refl _ _⟩
    | succ time ih =>
        cases hs : tm.step a with
        | none =>
            have fixed : paddedStep tm a = a := paddedStep_of_none tm a hs
            have iter : (paddedStep tm)^[time + 1] a = a :=
              Function.IsFixedPt.iterate fixed _
            have hab := iter.symm.trans h
            subst a
            exact ⟨{ steps := 0, evals_in_steps := rfl, steps_le_m := Nat.zero_le _ }⟩
        | some mid =>
            have hm : (paddedStep tm)^[time] mid = b := by
              rw [Function.iterate_succ_apply, paddedStep_of_some tm a mid hs] at h
              exact h
            obtain ⟨run⟩ := ih mid hm
            exact ⟨{
              steps := run.steps + 1
              evals_in_steps := by
                rw [Function.iterate_succ_apply]
                change (flip Option.bind tm.step)^[run.steps] (tm.step a) = some b
                rw [hs]
                exact run.evals_in_steps
              steps_le_m := Nat.succ_le_succ run.steps_le_m }⟩
  · rintro ⟨run⟩
    have reached := padded_iterate_of_run tm run.steps a b run.evals_in_steps
    have fixed : paddedStep tm b = b := paddedStep_of_none tm b halted
    obtain ⟨extra, htime⟩ := Nat.exists_eq_add_of_le run.steps_le_m
    rw [htime, Nat.add_comm run.steps extra, Function.iterate_add_apply, reached]
    exact Function.IsFixedPt.iterate fixed extra

/-- Every row carries the actual finite control and the actual lists on all
stacks. The final Boolean encoding must faithfully represent these fields. -/
structure Tableau (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (time : ℕ) where
  row : Fin (time + 1) → tm.Cfg
  initial : row ⟨0, Nat.zero_lt_succ time⟩ = Turing.initList tm input
  terminal : row (Fin.last time) = Turing.haltList tm output
  next : ∀ i : Fin time, paddedStep tm (row i.castSucc) = row i.succ

namespace Tableau

theorem row_eq_iterate {tm : Turing.FinTM2} {input output time}
    (tableau : Tableau tm input output time) (n : ℕ) (hn : n ≤ time) :
    tableau.row ⟨n, Nat.lt_succ_of_le hn⟩ =
      (paddedStep tm)^[n] (Turing.initList tm input) := by
  induction n with
  | zero => exact tableau.initial
  | succ n ih =>
      have hn' : n < time := by omega
      have hstep := tableau.next ⟨n, hn'⟩
      have hi := ih (Nat.le_of_lt hn')
      rw [Function.iterate_succ_apply']
      exact hstep.symm.trans (congrArg (paddedStep tm) hi)

end Tableau

/-- The proposed finite tableau neither adds accepting runs nor loses any:
it is equivalent in both directions to the original bounded TM2 execution. -/
theorem tableau_iff_outputs (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (time : ℕ) :
    Nonempty (Tableau tm input output time) ↔
      Nonempty (Turing.TM2OutputsInTime tm input (some output) time) := by
  change Nonempty (Tableau tm input output time) ↔
    Nonempty (StateTransition.EvalsToInTime tm.step (Turing.initList tm input)
      (some (Turing.haltList tm output)) time)
  rw [← padded_iterate_iff_run tm time _ _ (halt_step tm output)]
  constructor
  · rintro ⟨tableau⟩
    exact (tableau.row_eq_iterate time le_rfl).symm.trans tableau.terminal
  · intro h
    exact ⟨{
      row := fun i => (paddedStep tm)^[i.val] (Turing.initList tm input)
      initial := rfl
      terminal := h
      next := fun i => (Function.iterate_succ_apply' _ _ _).symm }⟩

/-- Padding cannot grow a stack; the same actual-program push bound holds. -/
theorem padded_step_stack_length (tm : Turing.FinTM2) (a : tm.Cfg) (k : tm.K) :
    ((paddedStep tm a).stk k).length ≤ (a.stk k).length + machinePushes tm := by
  cases hs : tm.step a with
  | none => simp only [paddedStep_of_none tm a hs]; omega
  | some b => rw [paddedStep_of_some tm a b hs]; exact step_stack_length tm hs k

theorem padded_iterate_stack_length (tm : Turing.FinTM2) (n : ℕ)
    (a : tm.Cfg) (k : tm.K) :
    (((paddedStep tm)^[n] a).stk k).length ≤
      (a.stk k).length + n * machinePushes tm := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := padded_step_stack_length tm ((paddedStep tm)^[n] a) k
      rw [Nat.succ_mul]
      omega

/-- All rows, including padded terminal rows, fit the fixed polynomial cell
allocation. This uses actual statement execution rather than a size oracle. -/
theorem Tableau.height {tm : Turing.FinTM2} {input output time}
    (tableau : Tableau tm input output time) (i : Fin (time + 1)) (k : tm.K) :
    ((tableau.row i).stk k).length ≤ input.length + time * machinePushes tm := by
  have hn : i.val ≤ time := Nat.le_of_lt_succ i.isLt
  rw [show i = ⟨i.val, Nat.lt_succ_of_le hn⟩ from rfl, tableau.row_eq_iterate _ hn]
  exact (padded_iterate_stack_length tm i.val (Turing.initList tm input) k).trans
    (Nat.add_le_add (initial_stack_length tm input k)
      (Nat.mul_le_mul_right (machinePushes tm) hn))

end Complexity.Reduction

#print axioms Complexity.Reduction.tableau_iff_outputs
#print axioms Complexity.Reduction.Tableau.height
