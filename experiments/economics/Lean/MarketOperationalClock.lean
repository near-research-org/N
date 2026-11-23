import GeometryHistory
import IsomorphismProjection
import MarketOperationalChecker

/-!
Connect the executable source checker to FTN's existing history semantics.
The clock length is computed from the checker's selected operation counters,
not supplied as an external duration. This schedules the source work on FTN
but does not claim that the source program, input or bank is encoded in its
spin/force coordinates. The existing GeometryHistory uniqueness results apply.
-/
namespace Economics.OperationalClock
open Economics.Operational Benchmarks.Geometry

/-- The three counted source events which correspond directly to the original
Python checker. The Lean term-visit metric is intentionally not included:
canonical N1 placements have a different node encoding. This is a selected
operation metric, not a complete instruction count or elapsed seconds. -/
def selectedSourceWork (s : State) : Nat :=
  s.cost.sourceOperations

/-- Attach the source-derived cost clock using the existing FTN existence
construction. The machine's State is still supplied to this construction. -/
noncomputable def clockCheckedState {q : Nat} (χ : DirichletCharacter ℂ q)
    (s : State) : History :=
  Classical.choose (history_exists_at χ (selectedSourceWork s))

theorem checkedClock_allowed {q : Nat} (χ : DirichletCharacter ℂ q) (s : State) :
    N.Isomorphism χ (clockCheckedState χ s) :=
  (Classical.choose_spec (history_exists_at χ (selectedSourceWork s))).1

theorem checkedClock_exact_work {q : Nat} (χ : DirichletCharacter ℂ q) (s : State) :
    (clockCheckedState χ s).length = selectedSourceWork s :=
  (Classical.choose_spec (history_exists_at χ (selectedSourceWork s))).2

/-- An accepted concrete checker run yields both a source derivation and an
allowed FTN history with the exactly computed source-operation count. No
supplied soundness oracle or assumed economic prediction is used. -/
theorem accepted_check_clocked {rules : List (String × Rule)} {hyps : List Term}
    {conclusion : Term} {steps : List Step} {s : State}
    (h : check rules hyps conclusion steps = some s)
    {q : Nat} (χ : DirichletCharacter ℂ q) :
    Derivable rules hyps conclusion ∧
    N.Isomorphism χ (clockCheckedState χ s) ∧
    (clockCheckedState χ s).length = selectedSourceWork s :=
  ⟨check_sound h,checkedClock_allowed χ s,checkedClock_exact_work χ s⟩

/-- The clock length is the proved recurrence of the concrete source checker,
not an arbitrary work number attached to the program. -/
theorem accepted_clock_source_recurrence {rules : List (String × Rule)} {hyps : List Term}
    {conclusion : Term} {steps : List Step} {s : State}
    (h : check rules hyps conclusion steps = some s)
    {q : Nat} (χ : DirichletCharacter ℂ q) :
    (clockCheckedState χ s).length = certificateSourceOperations steps := by
  rw [checkedClock_exact_work]
  exact check_sourceOperations h

/-- The existing arithmetic projection applies to this actual reached clock.
It still reads the Möbius walk at the counted work, not a proof bank or profit. -/
theorem checkedClock_force {q : Nat} (χ : DirichletCharacter ℂ q) (s : State) :
    Benchmarks.Projection.storedForce (clockCheckedState χ s) =
      (N.tickForce (selectedSourceWork s) : Quaternion ℝ) := by
  rw [Benchmarks.Projection.storedForce_eq_tickForce (checkedClock_allowed χ s),
    checkedClock_exact_work]

/-- The source checker actually computes these states; no event counts are
entered as test expectations without executing the checker. -/
def bareChecked : State := (check tickRules [] target bareCertificate).get!
def bankedChecked : State := (check bankedRules [] target bankedCertificate).get!

/-- The banked example's receipt is itself checked before it is reused.
Thus its accepted one-line certificate derives from the original tick rules. -/
theorem banked_example_from_original_rules : Derivable tickRules [] target := by
  apply checked_bank_use_sound (rules := tickRules) (hyps := [])
    (receipt := target) (target := target) (receiptSteps := bareCertificate)
    (laterSteps := bankedCertificate) (receiptState := bareChecked)
    (laterState := bankedChecked) "bank.tick2"
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem bare_selected_work : selectedSourceWork bareChecked = 7 := by decide +kernel

theorem banked_selected_work : selectedSourceWork bankedChecked = 1 := by decide +kernel

theorem receipt_reuse_reduces_selected_checker_work :
    selectedSourceWork bankedChecked < selectedSourceWork bareChecked := by decide +kernel

theorem bare_clock_length {q : Nat} (χ : DirichletCharacter ℂ q) :
    (clockCheckedState χ bareChecked).length = 7 := by
  rw [checkedClock_exact_work,bare_selected_work]

theorem banked_clock_length {q : Nat} (χ : DirichletCharacter ℂ q) :
    (clockCheckedState χ bankedChecked).length = 1 := by
  rw [checkedClock_exact_work,banked_selected_work]

/-- Equal selected work collapses source states to the same entire clock
history. Reusing the existing history theorem makes the limitation explicit:
this clock attachment alone is not a state-preserving isomorphism. -/
theorem equal_source_work_same_clock {q : Nat} (χ : DirichletCharacter ℂ q)
    (s t : State) (h : selectedSourceWork s = selectedSourceWork t) :
    clockCheckedState χ s = clockCheckedState χ t := by
  apply history_unique_of_length (checkedClock_allowed χ s) (checkedClock_allowed χ t)
  simpa only [checkedClock_exact_work] using h

#print axioms accepted_clock_source_recurrence
#print axioms banked_example_from_original_rules
#print axioms accepted_check_clocked
#print axioms checkedClock_exact_work
#print axioms checkedClock_force
#print axioms receipt_reuse_reduces_selected_checker_work
#print axioms bare_clock_length
#print axioms banked_clock_length
#print axioms equal_source_work_same_clock

end Economics.OperationalClock
