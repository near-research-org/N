import ComplexityTMTransfer

/-! Real TM2 copying and emission, followed by source restoration. The
original source symbols are copied to scratch while mapped output symbols
are pushed. A second actual loop restores the original source exactly. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.GeneratorCopyEmit
open Turing.TM2

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Three designated stacks, with every other stack inherited unchanged. -/
def stackView (base : ∀ k, List (Γ k)) (src scratch out : K)
    (xs : List (Γ src)) (saved : List (Γ scratch)) (output : List (Γ out)) :
    ∀ k, List (Γ k) :=
  Function.update (Function.update (Function.update base src xs) scratch saved) out output

@[simp] theorem stackView_src (base : ∀ k, List (Γ k)) (src scratch out : K)
    (hss : src ≠ scratch) (hso : src ≠ out)
    (xs : List (Γ src)) (saved : List (Γ scratch)) (output : List (Γ out)) :
    stackView base src scratch out xs saved output src = xs := by
  simp [stackView, hss, hso]

@[simp] theorem stackView_scratch (base : ∀ k, List (Γ k)) (src scratch out : K)
    (hso : scratch ≠ out)
    (xs : List (Γ src)) (saved : List (Γ scratch)) (output : List (Γ out)) :
    stackView base src scratch out xs saved output scratch = saved := by
  simp [stackView, hso]

@[simp] theorem stackView_out (base : ∀ k, List (Γ k)) (src scratch out : K)
    (xs : List (Γ src)) (saved : List (Γ scratch)) (output : List (Γ out)) :
    stackView base src scratch out xs saved output out = output := by simp [stackView]

theorem update_stackView_src (base : ∀ k, List (Γ k)) (src scratch out : K)
    (hss : src ≠ scratch) (hso : src ≠ out)
    (xs xs' : List (Γ src)) (saved : List (Γ scratch)) (output : List (Γ out)) :
    Function.update (stackView base src scratch out xs saved output) src xs' =
      stackView base src scratch out xs' saved output := by
  funext k
  by_cases hk : k = src
  · subst k; simp [stackView, hss, hso]
  · by_cases hj : k = scratch
    · subst k
      by_cases ho : scratch = out
      · subst out; simp [stackView, hk]
      · simp [stackView, hk, ho]
    · by_cases ho : k = out
      · subst k; simp [stackView, hk]
      · simp [stackView, hk, hj, ho]

theorem update_stackView_scratch (base : ∀ k, List (Γ k)) (src scratch out : K)
    (hso : scratch ≠ out)
    (xs : List (Γ src)) (saved saved' : List (Γ scratch)) (output : List (Γ out)) :
    Function.update (stackView base src scratch out xs saved output) scratch saved' =
      stackView base src scratch out xs saved' output := by
  funext k
  by_cases hk : k = scratch
  · subst k; simp [stackView, hso]
  · by_cases ho : k = out
    · subst k; simp [stackView, hk]
    · simp [stackView, hk, ho]

theorem update_stackView_out (base : ∀ k, List (Γ k)) (src scratch out : K)
    (xs : List (Γ src)) (saved : List (Γ scratch)) (output output' : List (Γ out)) :
    Function.update (stackView base src scratch out xs saved output) out output' =
      stackView base src scratch out xs saved output' := by
  simp [stackView, Function.update_idem]

/-- One actual copy-loop transition pops a symbol, saves it and emits its map. -/
def code (src scratch out : K) (symbol : Γ src) (copy : Γ src ≃ Γ scratch)
    (emit : Γ src → Γ out) (get : σ → Option (Γ src))
    (put : σ → Option (Γ src) → σ) (loop restore : Λ) : Stmt Γ Λ σ :=
  .pop src put (.branch (fun s => (get s).isSome)
    (.push scratch (fun s => copy ((get s).getD symbol))
      (.push out (fun s => emit ((get s).getD symbol)) (.goto (fun _ => loop))))
    (.goto (fun _ => restore)))

/-- Restoration is exactly the already verified real stack-transfer code. -/
def restoreCode (src scratch : K) (symbol : Γ src) (copy : Γ src ≃ Γ scratch)
    (get : σ → Option (Γ src)) (put : σ → Option (Γ src) → σ)
    (restore next : Λ) : Stmt Γ Λ σ :=
  TMTransfer.code scratch src (copy symbol) copy.symm (fun v => (get v).map copy)
    (fun v b => put v (b.map copy.symm)) restore next

/-- Reuse the actual transfer steps while exposing their exact iteration
count, so subsequent composition retains an exact clock rather than a bound. -/
theorem transfer_exact (src dst : K) (hne : src ≠ dst) (symbol : Γ src)
    (map : Γ src → Γ dst) (get : σ → Option (Γ src))
    (put : σ → Option (Γ src) → σ) (hget : ∀ v b, get (put v b) = b)
    (hput : ∀ v a b, put (put v a) b = put v b)
    (loop next : Λ) (M : Λ → Stmt Γ Λ σ)
    (hM : M loop = TMTransfer.code src dst symbol map get put loop next)
    (base : ∀ k, List (Γ k)) (xs : List (Γ src)) (ys : List (Γ dst)) (v : σ) :
    (flip Option.bind (step M))^[xs.length + 1]
      (some ⟨some loop, v, TMTransfer.stackView base src dst xs ys⟩) =
      some ⟨some next, put v none,
        TMTransfer.stackView base src dst [] (xs.reverse.map map ++ ys)⟩ := by
  induction xs generalizing ys v with
  | nil =>
      simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, flip,
        Option.bind_some, List.reverse_nil, List.map_nil, List.nil_append] using
        TMTransfer.step_nil src dst hne symbol map get put hget loop next M hM base v ys
  | cons a xs ih =>
      rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 1, ← Nat.add_assoc,
        Function.iterate_succ_apply]
      change (flip Option.bind (step M))^[xs.length + 1]
        (step M ⟨some loop, v, TMTransfer.stackView base src dst (a :: xs) ys⟩) = _
      rw [TMTransfer.step_cons src dst hne symbol map get put hget loop next M hM base v a xs ys]
      simpa [hput, List.reverse_cons, List.map_append, List.append_assoc] using
        ih (map a :: ys) (put v (some a))

/-- Reorder the transfer's two stack updates into the triple-stack view;
the output accumulator is untouched throughout restoration. -/
theorem transfer_stackView (base : ∀ k, List (Γ k)) (src scratch out : K)
    (hss : src ≠ scratch) (hso : src ≠ out) (hco : scratch ≠ out)
    (xs : List (Γ src)) (saved : List (Γ scratch)) (output : List (Γ out)) :
    TMTransfer.stackView (Function.update base out output) scratch src saved xs =
      stackView base src scratch out xs saved output := by
  funext k
  by_cases hs : k = src
  · subst k; simp [TMTransfer.stackView, stackView, hss, hso]
  · by_cases hc : k = scratch
    · subst k; simp [TMTransfer.stackView, stackView, hs, hco]
    · by_cases ho : k = out
      · subst k; simp [TMTransfer.stackView, stackView, hs, hc]
      · simp [TMTransfer.stackView, stackView, hs, hc, ho]

variable (src scratch out : K) (hss : src ≠ scratch) (hso : src ≠ out) (hco : scratch ≠ out)
variable (symbol : Γ src) (copy : Γ src ≃ Γ scratch) (emit : Γ src → Γ out)
variable (get : σ → Option (Γ src)) (put : σ → Option (Γ src) → σ)
variable (hget : ∀ v b, get (put v b) = b)
variable (hput : ∀ v a b, put (put v a) b = put v b)
variable (loop restore next : Λ) (M : Λ → Stmt Γ Λ σ)
variable (hM : M loop = code src scratch out symbol copy emit get put loop restore)
variable (hR : M restore = restoreCode src scratch symbol copy get put restore next)

include hss hso hco hget hM

/-- One emitted symbol is one real TM2 transition. -/
theorem step_cons (base : ∀ k, List (Γ k)) (v : σ) (a : Γ src)
    (xs : List (Γ src)) (saved : List (Γ scratch)) (output : List (Γ out)) :
    step M ⟨some loop, v, stackView base src scratch out (a :: xs) saved output⟩ =
      some ⟨some loop, put v (some a),
        stackView base src scratch out xs (copy a :: saved) (emit a :: output)⟩ := by
  simp [step, hM, code, stepAux, hget, hss, hso, hco,
    update_stackView_src, update_stackView_scratch, update_stackView_out]

/-- The empty-source exit also uses one real TM2 transition. -/
theorem step_nil (base : ∀ k, List (Γ k)) (v : σ)
    (saved : List (Γ scratch)) (output : List (Γ out)) :
    step M ⟨some loop, v, stackView base src scratch out [] saved output⟩ =
      some ⟨some restore, put v none, stackView base src scratch out [] saved output⟩ := by
  simp [step, hM, code, stepAux, hget, hss, hso, update_stackView_src]

include hput

/-- The copy loop performs exactly length+1 actual transitions, including
its empty-source exit. Both accumulators and the final register are exact. -/
theorem copy_exact (base : ∀ k, List (Γ k)) (xs : List (Γ src))
    (saved : List (Γ scratch)) (output : List (Γ out)) (v : σ) :
    (flip Option.bind (step M))^[xs.length + 1]
      (some ⟨some loop, v, stackView base src scratch out xs saved output⟩) =
      some ⟨some restore, put v none, stackView base src scratch out []
        (xs.reverse.map copy ++ saved) (xs.reverse.map emit ++ output)⟩ := by
  induction xs generalizing saved output v with
  | nil =>
      simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, flip,
        Option.bind_some, List.reverse_nil, List.map_nil, List.nil_append] using
        step_nil src scratch out hss hso hco symbol copy emit get put hget
          loop restore M hM base v saved output
  | cons a xs ih =>
      rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 1, ← Nat.add_assoc,
        Function.iterate_succ_apply]
      change (flip Option.bind (step M))^[xs.length + 1]
        (step M ⟨some loop, v, stackView base src scratch out (a :: xs) saved output⟩) = _
      rw [step_cons src scratch out hss hso hco symbol copy emit get put hget
        loop restore M hM base v a xs saved output]
      simpa [hput, List.reverse_cons, List.map_append, List.append_assoc] using
        ih (copy a :: saved) (emit a :: output) (put v (some a))

/-- A run record whose step count is the exact constructed transition count. -/
def copyRun (base : ∀ k, List (Γ k)) (xs : List (Γ src))
    (saved : List (Γ scratch)) (output : List (Γ out)) (v : σ) :
    StateTransition.EvalsToInTime (step M)
      ⟨some loop, v, stackView base src scratch out xs saved output⟩
      (some ⟨some restore, put v none, stackView base src scratch out []
        (xs.reverse.map copy ++ saved) (xs.reverse.map emit ++ output)⟩)
      (xs.length + 1) :=
  { steps := xs.length + 1
    evals_in_steps := copy_exact src scratch out hss hso hco symbol copy emit get put hget hput
      loop restore M hM base xs saved output v
    steps_le_m := le_rfl }

include hR

/-- The saved reverse is transferred back to source, using the inverse
alphabet equivalence and preserving the emitted output accumulator. -/
theorem restore_exact (base : ∀ k, List (Γ k)) (xs : List (Γ src))
    (output : List (Γ out)) (v : σ) :
    (flip Option.bind (step M))^[xs.length + 1]
      (some ⟨some restore, v,
        stackView base src scratch out [] (xs.reverse.map copy) output⟩) =
      some ⟨some next, put v none, stackView base src scratch out xs [] output⟩ := by
  have hget' : ∀ v b, (get (put v (b.map copy.symm))).map copy = b := by
    intro v b
    rw [hget]
    cases b <;> simp
  have hput' : ∀ (v : σ) (a b : Option (Γ scratch)), put (put v (a.map copy.symm)) (b.map copy.symm) =
      put v (b.map copy.symm) := fun v a b => hput v _ _
  have h := transfer_exact scratch src hss.symm (copy symbol) copy.symm
    (fun v => (get v).map copy) (fun v b => put v (b.map copy.symm)) hget' hput'
    restore next M hR (Function.update base out output) (xs.reverse.map copy) [] v
  simpa [transfer_stackView base src scratch out hss hso hco, List.map_reverse,
    List.map_map, Function.comp_def] using h

/-- Copy, emit, then restore: exactly 2*length+2 actual macrosteps, with
source restored, scratch empty, and every unrelated stack unchanged. -/
theorem run_exact (base : ∀ k, List (Γ k)) (xs : List (Γ src))
    (output : List (Γ out)) (v : σ) :
    (flip Option.bind (step M))^[2 * xs.length + 2]
      (some ⟨some loop, v, stackView base src scratch out xs [] output⟩) =
      some ⟨some next, put v none,
        stackView base src scratch out xs [] (xs.reverse.map emit ++ output)⟩ := by
  have hc := copy_exact src scratch out hss hso hco symbol copy emit get put hget hput
    loop restore M hM base xs [] output v
  have hr := restore_exact src scratch out hss hso hco symbol copy emit get put hget hput
    loop restore next M hM hR base xs (xs.reverse.map emit ++ output) (put v none)
  rw [show 2 * xs.length + 2 = (xs.length + 1) + (xs.length + 1) by omega,
    Function.iterate_add_apply]
  simp only [List.append_nil] at hc
  rw [hc]
  simpa only [hput] using hr

/-- Composable exact-time run record for a complete preserving emission. -/
def run (base : ∀ k, List (Γ k)) (xs : List (Γ src))
    (output : List (Γ out)) (v : σ) :
    StateTransition.EvalsToInTime (step M)
      ⟨some loop, v, stackView base src scratch out xs [] output⟩
      (some ⟨some next, put v none,
        stackView base src scratch out xs [] (xs.reverse.map emit ++ output)⟩)
      (2 * xs.length + 2) :=
  { steps := 2 * xs.length + 2
    evals_in_steps := run_exact src scratch out hss hso hco symbol copy emit get put hget hput
      loop restore next M hM hR base xs output v
    steps_le_m := le_rfl }

end Complexity.GeneratorCopyEmit

#print axioms Complexity.GeneratorCopyEmit.copy_exact
#print axioms Complexity.GeneratorCopyEmit.copyRun

#print axioms Complexity.GeneratorCopyEmit.transfer_exact
#print axioms Complexity.GeneratorCopyEmit.run_exact
#print axioms Complexity.GeneratorCopyEmit.run
