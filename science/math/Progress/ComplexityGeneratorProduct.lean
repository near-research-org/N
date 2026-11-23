import ComplexityGeneratorMultiply

/-! Full nested unary multiplication on the actual caller-owned TM2 code.
Both arbitrary Boolean-word counters are preserved, both scratch stacks are
cleared, and the output receives their length product in unary. -/
set_option backward.isDefEq.respectTransparency false
namespace Complexity.GeneratorProduct
open Turing.TM2 GeneratorMultiply
variable {K Λ : Type} [DecidableEq K]

/-- Canonical five-stack view; all unmentioned stacks are preserved. -/
def view (base : K → Word) (s : Layout K) (xs ys saved output : Word) : K → Word :=
  GeneratorCopyEmit.stackView
    (TMTransfer.stackView base (s.position 0) (s.position 2) xs saved)
    (s.position 1) (s.position 3) (s.position 4) ys [] output

@[simp] theorem view_a (base : K → Word) (s : Layout K) (xs ys saved output : Word) :
    view base s xs ys saved output (s.position 0) = xs := by
  simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]

@[simp] theorem view_saved (base : K → Word) (s : Layout K) (xs ys saved output : Word) :
    view base s xs ys saved output (s.position 2) = saved := by
  simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]

theorem update_view_a (base : K → Word) (s : Layout K) (xs xs' ys saved output : Word) :
    Function.update (view base s xs ys saved output) (s.position 0) xs' =
      view base s xs' ys saved output := by
  funext k
  by_cases h0 : k = s.position 0
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h1 : k = s.position 1
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h2 : k = s.position 2
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h3 : k = s.position 3
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h4 : k = s.position 4
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, h0, h1, h2, h3, h4]

theorem update_view_saved (base : K → Word) (s : Layout K) (xs ys saved saved' output : Word) :
    Function.update (view base s xs ys saved output) (s.position 2) saved' =
      view base s xs ys saved' output := by
  funext k
  by_cases h0 : k = s.position 0
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h1 : k = s.position 1
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h2 : k = s.position 2
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h3 : k = s.position 3
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h4 : k = s.position 4
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, h0, h1, h2, h3, h4]

/-- Present the same state to the outer counter's restoring transfer. -/
theorem view_restore (base : K → Word) (s : Layout K) (xs ys saved output : Word) :
    TMTransfer.stackView
      (GeneratorCopyEmit.stackView base (s.position 1) (s.position 3) (s.position 4) ys [] output)
      (s.position 2) (s.position 0) saved xs = view base s xs ys saved output := by
  funext k
  by_cases h0 : k = s.position 0
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h1 : k = s.position 1
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h2 : k = s.position 2
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h3 : k = s.position 3
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  by_cases h4 : k = s.position 4
  · subst k; simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, s.injective.eq_iff]
  simp [view, GeneratorCopyEmit.stackView, TMTransfer.stackView, h0, h1, h2, h3, h4]

variable (s : Layout K) (outer inner restoreB restoreA next : Λ)
variable (M : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
variable (hO : M outer = outerCode s outer inner restoreA)
variable (hI : M inner = innerCode s inner restoreB)
variable (hB : M restoreB = restoreInnerCode s restoreB outer)
variable (hA : M restoreA = restoreOuterCode s restoreA next)

include hI hB

/-- Exact complete inner-factor call on the five-stack representation. -/
theorem inner_exact (base : K → Word) (xs ys saved output : Word) (v : Option Bool) :
    (flip Option.bind (step M))^[2 * ys.length + 2]
      (some ⟨some inner, v, view base s xs ys saved output⟩) =
      some ⟨some outer, none,
        view base s xs ys saved (List.replicate ys.length true ++ output)⟩ := by
  simpa [view, List.map_const] using GeneratorCopyEmit.run_exact
    (K := K) (Γ := fun _ : K => Bool) (Λ := Λ) (σ := Option Bool)
    (s.position 1) (s.position 3) (s.position 4)
    (s.injective.ne (by decide)) (s.injective.ne (by decide)) (s.injective.ne (by decide))
    false (Equiv.refl Bool) (fun _ => true) id (fun _ bit => bit)
    (fun _ _ => rfl) (fun _ _ _ => rfl) inner restoreB outer M hI hB
    (TMTransfer.stackView base (s.position 0) (s.position 2) xs saved) ys output v

include hO

/-- All outer iterations, including the final empty exit. Each iteration
contains one actual outer transition and the full checked inner emission. -/
theorem outer_exact (base : K → Word) (xs ys saved output : Word) (v : Option Bool) :
    (flip Option.bind (step M))^[xs.length * (2 * ys.length + 3) + 1]
      (some ⟨some outer, v, view base s xs ys saved output⟩) =
      some ⟨some restoreA, none,
        view base s [] ys (xs.reverse ++ saved)
          (List.replicate (xs.length * ys.length) true ++ output)⟩ := by
  induction xs generalizing saved output v with
  | nil =>
      simpa [flip] using outer_nil_step s outer inner restoreA M hO v
        (view base s [] ys saved output) (view_a base s [] ys saved output)
  | cons a xs ih =>
      have ho := outer_cons_step s outer inner restoreA M hO v
        (view base s (a :: xs) ys saved output) a xs (view_a base s (a :: xs) ys saved output)
      simp only [view_saved, update_view_a, update_view_saved] at ho
      have hc : (a :: xs).length * (2 * ys.length + 3) + 1 =
          (xs.length * (2 * ys.length + 3) + 1) + (2 * ys.length + 2) + 1 := by
        simp only [List.length_cons, Nat.succ_mul]
        omega
      rw [hc, Function.iterate_add_apply]
      change (flip Option.bind (step M))^[(xs.length * (2 * ys.length + 3) + 1) + (2 * ys.length + 2)]
        (step M ⟨some outer, v, view base s (a :: xs) ys saved output⟩) = _
      rw [ho, Function.iterate_add_apply]
      rw [inner_exact s outer inner restoreB M hI hB base xs ys (a :: saved) output (some a)]
      rw [ih (a :: saved) (List.replicate ys.length true ++ output) none]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.length_cons, Nat.succ_mul, List.replicate_add]

include hA

/-- Complete multiplication, preserving both original counters and returning
both scratch stacks empty. All listed steps are actual TM2 transitions. -/
theorem run_exact (base : K → Word) (xs ys output : Word) (v : Option Bool) :
    (flip Option.bind (step M))^[xs.length * (2 * ys.length + 3) + xs.length + 2]
      (some ⟨some outer, v, view base s xs ys [] output⟩) =
      some ⟨some next, none,
        view base s xs ys [] (List.replicate (xs.length * ys.length) true ++ output)⟩ := by
  have ho := outer_exact s outer inner restoreB restoreA M hO hI hB base xs ys [] output v
  have hr := GeneratorCopyEmit.transfer_exact
    (K := K) (Γ := fun _ : K => Bool) (Λ := Λ) (σ := Option Bool)
    (s.position 2) (s.position 0) (s.injective.ne (by decide)) false id id
    (fun _ bit => bit) (fun _ _ => rfl) (fun _ _ _ => rfl)
    restoreA next M hA
    (GeneratorCopyEmit.stackView base (s.position 1) (s.position 3) (s.position 4)
      ys [] (List.replicate (xs.length * ys.length) true ++ output)) xs.reverse [] none
  simp only [List.length_reverse, view_restore, List.reverse_reverse, List.map_id,
    List.append_nil] at hr
  rw [show xs.length * (2 * ys.length + 3) + xs.length + 2 =
      (xs.length + 1) + (xs.length * (2 * ys.length + 3) + 1) by omega,
    Function.iterate_add_apply]
  simp only [List.append_nil] at ho
  rw [ho]
  exact hr

/-- Exact-time composable multiplication execution record. No program input
or counter is evaluated by a host-language arithmetic oracle. -/
def run (base : K → Word) (xs ys output : Word) (v : Option Bool) :
    StateTransition.EvalsToInTime (step M)
      ⟨some outer, v, view base s xs ys [] output⟩
      (some ⟨some next, none,
        view base s xs ys [] (List.replicate (xs.length * ys.length) true ++ output)⟩)
      (xs.length * (2 * ys.length + 3) + xs.length + 2) :=
  { steps := xs.length * (2 * ys.length + 3) + xs.length + 2
    evals_in_steps := run_exact s outer inner restoreB restoreA next M hO hI hB hA
      base xs ys output v
    steps_le_m := le_rfl }

end Complexity.GeneratorProduct

#print axioms Complexity.GeneratorProduct.view_restore

#print axioms Complexity.GeneratorProduct.inner_exact
#print axioms Complexity.GeneratorProduct.outer_exact
#print axioms Complexity.GeneratorProduct.run_exact
#print axioms Complexity.GeneratorProduct.run
