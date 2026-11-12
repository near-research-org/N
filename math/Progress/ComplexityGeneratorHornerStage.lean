import ComplexityGeneratorHornerProgram
import ComplexityGeneratorProduct

/-! A genuine Horner stage on the finite TM2 program: multiply the unary
accumulator by the preserved input length, clear the old accumulator, transfer
the product and append one fixed coefficient. All transitions are counted. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.HornerGeneratorTM
open Turing.TM2

/-- Exact iteration count for the actual clearing loop used after multiplication. -/
theorem clear_exact {K Λ : Type} [DecidableEq K] (src : K) (loop next : Λ)
    (M : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (hM : M loop = TMClear.code src id (fun _ b => b) loop next)
    (base : K → Word) (xs : Word) (v : Option Bool) :
    (flip Option.bind (step M))^[xs.length + 1]
      (some ⟨some loop, v, Function.update base src xs⟩) =
      some ⟨some next, none, Function.update base src []⟩ := by
  induction xs generalizing v with
  | nil =>
      simpa only [List.length_nil, Nat.zero_add, Function.iterate_one, flip,
        Option.bind_some] using
        TMClear.step_nil src id (fun _ b => b) (fun _ _ => rfl) loop next M hM base v
  | cons a xs ih =>
      rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 1, ← Nat.add_assoc,
        Function.iterate_succ_apply]
      change (flip Option.bind (step M))^[xs.length + 1]
        (step M ⟨some loop, v, Function.update base src (a :: xs)⟩) = _
      rw [TMClear.step_cons src id (fun _ b => b) (fun _ _ => rfl)
        loop next M hM base v a xs]
      exact ih (some a)

/-- Every finite machine stack is explicit in the stage invariant. -/
def tapes (accumulator input savedAcc savedInput product : Word) : Stack → Word
  | .accumulator => accumulator
  | .input => input
  | .saveAcc => savedAcc
  | .saveInput => savedInput
  | .product => product

/-- A ready stage has its unary accumulator and original input only. -/
def stageTapes (m : ℕ) (xs : Word) : Stack → Word :=
  tapes (List.replicate m true) xs [] [] []

@[simp] theorem product_view (accumulator input saved product : Word) :
    GeneratorProduct.view (fun _ : Stack => []) layout accumulator input saved product =
      tapes accumulator input saved [] product := by
  funext k
  cases k <;> rfl

@[simp] theorem clear_view (accumulator input product : Word) :
    Function.update (tapes [] input [] [] product) .accumulator accumulator =
      tapes accumulator input [] [] product := by
  funext k
  cases k <;> rfl

@[simp] theorem transfer_view (accumulator input product : Word) :
    TMTransfer.stackView (tapes [] input [] [] []) .product .accumulator product accumulator =
      tapes accumulator input [] [] product := by
  funext k
  cases k <;> rfl

/-- Multiplication preserves the old accumulator and original input; the
length product is placed on the product stack and both saved stacks are empty. -/
theorem stage_product_exact (cs : List ℕ) (i : Fin cs.length) (m : ℕ) (xs : Word) :
    (flip Option.bind (step (program cs)))^[m * (2 * xs.length + 3) + m + 2]
      (some ⟨some (.stage i .outer), none, stageTapes m xs⟩) =
      some ⟨some (.stage i .clearAcc), none,
        tapes (List.replicate m true) xs [] [] (List.replicate (m * xs.length) true)⟩ := by
  have raw := GeneratorProduct.run_exact layout (.stage i .outer) (.stage i .inner)
    (.stage i .restoreInput) (.stage i .restoreAcc) (.stage i .clearAcc) (program cs)
    (by rfl) (by rfl) (by rfl) (by rfl)
    (fun _ : Stack => []) (List.replicate m true) xs [] none
  simpa only [product_view, List.length_replicate, List.append_nil, stageTapes] using raw

/-- The obsolete accumulator is cleared by m+1 real transitions. -/
theorem stage_clear_exact (cs : List ℕ) (i : Fin cs.length) (m : ℕ) (xs : Word) :
    (flip Option.bind (step (program cs)))^[m + 1]
      (some ⟨some (.stage i .clearAcc), none,
        tapes (List.replicate m true) xs [] [] (List.replicate (m * xs.length) true)⟩) =
      some ⟨some (.stage i .transfer), none,
        tapes [] xs [] [] (List.replicate (m * xs.length) true)⟩ := by
  have raw := clear_exact .accumulator (.stage i .clearAcc) (.stage i .transfer) (program cs)
    (by rfl) (tapes [] xs [] [] (List.replicate (m * xs.length) true))
    (List.replicate m true) none
  simpa only [clear_view, List.length_replicate] using raw

/-- The unary product is moved into the now empty accumulator by its actual
transfer loop, leaving the product stack empty. -/
theorem stage_transfer_exact (cs : List ℕ) (i : Fin cs.length) (m : ℕ) (xs : Word) :
    (flip Option.bind (step (program cs)))^[m * xs.length + 1]
      (some ⟨some (.stage i .transfer), none,
        tapes [] xs [] [] (List.replicate (m * xs.length) true)⟩) =
      some ⟨some (.stage i .literal), none, stageTapes (m * xs.length) xs⟩ := by
  have raw := GeneratorCopyEmit.transfer_exact .product .accumulator (by decide) false id id
    (fun _ b => b) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (.stage i .transfer) (.stage i .literal) (program cs) (by rfl)
    (tapes [] xs [] [] []) (List.replicate (m * xs.length) true) [] none
  simpa only [transfer_view, List.length_replicate, List.reverse_replicate,
    List.map_id, List.append_nil, stageTapes] using raw

end Complexity.HornerGeneratorTM
