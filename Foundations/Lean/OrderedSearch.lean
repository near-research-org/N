import Init

/-!
# Choice by ordered search

A traversal may contain empty ticks. For any type covered by a sequence
of optional observations, a proof of nonemptiness suffices to select an
element. The search uses accessibility to justify the first matching
position. Lean's code generator does not compile this recursor.
-/
namespace Ordinary

-- Time advances only while the observation is false. Existence proves
-- termination even when the first matching position is unknown.
private def advance (p : Nat → Prop) (j i : Nat) := j = i+1 ∧ ¬ p i

private theorem stops {p : Nat → Prop} (hit : ∃ n, p n) : Acc (advance p) 0 := by
  obtain ⟨n, hn⟩ := hit
  have reach (k i : Nat) (h : p (i+k)) : Acc (advance p) i := by
    induction k generalizing i with
    | zero => exact ⟨i, fun _ edge => (edge.2 h).elim⟩
    | succ k ih =>
      refine ⟨i, fun j edge => ?_⟩
      exact edge.1.symm ▸ ih (i+1) ((Nat.succ_add i k).symm ▸ h)
  exact reach n 0 ((Nat.zero_add n).symm ▸ hn)

noncomputable def first (p : Nat → Prop) [DecidablePred p] (hit : ∃ i, p i) :
    {i // p i ∧ ∀ j, p j → i ≤ j} :=
  Acc.recOn (motive := fun i _ =>
      {k // p k ∧ ∀ j, i ≤ j → p j → k ≤ j}) (stops hit)
    (fun i _ next =>
      if h : p i then ⟨i, h, fun _ le _ => le⟩
      else
        let k := next (i+1) ⟨rfl,h⟩
        ⟨k.val, k.property.1, fun j le hj =>
          k.property.2 j (Nat.lt_of_le_of_ne le (fun e => h (e.symm ▸ hj))) hj⟩)
  |> fun k => ⟨k.val, k.property.1, fun j => k.property.2 j (Nat.zero_le j)⟩

-- A partial enumeration may have empty ticks. Coverage and mere
-- nonemptiness now suffice to return an actual element.
noncomputable def choose {α : Type u} (tick : Nat → Option α)
    (covers : ∀ x, ∃ i, tick i = some x) (h : Nonempty α) : α :=
  let occupied i := (tick i).isSome = true
  have hit : ∃ i, occupied i := h.elim fun x =>
    (covers x).elim fun i e => ⟨i, congrArg Option.isSome e⟩
  let k := first occupied hit
  (tick k.val).get k.property.1

end Ordinary
