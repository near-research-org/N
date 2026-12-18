import Init

namespace Ordinary

noncomputable section

universe a

private theorem existsOccupied {α : Type a} (tick : Nat → Option α)
    (covers : ∀ x, ∃ i, tick i = some x) (h : Nonempty α) :
    ∃ i, (tick i).isSome = true :=
  h.elim fun x => (covers x).elim fun i e => ⟨i, congrArg Option.isSome e⟩

private def advance (p : Nat → Prop) (j i : Nat) := j = i + 1 ∧ ¬ p i

private theorem stops {p : Nat → Prop} (hit : ∃ n, p n) : Acc (advance p) 0 := by
  obtain ⟨n, hn⟩ := hit
  have reach (k i : Nat) (h : p (i + k)) : Acc (advance p) i := by
    induction k generalizing i with
    | zero => exact ⟨i, fun _ edge => (edge.2 h).elim⟩
    | succ k ih =>
      refine ⟨i, fun j edge => ?_⟩
      exact edge.1.symm ▸ ih (i + 1) ((Nat.succ_add i k).symm ▸ h)
  exact reach n 0 ((Nat.zero_add n).symm ▸ hn)

def first (p : Nat → Prop) [DecidablePred p] (hit : ∃ i, p i) :
    {i // p i ∧ ∀ j, p j → i ≤ j} :=
  Acc.recOn (motive := fun i _ =>
      {k // p k ∧ ∀ j, i ≤ j → p j → k ≤ j}) (stops hit)
    (fun i _ next =>
      if h : p i then ⟨i, h, fun _ le _ => le⟩
      else
        let k := next (i + 1) ⟨rfl, h⟩
        ⟨k.val, k.property.1, fun j le hj =>
          k.property.2 j (Nat.lt_of_le_of_ne le (fun e => h (e.symm ▸ hj))) hj⟩)
  |> fun k => ⟨k.val, k.property.1, fun j => k.property.2 j (Nat.zero_le j)⟩

def choose {α : Type a} (tick : Nat → Option α)
    (covers : ∀ x, ∃ i, tick i = some x) (h : Nonempty α) : α :=
  let occupied i := (tick i).isSome = true
  let k := first occupied (existsOccupied tick covers h)
  (tick k.val).get k.property.1

end

end Ordinary
