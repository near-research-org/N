import FTN

/-!
The existing arithmetic projection proof, attempted against the experimental
force-driven Isomorphism in this worktree. The fixed default configuration is
the rolling candidate; this is not a claim about arbitrary configurations.

The old arithmetic definitions remain the reference. In particular, their
prime-birth and Möbius proofs do not establish that the new interacting state
has those readings. This file stops at the original `reachable_entry` bridge.
Downstream force-bound equivalences cannot be reused until that bridge holds.
No new conjecture or extra benchmark is introduced.
-/
namespace Benchmarks.Projection

abbrev Frame := ℕ × Quaternion ℝ × Quaternion ℝ × ℂ
abbrev History := List (N.Isomorphism.State × ℂ)

def configuration : N.Isomorphism.Config := {}

noncomputable def arithmeticFrame {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : Frame :=
  (n, (N.spin n : Quaternion ℝ), (N.walk n : Quaternion ℝ), χ (n : ZMod q))

/-- Read the actual candidate state; no arithmetic value is inserted here. -/
def readFrame (entry : N.Isomorphism.State × ℂ) : Frame :=
  (entry.1.tick, (entry.1.spin : Quaternion ℝ),
    (entry.1.accumulated : Quaternion ℝ), entry.2)

/-- The same existing projection obligation, now reading the coupled state.
The old-entry induction cases still work. The newest state must actually have
the canonical arithmetic reading; its successful force update alone has not
established that fact. -/
theorem reachable_entry {q : ℕ} {χ : DirichletCharacter ℂ q} {h : History}
    (hh : N.Isomorphism χ configuration h) (i : ℕ) (hi : i < h.length) :
    readFrame (h.getD i (N.Isomorphism.empty, 0)) = arithmeticFrame χ (i + 1) := by
  induction hh generalizing i with
  | bigbang => simp at hi
  | @next h state hh step ih =>
    have hlast : ((h.getLast?).map Prod.fst |>.getD N.Isomorphism.empty).tick = h.length := by
      by_cases hz : h = []
      · subst h
        rfl
      · have hp : 0 < h.length := List.length_pos_iff.mpr hz
        have he := congrArg Prod.fst (ih (h.length - 1) (by omega))
        have hop : (Option.map Prod.fst h.getLast?).getD N.Isomorphism.empty =
            (h.getD (h.length - 1) (N.Isomorphism.empty, 0)).1 := by
          rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
          cases h[h.length - 1]? <;> rfl
        rw [hop]
        simpa [readFrame, arithmeticFrame,
          Nat.sub_add_cancel (by omega : 1 ≤ h.length)] using he
    have ht : state.tick = h.length + 1 :=
      (N.Isomorphism.advance_tick configuration _ state step).trans (congrArg (· + 1) hlast)
    by_cases hil : i < h.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hil,
        ← List.getD_eq_getElem?_getD]
      exact ih i hil
    · have hieq : i = h.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst i
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      change (state.tick, (state.spin : Quaternion ℝ),
          (state.accumulated : Quaternion ℝ), χ (state.tick : ZMod q)) =
        (h.length + 1, (N.spin (h.length + 1) : Quaternion ℝ),
          (N.walk (h.length + 1) : Quaternion ℝ), χ ((h.length + 1 : ℕ) : ZMod q))
      rw [ht]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · -- This is the actual interacting return/birth reading, not N.spin by definition.
          change (state.spin : Quaternion ℝ) = (N.spin (h.length + 1) : Quaternion ℝ)
          done
        · apply Prod.ext
          · -- The accumulated force must also agree with the canonical arithmetic walk.
            change (state.accumulated : Quaternion ℝ) = (N.walk (h.length + 1) : Quaternion ℝ)
            done
          · rfl

end Benchmarks.Projection

#print axioms Benchmarks.Projection.reachable_entry
