import Mathlib

namespace SpinFunctionComposition

-- Evolution of a complete state on an interval where the flow is defined.
theorem split_time {S : Type*} (flow : ℝ → S → S)
    (compose : ∀ a b x, flow (a + b) x = flow a (flow b x))
    (t : ℝ) (x : S) : flow t x = flow (t / 2) (flow (t / 2) x) := by
  calc
    flow t x = flow (t / 2 + t / 2) x := by rw [show t / 2 + t / 2 = t by ring]
    _ = _ := compose _ _ _

-- Can an observed value determine its own next observed value?
theorem observed_update_iff {S Y : Type*} (read : S → Y)
    (onto : Function.Surjective read) (step : S → S) :
    (∃ update : Y → Y, ∀ x, update (read x) = read (step x)) ↔
      ∀ x y, read x = read y → read (step x) = read (step y) := by
  constructor
  · rintro ⟨update, commutes⟩ x y same
    rw [← commutes x, ← commutes y, same]
  · intro stable
    classical
    refine ⟨fun y => read (step ((onto y).choose)), ?_⟩
    intro x
    exact stable _ x (onto (read x)).choose_spec

-- At fixed origins, t modulo T can be read as t modulo U precisely
-- when every ambiguity in the source time is an ambiguity in the target.
def SamePhase (period a b : ℝ) : Prop := ∃ k : ℤ, a - b = k * period

theorem phase_factor_iff (T U : ℝ) :
    (∀ a b, SamePhase T a b → SamePhase U a b) ↔ ∃ n : ℤ, T = n * U := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h T 0 ⟨1, by simp⟩
    exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, hn⟩ a b ⟨k, hk⟩
    exact ⟨k*n, by rw [hk, hn, Int.cast_mul]; ring⟩

#print axioms split_time
#print axioms observed_update_iff
#print axioms phase_factor_iff
end SpinFunctionComposition
