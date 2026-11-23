import IsomorphismProjection

/-!
An exact diagnostic of the current Isomorphism constructor. Its stored
character reading can differ across actual histories, but never affects the
time, spin or accumulated-force projection, even at later ticks. This does
not identify characters with physical inputs, exclude richer full-history
readings, or establish that the inference rule must change. Character-weighted
sums can still differ: their observable explicitly uses the erased phase.
-/
namespace Benchmarks.PhaseBlindness
open Benchmarks.Geometry Benchmarks.Projection

abbrev ArithmeticFrame := ℕ × Quaternion ℝ × Quaternion ℝ

def erasePhase (e : Frame) : ArithmeticFrame := (e.1, e.2.1, e.2.2.1)
def arithmeticProjection (h : History) : List ArithmeticFrame := h.map erasePhase

noncomputable def clockFrame (n : ℕ) : ArithmeticFrame :=
  (n, (N.spin n : Quaternion ℝ), (N.walk n : Quaternion ℝ))

/-- The unique arithmetic trace, without a character parameter. -/
noncomputable def clockHistory : ℕ → List ArithmeticFrame
  | 0 => []
  | n + 1 => clockHistory n ++ [clockFrame (n + 1)]

/-- The arithmetic part of the existing next constructor, not a proposed new
transition. Its only previous-state input is the stored accumulated force. -/
noncomputable def nextArithmetic (h : History) : ArithmeticFrame :=
  (h.length + 1, (N.spin (h.length + 1) : Quaternion ℝ),
    storedForce h + (N.spin (h.length + 1) : Quaternion ℝ))

private theorem walk_succ (n : ℕ) : N.walk (n + 1) = N.walk n + N.spin (n + 1) := by
  unfold N.walk
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

theorem nextArithmetic_eq_clockFrame {q : ℕ} {χ : DirichletCharacter ℂ q}
    {h : History} (hh : N.Isomorphism χ h) :
    nextArithmetic h = clockFrame (h.length + 1) := by
  unfold nextArithmetic clockFrame
  rw [storedForce_eq_walk hh, walk_succ, Int.cast_add]

/-- Every actual reachable history has this character-independent arithmetic
projection. No lower bound on the modulus or extra reachability premise is used. -/
theorem arithmeticProjection_eq_clockHistory {q : ℕ} {χ : DirichletCharacter ℂ q}
    {h : History} (hh : N.Isomorphism χ h) :
    arithmeticProjection h = clockHistory h.length := by
  induction hh with
  | bigbang => rfl
  | @next h hh ih =>
    simp only [arithmeticProjection, List.map_append, List.map_singleton,
      List.length_append, List.length_singleton, clockHistory]
    change arithmeticProjection h ++ [nextArithmetic h] = _
    rw [ih, nextArithmetic_eq_clockFrame hh]

/-- Changing the character, including its modulus, cannot change any stored
time, spin or force at a common finite horizon. -/
theorem arithmeticProjection_eq_of_length
    {q r : ℕ} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    {h k : History} (hh : N.Isomorphism χ h) (hk : N.Isomorphism ψ k)
    (hlen : h.length = k.length) : arithmeticProjection h = arithmeticProjection k := by
  rw [arithmeticProjection_eq_clockHistory hh,
    arithmeticProjection_eq_clockHistory hk, hlen]

/-- The next arithmetic update also cannot respond to a changed character
history at the same tick. This is specific to the unchanged constructor. -/
theorem nextArithmetic_eq_of_length
    {q r : ℕ} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    {h k : History} (hh : N.Isomorphism χ h) (hk : N.Isomorphism ψ k)
    (hlen : h.length = k.length) : nextArithmetic h = nextArithmetic k := by
  rw [nextArithmetic_eq_clockFrame hh, nextArithmetic_eq_clockFrame hk, hlen]

/-- Any observable factoring through this arithmetic projection inherits its
phase blindness. This conclusion is not asserted for arbitrary history readouts. -/
theorem arithmetic_readout_eq {V : Type*} (read : List ArithmeticFrame → V)
    {q r : ℕ} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    {h k : History} (hh : N.Isomorphism χ h) (hk : N.Isomorphism ψ k)
    (hlen : h.length = k.length) : read (arithmeticProjection h) = read (arithmeticProjection k) :=
  congrArg read (arithmeticProjection_eq_of_length hh hk hlen)

/-- The blindness is not vacuous: at tick two, principal characters modulo
one and two have different stored readings (one and zero). Both histories
really exist and have the same complete arithmetic projection. -/
theorem exists_distinct_phases_same_arithmetic :
    ∃ h k : History,
      N.Isomorphism (1 : DirichletCharacter ℂ 1) h ∧
      N.Isomorphism (1 : DirichletCharacter ℂ 2) k ∧
      h.length = 2 ∧ k.length = 2 ∧
      (h.getD 1 (0, 0, 0, 0)).2.2.2 = 1 ∧
      (k.getD 1 (0, 0, 0, 0)).2.2.2 = 0 ∧
      arithmeticProjection h = arithmeticProjection k ∧ h ≠ k := by
  obtain ⟨h, hh, hl⟩ := history_exists_at (1 : DirichletCharacter ℂ 1) 2
  obtain ⟨k, hk, kl⟩ := history_exists_at (1 : DirichletCharacter ℂ 2) 2
  have hentry := reachable_entry hh 1 (by omega)
  have kentry := reachable_entry hk 1 (by omega)
  have hp : (h.getD 1 (0, 0, 0, 0)).2.2.2 = 1 := by
    rw [hentry]
    change (1 : DirichletCharacter ℂ 1) (2 : ZMod 1) = 1
    have hz : (2 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hz, map_one]
  have kp : (k.getD 1 (0, 0, 0, 0)).2.2.2 = 0 := by
    rw [kentry]
    change (1 : DirichletCharacter ℂ 2) (2 : ZMod 2) = 0
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [hz]
    exact MulChar.map_zero _
  refine ⟨h, k, hh, hk, hl, kl, hp, kp,
    arithmeticProjection_eq_of_length hh hk (hl.trans kl.symm), ?_⟩
  intro heq
  rw [heq, kp] at hp
  exact zero_ne_one hp

end Benchmarks.PhaseBlindness

#print axioms Benchmarks.PhaseBlindness.arithmeticProjection_eq_clockHistory
#print axioms Benchmarks.PhaseBlindness.arithmeticProjection_eq_of_length
#print axioms Benchmarks.PhaseBlindness.nextArithmetic_eq_of_length
#print axioms Benchmarks.PhaseBlindness.arithmetic_readout_eq
#print axioms Benchmarks.PhaseBlindness.exists_distinct_phases_same_arithmetic
