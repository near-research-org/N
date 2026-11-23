import FTN

/-!
Exact mathematical port of the probability and update in
`physics/ToE/src/suite/hand.py`. Real arithmetic represents the intended
formula; this does not assert equivalence of every floating-point operation.

Crucially, the Python program explicitly uses a different branch when R=0:
  q > 1: probability 1; q <= 1: probability L/(L+1).
The theorem below covers every random draw in [0,1), not a sampled run. It
shows why the reported q=1.5 and q=2 universes are always left-handed: the
initial condition is already an absorbing state under the specified branch.
Neither the probability law nor the chosen initial hand is derived from FTN.
-/

namespace Physics.Handedness

abbrev State := ℕ × ℕ

noncomputable def leftProbability (q : ℝ) (s : State) : ℝ :=
  if s.2 = 0 then
    if 1 < q then 1 else (s.1 : ℝ) / ((s.1 : ℝ) + 1)
  else
    Real.rpow (s.1 : ℝ) q /
      (Real.rpow (s.1 : ℝ) q + Real.rpow (s.2 : ℝ) q)

noncomputable def step (q draw : ℝ) (s : State) : State :=
  if draw < leftProbability q s then (s.1 + 1, s.2) else (s.1, s.2 + 1)

noncomputable def run (q : ℝ) (draws : ℕ → ℝ) : ℕ → State
  | 0 => (1, 0)
  | n + 1 => step q (draws n) (run q draws n)

noncomputable def leftShare (s : State) : ℝ :=
  (s.1 : ℝ) / ((s.1 : ℝ) + (s.2 : ℝ))

theorem pure_left_probability (q : ℝ) (hq : 1 < q) (L : ℕ) :
    leftProbability q (L, 0) = 1 := by
  simp [leftProbability, hq]

theorem pure_left_absorbing (q draw : ℝ) (hq : 1 < q) (hd : draw < 1) (L : ℕ) :
    step q draw (L, 0) = (L + 1, 0) := by
  simp [step, pure_left_probability q hq L, hd]

/-- The pure outcome follows for every admissible stream. No probability,
independence, empirical estimate, or amplification argument is required. -/
theorem run_pure_left (q : ℝ) (hq : 1 < q) (draws : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ draws n ∧ draws n < 1) (n : ℕ) :
    run q draws n = (n + 1, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih, pure_left_absorbing q (draws n) hq (hd n).2]

theorem final_share_one (q : ℝ) (hq : 1 < q) (draws : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ draws n ∧ draws n < 1) (n : ℕ) :
    leftShare (run q draws n) = 1 := by
  rw [run_pure_left q hq draws hd n]
  simp only [leftShare, Nat.cast_zero, add_zero]
  exact div_self (by positivity)

/-- The q=1 control uses L/(L+1) at R=0. It can generate the other hand on
its first birth, so comparing it with q>1 also changes the boundary rule. -/
theorem proportional_first_right : step 1 (3 / 4) (1, 0) = (1, 1) := by
  norm_num [step, leftProbability]

theorem reinforced_first_left : step 2 (3 / 4) (1, 0) = (2, 0) := by
  norm_num [step, leftProbability]

theorem reported_q_three_halves (draws : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ draws n ∧ draws n < 1) :
    leftShare (run (3 / 2) draws 20000) = 1 :=
  final_share_one (3 / 2) (by norm_num) draws hd 20000

theorem reported_q_two (draws : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ draws n ∧ draws n < 1) :
    leftShare (run 2 draws 20000) = 1 :=
  final_share_one 2 (by norm_num) draws hd 20000

end Physics.Handedness

#print axioms Physics.Handedness.pure_left_absorbing
#print axioms Physics.Handedness.run_pure_left
#print axioms Physics.Handedness.final_share_one
#print axioms Physics.Handedness.proportional_first_right
#print axioms Physics.Handedness.reinforced_first_left
#print axioms Physics.Handedness.reported_q_three_halves
#print axioms Physics.Handedness.reported_q_two
