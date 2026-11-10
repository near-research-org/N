import FTN
import WalkLawBridge

/-!
# The sway's energy is the alignment of pairs

`walk n ^ 2 = count n + 2 * pairs n`: the squared force is the number of nonzero spins plus twice
the sum over pairs of ticks of the product of their spins. The count's share of the energy is
finite against every decay, so `SwayAt ε` is exactly the finiteness of the pairs' share.
No new axioms; `FTN.lean` is unchanged.
-/

namespace N

open Finset MeasureTheory

/-- The number of ticks up to `n` with a nonzero spin. -/
noncomputable def count (n : ℕ) : ℤ := ∑ b ∈ Icc 1 n, spin b ^ 2

/-- The pairs: over every pair of ticks `a < b ≤ n`, the product of their spins. -/
noncomputable def pairs (n : ℕ) : ℤ := ∑ b ∈ Icc 1 n, spin b * walk (b - 1)

theorem walk_succ (n : ℕ) : walk (n + 1) = walk n + spin (n + 1) := by
  unfold walk
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- The squared force is the count plus twice the pairs. -/
theorem walk_sq (n : ℕ) : walk n ^ 2 = count n + 2 * pairs n := by
  induction n with
  | zero => simp [walk, count, pairs]
  | succ n ih =>
    have hc : count (n + 1) = count n + spin (n + 1) ^ 2 := by
      unfold count; rw [Finset.sum_Icc_succ_top (by omega)]
    have hp : pairs (n + 1) = pairs n + spin (n + 1) * walk n := by
      unfold pairs; rw [Finset.sum_Icc_succ_top (by omega)]; simp
    rw [walk_succ, hc, hp]
    nlinarith [ih]

theorem spin_sq_le_one (b : ℕ) : spin b ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [spin, births]
  · rw [spin_eq_moebius b hb]
    have h := ArithmeticFunction.abs_moebius_le_one (n := b)
    have h2 := abs_le.mp h
    nlinarith

theorem count_nonneg (n : ℕ) : 0 ≤ count n := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem count_le (n : ℕ) : count n ≤ n := by
  unfold count
  calc ∑ b ∈ Icc 1 n, spin b ^ 2 ≤ ∑ b ∈ Icc 1 n, (1 : ℤ) := Finset.sum_le_sum fun b _ => spin_sq_le_one b
    _ = n := by simp

/-- The alignment: the pairs at time `e^u`, per unit of time. -/
noncomputable def alignment (u : ℝ) : ℝ := (pairs ⌊Real.exp u⌋₊ : ℝ) / Real.exp u

theorem measurable_step (F : ℕ → ℝ) : Measurable fun u : ℝ => F ⌊Real.exp u⌋₊ :=
  (measurable_from_nat (f := F)).comp (Nat.measurable_floor.comp Real.measurable_exp)

/-- **The sway's energy is the pairs' energy.** For every decay `ε > 0`, the sway's energy is
finite exactly when the alignment's is: the count's share is always finite. -/
theorem swayAt_iff_alignment {ε : ℝ} (hε : 0 < ε) :
    SwayAt ε ↔ IntegrableOn (fun u : ℝ => alignment u * Real.exp (-2 * ε * u)) (Set.Ioi 0) := by
  have hsplit : ∀ u : ℝ, sway u ^ 2 * Real.exp (-2 * ε * u)
      = (count ⌊Real.exp u⌋₊ : ℝ) / Real.exp u * Real.exp (-2 * ε * u)
        + 2 * (alignment u * Real.exp (-2 * ε * u)) := by
    intro u
    have he : Real.exp (u / 2) ^ 2 = Real.exp u := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hw : (walk ⌊Real.exp u⌋₊ : ℝ) ^ 2
        = (count ⌊Real.exp u⌋₊ : ℝ) + 2 * (pairs ⌊Real.exp u⌋₊ : ℝ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (walk_sq ⌊Real.exp u⌋₊)
    unfold sway alignment
    rw [div_pow, he, hw]
    ring
  have hdecay : IntegrableOn (fun u : ℝ => Real.exp (-(2 * ε) * u)) (Set.Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (by linarith)
  have hQ : IntegrableOn (fun u : ℝ =>
      (count ⌊Real.exp u⌋₊ : ℝ) / Real.exp u * Real.exp (-2 * ε * u)) (Set.Ioi 0) := by
    refine hdecay.mono' ?_ ?_
    · exact (((measurable_step fun n => (count n : ℝ)).div Real.measurable_exp).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u _ => ?_)
      have hpos := Real.exp_pos u
      have h0 : (0 : ℝ) ≤ count ⌊Real.exp u⌋₊ := by exact_mod_cast count_nonneg _
      have h1 : (count ⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u := by
        have : (count ⌊Real.exp u⌋₊ : ℝ) ≤ (⌊Real.exp u⌋₊ : ℝ) := by exact_mod_cast count_le _
        exact this.trans (Nat.floor_le hpos.le)
      have hr0 : 0 ≤ (count ⌊Real.exp u⌋₊ : ℝ) / Real.exp u := div_nonneg h0 hpos.le
      have hr1 : (count ⌊Real.exp u⌋₊ : ℝ) / Real.exp u ≤ 1 := (div_le_one hpos).mpr h1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr0 (Real.exp_pos _).le)]
      have : Real.exp (-2 * ε * u) = Real.exp (-(2 * ε) * u) := by congr 1; ring
      rw [this]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hr1
  unfold SwayAt
  constructor
  · intro h
    have h2 := (h.sub hQ).const_mul (1 / 2)
    refine (integrableOn_congr_fun (fun u _ => ?_) measurableSet_Ioi).mp h2
    simp only [Pi.sub_apply]
    rw [hsplit u]; ring
  · intro h
    have h2 := hQ.add (h.const_mul 2)
    refine (integrableOn_congr_fun (fun u _ => ?_) measurableSet_Ioi).mp h2
    simp only [Pi.add_apply]
    rw [hsplit u]

theorem measurable_alignment : Measurable alignment :=
  (measurable_step fun n => (pairs n : ℝ)).div Real.measurable_exp

/-- The pairs can never repel by more than half the count: the alignment is at least `-1/2`. -/
theorem neg_half_le_alignment {u : ℝ} (hu : 0 < u) : -(1 / 2 : ℝ) ≤ alignment u := by
  have hpos := Real.exp_pos u
  set n := ⌊Real.exp u⌋₊
  have hw : (0 : ℤ) ≤ count n + 2 * pairs n := by rw [← walk_sq]; positivity
  have hc : count n ≤ n := count_le n
  have hw' : (0 : ℝ) ≤ (count n : ℝ) + 2 * (pairs n : ℝ) := by exact_mod_cast hw
  have hc' : (count n : ℝ) ≤ Real.exp u :=
    (show (count n : ℝ) ≤ (n : ℝ) by exact_mod_cast hc).trans (Nat.floor_le hpos.le)
  unfold alignment
  rw [le_div_iff₀ hpos]
  linarith

/-- The attraction: the alignment where like pairs outnumber unlike pairs, zero elsewhere. -/
noncomputable def attraction (u : ℝ) : ℝ := max (alignment u) 0

/-- **Only the attraction can carry infinite energy.** For every decay `ε > 0`, the sway's energy
is finite exactly when the attraction's is. -/
theorem swayAt_iff_attraction {ε : ℝ} (hε : 0 < ε) :
    SwayAt ε ↔ IntegrableOn (fun u : ℝ => attraction u * Real.exp (-2 * ε * u)) (Set.Ioi 0) := by
  rw [swayAt_iff_alignment hε]
  have hdecay : IntegrableOn (fun u : ℝ => Real.exp (-(2 * ε) * u)) (Set.Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (by linarith)
  have hmexp : Measurable fun u : ℝ => Real.exp (-2 * ε * u) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have hneg : IntegrableOn (fun u : ℝ => max (-alignment u) 0 * Real.exp (-2 * ε * u))
      (Set.Ioi 0) := by
    refine hdecay.mono' ?_ ?_
    · exact ((measurable_alignment.neg.max measurable_const).mul hmexp).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
      have h := neg_half_le_alignment (Set.mem_Ioi.mp hu)
      have h0 : 0 ≤ max (-alignment u) 0 := le_max_right _ _
      have h1 : max (-alignment u) 0 ≤ 1 := max_le (by linarith) zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le)]
      have : Real.exp (-2 * ε * u) = Real.exp (-(2 * ε) * u) := by congr 1; ring
      rw [this]
      exact mul_le_of_le_one_left (Real.exp_pos _).le h1
  have hsplit : ∀ u : ℝ, alignment u * Real.exp (-2 * ε * u)
      = attraction u * Real.exp (-2 * ε * u) - max (-alignment u) 0 * Real.exp (-2 * ε * u) := by
    intro u
    unfold attraction
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  constructor
  · intro h
    refine (integrableOn_congr_fun (fun u _ => ?_) measurableSet_Ioi).mp (h.add hneg)
    simp only [Pi.add_apply]
    rw [hsplit u]; ring
  · intro h
    refine (integrableOn_congr_fun (fun u _ => ?_) measurableSet_Ioi).mp (h.sub hneg)
    simp only [Pi.sub_apply]
    rw [hsplit u]

end N

#print axioms N.walk_sq
#print axioms N.swayAt_iff_alignment
#print axioms N.swayAt_iff_attraction
