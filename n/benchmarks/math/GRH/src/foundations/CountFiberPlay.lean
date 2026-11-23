import SixRingResonance
import ArmsCancellation

set_option autoImplicit false

namespace FTM.CountFiberPlay

open scoped BigOperators
open ArithmeticFunction

section Columns

variable {ι : Type*} [DecidableEq ι]

/-- The Möbius detector column with a character: the prime ring `i` carries the spin `c i`. -/
def twistedColumn (w : ι → ℕ) (c : ι → ℂ) (D : ℕ) (s : Finset ι) : ℂ :=
  ∑ T ∈ s.powerset, (-1 : ℂ) ^ T.card * ((∏ i ∈ T, c i) * (if ∏ i ∈ T, w i ≤ D then 1 else 0))

/-- The plain (unweighted) detector column with the same character. -/
def plainColumn (w : ι → ℕ) (c : ι → ℂ) (D : ℕ) (s : Finset ι) : ℂ :=
  ∑ T ∈ s.powerset, ((∏ i ∈ T, c i) * (if ∏ i ∈ T, w i ≤ D then 1 else 0))

/-- The twisted fiber: the native two-spin at `q` turns the column at cutoff `D` into the column
without `q` at `D`, minus the spin `c q` of the column without `q` at `D / N q`. -/
theorem twisted_cube_fiber (w : ι → ℕ) (c : ι → ℂ) (D : ℕ) (q : ι) (t : Finset ι)
    (hq : q ∉ t) (hw : 0 < w q) :
    twistedColumn w c D (insert q t) =
      twistedColumn w c D t - c q * twistedColumn w c (D / w q) t := by
  unfold twistedColumn
  rw [FTM.SixRingResonance.cube_toggle _ q t hq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
  have hiff : (w q * ∏ i ∈ T, w i ≤ D) ↔ (∏ i ∈ T, w i ≤ D / w q) := by
    rw [Nat.le_div_iff_mul_le hw, mul_comm]
  rw [Finset.prod_insert hqT, Finset.prod_insert hqT]
  simp only [hiff]
  ring

/-- The plain fiber: the same move adds the spun lower column instead of subtracting it. -/
theorem plain_cube_fiber (w : ι → ℕ) (c : ι → ℂ) (D : ℕ) (q : ι) (t : Finset ι)
    (hq : q ∉ t) (hw : 0 < w q) :
    plainColumn w c D (insert q t) = plainColumn w c D t + c q * plainColumn w c (D / w q) t := by
  unfold plainColumn
  rw [Finset.sum_powerset_insert hq, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
  have hiff : (w q * ∏ i ∈ T, w i ≤ D) ↔ (∏ i ∈ T, w i ≤ D / w q) := by
    rw [Nat.le_div_iff_mul_le hw, mul_comm]
  rw [Finset.prod_insert hqT, Finset.prod_insert hqT]
  simp only [hiff]
  ring

/-- A half turn `c q = -1` undoes the Möbius toggle (the two columns add) and imposes it on the
plain column (they subtract). -/
theorem half_turn_opposition (w : ι → ℕ) (c : ι → ℂ) (D : ℕ) (q : ι) (t : Finset ι)
    (hq : q ∉ t) (hw : 0 < w q) (hc : c q = -1) :
    twistedColumn w c D (insert q t) = twistedColumn w c D t + twistedColumn w c (D / w q) t ∧
      plainColumn w c D (insert q t) = plainColumn w c D t - plainColumn w c (D / w q) t := by
  constructor
  · rw [twisted_cube_fiber w c D q t hq hw, hc]
    ring
  · rw [plain_cube_fiber w c D q t hq hw, hc]
    ring

/-- A whole turn `c q = 1` is the plain toggle: the Möbius columns subtract, the plain ones add. -/
theorem whole_turn_opposition (w : ι → ℕ) (c : ι → ℂ) (D : ℕ) (q : ι) (t : Finset ι)
    (hq : q ∉ t) (hw : 0 < w q) (hc : c q = 1) :
    twistedColumn w c D (insert q t) = twistedColumn w c D t - twistedColumn w c (D / w q) t ∧
      plainColumn w c D (insert q t) = plainColumn w c D t + plainColumn w c (D / w q) t := by
  constructor
  · rw [twisted_cube_fiber w c D q t hq hw, hc]
    ring
  · rw [plain_cube_fiber w c D q t hq hw, hc]
    ring

private theorem prod_le_of_insert (w : ι → ℕ) (hw : ∀ i, 0 < w i) (D : ℕ) (q : ι) (t : Finset ι)
    (hq : q ∉ t) (hs : ∏ i ∈ insert q t, w i ≤ D) :
    ∏ i ∈ t, w i ≤ D ∧ ∏ i ∈ t, w i ≤ D / w q := by
  rw [Finset.prod_insert hq] at hs
  refine ⟨(Nat.le_mul_of_pos_left _ (hw q)).trans hs, ?_⟩
  rw [Nat.le_div_iff_mul_le (hw q), mul_comm]
  exact hs

/-- A complete twisted column is the Euler product of the toggles: each fiber contributes
`1 - c q`.  Proved by the fiber, prime ring by prime ring. -/
theorem twisted_complete (w : ι → ℕ) (hw : ∀ i, 0 < w i) (c : ι → ℂ) (s : Finset ι) :
    ∀ D : ℕ, ∏ i ∈ s, w i ≤ D → twistedColumn w c D s = ∏ i ∈ s, (1 - c i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro D hD
    simp only [Finset.prod_empty] at hD
    simp [twistedColumn, hD]
  | insert q t hq ih =>
    intro D hD
    obtain ⟨h1, h2⟩ := prod_le_of_insert w hw D q t hq hD
    rw [twisted_cube_fiber w c D q t hq (hw q), ih D h1, ih (D / w q) h2, Finset.prod_insert hq]
    ring

/-- A complete plain column is the Euler product with the opposite sign: `1 + c q` per fiber. -/
theorem plain_complete (w : ι → ℕ) (hw : ∀ i, 0 < w i) (c : ι → ℂ) (s : Finset ι) :
    ∀ D : ℕ, ∏ i ∈ s, w i ≤ D → plainColumn w c D s = ∏ i ∈ s, (1 + c i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro D hD
    simp only [Finset.prod_empty] at hD
    simp [plainColumn, hD]
  | insert q t hq ih =>
    intro D hD
    obtain ⟨h1, h2⟩ := prod_le_of_insert w hw D q t hq hD
    rw [plain_cube_fiber w c D q t hq (hw q), ih D h1, ih (D / w q) h2, Finset.prod_insert hq]
    ring

/-- The two complete columns multiply to `∏ (1 - c i ^ 2)`: no spin makes both large at once. -/
theorem complete_product (w : ι → ℕ) (hw : ∀ i, 0 < w i) (c : ι → ℂ) (s : Finset ι) (D : ℕ)
    (hD : ∏ i ∈ s, w i ≤ D) :
    twistedColumn w c D s * plainColumn w c D s = ∏ i ∈ s, (1 - c i ^ 2) := by
  rw [twisted_complete w hw c s D hD, plain_complete w hw c s D hD, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- Half turns on every prime ring of a nonempty complete column: the Möbius column is `2^|s|`
and the plain column vanishes. -/
theorem half_turn_complete (w : ι → ℕ) (hw : ∀ i, 0 < w i) (c : ι → ℂ) (s : Finset ι) (D : ℕ)
    (hD : ∏ i ∈ s, w i ≤ D) (hs : s.Nonempty) (hc : ∀ i ∈ s, c i = -1) :
    twistedColumn w c D s = 2 ^ s.card ∧ plainColumn w c D s = 0 := by
  constructor
  · rw [twisted_complete w hw c s D hD, Finset.prod_congr rfl (fun i hi => by rw [hc i hi]),
      Finset.prod_const]
    norm_num
  · rw [plain_complete w hw c s D hD]
    obtain ⟨i, hi⟩ := hs
    exact Finset.prod_eq_zero hi (by rw [hc i hi]; ring)

end Columns

/-- The fiber covariance: pairing `n = p m` with `m` (the toggle) gives `μ(p m) μ(m) = -1` on the
squarefree `m` prime to `p` and `0` elsewhere.  Over the character family this is the exact
correlation of `M(D)` with `χ(p) M(D / p)` when `D < q`. -/
theorem fiber_covariance {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ m ∈ Finset.Ioc 0 M, (moebius (p * m) : ℤ) * moebius m =
      -(((Finset.Ioc 0 M).filter (fun m => ¬ p ∣ m ∧ Squarefree m)).card : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hpm : p ∣ m
  · have hns : ¬ Squarefree (p * m) := by
      intro hsq
      obtain ⟨k, rfl⟩ := hpm
      have hu := hsq p ⟨k, by ring⟩
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp hu)
    rw [moebius_eq_zero_of_not_squarefree hns]
    simp [hpm]
  · rw [FTM.ArmsCancellation.toggle_sign hp hpm]
    by_cases hsq : Squarefree m
    · have h1 := moebius_sq_eq_one_of_squarefree hsq
      simp only [hpm, hsq, not_false_eq_true, and_self, ↓reduceIte, Nat.cast_one]
      linear_combination -h1
    · rw [moebius_eq_zero_of_not_squarefree hsq]
      simp [hpm, hsq]

#print axioms twisted_cube_fiber
#print axioms plain_cube_fiber
#print axioms half_turn_opposition
#print axioms whole_turn_opposition
#print axioms twisted_complete
#print axioms plain_complete
#print axioms complete_product
#print axioms half_turn_complete
#print axioms fiber_covariance

end FTM.CountFiberPlay
