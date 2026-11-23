import CommonBlockSpin
import DivisorSpin

set_option autoImplicit false

namespace FTM.SixRingResonance

open scoped BigOperators

section WholeTurn

open scoped Classical

variable {R : Type*} [CommMonoid R]

/-- The six-ring spun by a whole number of turns: the frequency exponent `6(j+1)`
leaves only the unit mask. -/
theorem whole_turn_value (χ : MulChar R ℂ) (h6 : χ ^ 6 = 1) (j : ℕ) (x : R) :
    χ x ^ (6 * (j + 1)) = if IsUnit x then 1 else 0 := by
  by_cases hx : IsUnit x
  · simp only [hx, ↓reduceIte]
    rw [pow_mul, ← MulChar.pow_apply' χ (by norm_num : (6 : ℕ) ≠ 0), h6, MulChar.one_apply hx,
      one_pow]
  · simp only [hx, ↓reduceIte]
    rw [MulChar.map_nonunit χ hx, zero_pow (by omega)]

/-- The two-column frequency weight of the C = 1 resonant branch at one prime. -/
def resonantWeight (χ : MulChar R ℂ) (j : ℕ) (x y : R) : ℂ :=
  χ x ^ (6 * (j + 1)) * star (χ y ^ (6 * (j + 1)))

theorem resonantWeight_eq (χ : MulChar R ℂ) (h6 : χ ^ 6 = 1) (j : ℕ) (x y : R) :
    resonantWeight χ j x y = (if IsUnit x then 1 else 0) * (if IsUnit y then 1 else 0) := by
  unfold resonantWeight
  rw [whole_turn_value χ h6, whole_turn_value χ h6]
  split_ifs <;> simp

/-- Which spin fails: the unit rotation of the six-ring acts on the resonant branch with
phase one, so it is a symmetry and gives no cancellation. -/
theorem resonant_spin_fixed (χ : MulChar R ℂ) (h6 : χ ^ 6 = 1) (j : ℕ) (a : Rˣ) (x y : R) :
    resonantWeight χ j ((a : R) * x) y = 1 * resonantWeight χ j x y := by
  rw [one_mul, resonantWeight_eq χ h6, resonantWeight_eq χ h6]
  simp only [Units.isUnit_units_mul]

/-- The complete two-column mean of the resonant branch is the squared unit count. -/
theorem resonant_complete_sum [Fintype R] [DecidablePred (fun x : R => IsUnit x)]
    (χ : MulChar R ℂ) (h6 : χ ^ 6 = 1) (j : ℕ) :
    ∑ x : R, ∑ y : R, resonantWeight χ j x y =
      ((Finset.univ.filter (fun x : R => IsUnit x)).card : ℂ) ^ 2 := by
  simp_rw [resonantWeight_eq χ h6 j]
  rw [← Finset.sum_mul_sum, sq, Finset.natCast_card_filter]
  congr 1 <;> exact Finset.sum_congr rfl (fun x _ => by congr)

end WholeTurn

theorem field_resonant_complete_sum {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (h6 : χ ^ 6 = 1) (j : ℕ) :
    ∑ x : F, ∑ y : F, resonantWeight χ j x y = ((Fintype.card F : ℂ) - 1) ^ 2 := by
  classical
  rw [resonant_complete_sum χ h6 j]
  have hfilter : (Finset.univ.filter (fun x : F => IsUnit x)) = Finset.univ.erase 0 := by
    ext x
    simp [isUnit_iff_ne_zero]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem six_ring_whole_turn
    (x : (FTM.CommutativeMonoids.p.together FTM.CommutativeMonoids.q).Carrier) :
    (FTM.CommutativeMonoids.p.together FTM.CommutativeMonoids.q).spin.forward^[6] x = x := by
  rcases x with ⟨u, v⟩
  cases u <;> cases v <;> rfl

section ActualSixRing

open OAI OAI.SevenEighths OAI.CompletedGauss OAI.ConcretePrimeRowBridge
open CenteredMomentCorrelation CenteredMomentCommonSupport ProbeGramCommon
open ProbePhysical CanonicalQuadraticSieve CanonicalRowCompletion RayFourExpansion

local notation "O" => OAI.ActualEisensteinCubic.O

theorem actualSextic_whole_turn (P : Ideal O) [P.IsMaximal] (hg : goodLambda ∉ P)
    (hc : ringChar (O ⧸ P) ≠ 2) : actualSextic P hg ^ 6 = 1 := by
  rw [← CenteredMomentCanonical.actualSextic_order_six P hg hc]
  exact pow_orderOf_eq_one _

/-- The actual OAI row factor at a prime whose frequency valuation is a positive multiple
of six: the sextic phase disappears and only the two unit masks remain. -/
theorem resonant_row_factor (P : Ideal O) [P.IsMaximal] (hg : goodLambda ∉ P)
    (J : Ideal O) (r : O) (j : ℕ) (hfactor : Ideal.span {r} = J * P ^ (6 * (j + 1)))
    (x y : O) :
    idealRowHom x (Ideal.span {r}) * star (idealRowHom y (Ideal.span {r})) =
      idealRowHom x J * star (idealRowHom y J) *
        resonantWeight (actualSextic P hg) j (Ideal.Quotient.mk P x) (Ideal.Quotient.mk P y) := by
  rw [hfactor, map_mul, map_mul, map_pow, map_pow, idealRowHom_prime x P hg,
    idealRowHom_prime y P hg, star_mul]
  unfold resonantWeight
  ring

/-- The six-ring unit rotation of a column residue at `P` fixes the resonant row factor. -/
theorem resonant_row_spin_fixed (P : Ideal O) [P.IsMaximal] (hg : goodLambda ∉ P)
    (hc : ringChar (O ⧸ P) ≠ 2) (j : ℕ) (a : (O ⧸ P)ˣ) (x x' y : O)
    (hx : Ideal.Quotient.mk P x' = a * Ideal.Quotient.mk P x) :
    resonantWeight (actualSextic P hg) j (Ideal.Quotient.mk P x') (Ideal.Quotient.mk P y) =
      resonantWeight (actualSextic P hg) j (Ideal.Quotient.mk P x) (Ideal.Quotient.mk P y) := by
  rw [hx, resonant_spin_fixed _ (actualSextic_whole_turn P hg hc) j a, one_mul]

end ActualSixRing

section Cube

variable {ι : Type*} [DecidableEq ι]

/-- The prime-once column: a squarefree column is a cube of two-rings, one per prime;
`T` is the inverse part `I`, the rest is the plain part `J`, and `w` gives prime norms. -/
def cubeCoefficient (w : ι → ℕ) (D : ℕ) (s : Finset ι) : ℂ :=
  ∑ T ∈ s.powerset, (-1 : ℂ) ^ T.card * (if ∏ i ∈ T, w i ≤ D then 1 else 0)

/-- Moving the prime `q` between the inverse and plain parts is the native two-spin. -/
theorem cube_toggle (f : Finset ι → ℂ) (q : ι) (t : Finset ι) (hq : q ∉ t) :
    ∑ T ∈ (insert q t).powerset, (-1 : ℂ) ^ T.card * f T =
      ∑ T ∈ t.powerset, (-1 : ℂ) ^ T.card * (f T - f (insert q T)) := by
  rw [Finset.sum_powerset_insert hq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
  rw [Finset.card_insert_of_notMem hqT, pow_succ]
  have h := FTM.DivisorSpin.native_pair_difference ((-1 : ℂ) ^ T.card) (f T) (f (insert q T))
  linear_combination h

/-- The toggle keeps the column, hence every outer window and the resonant phase; it fails
only at the inverse cutoff, leaving the boundary `d ≤ D < N(q) d`. -/
theorem cube_window_toggle (w : ι → ℕ) (D : ℕ) (q : ι) (t : Finset ι) (hq : q ∉ t)
    (hw : 0 < w q) :
    cubeCoefficient w D (insert q t) =
      ∑ T ∈ t.powerset, (-1 : ℂ) ^ T.card *
        (if ∏ i ∈ T, w i ≤ D ∧ D < w q * ∏ i ∈ T, w i then 1 else 0) := by
  unfold cubeCoefficient
  rw [cube_toggle _ q t hq]
  apply Finset.sum_congr rfl
  intro T hT
  have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
  rw [Finset.prod_insert hqT]
  congr 1
  have hle : ∏ i ∈ T, w i ≤ w q * ∏ i ∈ T, w i := Nat.le_mul_of_pos_left _ hw
  by_cases h2 : w q * ∏ i ∈ T, w i ≤ D
  · have h1 : ∏ i ∈ T, w i ≤ D := hle.trans h2
    simp [h1, h2]
  · by_cases h1 : ∏ i ∈ T, w i ≤ D
    · simp [h1, h2, not_le.mp h2]
    · simp [h1, h2]

/-- The resonant column sum after one toggle per column: arbitrary outer weights `W`
(window, frequency twist, coprimality with the resonant frequency) are untouched. -/
theorem resonant_column_boundary (w : ι → ℕ) (hw : ∀ i, 0 < w i) (D : ℕ)
    (cols : Finset (Finset ι)) (sel : Finset ι → ι) (hsel : ∀ s ∈ cols, sel s ∈ s)
    (W : Finset ι → ℂ) :
    ∑ s ∈ cols, W s * cubeCoefficient w D s =
      ∑ s ∈ cols, W s * ∑ T ∈ (s.erase (sel s)).powerset, (-1 : ℂ) ^ T.card *
        (if ∏ i ∈ T, w i ≤ D ∧ D < w (sel s) * ∏ i ∈ T, w i then 1 else 0) := by
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  conv_lhs => rw [← Finset.insert_erase (hsel s hs)]
  exact cube_window_toggle w D (sel s) _ (Finset.notMem_erase _ _) (hw _)

/-- The inverse ring after the plain ring is completed: each inverse prime carries the
weight `1/(N P + 1)`. -/
noncomputable def cubeMollifier (w : ι → ℕ) (D : ℕ) (s : Finset ι) : ℂ :=
  ∑ T ∈ s.powerset, (-1 : ℂ) ^ T.card * ((if ∏ i ∈ T, w i ≤ D then 1 else 0) /
    ∏ i ∈ T, ((w i : ℂ) + 1))

/-- Inside the cutoff the completed toggle no longer cancels: the native two-spin pair of
weights `1` and `1/(N q + 1)` leaves the factor `N q/(N q + 1)` at every prime. -/
theorem cube_mollifier_inside (w : ι → ℕ) (hw : ∀ i, 0 < w i) (D : ℕ) (s : Finset ι)
    (hs : ∏ i ∈ s, w i ≤ D) :
    cubeMollifier w D s = ∏ i ∈ s, ((w i : ℂ) / ((w i : ℂ) + 1)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [cubeMollifier, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      pow_zero, Finset.prod_empty, one_mul, div_one]
    simp only [Finset.prod_empty] at hs
    simp [hs]
  | insert q t hq ih =>
    have hst : ∏ i ∈ t, w i ≤ D := by
      rw [Finset.prod_insert hq] at hs
      exact (Nat.le_mul_of_pos_left _ (hw q)).trans hs
    have hsub (T : Finset ι) (hT : T ∈ t.powerset) :
        ∏ i ∈ T, w i ≤ ∏ i ∈ t, w i :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.mem_powerset.mp hT)
        (fun i _ _ => hw i)
    have hq1 : ((w q : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < (w q : ℝ) + 1 := by positivity
      exact_mod_cast this.ne'
    have hpair (T : Finset ι) (hT : T ∈ t.powerset) :
        (if ∏ i ∈ T, w i ≤ D then (1 : ℂ) else 0) / ∏ i ∈ T, ((w i : ℂ) + 1) -
          (if ∏ i ∈ insert q T, w i ≤ D then (1 : ℂ) else 0) /
            ∏ i ∈ insert q T, ((w i : ℂ) + 1) =
        ((w q : ℂ) / ((w q : ℂ) + 1)) *
          ((if ∏ i ∈ T, w i ≤ D then (1 : ℂ) else 0) / ∏ i ∈ T, ((w i : ℂ) + 1)) := by
      have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
      have hT1 : ∏ i ∈ T, w i ≤ D := (hsub T hT).trans hst
      have hT2 : ∏ i ∈ insert q T, w i ≤ D := by
        rw [Finset.prod_insert hqT]
        rw [Finset.prod_insert hq] at hs
        exact (Nat.mul_le_mul_left _ (hsub T hT)).trans hs
      have hprod : ∏ i ∈ T, ((w i : ℂ) + 1) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        have : (0 : ℝ) < (w i : ℝ) + 1 := by positivity
        exact_mod_cast this.ne'
      simp only [hT1, hT2, ↓reduceIte]
      rw [Finset.prod_insert hqT]
      field_simp
      ring
    unfold cubeMollifier
    rw [cube_toggle _ q t hq, Finset.prod_insert hq, ← ih hst]
    unfold cubeMollifier
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [hpair T hT]
    ring

theorem cube_mollifier_inside_ne_zero (w : ι → ℕ) (hw : ∀ i, 0 < w i) (D : ℕ)
    (s : Finset ι) (hs : ∏ i ∈ s, w i ≤ D) : cubeMollifier w D s ≠ 0 := by
  rw [cube_mollifier_inside w hw D s hs, Finset.prod_ne_zero_iff]
  intro i _
  apply div_ne_zero
  · exact_mod_cast (hw i).ne'
  · have : (0 : ℝ) < (w i : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'

/-- The `q`-fiber of a column is the toggle's cutoff residual: the column at scale `D`
minus the column at scale `D / N q`. -/
theorem cube_fiber (w : ι → ℕ) (D : ℕ) (q : ι) (t : Finset ι) (hq : q ∉ t) (hw : 0 < w q) :
    cubeCoefficient w D (insert q t) = cubeCoefficient w D t - cubeCoefficient w (D / w q) t := by
  unfold cubeCoefficient
  rw [cube_toggle _ q t hq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
  have hiff : (w q * ∏ i ∈ T, w i ≤ D) ↔ (∏ i ∈ T, w i ≤ D / w q) := by
    rw [Nat.le_div_iff_mul_le hw, mul_comm]
  rw [Finset.prod_insert hqT]
  simp only [hiff]
  ring

/-- The pair-coupling of the C = 1 branch: the common primes of two columns form a complete
cube whose two-ring toggles cancel unless it is empty. -/
theorem coupling_projector (s₁ s₂ : Finset ι) :
    (if Disjoint s₁ s₂ then (1 : ℂ) else 0) = ∑ B ∈ (s₁ ∩ s₂).powerset, (-1 : ℂ) ^ B.card := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := s₁ ∩ s₂)
  have h' : (∑ B ∈ (s₁ ∩ s₂).powerset, (-1 : ℂ) ^ B.card) =
      if s₁ ∩ s₂ = ∅ then 1 else 0 := by
    exact_mod_cast h
  rw [h']
  simp only [Finset.disjoint_iff_inter_eq_empty]

/-- The coupled resonant term is the signed sum of the squared fibers. -/
theorem coupled_resonant_sum (U : Finset ι) (cols : Finset (Finset ι))
    (hU : ∀ s ∈ cols, s ⊆ U) (f : Finset ι → ℂ) :
    ∑ s₁ ∈ cols, ∑ s₂ ∈ cols, (if Disjoint s₁ s₂ then (1 : ℂ) else 0) * (f s₁ * f s₂) =
      ∑ B ∈ U.powerset, (-1 : ℂ) ^ B.card * (∑ s ∈ cols.filter (fun s => B ⊆ s), f s) ^ 2 := by
  have hexpand (s₁ s₂ : Finset ι) (h₁ : s₁ ∈ cols) :
      (if Disjoint s₁ s₂ then (1 : ℂ) else 0) * (f s₁ * f s₂) =
        ∑ B ∈ U.powerset, (-1 : ℂ) ^ B.card *
          ((if B ⊆ s₁ then f s₁ else 0) * (if B ⊆ s₂ then f s₂ else 0)) := by
    have hset : U.powerset.filter (fun B => B ⊆ s₁ ∧ B ⊆ s₂) = (s₁ ∩ s₂).powerset := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        exact ⟨h.1.trans (hU s₁ h₁), h⟩
    rw [coupling_projector, Finset.sum_mul, ← hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro B _
    by_cases hb1 : B ⊆ s₁ <;> by_cases hb2 : B ⊆ s₂ <;> simp [hb1, hb2]
  calc
    _ = ∑ s₁ ∈ cols, ∑ s₂ ∈ cols, ∑ B ∈ U.powerset, (-1 : ℂ) ^ B.card *
          ((if B ⊆ s₁ then f s₁ else 0) * (if B ⊆ s₂ then f s₂ else 0)) := by
        apply Finset.sum_congr rfl
        intro s₁ h₁
        apply Finset.sum_congr rfl
        intro s₂ _
        exact hexpand s₁ s₂ h₁
    _ = ∑ B ∈ U.powerset, ∑ s₁ ∈ cols, ∑ s₂ ∈ cols, (-1 : ℂ) ^ B.card *
          ((if B ⊆ s₁ then f s₁ else 0) * (if B ⊆ s₂ then f s₂ else 0)) := by
        rw [Finset.sum_congr rfl (fun s₁ _ => Finset.sum_comm), Finset.sum_comm]
    _ = _ := by
        apply Finset.sum_congr rfl
        intro B _
        rw [Finset.sum_filter, sq, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s₁ _
        rw [Finset.mul_sum]

end Cube

#print axioms whole_turn_value
#print axioms resonant_spin_fixed
#print axioms resonant_complete_sum
#print axioms field_resonant_complete_sum
#print axioms six_ring_whole_turn
#print axioms actualSextic_whole_turn
#print axioms resonant_row_factor
#print axioms resonant_row_spin_fixed
#print axioms cube_toggle
#print axioms cube_window_toggle
#print axioms resonant_column_boundary
#print axioms cube_mollifier_inside
#print axioms cube_mollifier_inside_ne_zero
#print axioms cube_fiber
#print axioms coupling_projector
#print axioms coupled_resonant_sum

end FTM.SixRingResonance
