import FTN

/-!
# Power bounds under finite prime-birth changes

A fixed prime birth applies the same scale difference twice. For walks
vanishing at zero, that difference is reversible with a finite bound on its
inverse at each positive power exponent. We apply this to the retained FTN
walk with finitely many births omitted.
-/

namespace PrimeBirthBounds

/-- A power bound uniform in the reach. -/
def HasPowerBound (α : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C * (n : ℝ) ^ α

/-- The first difference between a reach and that reach divided by `p`. -/
def difference (p : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n - f (n / p)

private theorem powerBound_difference_iff {α : ℝ} (hα : 0 < α)
    {p : ℕ} (hp : 1 < p) {f : ℕ → ℝ} (hzero : f 0 = 0) :
    HasPowerBound α (difference p f) ↔ HasPowerBound α f := by
  constructor
  · rintro ⟨D, hD, hdifference⟩
    let ratio : ℝ := ((p : ℝ)⁻¹) ^ α
    have hprime : (1 : ℝ) < p := by exact_mod_cast hp
    have hp_nonneg : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hratio_lt : ratio < 1 := by
      simpa [ratio] using Real.rpow_lt_rpow hp_nonneg
        ((inv_lt_one₀ (by linarith : (0 : ℝ) < p)).2 hprime) hα
    have hdenom : 0 < 1 - ratio := sub_pos.mpr hratio_lt
    let C := D / (1 - ratio)
    have hC : 0 ≤ C := div_nonneg hD hdenom.le
    have hC_eq : D + C * ratio = C := by
      have h := div_mul_cancel₀ D hdenom.ne'
      change C * (1 - ratio) = D at h
      linarith
    refine ⟨C, hC, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst n
        rw [hzero, abs_zero]
        positivity
      have hdivision : (n / p : ℕ) < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp
      have hrpow : (((n / p : ℕ) : ℝ) ^ α) ≤ (n : ℝ) ^ α * ratio := by
        calc
          (((n / p : ℕ) : ℝ) ^ α) ≤ ((n : ℝ) / p) ^ α :=
            Real.rpow_le_rpow (by positivity) Nat.cast_div_le hα.le
          _ = (n : ℝ) ^ α * ratio := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) hp_nonneg]
      have hsplit : f n = difference p f n + f (n / p) := by
        simp [difference]
      calc
        |f n| = |difference p f n + f (n / p)| := congrArg abs hsplit
        _ ≤ |difference p f n| + |f (n / p)| := abs_add_le _ _
        _ ≤ D * (n : ℝ) ^ α + C * (((n / p : ℕ) : ℝ) ^ α) :=
          add_le_add (hdifference n) (ih _ hdivision)
        _ ≤ D * (n : ℝ) ^ α + C * ((n : ℝ) ^ α * ratio) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow hC)
        _ = (D + C * ratio) * (n : ℝ) ^ α := by ring
        _ = C * (n : ℝ) ^ α := by rw [hC_eq]
  · rintro ⟨C, hC, hbound⟩
    refine ⟨2 * C, by positivity, fun n => ?_⟩
    have hrpow : (((n / p : ℕ) : ℝ) ^ α) ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_le_self n p) hα.le
    calc
      |difference p f n| = |f n - f (n / p)| := rfl
      _ ≤ |f n| + |f (n / p)| := abs_sub _ _
      _ ≤ C * (n : ℝ) ^ α + C * (((n / p : ℕ) : ℝ) ^ α) :=
        add_le_add (hbound n) (hbound (n / p))
      _ ≤ C * (n : ℝ) ^ α + C * (n : ℝ) ^ α :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hrpow hC)
      _ = 2 * C * (n : ℝ) ^ α := by ring

/-- The actual FTN tally, with a fixed set of births omitted at every reach. -/
def walkOmitting (omitted : Finset ℕ) (n : ℕ) : ℝ :=
  (N.tally (N.bornBy n \ omitted) n : ℤ)

private theorem arrow_omitting_stable (omitted : Finset ℕ) {k horizon : ℕ}
    (hk_pos : 1 ≤ k) (hle : k ≤ horizon) :
    N.classArrow (N.bornBy horizon \ omitted) k =
      N.classArrow (N.bornBy k \ omitted) k := by
  unfold N.classArrow
  symm
  refine Finset.prod_subset ?_ ?_
  · intro p hp
    obtain ⟨hborn, homitted⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp_le, hp_prime⟩ := N.mem_bornBy.mp hborn
    exact Finset.mem_sdiff.mpr ⟨N.mem_bornBy.mpr ⟨hp_le.trans hle, hp_prime⟩, homitted⟩
  · intro p hp hp_not
    obtain ⟨hborn, homitted⟩ := Finset.mem_sdiff.mp hp
    have hp_prime := (N.mem_bornBy.mp hborn).2
    have hp_not_dvd : ¬ p ∣ k := by
      intro hdvd
      have hp_le := Nat.le_of_dvd hk_pos hdvd
      exact hp_not (Finset.mem_sdiff.mpr ⟨N.mem_bornBy.mpr ⟨hp_le, hp_prime⟩, homitted⟩)
    have hp_not_sq : ¬ p ^ 2 ∣ k :=
      fun hdvd => hp_not_dvd ((dvd_pow_self p two_ne_zero).trans hdvd)
    simp [N.localArrow, hp_not_dvd, hp_not_sq]

private theorem tally_omitting_stable (omitted : Finset ℕ) {n horizon : ℕ}
    (hle : n ≤ horizon) :
    N.tally (N.bornBy horizon \ omitted) n = N.tally (N.bornBy n \ omitted) n := by
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk_pos, hk_le⟩ := Finset.mem_Icc.mp hk
  exact (arrow_omitting_stable omitted hk_pos (hk_le.trans hle)).trans
    (arrow_omitting_stable omitted hk_pos hk_le).symm

theorem walkOmitting_empty :
    walkOmitting ∅ = fun n => (N.walk n : ℝ) := by
  funext n
  unfold walkOmitting
  congr 1
  unfold N.walk N.tally
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk_pos, hk_le⟩ := Finset.mem_Icc.mp hk
  rw [N.spin_eq_classArrow]
  simpa using arrow_omitting_stable ∅ hk_pos hk_le

private theorem omitted_zero (omitted : Finset ℕ) : walkOmitting omitted 0 = 0 := by
  simp [walkOmitting, N.tally]

/-- Adding back a single previously omitted prime applies two scale differences. -/
theorem walkOmitting_eq_difference {omitted : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hp_not : p ∉ omitted) :
    walkOmitting omitted = difference p (difference p (walkOmitting (insert p omitted))) := by
  funext n
  let S := N.bornBy n \ insert p omitted
  have hS : ∀ k ∈ S, k.Prime := fun k hk => (N.mem_bornBy.mp (Finset.mem_sdiff.mp hk).1).2
  have hpS : p ∉ S := by simp [S]
  have hshift (m : ℕ) (hm : m ≤ n) :
      (N.tally S m : ℝ) = walkOmitting (insert p omitted) m := by
    unfold walkOmitting S
    exact congrArg (fun z : ℤ => (z : ℝ)) (tally_omitting_stable (insert p omitted) hm)
  have hrestore : N.tally (insert p S) n = N.tally (N.bornBy n \ omitted) n := by
    by_cases hp_le : p ≤ n
    · congr 1
      ext k
      by_cases hkp : k = p
      · subst k
        simp [hp_not, N.mem_bornBy.mpr ⟨hp_le, hp⟩]
      · simp [S, hkp]
    · refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk_pos, hk_le⟩ := Finset.mem_Icc.mp hk
      have hs : S = N.bornBy n \ omitted := by
        ext r
        by_cases hrp : r = p
        · subst r
          simp [S, N.mem_bornBy, hp_le]
        · simp [S, hrp]
      have hp_not_dvd : ¬ p ∣ k :=
        fun hdvd => hp_le ((Nat.le_of_dvd hk_pos hdvd).trans hk_le)
      have hp_not_sq : ¬ p ^ 2 ∣ k :=
        fun hdvd => hp_not_dvd ((dvd_pow_self p two_ne_zero).trans hdvd)
      rw [N.classArrow_insert hpS, hs]
      simp [N.localArrow, hp_not_dvd, hp_not_sq]
  have hlaw : (N.tally (insert p S) n : ℝ) =
      (N.tally S n : ℝ) - 2 * (N.tally S (n / p) : ℝ) + (N.tally S (n / p ^ 2) : ℝ) := by
    exact_mod_cast N.birth_update hS hp hpS n
  rw [hrestore, hshift n le_rfl, hshift _ (Nat.div_le_self _ _),
    hshift _ (Nat.div_le_self _ _)] at hlaw
  change walkOmitting omitted n = _ at hlaw
  rw [hlaw]
  unfold difference
  rw [Nat.div_div_eq_div_mul, ← pow_two]
  ring

/-- At every positive exponent, deleting a fixed finite set of primes preserves
the existence of a uniform power bound on the FTN walk. -/
theorem powerBound_walkOmitting_iff {α : ℝ} (hα : 0 < α)
    (omitted : Finset ℕ) (hprimes : ∀ p ∈ omitted, p.Prime) :
    HasPowerBound α (walkOmitting omitted) ↔ HasPowerBound α (fun n => (N.walk n : ℝ)) := by
  rw [← walkOmitting_empty]
  classical
  induction omitted using Finset.induction_on with
  | empty => rfl
  | @insert p omitted hp_not ih =>
    have hp := hprimes p (Finset.mem_insert_self p omitted)
    have hsmaller : ∀ q ∈ omitted, Nat.Prime q :=
      fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    have hstep : HasPowerBound α (walkOmitting omitted) ↔
        HasPowerBound α (walkOmitting (insert p omitted)) := by
      rw [walkOmitting_eq_difference hp hp_not]
      exact (powerBound_difference_iff hα hp.one_lt (by simp [difference])).trans
        (powerBound_difference_iff hα hp.one_lt (omitted_zero _))
    exact hstep.symm.trans (ih hsmaller)

end PrimeBirthBounds

#print axioms PrimeBirthBounds.walkOmitting_eq_difference
#print axioms PrimeBirthBounds.walkOmitting_empty
#print axioms PrimeBirthBounds.powerBound_walkOmitting_iff
