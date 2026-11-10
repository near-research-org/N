import Mathlib

/-! **Γ_λ · Δ on the two-time square is the ruler length of the births λ closes (099).**

Growing by λ closes the clocks of λ's births (099, exact counts). On the ruler (log scale) those
births generate the subgroup of ℝ spanned by their log p. One birth: the subgroup is cyclic,
ℤ · log p, a circle of length log p = Λ(p^k). Two distinct births: the subgroup is not cyclic, so
it is dense (`AddSubgroup.dense_or_cyclic`) and closes no circle: length 0 = Λ. -/

namespace N.TwoTime

open Real

/-- Two distinct births never share a ruler step: log p and log q have no common multiple-generator. -/
theorem two_births_not_cyclic {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (g : ℝ)
    (h1 : Real.log p ∈ AddSubgroup.zmultiples g) (h2 : Real.log q ∈ AddSubgroup.zmultiples g) :
    False := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  simp only [zsmul_eq_mul] at ha hb
  have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have lq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  -- b · log p = a · log q
  have key : (b : ℝ) * Real.log p = (a : ℝ) * Real.log q := by rw [← ha, ← hb]; ring
  -- a and b have the same sign as g, so |b| log p = |a| log q
  have key' : (b.natAbs : ℝ) * Real.log p = (a.natAbs : ℝ) * Real.log q := by
    rcases lt_trichotomy g 0 with hg | hg | hg
    · have ha' : a < 0 := by
        by_contra h; push Not at h
        have : (a : ℝ) * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast h) hg.le
        linarith
      have hb' : b < 0 := by
        by_contra h; push Not at h
        have : (b : ℝ) * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast h) hg.le
        linarith
      have e1 : (a.natAbs : ℝ) = -(a : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast ha')]
      have e2 : (b.natAbs : ℝ) = -(b : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hb')]
      rw [e1, e2]; linarith
    · rw [hg, mul_zero] at ha; linarith
    · have ha' : 0 ≤ a := by
        by_contra h; push Not at h
        have : (a : ℝ) * g < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast h) hg
        linarith
      have hb' : 0 ≤ b := by
        by_contra h; push Not at h
        have : (b : ℝ) * g < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast h) hg
        linarith
      have e1 : (a.natAbs : ℝ) = (a : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast ha')]
      have e2 : (b.natAbs : ℝ) = (b : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hb')]
      rw [e1, e2]; exact key
  have hb0 : b.natAbs ≠ 0 := by
    apply Int.natAbs_ne_zero.mpr
    rintro rfl
    simp at hb
    linarith
  -- p^|b| = q^|a|
  have hpow : ((p ^ b.natAbs : ℕ) : ℝ) = ((q ^ a.natAbs : ℕ) : ℝ) := by
    have hpos1 : (0 : ℝ) < ((p ^ b.natAbs : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hp.pos _
    have hpos2 : (0 : ℝ) < ((q ^ a.natAbs : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hq.pos _
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hpos1) (Set.mem_Ioi.mpr hpos2)
    push_cast
    rw [Real.log_pow, Real.log_pow]
    exact key'
  have hnat : p ^ b.natAbs = q ^ a.natAbs := by exact_mod_cast hpow
  have hdvd : p ∣ q ^ a.natAbs := by
    rw [← hnat]; exact dvd_pow_self p hb0
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))

/-- Two births close no circle: the ruler subgroup they span is dense. -/
theorem two_births_dense {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Dense ((AddSubgroup.closure {Real.log p, Real.log q} : AddSubgroup ℝ) : Set ℝ) := by
  rcases AddSubgroup.dense_or_cyclic (AddSubgroup.closure {Real.log p, Real.log q}) with h | ⟨g, hg⟩
  · exact h
  · exfalso
    apply two_births_not_cyclic hp hq hpq g
    · rw [AddSubgroup.zmultiples_eq_closure, ← hg]; exact AddSubgroup.subset_closure (by simp)
    · rw [AddSubgroup.zmultiples_eq_closure, ← hg]; exact AddSubgroup.subset_closure (by simp)

/-- One birth closes a circle of ruler length log p, which is Λ(p^k). -/
theorem one_birth_circle {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k ≠ 0) :
    AddSubgroup.closure {Real.log p} = AddSubgroup.zmultiples (Real.log p) ∧
      ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
  refine ⟨(AddSubgroup.zmultiples_eq_closure _).symm, ?_⟩
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]

#print axioms two_births_dense
#print axioms one_birth_circle

end N.TwoTime
