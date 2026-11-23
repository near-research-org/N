import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! **A glyph nudge is never one-signed.**

Changing finitely many glyph sizes or weights changes the spectrum of Weil's form by
D(t) = Σ_j c_j cos(λ_j t): distinct positive frequencies λ_j (the logs of the moved words),
no constant term. If D(t) ≥ 0 for every t, then D = 0.

Under RH, Weil's spectrum is exactly 0 between the zeros (061), so a nonzero nudge, being
negative somewhere, breaks positivity: the integers cannot be moved.

Proof without integrals: G(T) = antiderivative of D(t)(1 + s cos λ_k t) is monotone (its
derivative is ≥ 0 for |s| ≤ 1), vanishes at 0, and equals s c_k T/2 plus a bounded term.
So s c_k ≥ 0 for s = ±1. -/

open Real Finset

namespace N.Forcing

theorem hasDerivAt_sin_div {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => sin (a * t) / a) (cos (a * t)) t := by
  have h := ((Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)).div_const a
  convert h using 1 <;> first | rfl | field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Antiderivative of cos(λ_j t) cos(λ_k t). -/
noncomputable def P (lam : ι → ℝ) (j k : ι) : ℝ → ℝ :=
  if j = k then fun t => t / 2 + sin (2 * lam k * t) / (2 * lam k) / 2
  else fun t => (sin ((lam j - lam k) * t) / (lam j - lam k) +
    sin ((lam j + lam k) * t) / (lam j + lam k)) / 2

theorem hasDerivAt_P (lam : ι → ℝ) (hpos : ∀ j, 0 < lam j) (hinj : Function.Injective lam)
    (j k : ι) (t : ℝ) : HasDerivAt (P lam j k) (cos (lam j * t) * cos (lam k * t)) t := by
  unfold P
  split_ifs with h
  · subst h
    have h2 : (2 * lam j) ≠ 0 := by have := hpos j; positivity
    have := ((hasDerivAt_id t).div_const 2).add ((hasDerivAt_sin_div h2 t).div_const 2)
    convert this using 1
    · rfl
    · rw [show 2 * lam j * t = 2 * (lam j * t) by ring, Real.cos_two_mul]; simp; ring
  · have h1 : lam j - lam k ≠ 0 := sub_ne_zero.mpr fun e => h (hinj e)
    have h2 : lam j + lam k ≠ 0 := by have := hpos j; have := hpos k; positivity
    have := ((hasDerivAt_sin_div h1 t).add (hasDerivAt_sin_div h2 t)).div_const 2
    convert this using 1
    rw [show (lam j - lam k) * t = lam j * t - lam k * t by ring,
      show (lam j + lam k) * t = lam j * t + lam k * t by ring, Real.cos_sub, Real.cos_add]
    ring

theorem abs_sin_div_le (x a : ℝ) : |sin x / a| ≤ 1 / |a| := by
  rw [abs_div]; gcongr; exact abs_sin_le_one x

/-- One side, with tolerance: if the nudge is never below −ε, then s · c_k ≥ −4ε for |s| ≤ 1. -/
theorem side (lam c : ι → ℝ) (hpos : ∀ j, 0 < lam j) (hinj : Function.Injective lam)
    {ε : ℝ} (hε : 0 ≤ ε) (hD : ∀ t, -ε ≤ ∑ j, c j * cos (lam j * t)) (k : ι) {s : ℝ}
    (hs : |s| ≤ 1) : -(4 * ε) ≤ s * c k := by
  set G : ℝ → ℝ := fun t => ∑ j, c j * (sin (lam j * t) / lam j + s * P lam j k t)
  have hG : ∀ t, HasDerivAt G ((∑ j, c j * cos (lam j * t)) * (1 + s * cos (lam k * t))) t := by
    intro t
    have := HasDerivAt.fun_sum (u := Finset.univ) (x := t)
      (A := fun j t => c j * (sin (lam j * t) / lam j + s * P lam j k t))
      (A' := fun j => c j * (cos (lam j * t) + s * (cos (lam j * t) * cos (lam k * t))))
      (fun j _ => ((hasDerivAt_sin_div (hpos j).ne' t).add
        ((hasDerivAt_P lam hpos hinj j k t).const_mul s)).const_mul (c j))
    convert this using 1
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  have hG' : ∀ t, HasDerivAt (fun t => G t + 2 * ε * t)
      ((∑ j, c j * cos (lam j * t)) * (1 + s * cos (lam k * t)) + 2 * ε) t := fun t => by
    have h := (hG t).add ((hasDerivAt_id t).const_mul (2 * ε))
    rw [mul_one] at h
    exact h
  have hmono : Monotone (fun t => G t + 2 * ε * t) := monotone_of_hasDerivAt_nonneg hG' fun t => by
    have : |s * cos (lam k * t)| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg s, abs_cos_le_one (lam k * t), abs_nonneg (cos (lam k * t))]
    have h0 : 0 ≤ 1 + s * cos (lam k * t) := by linarith [neg_abs_le (s * cos (lam k * t))]
    have h2 : 1 + s * cos (lam k * t) ≤ 2 := by linarith [le_abs_self (s * cos (lam k * t))]
    have hDt := hD t
    show 0 ≤ (∑ j, c j * cos (lam j * t)) * (1 + s * cos (lam k * t)) + 2 * ε
    nlinarith [mul_nonneg (by linarith : 0 ≤ (∑ j, c j * cos (lam j * t)) + ε) h0,
      mul_nonneg hε (by linarith : 0 ≤ 2 - (1 + s * cos (lam k * t)))]
  have hG0 : G 0 = 0 := by
    simp only [G, P]; refine Finset.sum_eq_zero fun j _ => ?_; split_ifs <;> simp
  -- the bounded remainder
  set B : ι → ℝ := fun j => |c j| * (1 / lam j + |s| * (1 / |2 * lam k| / 2 +
      1 / |lam j - lam k| / 2 + 1 / |lam j + lam k| / 2))
  set C := ∑ j, B j
  have hterm : ∀ T j, |c j * (sin (lam j * T) / lam j + s * P lam j k T) -
      (if j = k then s * c k * (T / 2) else 0)| ≤ B j := by
    intro T j
    have hl : 1 / |lam j| = 1 / lam j := by rw [abs_of_pos (hpos j)]
    simp only [B, P]
    split_ifs with h
    · subst h
      have e : c j * (sin (lam j * T) / lam j + s * (T / 2 + sin (2 * lam j * T) / (2 * lam j) / 2))
          - s * c j * (T / 2) = c j * (sin (lam j * T) / lam j + s * (sin (2 * lam j * T) / (2 * lam j) / 2)) := by ring
      rw [e, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |sin (lam j * T) / lam j + s * (sin (2 * lam j * T) / (2 * lam j) / 2)|
          ≤ |sin (lam j * T) / lam j| + |s| * (|sin (2 * lam j * T) / (2 * lam j)| / 2) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_div (sin (2 * lam j * T) / (2 * lam j)) 2, abs_two]
          _ ≤ 1 / lam j + |s| * (1 / |2 * lam j| / 2) := by
            gcongr
            · exact hl ▸ abs_sin_div_le _ _
            · exact abs_sin_div_le _ _
          _ ≤ _ := by
            have : 0 ≤ |s| * (1 / |lam j - lam j| / 2 + 1 / |lam j + lam j| / 2) := by positivity
            nlinarith [abs_nonneg s]
    · rw [sub_zero, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |sin (lam j * T) / lam j + s * ((sin ((lam j - lam k) * T) / (lam j - lam k) +
              sin ((lam j + lam k) * T) / (lam j + lam k)) / 2)|
          ≤ |sin (lam j * T) / lam j| + |s| * ((|sin ((lam j - lam k) * T) / (lam j - lam k)| +
              |sin ((lam j + lam k) * T) / (lam j + lam k)|) / 2) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_div _ (2 : ℝ), abs_two]
            gcongr; exact abs_add_le _ _
          _ ≤ 1 / lam j + |s| * ((1 / |lam j - lam k| + 1 / |lam j + lam k|) / 2) := by
            gcongr
            · exact hl ▸ abs_sin_div_le _ _
            · exact abs_sin_div_le _ _
            · exact abs_sin_div_le _ _
          _ ≤ _ := by
            have : 0 ≤ |s| * (1 / |2 * lam k| / 2) := by positivity
            nlinarith [abs_nonneg s]
  have hsplit : ∀ T, G T = s * c k * (T / 2) + ∑ j, (c j * (sin (lam j * T) / lam j + s * P lam j k T) -
      (if j = k then s * c k * (T / 2) else 0)) := by
    intro T; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k]; simp [G]
  have hbound : ∀ T, s * c k * (T / 2) + C ≥ G T := by
    intro T; rw [hsplit T]
    have := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm T j)
    linarith [le_abs_self (∑ j, (c j * (sin (lam j * T) / lam j + s * P lam j k T) -
      (if j = k then s * c k * (T / 2) else 0)))]
  by_contra hneg
  push Not at hneg
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (add_nonneg (one_div_nonneg.mpr (hpos j).le) (by positivity))
  set κ := -(s * c k / 2 + 2 * ε)
  have hκ : 0 < κ := by simp only [κ]; linarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (C + 1) / κ := ⟨_, rfl⟩
  have hT : 0 ≤ T := hTdef ▸ div_nonneg (by linarith) hκ.le
  have h1 : 0 ≤ G T + 2 * ε * T := by
    have := hmono hT; simp only [hG0, mul_zero, add_zero] at this; exact this
  have h2 := hbound T
  have hκT : κ * T = C + 1 := by rw [hTdef]; field_simp
  have : s * c k * (T / 2) + 2 * ε * T = -(κ * T) := by simp only [κ]; ring
  linarith

/-- **Quantitative:** a nudge that never goes below −ε has every coefficient at most 4ε. -/
theorem nudge_rigid_approx (lam c : ι → ℝ) (hpos : ∀ j, 0 < lam j) (hinj : Function.Injective lam)
    {ε : ℝ} (hε : 0 ≤ ε) (hD : ∀ t, -ε ≤ ∑ j, c j * cos (lam j * t)) (k : ι) : |c k| ≤ 4 * ε := by
  have h1 := side lam c hpos hinj hε hD k (s := 1) (by simp)
  have h2 := side lam c hpos hinj hε hD k (s := -1) (by simp)
  rw [abs_le]; constructor <;> linarith

/-- **A nudge that never goes negative is no nudge** (finitely many moved words). -/
theorem nudge_rigid (lam c : ι → ℝ) (hpos : ∀ j, 0 < lam j) (hinj : Function.Injective lam)
    (hD : ∀ t, 0 ≤ ∑ j, c j * cos (lam j * t)) (k : ι) : c k = 0 :=
  abs_nonpos_iff.mp ((nudge_rigid_approx lam c hpos hinj le_rfl (fun t => by simpa using hD t) k).trans
    (by norm_num))

end N.Forcing

namespace N.Forcing

/-- **All powers at once:** an absolutely summable nudge Σ c_j cos(λ_j t) (distinct positive
frequencies) that is everywhere ≥ 0 vanishes. This covers resizing a glyph, which moves
every power q^j of it. -/
theorem nudge_rigid_summable (lam c : ℕ → ℝ) (hpos : ∀ j, 0 < lam j)
    (hinj : Function.Injective lam) (hc : Summable fun j => |c j|)
    (hD : ∀ t, 0 ≤ ∑' j, c j * cos (lam j * t)) (k : ℕ) : c k = 0 := by
  have hs : ∀ t, Summable fun j => c j * cos (lam j * t) := fun t =>
    Summable.of_norm_bounded hc fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have key : ∀ N, k < N → |c k| ≤ 4 * ∑' j, |c (j + N)| := by
    intro N hkN
    have htail : ∀ t, |∑' j, c (j + N) * cos (lam (j + N) * t)| ≤ ∑' j, |c (j + N)| := by
      intro t
      have hsum : Summable fun j => |c (j + N)| := (summable_nat_add_iff N).mpr hc
      rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded hsum.hasSum fun j => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    have hfin : ∀ t, -(∑' j, |c (j + N)|) ≤ ∑ j : Fin N, c j * cos (lam j * t) := by
      intro t
      have e := (hs t).sum_add_tsum_nat_add N
      rw [Fin.sum_univ_eq_sum_range (fun j => c j * cos (lam j * t)) N]
      have := hD t
      linarith [le_abs_self (∑' j, c (j + N) * cos (lam (j + N) * t)), htail t]
    have := nudge_rigid_approx (ι := Fin N) (fun j => lam j) (fun j => c j) (fun j => hpos j)
      (fun a b h => Fin.ext (hinj h)) (tsum_nonneg fun j => abs_nonneg _) hfin ⟨k, hkN⟩
    simpa using this
  have hlim : Filter.Tendsto (fun N => 4 * ∑' j, |c (j + N)|) Filter.atTop (nhds (4 * 0)) :=
    (tendsto_sum_nat_add fun j => |c j|).const_mul 4
  have : |c k| ≤ 4 * 0 := ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨k + 1, fun N hN => key N hN⟩)
  exact abs_nonpos_iff.mp (by simpa using this)

#print axioms nudge_rigid
#print axioms nudge_rigid_summable

end N.Forcing
