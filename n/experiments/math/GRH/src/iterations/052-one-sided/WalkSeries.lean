import EtaZeta
import Mathlib.NumberTheory.LSeries.Convolution

/-! The direction walk's Dirichlet series, through the fold (041/046):
λ * 1 = see-through words, so Σ λ(n) n^(−s) · ζ(s) = ζ(2s). -/

open ArithmeticFunction Complex

/-- The see-through words' series is ζ(2s): the square scale is the half-scale. -/
theorem LSeries_seeThrough {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (seeThrough n : ℂ)) (s / 2) = riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  set g : ℕ → ℕ := fun m => (m + 1) ^ 2
  have hg : Function.Injective g := by
    intro a b h
    simpa [g] using (Nat.pow_left_injective two_ne_zero) h
  have hsupp : Function.support (LSeries.term (fun n => (seeThrough n : ℂ)) (s / 2)) ⊆
      Set.range g := by
    intro n hn
    rw [Function.mem_support] at hn
    by_contra hng
    apply hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rw [LSeries.term_of_ne_zero hn0, seeThrough_apply]
    split_ifs with h
    · obtain ⟨-, ⟨r, rfl⟩⟩ := h
      exfalso; apply hng
      have hr : r ≠ 0 := by rintro rfl; simp at hn0
      exact ⟨r - 1, by simp only [g]; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr)]; ring⟩
    · simp
  rw [LSeries, ← hg.tsum_eq hsupp]
  have hz := zeta_eq_tsum_one_div_nat_cpow hs
  rw [hz, (Complex.summable_one_div_nat_cpow.mpr hs).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_cpow hs0, div_zero, zero_add]
  refine tsum_congr fun m => ?_
  have hm : ((m + 1) ^ 2 : ℕ) ≠ 0 := by positivity
  rw [LSeries.term_of_ne_zero hm, seeThrough_apply, if_pos ⟨hm, ⟨m + 1, by ring⟩⟩]
  have hc := natCast_cpow_natCast_mul (m + 1) 2 (s / 2)
  push_cast at hc ⊢
  rw [show (2 : ℂ) * (s / 2) = s by ring] at hc
  rw [← hc]

theorem liouville_LSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (liouville n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
  rw [liouville_apply hn]
  push_cast
  simp

/-- **Unfolding the fold.** Σ λ(n) n^(−s) · ζ(s) = ζ(2s) on Re s > 1. -/
theorem LSeries_liouville_mul_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (liouville n : ℂ)) s * riemannZeta s = riemannZeta (2 * s) := by
  have hz : LSeriesSummable (fun n => ((zeta : ArithmeticFunction ℂ) n)) s := by
    have := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
    exact (LSeriesSummable_congr s (fun hn => by simp [natCoe_apply])).mp this
  have hmul := ArithmeticFunction.LSeries_mul' (f := (liouville : ArithmeticFunction ℂ))
    (g := (zeta : ArithmeticFunction ℂ))
    ((LSeriesSummable_congr s (fun hn => by simp [intCoe_apply])).mp (liouville_LSeriesSummable hs)) hz
  have hfold : ((liouville : ArithmeticFunction ℂ) * (zeta : ArithmeticFunction ℂ)) =
      ((seeThrough : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) := by
    rw [← fold_eq_seeThrough, intCoe_mul, coe_coe]
  rw [hfold] at hmul
  have h1 : LSeries (fun n => ((liouville : ArithmeticFunction ℂ) n)) s =
      LSeries (fun n => (liouville n : ℂ)) s := LSeries_congr (fun hn => by simp [intCoe_apply]) s
  have h2 : LSeries (fun n => ((zeta : ArithmeticFunction ℂ) n)) s = riemannZeta s := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    exact LSeries_congr (fun hn => by simp [natCoe_apply]) s
  have h3 : LSeries (fun n => (((seeThrough : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) n)) s =
      riemannZeta (2 * s) := by
    rw [← LSeries_seeThrough (s := 2 * s) (by simp; linarith)]
    rw [show 2 * s / 2 = s by ring]
    exact LSeries_congr (fun hn => by simp [intCoe_apply]) s
  rw [← h1, ← h2, ← h3]
  exact hmul.symm

#print axioms LSeries_seeThrough
#print axioms LSeries_liouville_mul_zeta
