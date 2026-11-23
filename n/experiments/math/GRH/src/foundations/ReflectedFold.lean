import RealignFold
import FoldedSpin
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FTM.ReflectedFold

open scoped BigOperators ComplexConjugate
open Finset

def Lower (Q d : ℕ) : Prop := d * d < Q

instance (Q d : ℕ) : Decidable (Lower Q d) := inferInstanceAs (Decidable (d * d < Q))

theorem no_center {Q : ℕ} (hQ : Squarefree Q) (h1 : Q ≠ 1) (d : ℕ) : d * d ≠ Q := by
  intro hd
  have hu : IsUnit d := hQ d ⟨1, by rw [mul_one, hd]⟩
  rw [Nat.isUnit_iff] at hu
  subst hu
  exact h1 (by simpa using hd.symm)

theorem partner_lower_iff {Q d : ℕ} (hd : d ∣ Q) (hc : ∀ e, e * e ≠ Q) :
    Lower Q (Q / d) ↔ ¬ Lower Q d := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact (hc 0 (by simp [h])).elim
    · exact h
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exact (hc 0 (by simp [h])).elim
    · exact h
  unfold Lower
  rw [Nat.mul_div_cancel_left e hd0]
  constructor
  · intro h h'
    have h1 : e < d := Nat.lt_of_mul_lt_mul_right h
    have h2 : d < e := Nat.lt_of_mul_lt_mul_left h'
    omega
  · intro h
    have hle : e ≤ d := Nat.le_of_mul_le_mul_left (Nat.le_of_not_lt h) hd0
    have hne : e ≠ d := by
      intro hed
      apply hc e
      rw [hed]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hle hne) he0

theorem fold_selects {Q : ℕ} (hQ0 : Q ≠ 0) (hc : ∀ e, e * e ≠ Q) (x : {d // d ∣ Q}) :
    Lower Q ((FTM.RealignFold.fold Q hQ0).forward x).val ↔ ¬ Lower Q x.val :=
  partner_lower_iff x.property hc

def lowerRepresentative {Q : ℕ} (hQ0 : Q ≠ 0) (hc : ∀ e, e * e ≠ Q) (x : {d // d ∣ Q}) :
    {x : {d // d ∣ Q} // Lower Q x.val} :=
  FTM.FoldedSpin.representative (FTM.RealignFold.fold Q hQ0) (fun x => Lower Q x.val)
    (fold_selects hQ0 hc) x

theorem lowerRepresentative_fold {Q : ℕ} (hQ0 : Q ≠ 0) (hc : ∀ e, e * e ≠ Q) (x : {d // d ∣ Q}) :
    lowerRepresentative hQ0 hc ((FTM.RealignFold.fold Q hQ0).forward x) =
      lowerRepresentative hQ0 hc x :=
  FTM.FoldedSpin.representative_complement (FTM.RealignFold.fold Q hQ0) (fun x => Lower Q x.val)
    (FTM.RealignFold.fold Q hQ0).backward_forward (fold_selects hQ0 hc) x

theorem fold_split {M : Type*} [AddCommMonoid M] {Q : ℕ} (hc : ∀ e, e * e ≠ Q) (f : ℕ → M) :
    ∑ d ∈ Q.divisors, f d = ∑ d ∈ Q.divisors.filter (Lower Q), (f d + f (Q / d)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Q.divisors (Lower Q) f]
  congr 1
  apply Finset.sum_nbij' (fun d => Q / d) (fun d => Q / d)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdq, hQ0⟩, hnl⟩ := hd
    exact ⟨⟨Nat.div_dvd_of_dvd hdq, hQ0⟩, (partner_lower_iff hdq hc).mpr hnl⟩
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdq, hQ0⟩, hl⟩ := hd
    exact ⟨⟨Nat.div_dvd_of_dvd hdq, hQ0⟩, fun h => (partner_lower_iff hdq hc).mp h hl⟩
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hd.1.2
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hd.1.2
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Nat.div_div_self hd.1.1 hd.1.2]

variable {K : Type*} [Field K]

theorem pair_weight {w : ArithmeticFunction K} (hw : w.IsMultiplicative) {Q d : ℕ}
    (hQ : Squarefree Q) (hd : d ∣ Q) : w d * w (Q / d) = w Q := by
  have hmul : d * (Q / d) = Q := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (Q / d) := Nat.coprime_of_squarefree_mul (by rw [hmul]; exact hQ)
  rw [← hw.map_mul_of_coprime hcop, hmul]

theorem reflect {w : ArithmeticFunction K} (hw : w.IsMultiplicative) {Q : ℕ} (hQ : Squarefree Q)
    (hne : ∀ d ∈ Q.divisors, w d ≠ 0) :
    ∑ d ∈ Q.divisors, w d = w Q * ∑ d ∈ Q.divisors, (w d)⁻¹ := by
  rw [Finset.mul_sum, ← FTM.RealignFold.fold_sum Q (fun d => w d)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← pair_weight hw hQ (Nat.dvd_of_mem_divisors hd), mul_comm (w d), mul_assoc,
    mul_inv_cancel₀ (hne d hd), mul_one]

theorem reflect_split {w : ArithmeticFunction K} (hw : w.IsMultiplicative) {Q : ℕ}
    (hQ : Squarefree Q) (h1 : Q ≠ 1) (hne : ∀ d ∈ Q.divisors, w d ≠ 0) :
    ∑ d ∈ Q.divisors, w d =
      ∑ d ∈ Q.divisors.filter (Lower Q), (w d + w Q * (w d)⁻¹) := by
  rw [fold_split (no_center hQ h1) (fun d => w d)]
  apply Finset.sum_congr rfl
  intro d hd
  have hdd : d ∈ Q.divisors := (Finset.mem_filter.mp hd).1
  rw [← pair_weight hw hQ (Nat.dvd_of_mem_divisors hdd), mul_comm (w d), mul_assoc,
    mul_inv_cancel₀ (hne d hdd), mul_one]

theorem toggle_factor {w : ArithmeticFunction K} (hw : w.IsMultiplicative) {Q p : ℕ}
    (hp : p.Prime) (hpQ : p ∣ Q) (hQ : Squarefree Q) :
    ∑ d ∈ Q.divisors, w d = (1 + w p) * ∑ d ∈ (Q / p).divisors, w d := by
  have hmul : p * (Q / p) = Q := Nat.mul_div_cancel' hpQ
  have hcop : p.Coprime (Q / p) := Nat.coprime_of_squarefree_mul (by rw [hmul]; exact hQ)
  have hz : (w * (ArithmeticFunction.zeta : ArithmeticFunction K)).IsMultiplicative :=
    hw.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have key : (w * (ArithmeticFunction.zeta : ArithmeticFunction K)) Q =
      (w * (ArithmeticFunction.zeta : ArithmeticFunction K)) p *
        (w * (ArithmeticFunction.zeta : ArithmeticFunction K)) (Q / p) := by
    conv_lhs => rw [← hmul]
    exact hz.map_mul_of_coprime hcop
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.coe_mul_zeta_apply, Nat.Prime.sum_divisors hp, hw.map_one] at key
  rw [key, add_comm]

theorem notch_of_toggle_cancel {w : ArithmeticFunction K} {p : ℕ} (h : 1 + w p = 0) :
    w p = -1 := by
  linear_combination h

theorem fold_keeps_iff {w : ArithmeticFunction K} (hw : w.IsMultiplicative) {Q d : ℕ}
    (hQ : Squarefree Q) (hd : d ∣ Q) (hne : w d ≠ 0) :
    w (Q / d) = w d ↔ w d * w d = w Q := by
  rw [← pair_weight hw hQ hd]
  constructor
  · intro h
    rw [h]
  · intro h
    exact (mul_left_cancel₀ hne h).symm

theorem fold_keeps_all_iff {w : ArithmeticFunction K} (hw : w.IsMultiplicative) {Q : ℕ}
    (hQ : Squarefree Q) (hne : ∀ d ∈ Q.divisors, w d ≠ 0) :
    (∀ d ∈ Q.divisors, w (Q / d) = w d) ↔ w Q = 1 ∧ ∀ p ∈ Q.primeFactors, w p * w p = 1 := by
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  constructor
  · intro h
    have h1 : w Q = 1 := by
      have := h 1 (Nat.one_mem_divisors.mpr hQ0)
      rwa [Nat.div_one, hw.map_one] at this
    refine ⟨h1, fun p hp => ?_⟩
    have hpQ : p ∣ Q := Nat.dvd_of_mem_primeFactors hp
    have hpd : p ∈ Q.divisors := Nat.mem_divisors.mpr ⟨hpQ, hQ0⟩
    rw [← h1]
    exact (fold_keeps_iff hw hQ hpQ (hne p hpd)).mp (h p hpd)
  · rintro ⟨h1, hp⟩ d hd
    have hdQ : d ∣ Q := Nat.dvd_of_mem_divisors hd
    rw [fold_keeps_iff hw hQ hdQ (hne d hd), h1]
    have hsd : Squarefree d := Squarefree.squarefree_of_dvd hdQ hQ
    have hv : (w.pmul w).IsMultiplicative := hw.pmul hw
    have hprod := hv.prod_primeFactors hsd
    rw [ArithmeticFunction.pmul_apply] at hprod
    rw [← hprod]
    apply Finset.prod_eq_one
    intro p hpd
    rw [ArithmeticFunction.pmul_apply]
    exact hp p (Nat.primeFactors_mono hdQ hQ0 hpd)

theorem off_line_no_fold {L : Type*} [NormedField L] {w : ArithmeticFunction L}
    (hw : w.IsMultiplicative) {Q p : ℕ} (hQ : Squarefree Q) (hp : p ∈ Q.primeFactors)
    (hoff : ‖w p‖ ≠ 1) (hne : ∀ d ∈ Q.divisors, w d ≠ 0) :
    ¬ ∀ d ∈ Q.divisors, w (Q / d) = w d := by
  intro h
  have hsq := ((fold_keeps_all_iff hw hQ hne).mp h).2 p hp
  apply hoff
  have h2 : ‖w p‖ * ‖w p‖ = 1 := by rw [← norm_mul, hsq, norm_one]
  nlinarith [norm_nonneg (w p)]

theorem off_line_no_notch {L : Type*} [NormedField L] {w : ArithmeticFunction L} {p : ℕ}
    (hoff : ‖w p‖ ≠ 1) : 1 + w p ≠ 0 := by
  intro h
  apply hoff
  rw [notch_of_toggle_cancel h, norm_neg, norm_one]

theorem dial_norm_ne_one {p : ℕ} (hp : p.Prime) {c : ℂ} (hc : ‖c‖ = 1) {s : ℂ} (hs : s.re ≠ 0) :
    ‖c * (p : ℂ) ^ (-s)‖ ≠ 1 := by
  rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rcases lt_or_gt_of_ne hs with h' | h'
  · have := Real.one_lt_rpow h1 (by linarith : 0 < -s.re)
    exact ne_of_gt this
  · have := Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith : -s.re < 0)
    exact ne_of_lt this

theorem palindrome_reflect {n : ℕ} (b : Fin (n + 1) → ℂ) (ε : ℂ)
    (hb : ∀ k, b (Fin.rev k) = ε * conj (b k)) (r : ℝ) (hr : r ≠ 0) :
    ∑ k : Fin (n + 1), b k * (r : ℂ) ^ k.val =
      ε * (r : ℂ) ^ n * conj (∑ k : Fin (n + 1), b k * ((r : ℂ)⁻¹) ^ k.val) := by
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := (FTM.RealignFold.dialFold n).forward, invFun := (FTM.RealignFold.dialFold n).backward,
      left_inv := (FTM.RealignFold.dialFold n).backward_forward,
      right_inv := (FTM.RealignFold.dialFold n).forward_backward }
  rw [← Equiv.sum_comp e (fun k => b k * (r : ℂ) ^ k.val), map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change b (Fin.rev k) * (r : ℂ) ^ (Fin.rev k).val = ε * (r : ℂ) ^ n * conj (b k * ((r : ℂ)⁻¹) ^ k.val)
  rw [hb k, map_mul, map_pow, map_inv₀, Complex.conj_ofReal]
  have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hrev : (Fin.rev k).val = n - k.val := by rw [Fin.val_rev]; omega
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsplit : (r : ℂ) ^ n = (r : ℂ) ^ k.val * (r : ℂ) ^ (n - k.val) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hrev, hsplit, inv_pow]
  have hk0 : (r : ℂ) ^ k.val ≠ 0 := pow_ne_zero _ hr'
  field_simp

theorem palindrome_reflect_norm {n : ℕ} (b : Fin (n + 1) → ℂ) (ε : ℂ)
    (hb : ∀ k, b (Fin.rev k) = ε * conj (b k)) (hε : ‖ε‖ = 1) (r : ℝ) (hr : r ≠ 0) :
    ‖∑ k : Fin (n + 1), b k * (r : ℂ) ^ k.val‖ =
      |r| ^ n * ‖∑ k : Fin (n + 1), b k * ((r : ℂ)⁻¹) ^ k.val‖ := by
  rw [palindrome_reflect b ε hb r hr, norm_mul, norm_mul, hε, one_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]

theorem dual_coefficient {Q D t : ℝ} (hQ : 0 < Q) (hD : 0 < D) :
    Q ^ (-t) * D ^ t = D ^ (-t) * (D * D / Q) ^ t := by
  rw [Real.div_rpow (by positivity) hQ.le, Real.mul_rpow hD.le hD.le, Real.rpow_neg hQ.le,
    Real.rpow_neg hD.le]
  have h1 : 0 < D ^ t := Real.rpow_pos_of_pos hD t
  have h2 : 0 < Q ^ t := Real.rpow_pos_of_pos hQ t
  field_simp

theorem dual_le_main {Q D t : ℝ} (hQ : 0 < Q) (hD : 0 < D) (hDD : D * D ≤ Q) (ht : 0 ≤ t) :
    Q ^ (-t) * D ^ t ≤ D ^ (-t) := by
  rw [dual_coefficient hQ hD]
  have h1 : (D * D / Q) ^ t ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hQ).mpr hDD) ht
  have h2 : 0 < D ^ (-t) := Real.rpow_pos_of_pos hD _
  calc D ^ (-t) * (D * D / Q) ^ t ≤ D ^ (-t) * 1 := by gcongr
    _ = D ^ (-t) := mul_one _

theorem balance (t q v m : ℝ) (h : t = q * v) :
    -(t * m) - q * (v * (1 - 2 * m)) / 2 = -(t / 2) := by
  subst h
  ring

theorem partner_exponent_le (e t m : ℝ) (ht : 0 ≤ t) (hm : m ≤ 1 / 2) :
    e - t * (1 - 2 * m) ≤ e := by
  nlinarith

theorem partner_exponent_eq_iff (e t m : ℝ) (ht : 0 < t) :
    e - t * (1 - 2 * m) = e ↔ m = 1 / 2 := by
  constructor
  · intro h
    have h0 : t * (1 - 2 * m) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h3 | h3
    · linarith
    · linarith
  · intro h
    subst h
    ring

theorem fold_max_unchanged {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (e m : ι → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (hm : ∀ i ∈ s, m i ≤ 1 / 2) :
    s.sup' hs (fun i => max (e i) (e i - t * (1 - 2 * m i))) = s.sup' hs e := by
  apply Finset.sup'_congr hs rfl
  intro i hi
  exact max_eq_left (partner_exponent_le (e i) t (m i) ht (hm i hi))

noncomputable def endpoint (b l c d x R : ℝ) : ℝ :=
  (-1 / 4 + b / 6 + 5 * l / 4) + d / 2 +
    d * x * (l + c * ((1 + b + 3 * l) / 2 / 4 - (1 + b - l) / 2 / 2)) -
      3 * ((1 + b + 3 * l) / 2) / 4 * (1 - R)

theorem endpoint_b_slope (b β l c d x R : ℝ) :
    endpoint (b + β) l c d x R - endpoint b l c d x R =
      β / 2 * ((3 * R + 1) / 4 - c * d * x / 2 / 2 - 2 / 3) := by
  unfold endpoint
  ring

theorem endpoint_b_flat_iff (b β l c d x R : ℝ) (hβ : β ≠ 0) :
    endpoint (b + β) l c d x R = endpoint b l c d x R ↔
      (3 * R + 1) / 4 - c * d * x / 2 / 2 = 2 / 3 := by
  rw [← sub_eq_zero, endpoint_b_slope]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd (by linarith : β = 0) hβ
    · linarith
  · intro h
    rw [h]
    ring

#print axioms endpoint_b_slope
#print axioms endpoint_b_flat_iff
#print axioms no_center
#print axioms partner_lower_iff
#print axioms fold_selects
#print axioms lowerRepresentative_fold
#print axioms fold_split
#print axioms pair_weight
#print axioms reflect
#print axioms reflect_split
#print axioms toggle_factor
#print axioms notch_of_toggle_cancel
#print axioms fold_keeps_iff
#print axioms fold_keeps_all_iff
#print axioms off_line_no_fold
#print axioms off_line_no_notch
#print axioms dial_norm_ne_one
#print axioms palindrome_reflect
#print axioms palindrome_reflect_norm
#print axioms dual_coefficient
#print axioms dual_le_main
#print axioms balance
#print axioms partner_exponent_le
#print axioms partner_exponent_eq_iff
#print axioms fold_max_unchanged

end FTM.ReflectedFold
