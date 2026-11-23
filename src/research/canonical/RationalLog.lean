import Mathlib

/-! The shipped real power scope can have an irrational exponent even when
both of its bases are prime. Bend generated the scope below from the N
comparison in its comment.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

namespace NCanonical.RationalLog

/-- Scope 1 (real reading).

```text
P↑x ≅ Q↑τ
```
-/
structure Scope1 (P Q x : ℝ) : Prop where
  pos_P : 0 < P
  pos_Q : 0 < Q
  dom_P_prime : ∃ nat : ℕ, Nat.Prime nat ∧ P = (nat : ℝ)
  dom_Q_prime : ∃ nat : ℕ, Nat.Prime nat ∧ Q = (nat : ℝ)
  line1 : P ^ x = Q ^ (1 : ℝ)

def Scope1.Consistent (P Q : ℝ) : Prop :=
  ∃ x : ℝ, Scope1 P Q x

theorem Scope1.amounts {P Q x : ℝ}
    (hS : Scope1 P Q x) :
    (x * Real.log P : ℝ) = Real.log Q := by
  have hline := hS.line1
  simp only [Real.rpow_def_of_pos hS.pos_P, Real.rpow_def_of_pos hS.pos_Q, ← Real.exp_add, Real.exp_eq_exp] at hline
  linear_combination hline


end NCanonical.RationalLog

end

namespace NCanonical.RationalLog

theorem real_log_two_three : Scope1.Consistent 2 3 := by
  refine ⟨Real.log 3 / Real.log 2, ⟨by norm_num, by norm_num,
    ⟨2, Nat.prime_two, rfl⟩, ⟨3, Nat.prime_three, rfl⟩, ?_⟩⟩
  rw [Real.rpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]

theorem no_rational_log_two_three (q : ℚ) : ¬ Scope1 2 3 (q : ℝ) := by
  intro h
  have hp : (2 : ℝ) ^ (q : ℝ) = 3 := by simpa using h.line1
  have hlog := congrArg Real.log hp
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hq : 0 < (q : ℝ) := by
    by_contra! hn
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hn (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    rw [hlog] at hnonpos
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 3)).not_ge hnonpos
  have hqQ : 0 < q := by exact_mod_cast hq
  have hnum := Rat.num_pos.mpr hqQ
  have hfrac : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
    exact_mod_cast q.num_div_den.symm
  have he : (q : ℝ) * (q.den : ℝ) = q.num.natAbs :=
    ((div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp hfrac.symm).symm
  have hr : (2 : ℝ) ^ q.num.natAbs = (3 : ℝ) ^ q.den := by
    rw [← Real.rpow_natCast, ← he, Real.rpow_mul (by norm_num), hp, Real.rpow_natCast]
  have hnat : (2 : ℕ) ^ q.num.natAbs = (3 : ℕ) ^ q.den := by exact_mod_cast hr
  have hd : (2 : ℕ) ∣ (2 : ℕ) ^ q.num.natAbs := dvd_pow_self _ (by omega)
  rw [hnat] at hd
  exact (by decide : ¬ (2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)

end NCanonical.RationalLog
