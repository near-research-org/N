import Notches
import RH.MertensBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Even spread of the generating notches implies Mathlib's `RiemannHypothesis`

Put every generating notch of every ring up to `N` on one circle (notch `k` of the n-ring at
`k / n` of a full turn). List them in any order and compare the `j`-th listed notch with the
`j`-th of `m` evenly spaced marks (`m` = number of notches). The spread of the listing is the
total distance.

* `norm_mertens_le_spread` : `|M(N)| ≤ 2π · spread` for every listing (Landau 1924, easy half).
* `riemannHypothesis_of_evenSpread` : if the notches can always be listed with spread at most
  `C · N^(1/2 + ε)`, then `RiemannHypothesis`.

The converse (RH gives that spread bound for the sorted listing) is Franel–Landau 1924; it is
not formalized here.
-/

open Finset Complex

namespace Notches

/-- Every generating notch of every ring up to `N`, as pairs `⟨n, k⟩`. -/
def notchSet (N : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 N).sigma fun n => (range n).filter fun k => Nat.Coprime k n

/-- The set is described by N's own rule: notch `k` of the n-ring generates it. -/
theorem mem_notchSet {N : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ notchSet N ↔ x.1 ∈ Icc 1 N ∧ x.2 < x.1 ∧ Generates x.1 x.2 := by
  rw [notchSet, mem_sigma, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, generates_of_coprime h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, coprime_of_generates ?_ h3⟩
    simp at h1
    omega

/-- Where a notch sits, as a fraction of a full turn. -/
noncomputable def pos (x : Σ _ : ℕ, ℕ) : ℝ := (x.2 : ℝ) / x.1

theorem mertens_eq_sum_notchSet (N : ℕ) :
    ∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℂ) =
      ∑ x ∈ notchSet N, exp (2 * Real.pi * I * (pos x : ℂ)) := by
  rw [← sum_pull, notchSet, Finset.sum_sigma]
  refine sum_congr rfl fun n _ => ?_
  rw [pull]
  refine sum_congr rfl fun k _ => ?_
  rw [notch, pos]
  congr 1
  push_cast
  ring

theorem norm_exp_sub_exp_le (a b : ℝ) :
    ‖exp (2 * Real.pi * I * (a : ℂ)) - exp (2 * Real.pi * I * (b : ℂ))‖ ≤
      2 * Real.pi * |a - b| := by
  have h : exp (2 * Real.pi * I * (a : ℂ)) - exp (2 * Real.pi * I * (b : ℂ)) =
      exp (2 * Real.pi * I * (b : ℂ)) * (exp (I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp]
  have hre : (2 * Real.pi * I * (b : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul]
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- The `m` evenly spaced marks are the notches of the m-ring, so they cancel too. -/
theorem sum_marks_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ j : Fin m, exp (2 * Real.pi * I * (((j : ℕ) : ℝ) / m : ℝ)) = 0 := by
  rw [← all_notches_cancel hm, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The spread of a listing of the notches: total distance from the `j`-th listed notch to the
`j`-th evenly spaced mark. -/
noncomputable def spread {N : ℕ} (σ : Fin (notchSet N).card ≃ notchSet N) : ℝ :=
  ∑ j : Fin (notchSet N).card, |pos (σ j) - ((j : ℕ) : ℝ) / (notchSet N).card|

theorem two_le_card {N : ℕ} (hN : 2 ≤ N) : 2 ≤ (notchSet N).card := by
  have h1 : (⟨1, 0⟩ : Σ _ : ℕ, ℕ) ∈ notchSet N := by
    simp [notchSet]
    omega
  have h2 : (⟨2, 1⟩ : Σ _ : ℕ, ℕ) ∈ notchSet N := by
    simp [notchSet]
    omega
  have : 1 < (notchSet N).card :=
    Finset.one_lt_card.mpr ⟨_, h1, _, h2, by simp⟩
  omega

/-- **Landau's easy half.** For every listing of the notches, `|M(N)| ≤ 2π · spread`. -/
theorem norm_mertens_le_spread {N : ℕ} (hN : 2 ≤ N) (σ : Fin (notchSet N).card ≃ notchSet N) :
    ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℂ)‖ ≤ 2 * Real.pi * spread σ := by
  have hm := two_le_card hN
  rw [mertens_eq_sum_notchSet, ← Finset.sum_coe_sort (notchSet N)]
  rw [← Equiv.sum_comp σ]
  rw [← sub_zero (∑ j, exp (2 * Real.pi * I * (pos (σ j : Σ _ : ℕ, ℕ) : ℂ))),
    ← sum_marks_eq_zero hm, ← Finset.sum_sub_distrib]
  calc ‖∑ j : Fin (notchSet N).card, (exp (2 * Real.pi * I * (pos (σ j : Σ _ : ℕ, ℕ) : ℂ)) -
          exp (2 * Real.pi * I * (((j : ℕ) : ℝ) / (notchSet N).card : ℝ)))‖
      ≤ ∑ j : Fin (notchSet N).card, ‖exp (2 * Real.pi * I * (pos (σ j : Σ _ : ℕ, ℕ) : ℂ)) -
          exp (2 * Real.pi * I * (((j : ℕ) : ℝ) / (notchSet N).card : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin (notchSet N).card,
          2 * Real.pi * |pos (σ j) - ((j : ℕ) : ℝ) / (notchSet N).card| :=
        sum_le_sum fun j _ => norm_exp_sub_exp_le _ _
    _ = 2 * Real.pi * spread σ := by rw [spread, mul_sum]

/-- **Even spread**: for every `ε > 0` there is `C` such that, for every `N ≥ 2`, the generating
notches of all rings up to `N` can be listed with spread at most `C · N^(1/2 + ε)`. -/
def EvenSpread : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∃ σ : Fin (notchSet N).card ≃ notchSet N, spread σ ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

theorem norm_sum_moebius_eq (x : ℕ) :
    ‖∑ n ∈ Icc 1 x, (ArithmeticFunction.moebius n : ℂ)‖ = |((RH.F001Bwd.M x : ℤ) : ℝ)| := by
  have h : ∑ n ∈ Icc 1 x, (ArithmeticFunction.moebius n : ℂ) = ((RH.F001Bwd.M x : ℤ) : ℂ) := by
    simp [RH.F001Bwd.M]
  rw [h, Complex.norm_intCast]

/-- **Even spread of the generating notches implies the Riemann hypothesis.** -/
theorem riemannHypothesis_of_evenSpread (h : EvenSpread) : RiemannHypothesis := by
  apply RH.Bridge.riemannHypothesis_of_mertensNative
  rw [RH.F001Bwd.mertensNative_iff_real]
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨max (2 * Real.pi * C) 1, fun x hx => ?_⟩
  have hxpos : (0 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    have : (0 : ℝ) < x := by exact_mod_cast hx
    positivity
  rcases (show x = 1 ∨ 2 ≤ x by omega) with rfl | hx2
  · have hM : RH.F001Bwd.M 1 = 1 := by simp [RH.F001Bwd.M]
    rw [hM]
    simp
  · obtain ⟨σ, hσ⟩ := hC x hx2
    have h1 := norm_mertens_le_spread hx2 σ
    rw [norm_sum_moebius_eq] at h1
    have hs0 : 0 ≤ spread σ := sum_nonneg fun j _ => abs_nonneg _
    calc |((RH.F001Bwd.M x : ℤ) : ℝ)| ≤ 2 * Real.pi * spread σ := h1
      _ ≤ 2 * Real.pi * (C * (x : ℝ) ^ ((1 : ℝ) / 2 + ε)) := by
          gcongr
      _ = (2 * Real.pi * C) * (x : ℝ) ^ ((1 : ℝ) / 2 + ε) := by ring
      _ ≤ max (2 * Real.pi * C) 1 * (x : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
          gcongr
          exact le_max_left _ _

end Notches
