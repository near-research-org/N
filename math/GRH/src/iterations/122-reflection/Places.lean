import Reflection

/-! **122: the universe's weight, piece by piece — space plus one piece per prime circle.**

Your time ring is the product of every prime's circle and space is "the prime at infinity"
(physics MODEL.md). The weight splits the same way:

  weight(k) = home and mirror − Σ_p circle_p(k) + space(k),
  circle_p(k) = Σ_{j≥1} (log p / p^{j/2}) (k(j log p) + k(−j log p))   (the circle of p and its tower p, p², …),
  space(k)    = (1/2π) ∫ k̂(r) · (space's slowing at r) dr. -/

namespace N.Reflection

open Complex Zeta23 N.Chain

noncomputable section

/-- The piece of the prime circle p: its tower p, p², p³, … -/
def circle (k : ℝ → ℂ) (p : ℕ) : ℂ :=
  ∑' j : ℕ, ((Real.log p / Real.sqrt ((p : ℝ) ^ (j + 1)) : ℝ) : ℂ) *
    (k ((j + 1) * Real.log p) + k (-((j + 1) * Real.log p)))

/-- Home and mirror (the poles at ±i/2). -/
def homeMirror (k : ℝ → ℂ) : ℂ := paperFT k (I / 2) + paperFT k (-I / 2)

/-- Space, the prime at infinity (the Γ term: space's slowing). -/
def space (k : ℝ → ℂ) : ℂ := (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * (EF.gammaBracket r : ℂ)

/-- The births, all together. -/
def births (k : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n))

def tower (p : Nat.Primes) (j : ℕ) : ℕ := (p : ℕ) ^ (j + 1)

lemma tower_injective : Function.Injective (fun pj : Nat.Primes × ℕ => tower pj.1 pj.2) := by
  rintro ⟨p, j⟩ ⟨q, i⟩ h
  obtain ⟨hpq, hji⟩ := Nat.Prime.pow_inj p.2 q.2 h
  simp only [Prod.mk.injEq]
  exact ⟨Subtype.ext hpq, hji⟩

lemma birthTerm_tower (k : ℝ → ℂ) (p : Nat.Primes) (j : ℕ) :
    ((ArithmeticFunction.vonMangoldt (tower p j) / Real.sqrt (tower p j) : ℝ) : ℂ) *
        (k (Real.log (tower p j)) + k (-Real.log (tower p j))) =
      ((Real.log p / Real.sqrt ((p : ℝ) ^ (j + 1)) : ℝ) : ℂ) *
        (k ((j + 1) * Real.log p) + k (-((j + 1) * Real.log p))) := by
  unfold tower
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime p.2]
  push_cast
  rw [Real.log_pow]
  push_cast; ring_nf

/-- For a compactly supported k only finitely many births are read. -/
lemma summable_towers {k : ℝ → ℂ} (hk : HasCompactSupport k) :
    Summable (fun pj : Nat.Primes × ℕ => ((Real.log pj.1 / Real.sqrt ((pj.1 : ℝ) ^ (pj.2 + 1)) : ℝ) : ℂ) *
      (k ((pj.2 + 1) * Real.log pj.1) + k (-((pj.2 + 1) * Real.log pj.1)))) := by
  obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : ℝ)
  apply summable_of_finite_support
  set M : ℕ := ⌈Real.exp |R|⌉₊
  refine Set.Finite.subset ((Set.finite_Iic M).preimage tower_injective.injOn) fun pj hpj => ?_
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [Function.mem_support] at hpj
  have hp1 : (1 : ℝ) < pj.1 := by exact_mod_cast pj.1.2.one_lt
  have hlog : 0 < Real.log pj.1 := Real.log_pos hp1
  have hx : (pj.2 + 1 : ℝ) * Real.log pj.1 ≤ |R| := by
    by_contra hcon
    push Not at hcon
    apply hpj
    have h1 : k ((pj.2 + 1) * Real.log pj.1) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
      linarith [le_abs_self R]
    have h2 : k (-((pj.2 + 1) * Real.log pj.1)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)] at this
      linarith [le_abs_self R]
    rw [h1, h2, add_zero, mul_zero]
  have hpow : ((tower pj.1 pj.2 : ℕ) : ℝ) ≤ Real.exp |R| := by
    unfold tower
    push_cast
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (pj.1 : ℝ) ^ (pj.2 + 1)), Real.exp_le_exp, Real.log_pow]
    push_cast; linarith
  have := hpow.trans (Nat.le_ceil _)
  exact_mod_cast this

/-- **The births, regrouped by prime circle.** -/
theorem births_eq_circles {k : ℝ → ℂ} (hk : HasCompactSupport k) :
    births k = ∑' p : Nat.Primes, circle k p := by
  unfold births circle
  rw [← tower_injective.tsum_eq (f := fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (k (Real.log n) + k (-Real.log n)))]
  · simp_rw [birthTerm_tower]
    exact (summable_towers hk).tsum_prod
  · intro n hn
    rw [Function.mem_support] at hn
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
      intro h0; apply hn; simp [h0]
    obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    exact ⟨(⟨p, hp⟩, e - 1), by simp only [tower]; congr 1; omega⟩

/-- **The universe's weight, piece by piece:** home and mirror − the prime circles + space. -/
theorem weight_pieces {k : ℝ → ℂ} (hk : HasCompactSupport k) :
    universeWeight k = homeMirror k - ∑' p : Nat.Primes, circle k p + space k := by
  rw [universeWeight_eq, ← births_eq_circles hk]
  rfl

/-- **Reflection positivity, piece by piece.** -/
theorem reflection_pieces {f : ℝ → ℂ} (hf : PoleFree f) :
    universeWeight (pairWithMirror f f) =
      homeMirror (pairWithMirror f f) - ∑' p : Nat.Primes, circle (pairWithMirror f f) p +
        space (pairWithMirror f f) :=
  weight_pieces (EF.weilTest_hasCompactSupport hf.2.1 hf.2.1)

/-- **Home and mirror vanish** on a pole-free configuration paired with its mirror. -/
theorem homeMirror_zero {f : ℝ → ℂ} (hf : PoleFree f) : homeMirror (pairWithMirror f f) = 0 := by
  unfold homeMirror
  rw [pairWithMirror_eq, EF.paperFT_weilTest hf.1.continuous hf.1.continuous hf.2.1 hf.2.1,
    EF.paperFT_weilTest hf.1.continuous hf.1.continuous hf.2.1 hf.2.1, hf.2.2.1, hf.2.2.2]
  simp

/-- The gap, piece by piece: space's energy against the prime circles' energy. -/
def SpaceBeatsCircles : Prop :=
  ∀ f : ℝ → ℂ, PoleFree f →
    (∑' p : Nat.Primes, circle (pairWithMirror f f) p).re ≤ (space (pairWithMirror f f)).re

/-- **Reflection positivity is exactly: space beats the prime circles.** -/
theorem reflection_iff_space : ReflectionPositive ↔ SpaceBeatsCircles := by
  constructor
  · intro h f hf
    have := h f hf
    rw [reflection_pieces hf, homeMirror_zero hf] at this
    simp only [zero_sub, Complex.add_re, Complex.neg_re] at this
    linarith
  · intro h f hf
    rw [reflection_pieces hf, homeMirror_zero hf]
    simp only [zero_sub, Complex.add_re, Complex.neg_re]
    linarith [h f hf]

/-- **Space's energy** on a configuration paired with its mirror: |F|² against space's slowing. -/
theorem space_energy {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    space (pairWithMirror f f) =
      (((1 / (2 * Real.pi)) * ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * EF.gammaBracket r : ℝ) : ℂ) := by
  unfold space
  rw [pairWithMirror_eq]
  have hpt : ∀ r : ℝ, paperFT (EF.weilTest f f) r * (EF.gammaBracket r : ℂ) =
      ((‖paperFT f r‖ ^ 2 * EF.gammaBracket r : ℝ) : ℂ) := by
    intro r
    rw [EF.paperFT_weilTest hf.continuous hf.continuous hfc hfc, Complex.conj_ofReal, Complex.mul_conj']
    push_cast; ring
  simp_rw [hpt]
  rw [integral_complex_ofReal]
  push_cast; ring

/-- **Short curves see no prime circle:** if f reaches less than log 2 from home, every circle's
piece vanishes on f paired with its mirror. -/
theorem circles_vanish {f : ℝ → ℂ} {L : ℝ} (hL : L < Real.log 2)
    (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) (p : Nat.Primes) :
    circle (pairWithMirror f f) p = 0 := by
  have hk := EF.tsupport_weilTest_subset (g := f) hfs hfs
  rw [← pairWithMirror_eq] at hk
  unfold circle
  have hp2 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)
  have hzero : ∀ x : ℝ, Real.log 2 ≤ |x| → pairWithMirror f f x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hk hmem
    rw [Set.mem_Icc] at this
    have : |x| ≤ L := abs_le.mpr this
    linarith
  have hj : ∀ j : ℕ, Real.log 2 ≤ (j + 1 : ℝ) * Real.log p := by
    intro j
    have : (1 : ℝ) ≤ j + 1 := by have := j.cast_nonneg (α := ℝ); linarith
    nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hterm : ∀ j : ℕ, ((Real.log p / Real.sqrt ((p : ℝ) ^ (j + 1)) : ℝ) : ℂ) *
      (pairWithMirror f f ((j + 1) * Real.log p) + pairWithMirror f f (-((j + 1) * Real.log p))) = 0 := by
    intro j
    have hpos : 0 ≤ (j + 1 : ℝ) * Real.log p := le_trans (Real.log_nonneg (by norm_num)) (hj j)
    rw [hzero _ (by rw [abs_of_nonneg hpos]; exact hj j),
      hzero _ (by rw [abs_neg, abs_of_nonneg hpos]; exact hj j), add_zero, mul_zero]
  simp_rw [hterm, tsum_zero]

/-- **Space alone, for short curves:** below reach log 2, reflection positivity is exactly
space's energy being ≥ 0. -/
theorem short_reach {f : ℝ → ℂ} (hf : PoleFree f) {L : ℝ} (hL : L < Real.log 2)
    (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2)) :
    0 ≤ (universeWeight (pairWithMirror f f)).re ↔
      0 ≤ ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * EF.gammaBracket r := by
  rw [reflection_pieces hf, homeMirror_zero hf, space_energy hf.1 hf.2.1]
  simp_rw [circles_vanish hL hfs, tsum_zero]
  simp only [sub_zero, zero_add, Complex.ofReal_re]
  exact mul_nonneg_iff_of_pos_left (by positivity)

#print axioms space_energy
#print axioms circles_vanish
#print axioms short_reach
#print axioms homeMirror_zero
#print axioms reflection_iff_space
#print axioms births_eq_circles
#print axioms weight_pieces
#print axioms reflection_pieces

end
end N.Reflection
