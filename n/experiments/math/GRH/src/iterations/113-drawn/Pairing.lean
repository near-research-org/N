import Drawn

/-! **113: the pairing on drawn lines; P3 and P5 proved.**

Weil's square, concretely: the home fibre `F₁`, the mirror fibre `F₂` (F₁·F₂ = 1, Fᵢ·Fᵢ = 0) and the
pole-free curves `D_f` (meeting neither fibre, D_f·D_g = −Re of Weil's form, symmetrized).

A drawn line with clock rates P and Q (P, Q ≥ 1) meets the fibres Q and P times, and its pole-free part
is a profile ψ shifted to log(Q/P), weighted by √(PQ):

    line = Q·F₁ + P·F₂ + √(PQ)·D_{ψ(· + log Q − log P)}.

Profiles range over all pole-free ψ with `wnorm ψ ≤ B`. Proved:

* **P3**: line·H = P + Q > 0;
* **P5**: every class D has |D·line| ≤ C_D·(line·H), uniformly over lines. The key bound is
  |W(g, shifted ψ)| ≤ e^{|log(Q/P)|/2}·wnorm g·wnorm ψ·Σ (zeros lie in |Im γ| < 1/2), and
  √(PQ)·e^{|log Q − log P|/2} = max(P, Q) ≤ P + Q. No RH is used. -/

namespace N.Drawn.Concrete

open Complex Zeta23 Kadiri MeasureTheory Filter N.Chain N.HBridge
open scoped ComplexConjugate

noncomputable section

/-! ### Analytic bounds -/

/-- The zero majorant Σ_ρ order ρ / (1 + (Im ρ)²). -/
def zsum : ℝ := ∑' ρ : NontrivialZeros, ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) * (1 + (ρ : ℂ).im ^ 2)⁻¹

lemma zsum_nonneg : 0 ≤ zsum := by
  refine tsum_nonneg fun ρ => mul_nonneg ?_ (by positivity)
  exact_mod_cast riemannZeta_order_nonneg (nontrivialZero_ne_one ρ)

/-- **Weil's form is bounded by the weighted norms:** ‖W f g‖ ≤ wnorm f · wnorm g · Σ. -/
theorem norm_W_le {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ‖zetaZeroConfig.W f g‖ ≤ wnorm f * wnorm g * zsum := by
  rw [W_eq_sum]
  refine tsum_of_norm_bounded (summable_order_div.hasSum.mul_left (wnorm f * wnorm g)) fun ρ => ?_
  have hγ : |(gammaOf (ρ : ℂ)).im| ≤ 1 / 2 := (abs_im_gammaOf_lt ρ).le
  have hγ' : |(conj (gammaOf (ρ : ℂ))).im| ≤ 1 / 2 := by rw [Complex.conj_im, abs_neg]; exact hγ
  have h1 := norm_paperFT_mul_le_wnorm hf hfc hγ
  have h2 := norm_paperFT_mul_le_wnorm hg hgc hγ'
  rw [Complex.conj_re, gammaOf_re] at h2
  rw [gammaOf_re] at h1
  have hord : (0 : ℝ) ≤ ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) := by
    exact_mod_cast riemannZeta_order_nonneg (nontrivialZero_ne_one ρ)
  set a := ‖paperFT f (gammaOf (ρ : ℂ))‖
  set b := ‖paperFT g (conj (gammaOf (ρ : ℂ)))‖
  set x := (ρ : ℂ).im
  set o := ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ)
  have hnorm : ‖paperFT f (gammaOf (ρ : ℂ)) * conj (paperFT g (conj (gammaOf (ρ : ℂ)))) *
      ((riemannZeta.order (ρ : ℂ) : ℤ) : ℂ)‖ = a * b * o := by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_intCast, abs_of_nonneg hord]
  rw [hnorm]
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hab : a * b * (1 + |x|) ^ 2 ≤ wnorm f * wnorm g := by
    have := mul_le_mul h1 h2 (by positivity) (wnorm_nonneg f)
    nlinarith
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hab' : a * b ≤ wnorm f * wnorm g * (1 + x ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hx]
    have : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    nlinarith [mul_nonneg ha hb]
  calc a * b * o ≤ wnorm f * wnorm g * (1 + x ^ 2)⁻¹ * o := mul_le_mul_of_nonneg_right hab' hord
    _ = wnorm f * wnorm g * (o * (1 + x ^ 2)⁻¹) := by ring

/-- **Shifting costs at most e^{|s|/2}** in the weighted norm. -/
theorem wnorm_shift_le {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (s : ℝ) :
    wnorm (fun u => ψ (u + s)) ≤ Real.exp (|s| / 2) * wnorm ψ := by
  have hd : ∀ u, deriv (fun u => ψ (u + s)) u = deriv ψ (u + s) := fun u => deriv_comp_add_const ψ s u
  unfold wnorm
  simp_rw [hd]
  set G : ℝ → ℝ := fun v => (‖ψ v‖ + ‖deriv ψ v‖) * Real.exp (|v - s| / 2)
  have hshift : (∫ u, (‖ψ (u + s)‖ + ‖deriv ψ (u + s)‖) * Real.exp (|u| / 2)) = ∫ v, G v := by
    rw [← integral_add_right_eq_self G s]
    congr 1; funext u; simp only [G, add_sub_cancel_right]
  rw [hshift, ← integral_const_mul]
  have hint : Integrable (fun v => Real.exp (|s| / 2) *
      ((‖ψ v‖ + ‖deriv ψ v‖) * Real.exp (|v| / 2))) := by
    refine (((integrable_weighted hψ.continuous hc).add
      (integrable_weighted (hψ.continuous_deriv le_rfl) hc.deriv)).const_mul (Real.exp (|s| / 2))).congr ?_
    exact Eventually.of_forall fun v => by simp only [Pi.add_apply]; ring
  refine integral_mono_of_nonneg (Eventually.of_forall fun v => ?_) hint (Eventually.of_forall fun v => ?_)
  · exact mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  · show (‖ψ v‖ + ‖deriv ψ v‖) * Real.exp (|v - s| / 2) ≤
      Real.exp (|s| / 2) * ((‖ψ v‖ + ‖deriv ψ v‖) * Real.exp (|v| / 2))
    have he : Real.exp (|v - s| / 2) ≤ Real.exp (|s| / 2) * Real.exp (|v| / 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := abs_sub v s
      linarith
    have hn : 0 ≤ ‖ψ v‖ + ‖deriv ψ v‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left he hn]

/-- √(PQ), written through the logarithm. -/
def wt (p q : ℝ) : ℝ := Real.exp ((Real.log p + Real.log q) / 2)

lemma wt_pos (p q : ℝ) : 0 < wt p q := Real.exp_pos _

/-- √(PQ)·e^{|log Q − log P|/2} = max(P, Q) ≤ P + Q. -/
lemma wt_shift_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    wt p q * Real.exp (|Real.log q - Real.log p| / 2) ≤ p + q := by
  unfold wt
  rw [← Real.exp_add]
  rcases le_total (Real.log p) (Real.log q) with h | h
  · rw [abs_of_nonneg (by linarith)]
    have : (Real.log p + Real.log q) / 2 + (Real.log q - Real.log p) / 2 = Real.log q := by ring
    rw [this, Real.exp_log (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]
    have : (Real.log p + Real.log q) / 2 + -(Real.log q - Real.log p) / 2 = Real.log p := by ring
    rw [this, Real.exp_log (by linarith)]; linarith

/-- Shifting a pole-free curve keeps it pole-free. -/
def shiftC (ψ : Curve) (s : ℝ) : Curve :=
  ⟨fun u => ψ.1 (u + s),
    ψ.2.1.comp (contDiff_id.add contDiff_const),
    ψ.2.2.1.comp_homeomorph (Homeomorph.addRight s),
    by rw [paperFT_comp_add, ψ.2.2.2.1, mul_zero],
    by rw [paperFT_comp_add, ψ.2.2.2.2, mul_zero]⟩

/-! ### The square -/

inductive Idx
  | f1
  | f2
  | cur (f : Curve)

def pt : Idx → Idx → ℝ
  | .f1, .f2 => 1
  | .f2, .f1 => 1
  | .cur f, .cur g => -((zetaZeroConfig.W f.1 g.1).re + (zetaZeroConfig.W g.1 f.1).re) / 2
  | _, _ => 0

lemma pt_symm (i j : Idx) : pt i j = pt j i := by
  cases i <;> cases j <;> simp [pt, add_comm]

abbrev V := Idx →₀ ℝ

def bas : Module.Basis Idx ℝ V := Finsupp.basisSingleOne

def dot : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := bas.constr ℝ (fun i => bas.constr ℝ (fun j => pt i j))

lemma dot_bas (i j : Idx) : dot (bas i) (bas j) = pt i j := by
  simp [dot, Module.Basis.constr_basis]

lemma dot_symm (x y : V) : dot x y = dot y x := by
  have h : dot.flip = dot := by
    refine bas.ext fun i => bas.ext fun j => ?_
    rw [LinearMap.flip_apply, dot_bas, dot_bas, pt_symm]
  calc dot x y = dot.flip y x := rfl
    _ = dot y x := by rw [h]

def Hc : V := bas .f1 + bas .f2

def sq : WeilSquare' where
  V := V
  dot := dot
  symm := dot_symm
  H := Hc
  HH := by
    simp only [Hc, map_add, LinearMap.add_apply, dot_bas, pt]; norm_num
  Eff := fun _ => True
  weil := by
    intro f hf
    refine ⟨bas (.cur ⟨f, hf⟩), ?_, ?_⟩
    · simp only [Hc, map_add, dot_bas, pt]; norm_num
    · rw [dot_bas]; simp only [pt]; ring

/-- A drawn line: rates p+1, q+1, and a profile with weighted norm at most B. -/
structure Line (B : ℝ) where
  p : ℕ
  q : ℕ
  ψ : Curve
  hψ : wnorm ψ.1 ≤ B

def Line.P {B : ℝ} (L : Line B) : ℝ := L.p + 1
def Line.Q {B : ℝ} (L : Line B) : ℝ := L.q + 1
def Line.s {B : ℝ} (L : Line B) : ℝ := Real.log L.Q - Real.log L.P
def Line.prof {B : ℝ} (L : Line B) : Curve := shiftC L.ψ L.s

/-- **The class of a drawn line:** Q·F₁ + P·F₂ + √(PQ)·D_{ψ shifted to log(Q/P)}. -/
def lineV {B : ℝ} (L : Line B) : V :=
  L.Q • bas .f1 + L.P • bas .f2 + wt L.P L.Q • bas (.cur L.prof)

def drawnSq (B : ℝ) : DrawnSquare := ⟨sq, Line B, lineV⟩

lemma line_H {B : ℝ} (L : Line B) : dot (lineV L) Hc = L.P + L.Q := by
  simp only [lineV, Hc, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, dot_bas, pt,
    smul_eq_mul]
  ring

lemma P_ge {B : ℝ} (L : Line B) : 1 ≤ L.P := by unfold Line.P; have := L.p.cast_nonneg (α := ℝ); linarith
lemma Q_ge {B : ℝ} (L : Line B) : 1 ≤ L.Q := by unfold Line.Q; have := L.q.cast_nonneg (α := ℝ); linarith

/-- **P3 holds:** every drawn line meets H in P + Q > 0. -/
theorem P3_holds (B : ℝ) : (drawnSq B).P3 := by
  intro (L : Line B)
  show 0 < dot (lineV L) Hc
  rw [line_H]; linarith [P_ge L, Q_ge L]

/-- Each basis class is bounded by H on the drawn lines. -/
lemma basis_bound (B : ℝ) (k : Idx) : ∃ C : ℝ, ∀ L : Line B, |dot (bas k) (lineV L)| ≤ C * dot (lineV L) Hc := by
  cases k with
  | f1 =>
    refine ⟨1, fun L => ?_⟩
    rw [line_H]
    simp only [lineV, map_add, map_smul, dot_bas, pt, smul_eq_mul]
    have := P_ge L; have := Q_ge L
    rw [abs_le]; constructor <;> nlinarith
  | f2 =>
    refine ⟨1, fun L => ?_⟩
    rw [line_H]
    simp only [lineV, map_add, map_smul, dot_bas, pt, smul_eq_mul]
    have := P_ge L; have := Q_ge L
    rw [abs_le]; constructor <;> nlinarith
  | cur g =>
    refine ⟨wnorm g.1 * B * zsum, fun L => ?_⟩
    rw [line_H]
    simp only [lineV, map_add, map_smul, dot_bas, pt, smul_eq_mul, mul_zero, zero_add]
    have hg1 : ContDiff ℝ 1 g.1 := g.2.1.of_le (by norm_num)
    have hp1 : ContDiff ℝ 1 L.prof.1 := L.prof.2.1.of_le (by norm_num)
    have hψ1 : ContDiff ℝ 1 L.ψ.1 := L.ψ.2.1.of_le (by norm_num)
    have hW1 := norm_W_le hg1 g.2.2.1 hp1 L.prof.2.2.1
    have hW2 := norm_W_le hp1 L.prof.2.2.1 hg1 g.2.2.1
    have hsh : wnorm L.prof.1 ≤ Real.exp (|L.s| / 2) * wnorm L.ψ.1 := wnorm_shift_le hψ1 L.ψ.2.2.1 L.s
    have hwg := wnorm_nonneg g.1
    have hwψ := wnorm_nonneg L.ψ.1
    have hB : 0 ≤ B := hwψ.trans L.hψ
    have hz := zsum_nonneg
    set x := ((zetaZeroConfig.W g.1 L.prof.1).re + (zetaZeroConfig.W L.prof.1 g.1).re)
    have hx : |x| ≤ 2 * (wnorm g.1 * wnorm L.prof.1 * zsum) := by
      have e1 := Complex.abs_re_le_norm (zetaZeroConfig.W g.1 L.prof.1)
      have e2 := Complex.abs_re_le_norm (zetaZeroConfig.W L.prof.1 g.1)
      have e3 : wnorm L.prof.1 * wnorm g.1 * zsum = wnorm g.1 * wnorm L.prof.1 * zsum := by ring
      calc |x| ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add (e1.trans hW1) (e2.trans (hW2.trans e3.le))
        _ = _ := by ring
    have hprof : wnorm L.prof.1 ≤ Real.exp (|L.s| / 2) * B :=
      hsh.trans (mul_le_mul_of_nonneg_left L.hψ (Real.exp_pos _).le)
    have hwt := wt_shift_le (P_ge L) (Q_ge L)
    have hs : |L.s| = |Real.log L.Q - Real.log L.P| := rfl
    rw [hs] at hprof
    have hwtp := wt_pos L.P L.Q
    rw [abs_mul, abs_of_pos hwtp, abs_div, abs_neg, abs_two]
    -- |wt * (-x/2)| ≤ wt * (wnorm g * wnorm prof * zsum) ≤ wt * e^{|s|/2} * wnorm g * B * zsum
    have step1 : wt L.P L.Q * (|x| / 2) ≤ wt L.P L.Q * (wnorm g.1 * wnorm L.prof.1 * zsum) := by
      apply mul_le_mul_of_nonneg_left _ hwtp.le; linarith
    have step2 : wnorm g.1 * wnorm L.prof.1 * zsum ≤
        wnorm g.1 * (Real.exp (|Real.log L.Q - Real.log L.P| / 2) * B) * zsum := by
      apply mul_le_mul_of_nonneg_right _ hz
      exact mul_le_mul_of_nonneg_left hprof hwg
    have step3 : wt L.P L.Q * (wnorm g.1 * (Real.exp (|Real.log L.Q - Real.log L.P| / 2) * B) * zsum) =
        (wt L.P L.Q * Real.exp (|Real.log L.Q - Real.log L.P| / 2)) * (wnorm g.1 * B * zsum) := by ring
    have step4 : (wt L.P L.Q * Real.exp (|Real.log L.Q - Real.log L.P| / 2)) * (wnorm g.1 * B * zsum) ≤
        (L.P + L.Q) * (wnorm g.1 * B * zsum) :=
      mul_le_mul_of_nonneg_right hwt (by positivity)
    have := mul_le_mul_of_nonneg_left step2 hwtp.le
    nlinarith

/-- **P5 holds:** every class is bounded by H on the drawn lines (no RH used). -/
theorem P5_holds (B : ℝ) : (drawnSq B).P5 := by
  intro D
  show ∃ C : ℝ, ∀ L : Line B, |dot D (lineV L)| ≤ C * dot (lineV L) Hc
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, fun L => by simp⟩
  | add x y hx hy =>
    obtain ⟨C1, h1⟩ := hx
    obtain ⟨C2, h2⟩ := hy
    refine ⟨C1 + C2, fun L => ?_⟩
    rw [map_add, LinearMap.add_apply]
    calc |dot x (lineV L) + dot y (lineV L)| ≤ |dot x (lineV L)| + |dot y (lineV L)| := abs_add_le _ _
      _ ≤ C1 * dot (lineV L) Hc + C2 * dot (lineV L) Hc := add_le_add (h1 L) (h2 L)
      _ = (C1 + C2) * dot (lineV L) Hc := by ring
  | single k a =>
    obtain ⟨C, hC⟩ := basis_bound B k
    refine ⟨|a| * C, fun L => ?_⟩
    have e : Finsupp.single k a = a • bas k := by
      simp [bas, Finsupp.basisSingleOne, Finsupp.smul_single]
    rw [e, map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC L) (abs_nonneg a)

/-- **The chain on the drawn square, conditional on P4 where it is used** (classes with D·H = 0).
The general `P4` is not used: with a bounded profile budget it fails on this square even under RH
(directions whose weighted norm far exceeds their Weil norm are not reached by drawn lines). -/
theorem RH_of_P4zero (B : ℝ) (h4 : (drawnSq B).P4zero) : RiemannHypothesis :=
  (drawnSq B).RH_of_drawn0 (P3_holds B) h4 (P5_holds B)

#print axioms norm_W_le
#print axioms wnorm_shift_le
#print axioms P3_holds
#print axioms P5_holds
#print axioms RH_of_P4zero

end
end N.Drawn.Concrete
