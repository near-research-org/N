import NWeilBridge
import GaussianConverse
import HBridgeApprox

/-! **The whole chain to the Riemann hypothesis, checked by Lean (108).**

Every proven piece enters as an imported theorem; every missing piece is a named hypothesis of
`RH_of_chain`. `#print axioms` at the end shows nothing else is used.

- Proven and imported: Weil's pairing as the zero sum (`NWeilBridge`, 093), and the criterion
  "Gaussian zero sums ≥ 0 ⇒ RiemannHypothesis" (`GaussianConverse.RH_of_zeroSide_nonneg`, 020).
- Proven here: Grothendieck's Hodge-index argument (`hodge_index`, 094), with real quantifiers.
- Hypotheses: h51 (5.1 Riemann–Roch growth on the square), h52 (5.2 effectivity), h53 (5.3 ampleness of
  the twist), hsquare (the square is a surface whose pairing is Weil's, on curves meeting neither fibre),
  hbridge (positivity on compactly supported curves meeting neither fibre ⇒ the Gaussian zero sums ≥ 0). -/

open Complex Zeta23

namespace N.Chain

/-- **Hodge index from 5.1, 5.2, 5.3** (Grothendieck; Hartshorne V.1.9). -/
theorem hodge_index {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dot : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (H : V) (Eff Ample : V → Prop)
    (h51 : ∀ D H', Ample H' → 0 < dot D D → 0 < dot D H' → ∃ m : ℕ, 0 < m ∧ Eff ((m : ℝ) • D))
    (h52 : ∀ E, Eff E → E ≠ 0 → 0 < dot E H)
    (h53 : ∀ D, dot D H = 0 → ∃ n : ℝ, Ample (D + n • H))
    (D : V) (hD : dot D H = 0) : dot D D ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  obtain ⟨n, hn⟩ := h53 D hD
  have h1 : 0 < dot D (D + n • H) := by
    rw [map_add, map_smul, hD, smul_zero, add_zero]; exact hpos
  obtain ⟨m, hm, hE⟩ := h51 D _ hn hpos h1
  by_cases h0 : (m : ℝ) • D = 0
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hD0 : D = 0 := (smul_eq_zero.mp h0).resolve_left hm'
    rw [hD0] at hpos
    simp at hpos
  · have hpos2 := h52 _ hE h0
    rw [map_smul, LinearMap.smul_apply, hD, smul_zero] at hpos2
    exact lt_irrefl 0 hpos2

/-- Curves meeting neither fibre: compactly supported C² test functions with home and mirror zero. -/
def PoleFree (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ paperFT f (I / 2) = 0 ∧ paperFT f (-I / 2) = 0

/-- **The chain:** 5.1, 5.2, 5.3, the square carrying Weil's pairing, and the bridge to the Gaussian
probes imply Mathlib's Riemann hypothesis. -/
theorem RH_of_chain {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dot : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (H : V) (Eff Ample : V → Prop)
    (h51 : ∀ D H', Ample H' → 0 < dot D D → 0 < dot D H' → ∃ m : ℕ, 0 < m ∧ Eff ((m : ℝ) • D))
    (h52 : ∀ E, Eff E → E ≠ 0 → 0 < dot E H)
    (h53 : ∀ D, dot D H = 0 → ∃ n : ℝ, Ample (D + n • H))
    (hsquare : ∀ f, PoleFree f → ∃ D : V, dot D H = 0 ∧ dot D D = -(zetaZeroConfig.W f f).re)
    (hbridge : (∀ f, PoleFree f → 0 ≤ (zetaZeroConfig.W f f).re) →
      ∀ a c : ℝ, 0 < a → 0 ≤ (WeilZetaProved.zeroSide a c).re) :
    RiemannHypothesis := by
  apply GaussianConverse.RH_of_zeroSide_nonneg
  apply hbridge
  intro f hf
  obtain ⟨D, hDH, hDD⟩ := hsquare f hf
  have := hodge_index dot H Eff Ample h51 h52 h53 D hDH
  linarith

#print axioms hodge_index
#print axioms RH_of_chain

/-- **The square of the birth universe**, as 5.1 must build it: a real vector space of curves with an
intersection pairing, the class H = home + mirror, effective and ample curves, whose pairing is Weil's
on curves meeting neither fibre (093, 099). -/
structure WeilSquare where
  V : Type
  [grp : AddCommGroup V]
  [mod : Module ℝ V]
  dot : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  H : V
  Eff : V → Prop
  Ample : V → Prop
  weil : ∀ f, PoleFree f → ∃ D : V, dot D H = 0 ∧ dot D D = -(zetaZeroConfig.W f f).re

attribute [instance] WeilSquare.grp WeilSquare.mod

/-- 5.1: Riemann–Roch growth on the square. -/
def WeilSquare.RiemannRoch (S : WeilSquare) : Prop :=
  ∀ D H', S.Ample H' → 0 < S.dot D D → 0 < S.dot D H' → ∃ m : ℕ, 0 < m ∧ S.Eff ((m : ℝ) • D)

/-- 5.2: effective curves meet the ample class positively. -/
def WeilSquare.Effectivity (S : WeilSquare) : Prop :=
  ∀ E, S.Eff E → E ≠ 0 → 0 < S.dot E S.H

/-- 5.3: twisting by enough H makes a curve ample. -/
def WeilSquare.Ampleness (S : WeilSquare) : Prop :=
  ∀ D, S.dot D S.H = 0 → ∃ n : ℝ, S.Ample (D + n • S.H)

/-- **The chain, conditional on the square:** a square carrying Weil's pairing (built by 5.1), with
5.1, 5.2 and 5.3 on it, and the bridge to the Gaussian probes, imply Mathlib's Riemann hypothesis. -/
theorem RH_of_square
    (hS : ∃ S : WeilSquare, S.RiemannRoch ∧ S.Effectivity ∧ S.Ampleness)
    (hbridge : (∀ f, PoleFree f → 0 ≤ (zetaZeroConfig.W f f).re) →
      ∀ a c : ℝ, 0 < a → 0 ≤ (WeilZetaProved.zeroSide a c).re) :
    RiemannHypothesis := by
  obtain ⟨S, h51, h52, h53⟩ := hS
  exact RH_of_chain S.dot S.H S.Eff S.Ample h51 h52 h53 S.weil hbridge

#print axioms RH_of_square

/-! ## 5.3 from 5.2: the chain conditional on 5.1 and 5.2 -/

/-- The square with ampleness defined numerically (Nakai–Moishezon). -/
structure WeilSquare' where
  V : Type
  [grp : AddCommGroup V]
  [mod : Module ℝ V]
  dot : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ x y, dot x y = dot y x
  H : V
  HH : 0 < dot H H                          -- H·H = 2 on the square (094)
  Eff : V → Prop
  weil : ∀ f, PoleFree f → ∃ D : V, dot D H = 0 ∧ dot D D = -(zetaZeroConfig.W f f).re

attribute [instance] WeilSquare'.grp WeilSquare'.mod

/-- Numerical ampleness: positive square, positive on every nonzero effective curve. -/
def WeilSquare'.Ample (S : WeilSquare') (A : S.V) : Prop :=
  0 < S.dot A A ∧ ∀ E, S.Eff E → E ≠ 0 → 0 < S.dot A E

/-- 5.1: Riemann–Roch growth on the square. -/
def WeilSquare'.RiemannRoch (S : WeilSquare') : Prop :=
  ∀ D H', S.Ample H' → 0 < S.dot D D → 0 < S.dot D H' → ∃ m : ℕ, 0 < m ∧ S.Eff ((m : ℝ) • D)

/-- 5.2: effective curves meet H positively, and every curve is bounded by H on them
(on the cone of graphs and fibres this bound is 094's `Twist`). -/
def WeilSquare'.Effectivity (S : WeilSquare') : Prop :=
  (∀ E, S.Eff E → E ≠ 0 → 0 < S.dot E S.H) ∧
  (∀ D, ∃ C : ℝ, ∀ E, S.Eff E → |S.dot D E| ≤ C * S.dot E S.H)

/-- **5.3 is a theorem given 5.2:** for D·H = 0, D + nH is ample for some n. -/
theorem WeilSquare'.ampleness_of_effectivity (S : WeilSquare') (h52 : S.Effectivity)
    (D : S.V) (hD : S.dot D S.H = 0) : ∃ n : ℝ, S.Ample (D + n • S.H) := by
  obtain ⟨hpos, hbound⟩ := h52
  obtain ⟨C, hC⟩ := hbound D
  have hHH := S.HH
  set n : ℝ := max C 0 + (|S.dot D D| + 1) / S.dot S.H S.H + 1 with hn
  have hq : 0 ≤ (|S.dot D D| + 1) / S.dot S.H S.H := by positivity
  have hn1 : 1 ≤ n := by have := le_max_right C 0; linarith
  have hnC : C < n := by have := le_max_left C 0; linarith
  refine ⟨n, ?_, ?_⟩
  · have hDH' : S.dot S.H D = 0 := by rw [S.symm]; exact hD
    have expand : S.dot (D + n • S.H) (D + n • S.H) = S.dot D D + n ^ 2 * S.dot S.H S.H := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hD, hDH', smul_eq_mul]
      ring
    rw [expand]
    have h1 : n * S.dot S.H S.H ≥ |S.dot D D| + 1 := by
      have : n ≥ (|S.dot D D| + 1) / S.dot S.H S.H := by have := le_max_right C 0; linarith
      have := mul_le_mul_of_nonneg_right this hHH.le
      rwa [div_mul_cancel₀ _ hHH.ne'] at this
    have h2 : n ^ 2 * S.dot S.H S.H ≥ n * S.dot S.H S.H := by
      have : n ^ 2 ≥ n := by nlinarith
      exact mul_le_mul_of_nonneg_right this hHH.le
    have h3 := neg_abs_le (S.dot D D)
    linarith
  · intro E hE hE0
    have hEH := hpos E hE hE0
    have hb := hC E hE
    have hHE : S.dot S.H E = S.dot E S.H := S.symm _ _
    have expand : S.dot (D + n • S.H) E = S.dot D E + n * S.dot E S.H := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hHE]
    rw [expand]
    have := neg_abs_le (S.dot D E)
    nlinarith

/-- **The chain, conditional on 5.1 and 5.2:** a square carrying Weil's pairing with Riemann–Roch growth
(5.1) and effectivity (5.2), plus the bridge to the Gaussian probes, imply Mathlib's Riemann hypothesis. -/
theorem RH_of_51_52
    (hS : ∃ S : WeilSquare', S.RiemannRoch ∧ S.Effectivity)
    (hbridge : (∀ f, PoleFree f → 0 ≤ (zetaZeroConfig.W f f).re) →
      ∀ a c : ℝ, 0 < a → 0 ≤ (WeilZetaProved.zeroSide a c).re) :
    RiemannHypothesis := by
  obtain ⟨S, h51, h52⟩ := hS
  exact RH_of_chain S.dot S.H S.Eff S.Ample h51 h52.1 (S.ampleness_of_effectivity h52) S.weil hbridge

#print axioms WeilSquare'.ampleness_of_effectivity
#print axioms RH_of_51_52

/-! ## h⁰ as the weighted count of locked rhythms (110)
If h⁰(D) is ½ Σ_γ |F_D(γ)|², the curve's energy at the zeros, then by the explicit formula h⁰ = ½ D·D, and
"D carries sections" means D·D > 0. Then 5.1 is automatic, and 5.2 is exactly Hodge index. -/

/-- With effectivity meaning positive self-intersection, Riemann–Roch growth (5.1) holds automatically. -/
theorem WeilSquare'.riemannRoch_of_weighted (S : WeilSquare') (hEff : ∀ D, S.Eff D ↔ 0 < S.dot D D) :
    S.RiemannRoch := by
  intro D H' _ hDD _
  refine ⟨1, one_pos, ?_⟩
  rw [hEff, Nat.cast_one, one_smul]
  exact hDD

/-- ... and the first half of 5.2 is then Hodge index's contrapositive: positive square forces positive H-degree. -/
theorem WeilSquare'.effectivity_iff_hodge (S : WeilSquare') (hEff : ∀ D, S.Eff D ↔ 0 < S.dot D D) :
    (∀ E, S.Eff E → E ≠ 0 → 0 < S.dot E S.H) ↔ (∀ E, 0 < S.dot E E → E ≠ 0 → 0 < S.dot E S.H) := by
  constructor
  · intro h E hE hE0; exact h E ((hEff E).mpr hE) hE0
  · intro h E hE hE0; exact h E ((hEff E).mp hE) hE0

#print axioms WeilSquare'.riemannRoch_of_weighted
#print axioms WeilSquare'.effectivity_iff_hodge

/-! ## The concrete square: 5.1 discharged, the chain conditional on 5.2 alone -/

/-- Curves meeting neither fibre: the pole-free test functions. -/
abbrev Curve := {f : ℝ → ℂ // PoleFree f}

/-- The pairing on the basis {H} ∪ {curves}: H·H = 2, H·D_f = 0 (pole-free), D_f·D_g = −Re W, symmetrized. -/
noncomputable def pairBasis : Option Curve → Option Curve → ℝ
  | none, none => 2
  | none, some _ => 0
  | some _, none => 0
  | some f, some g => -((zetaZeroConfig.W f.1 g.1).re + (zetaZeroConfig.W g.1 f.1).re) / 2

lemma pairBasis_symm (i j : Option Curve) : pairBasis i j = pairBasis j i := by
  cases i <;> cases j <;> simp [pairBasis, add_comm]

/-- The square's space of curves: finite real combinations of H and the curves. -/
abbrev SqV := Option Curve →₀ ℝ

noncomputable def sqBasis : Module.Basis (Option Curve) ℝ SqV := Finsupp.basisSingleOne

noncomputable def sqDot : SqV →ₗ[ℝ] SqV →ₗ[ℝ] ℝ :=
  sqBasis.constr ℝ (fun i => sqBasis.constr ℝ (fun j => pairBasis i j))

lemma sqDot_basis (i j : Option Curve) : sqDot (sqBasis i) (sqBasis j) = pairBasis i j := by
  simp [sqDot, Module.Basis.constr_basis]

lemma sqDot_symm (x y : SqV) : sqDot x y = sqDot y x := by
  have h : sqDot.flip = sqDot := by
    refine sqBasis.ext fun i => sqBasis.ext fun j => ?_
    rw [LinearMap.flip_apply, sqDot_basis, sqDot_basis, pairBasis_symm]
  calc sqDot x y = sqDot.flip y x := rfl
    _ = sqDot y x := by rw [h]

/-- **The square of the birth universe, built:** its pairing is Weil's on curves meeting neither fibre,
and a curve carries sections when its self-intersection is positive (h⁰ = ½ D·D, the weighted count of 110). -/
noncomputable def theSquare : WeilSquare' where
  V := SqV
  dot := sqDot
  symm := sqDot_symm
  H := sqBasis none
  HH := by rw [sqDot_basis]; simp [pairBasis]
  Eff := fun D => 0 < sqDot D D
  weil := by
    intro f hf
    refine ⟨sqBasis (some ⟨f, hf⟩), ?_, ?_⟩
    · rw [sqDot_basis]; simp [pairBasis]
    · rw [sqDot_basis]; simp only [pairBasis]; ring

/-- **5.1 holds on the built square.** -/
theorem theSquare_riemannRoch : theSquare.RiemannRoch :=
  theSquare.riemannRoch_of_weighted (fun _ => Iff.rfl)

/-- **The chain, conditional on 5.2 alone** (plus hbridge, being formalized separately). -/
theorem RH_of_52 (h52 : theSquare.Effectivity)
    (hbridge : (∀ f, PoleFree f → 0 ≤ (zetaZeroConfig.W f f).re) →
      ∀ a c : ℝ, 0 < a → 0 ≤ (WeilZetaProved.zeroSide a c).re) :
    RiemannHypothesis :=
  RH_of_51_52 ⟨theSquare, theSquare_riemannRoch, h52⟩ hbridge

#print axioms theSquare_riemannRoch
#print axioms RH_of_52


/-- **hbridge, proved** (`HBridgeApprox.lean`): positivity on pole-free curves gives positivity of
every Gaussian zero sum. -/
theorem hbridge_proved : (∀ f, PoleFree f → 0 ≤ (zetaZeroConfig.W f f).re) →
    ∀ a c : ℝ, 0 < a → 0 ≤ (WeilZetaProved.zeroSide a c).re :=
  fun h a c ha => N.HBridge.hbridge (fun f h1 h2 h3 h4 => h f ⟨h1, h2, h3, h4⟩) a c ha

/-- **The chain, conditional on 5.2 alone.** -/
theorem RH_of_52' (h52 : theSquare.Effectivity) : RiemannHypothesis :=
  RH_of_52 h52 hbridge_proved

#print axioms hbridge_proved
#print axioms RH_of_52'


/-! ## Correction: effectivity by sign of D·D is false; effectivity by a cone of named curves (P1) -/

/-- **5.2 as stated on `theSquare` is false:** `-H` has square 2 > 0 but meets H negatively.
So `RH_of_52'` holds vacuously; the built square's effectivity must be defined differently. -/
theorem theSquare_not_effectivity : ¬ theSquare.Effectivity := by
  rintro ⟨h, -⟩
  have hHH : sqDot (sqBasis none) (sqBasis none) = 2 := by rw [sqDot_basis]; rfl
  have hne : -(sqBasis none : SqV) ≠ 0 := by
    simp [sqBasis, Finsupp.basisSingleOne]
  have hpos : theSquare.Eff (-(sqBasis none)) := by
    show 0 < sqDot (-(sqBasis none)) (-(sqBasis none))
    simp [hHH]
  have := h _ hpos hne
  change 0 < sqDot (-(sqBasis none)) (sqBasis none) at this
  simp [hHH] at this
  linarith

/-- Effective: a nonnegative finite combination of the named curves `g i`. -/
def coneEff {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} (g : ι → V) (E : V) : Prop :=
  ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, 0 ≤ c i) ∧ E = ∑ i ∈ s, c i • g i

/-- **P1: the square with effectivity defined by named curves** (fibres, diagonal, graphs of the
growing motion), independent of the pairing. -/
structure ConeSquare where
  base : WeilSquare'
  ι : Type
  gen : ι → base.V

namespace ConeSquare

variable (S : ConeSquare)

/-- The square whose effective curves are the cone of the named curves. -/
def toSquare : WeilSquare' := { S.base with Eff := coneEff S.gen }

/-- P3: every named curve meets H positively. -/
def P3 : Prop := ∀ i, 0 < S.base.dot (S.gen i) S.base.H

/-- P4: Riemann–Roch onto the cone (5.1 for this effectivity). -/
def P4 : Prop := S.toSquare.RiemannRoch

/-- P5: each curve is bounded by H on the named curves, uniformly (094's twist bound). -/
def P5 : Prop := ∀ D, ∃ C : ℝ, ∀ i, |S.base.dot D (S.gen i)| ≤ C * S.base.dot (S.gen i) S.base.H

lemma dot_cone_right (x : S.base.V) (s : Finset S.ι) (c : S.ι → ℝ) :
    S.base.dot x (∑ i ∈ s, c i • S.gen i) = ∑ i ∈ s, c i * S.base.dot x (S.gen i) := by
  simp [map_sum, map_smul, smul_eq_mul]

lemma dot_cone_left (s : Finset S.ι) (c : S.ι → ℝ) :
    S.base.dot (∑ i ∈ s, c i • S.gen i) S.base.H = ∑ i ∈ s, c i * S.base.dot (S.gen i) S.base.H := by
  simp [map_sum, map_smul, LinearMap.sum_apply, smul_eq_mul]

/-- **5.2 on the cone square follows from P3 and P5.** -/
theorem effectivity (h3 : S.P3) (h5 : S.P5) : S.toSquare.Effectivity := by
  refine ⟨?_, ?_⟩
  · rintro E ⟨s, c, hc, rfl⟩ hE0
    change 0 < S.base.dot (∑ i ∈ s, c i • S.gen i) S.base.H
    rw [S.dot_cone_left]
    have hex : ∃ i ∈ s, c i ≠ 0 := by
      by_contra hno
      push Not at hno
      have hz : ∑ i ∈ s, c i • S.gen i = (0 : S.base.V) :=
        Finset.sum_eq_zero fun i hi => by simp [hno i hi]
      exact hE0 hz
    obtain ⟨i, hi, hci⟩ := hex
    refine Finset.sum_pos' (fun j hj => mul_nonneg (hc j hj) (h3 j).le) ⟨i, hi, ?_⟩
    exact mul_pos (lt_of_le_of_ne (hc i hi) (Ne.symm hci)) (h3 i)
  · show ∀ D : S.base.V, ∃ C : ℝ, ∀ E, coneEff S.gen E →
        |S.base.dot D E| ≤ C * S.base.dot E S.base.H
    intro D
    obtain ⟨C, hC⟩ := h5 D
    refine ⟨C, ?_⟩
    rintro E ⟨s, c, hc, rfl⟩
    change |S.base.dot D (∑ i ∈ s, c i • S.gen i)| ≤ C * S.base.dot (∑ i ∈ s, c i • S.gen i) S.base.H
    rw [S.dot_cone_right, S.dot_cone_left, Finset.mul_sum]
    calc |∑ i ∈ s, c i * S.base.dot D (S.gen i)|
        ≤ ∑ i ∈ s, |c i * S.base.dot D (S.gen i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, c i * |S.base.dot D (S.gen i)| := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (hc i hi)]
      _ ≤ ∑ i ∈ s, C * (c i * S.base.dot (S.gen i) S.base.H) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := mul_le_mul_of_nonneg_left (hC i) (hc i hi)
          linarith
end ConeSquare

/-- **The chain on the cone square:** named curves meeting H positively (P3), Riemann–Roch onto
their cone (P4) and the twist bound (P5) imply Mathlib's Riemann hypothesis. hbridge is proved. -/
theorem RH_of_cone (S : ConeSquare) (h3 : S.P3) (h4 : S.P4) (h5 : S.P5) : RiemannHypothesis :=
  RH_of_51_52 ⟨S.toSquare, h4, S.effectivity h3 h5⟩ hbridge_proved

#print axioms theSquare_not_effectivity
#print axioms ConeSquare.effectivity
#print axioms RH_of_cone

end N.Chain
