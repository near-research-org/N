import Kernel.Ledger
import grh.Landau

/-! Real scales and finite prime-sum identities used in the GRH endgame. -/

namespace RH.GRH

open Lean.Grind Std Kernel.Ledger

/-- The scale operations on the Cauchy reals constructed in this development. -/
noncomputable def realScaleFunctions : ScaleFunctions Real :=
  ⟨Real.exp, Real.log, Real.sqrt, Real.ceil⟩

/-- The real place posts the logarithm of the absolute value of a nonzero real. -/
noncomputable instance realLogScale : LogScale Real where
  post x := Real.log (Real.abs x)
  post_one := by rw [Real.abs_of_nonneg (by grind only), Real.log_one]
  post_mul {x y} hx hy := by
    have pos {t : Real} (ht : t ≠ 0) : 0 < Real.abs t := by
      unfold Real.abs; split <;> grind only
    rw [← Complex.cNorm_ofReal, Complex.ofReal_mul, Complex.cNorm_mul,
      Complex.cNorm_ofReal, Complex.cNorm_ofReal, Real.log_mul (pos hx) (pos hy)]
  compare hx hy := by
    change Real.log (Real.abs _) ≤ Real.log (Real.abs _) ↔ _
    rw [Real.abs_of_nonneg (Preorder.le_of_lt hx), Real.abs_of_nonneg (Preorder.le_of_lt hy)]
    exact ⟨Real.le_of_log_le hx hy, Real.log_mono_positive hx⟩

private theorem ledger_log_of_pos {x : Real} (hx : 0<x) : LogScale.log x = Real.log x := by
  change Real.log (Real.abs x) = Real.log x
  rw [Real.abs_of_nonneg (Preorder.le_of_lt hx)]

variable {P : Parameters}

namespace ScaleData

/-- Change the log of the secondary cutoff while retaining the finite place data. -/
abbrev withSecondary (D : ScaleData Real P) (u : Real) : ScaleData Real P :=
  {D with logX₁ := u}


/-- Rounding up to a positive multiple always covers the requested real size. -/
theorem le_roundUp (D : ScaleData Real P) (ops : D.ops = realScaleFunctions) (y : Real) :
    y ≤ (D.roundUp y : Real) := by
  have hn : 0 < D.N₁ := Nat.mul_pos P.N₀_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have pos : 0 < (D.N₁ : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hn)
  have h := (Real.ceil_spec (y / D.N₁)).1
  change y / D.N₁ ≤ (Real.ceil (y/D.N₁) : Real) at h
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right h (Preorder.le_of_lt pos)
  rw [Field.div_mul_cancel (Preorder.ne_of_gt pos)] at scaled
  unfold roundUp
  rw [ops]
  change y ≤ ((D.N₁ * Real.ceil (y / D.N₁) : Nat) : Real)
  rw [Semiring.natCast_mul, CommSemiring.mul_comm]
  exact scaled

theorem a_pos (D : ScaleData Real P) (ops : D.ops = realScaleFunctions) : 0 < D.a := by
  have h := D.le_roundUp ops (D.x * D.b)
  have pos : 0 < D.x * D.b := by
    unfold x b; rw [ops]; exact OrderedRing.mul_pos (Real.exp_pos _) (Real.exp_pos _)
  exact Rat.natCast_pos.mp ((Real.ofRat_lt_ofRat _ _).mp (Preorder.lt_of_lt_of_le pos h))

/-- The signed height excess after the common main height and prime remainder cancel. -/
law heightPerRow_eq (D : ScaleData Real P) :
    D.heightPerRow = D.mainHeight - D.m * D.remainder +
      D.tops * (D.m * (D.jetSize D.a - D.mainAsk) - D.a * D.ops.log D.N)

/-- Taking the real logarithm of the period cancels the same factor in the chosen level. -/
theorem log_period_div_g (D : ScaleData Real P) (ops : D.ops = realScaleFunctions)
    (g : 0 < D.g) (rd : 0 < D.rootDisc) (pi : 0 < D.pi) :
    D.ops.log (D.bigOmega / D.g) = D.chowlaSelbergConst - D.G := by
  have gpos : 0 < (D.g : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr g)
  have ppos : 0 < 2*D.pi := by grind only
  unfold bigOmega G
  rw [ops]
  change Real.log (Real.exp _ * (2*D.pi / D.rootDisc) / (D.g : Real)) =
    _ - Real.log ((D.g : Real)*D.rootDisc / (2*D.pi))
  have divpos := positive_quotient ppos rd
  rw [Real.log_div (OrderedRing.mul_pos (Real.exp_pos _) divpos) gpos,
    Real.log_mul (Real.exp_pos _) divpos, Real.log_exp, Real.log_div ppos rd,
    Real.log_div (OrderedRing.mul_pos gpos rd) ppos, Real.log_mul gpos rd]
  grind only


private theorem sum_two_weights {n : Nat} (b : Fin n → Bool) (x y : Real) :
    (List.ofFn (fun i => if b i then x else y)).sum =
      (n : Real)*y + (((List.ofFn b).count true : Nat) : Real)*(x-y) := by
  induction n with
  | zero => simp [Semiring.natCast_zero, Semiring.zero_mul, Semiring.add_zero]
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons, ih (fun i => b i.succ), Semiring.natCast_succ]
    cases h : b 0 <;> simp [Semiring.natCast_succ] <;> grind only

/-- Multiplying the mean log weight by the number of places clears its denominator. -/
theorem mul_wBar (D : ScaleData Real P) (ops : D.ops = realScaleFunctions) (hf : 0 < D.f) :
    (D.f : Real)*D.wBar = D.f*(Real.log D.a - D.logX₁) -
      D.thick*(D.logX-D.logX₁) := by
  have af : 0 < (D.a : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (D.a_pos ops))
  have ff : 0 < (D.f : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hf)
  have weight (i : Fin D.f) : D.ops.log (D.nominalWeight i) = if D.isThick i then
      Real.log D.a - D.logX else Real.log D.a - D.logX₁ := by
    unfold nominalWeight x x₁
    cases h : D.isThick i <;> rw [ops] <;> exact (Real.log_div af (Real.exp_pos _)).trans (by rw [Real.log_exp]; simp)
  unfold wBar
  rw [CommSemiring.mul_comm, Field.div_mul_cancel (Preorder.ne_of_gt ff),
    funext weight, sum_two_weights]
  unfold thick
  grind only

/-- The main term at all top places expressed through the two logarithmic scales. -/
theorem tops_mul_mainAsk (base : ScaleData Real P) (ops : base.ops = realScaleFunctions)
    (adm : base.Admissible) (u : Real := base.logX₁) :
    let D := base.withSecondary u
    (D.tops : Real)*D.mainAsk = (D.a : Real)*Scales.primeMainTerms D := by
  let D := base.withSecondary u
  change (D.tops : Real)*D.mainAsk = (D.a : Real)*Scales.primeMainTerms D
  have phi : 0 < totient P.N₀ := by
    have gt : 1 < P.N₀ := Nat.le_trans (by decide : 2 ≤ 18480) (Nat.le_of_dvd P.N₀_pos P.dvd_N₀)
    have mem : 1 ∈ (List.range P.N₀).filter (fun i => decide (i.Coprime P.N₀)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr gt, by simp [Nat.Coprime]⟩
    exact List.length_pos_of_mem mem
  have top := adm.tops_eq
  have tp : 0 < D.tops := top ▸ Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have ff : 0 < D.f := adm.f_eq ▸ Nat.mul_pos tp phi
  have avg := D.mul_wBar ops ff
  have count : (D.f : Real) = (D.tops : Real)*(totient P.N₀ : Real) := by
    change (base.f : Real) = (base.tops : Real)*(totient P.N₀ : Real)
    rw [adm.f_eq, Semiring.natCast_mul]
  have hp : 0 < (totient P.N₀ : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr phi)
  unfold mainAsk Scales.primeMainTerms
  rw [ops]
  change (D.tops : Real) * (D.a * (Real.log D.a - 1 - D.chowlaSelbergConst - D.wBar)) = _
  have cancel := Field.mul_inv_cancel (Preorder.ne_of_gt hp)
  rw [count] at avg
  have scaled := congrArg (fun t : Real => t * (totient P.N₀ : Real)⁻¹) avg
  grind only [Field.div_eq_mul_inv]

end ScaleData

/-- Nonvanishing to the right of the critical line, with the principal pole excluded. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : Nat), 0 < N → ∀ (χ : DirichletChar N) (s : Complex),
    1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → dirichletL χ s ≠ 0

/-- All Dirichlet L-function zeros in the open critical strip lie on its midline. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : Nat), 0 < N → ∀ (χ : DirichletChar N) (s : Complex),
    0 < s.re → s.re < 1 → dirichletL χ s = 0 → s.re = 1/2

/-- The zeta statement excludes the negative even trivial zeros and the pole. -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : Complex, riemannZeta s = 0 → (¬ ∃ n : Nat, s = -2 * ((n : Complex) + 1)) →
    s ≠ 1 → s.re = 1/2

/-- The upper half of the critical strip follows by applying half-plane nonvanishing
at the zero itself. Lower-strip zeros require the functional equation. -/
theorem re_le_half_of_dirichletL_zero (halfPlane : DirichletLNonvanishingRightOfHalf)
    {N : Nat} (hN : 0 < N) (χ : DirichletChar N) {s : Complex}
    (pole : χ ≠ 1 ∨ s ≠ 1) (hs : dirichletL χ s = 0) : s.re ≤ 1/2 := by
  apply LinearOrder.le_of_not_lt
  exact fun h => halfPlane N hN χ s h pole hs

def EventuallyAtTop (p : Real → Prop) : Prop := ∃ X, ∀ x, X ≤ x → p x

/-- Root discriminant in conductor coordinates for the compositum of the
quadratic field of discriminant −d and the cyclotomic field of coprime conductor N.
The cyclotomic ramification factor has logarithm ∑ log(p)/(p−1). -/
noncomputable def quadraticCyclotomicRootDisc (d N : Nat) : Real :=
  let correction := Kernel.Operators.listSum (fun p : Nat =>
    if p ∣ N then Real.log (p : Real) / ((p : Real)-1) else 0) (primesBelow (N+1))
  Real.sqrt (d : Real) * (N : Real) / Real.exp correction

/-- The real scale data realize the period, prime weights and conductor formula. -/
def ScaleData.HasRealPrimeData (D : ScaleData Real P) : Prop :=
  D.ops = realScaleFunctions ∧ D.pi = Real.pi ∧ D.lambdaOne = lambdaClass P.d 1 ∧
  D.chowlaSelbergConst = RH.GRH.chowlaSelbergConst P.d ∧
  D.rootDisc = quadraticCyclotomicRootDisc P.d D.N₁

/-- Scale conditions affected by changing the secondary log scale to u.
The remaining inequalities in Admissible.scale keep their original values. -/
def ScaleData.SecondaryScale (D : ScaleData Real P) (u : Real) : Prop :=
  10^6*D.logX ≤ u ∧ 10^6*u ≤ D.logB ∧ 6*Real.log u ≤ Real.log D.logB

/-- The Phase 2 inequality for shifts of admissible numerical data at every sufficiently
large primary scale. The shift changes the secondary scale in the finite prime sum. -/
def StarBound (P : Parameters) : Prop :=
  ∀ ε : Real, 0 < ε → ε < 1/100 → EventuallyAtTop fun x =>
    ∃ D : ScaleData Real P, D.HasRealPrimeData ∧ D.Admissible ∧
      D.logX = Real.log x ∧ D.logB = x^ε ∧ D.logX₁ = x^(ε/6) ∧
      (D.tops : Real)/D.logB ≤ D.thick ∧
      ∀ u, D.SecondaryScale u →
        let S : ScaleData Real P := { D with logX₁ := u }
        (S.m : Real)*S.remainder ≤ S.logB^2*S.budget


namespace ScaleData
open Kernel.Operators

private theorem unit_at_tower {ν : Nat} (h : ν % P.N₀ = 1 % P.N₀) (s : Nat) :
    ν.Coprime (P.N₀ * towerDeg s) := by
  have hn := Nat.le_of_dvd P.N₀_pos P.dvd_N₀
  have cop : ν.Coprime P.N₀ := by
    change Nat.gcd ν P.N₀ = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, h, Nat.mod_eq_of_lt (by omega), Nat.gcd_one_left]
  have two := cop.coprime_dvd_right (Nat.dvd_trans (by decide : 2 ∣ 18480) P.dvd_N₀)
  have three := cop.coprime_dvd_right (Nat.dvd_trans (by decide : 3 ∣ 18480) P.dvd_N₀)
  exact cop.mul_right ((three.pow_right _).mul_right (two.pow_right _))

/-- Translation by the residue attached to an integer permutes the places,
including the identity translation for an integer divisible by a conductor prime. -/
theorem shift_perm (D : ScaleData Real P) (adm : D.Admissible) (ν : Nat) :
    ((List.finRange D.f).map (D.shift ν)).Perm (List.finRange D.f) := by
  let u := if ν.Coprime D.N₁ then D.N₁ - ν % D.N₁ else 1
  have pos : 0 < D.N₁ := Nat.mul_pos P.N₀_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have unit : u.Coprime D.N₁ := by
    dsimp only [u]; split
    · rename_i h
      change Nat.gcd (D.N₁-ν%D.N₁) D.N₁ = 1
      rw [Nat.gcd_self_sub_left (Nat.le_of_lt (Nat.mod_lt _ pos)), ← Nat.gcd_rec, Nat.gcd_comm]; exact h
    · simp [Nat.Coprime]
  obtain ⟨s,inv⟩ := exists_modular_inverse unit
  have undo (i : Fin D.f) : (s * D.classOf (D.shift ν i)) % D.N₁ = D.classOf i := by
    rw [adm.shiftClass]
    change (s * ((u*D.classOf i) % D.N₁)) % D.N₁ = _
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod (s*u), Nat.mul_comm s u, inv, Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (adm.unitClass i).1]
  have inj (i j : Fin D.f) (h : D.shift ν i = D.shift ν j) : i = j :=
    adm.injectiveClass i j ((undo i).symm.trans ((congrArg (fun t => s * D.classOf t % D.N₁) h).trans (undo j)))
  have nodup : ((List.finRange D.f).map (D.shift ν)).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange D.f).imp (fun {x y} ne eq => ne (inj x y eq)))
  apply (List.perm_ext_iff_of_nodup nodup (List.nodup_finRange D.f)).mpr
  intro y
  obtain ⟨x,hx⟩ := fin_surjective_of_injective (D.shift ν) inj y
  exact ⟨fun _ => List.mem_finRange _, fun _ => List.mem_map.mpr ⟨x,List.mem_finRange _,hx⟩⟩

/-- For a translated thick place, the original place is top exactly when
the translating integer lies in the distinguished residue class. -/
theorem isTop_of_shift_thick (D : ScaleData Real P) (adm : D.Admissible) (ν : Nat)
    (i : Fin D.f) (thick : D.isThick (D.shift ν i) = true) :
    D.isTop i = true ↔ ν % P.N₀ = 1 % P.N₀ := by
  let t := D.classOf (D.shift ν i)
  let a := D.classOf i
  have dvdN : P.N₀ ∣ D.N₁ := Nat.dvd_mul_right _ _
  have hn := Nat.le_of_dvd P.N₀_pos P.dvd_N₀
  have one : 1 % P.N₀ = 1 := Nat.mod_eq_of_lt (by omega)
  have ht := (Nat.mod_eq_sub_iff Nat.zero_lt_one P.N₀_pos).mpr
    (adm.thick_eq_neg_one_mod _ dvdN (Nat.dvd_mul_right _ _) _ thick)
  rw [adm.isTop_iff, one]
  change a % P.N₀ = 1 ↔ ν % P.N₀ = 1
  by_cases unit : ν.Coprime D.N₁
  · have npos : 0 < D.N₁ := Nat.mul_pos P.N₀_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have balance : (t + ν*a) % D.N₁ = 0 := by
      dsimp only [t]; rw [adm.shiftClass, ite_eq_left unit, Nat.mod_add_mod]
      change ((D.N₁-ν%D.N₁)*a+ν*a)%D.N₁=0
      rw [← Nat.add_mul, ← Nat.mod_mul_mod, ← Nat.add_mod_mod, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ npos)), Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
    have small : (t + ν*a) % P.N₀ = 0 := by rw [← Nat.mod_mod_of_dvd _ dvdN, balance, Nat.zero_mod]
    have parts := Nat.mod_add_mod_eq (a := t) (b := ν*a) (c := P.N₀)
    change t % P.N₀ = P.N₀ - 1 at ht
    rw [small, ht] at parts
    have product : (ν*a) % P.N₀ = 1 := by split at parts <;> omega
    constructor
    · intro ha
      rwa [← Nat.mul_mod_mod, ha, Nat.mul_one] at product
    · intro hν
      rwa [← Nat.mod_mul_mod, hν, Nat.one_mul] at product
  · have hν : ν % P.N₀ ≠ 1 := fun h => unit (unit_at_tower (P := P) (h.trans one.symm) D.s)
    rw [adm.shiftClass, ite_eq_right unit, Nat.one_mul, Nat.mod_mod_of_dvd _ dvdN] at ht
    change a % P.N₀ = P.N₀-1 at ht
    omega
end ScaleData


namespace ScaleData
open Kernel.Operators

private theorem sum_map_eq_listSum {ι : Type} (f : ι → Real) (xs : List ι) :
    (xs.map f).sum = listSum f xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons, List.sum_cons, listSum, ih]

private theorem sum_places {n : Nat} (f : Fin n → Real) :
    (List.ofFn f).sum = listSum f (List.finRange n) := by
  rw [← sum_map_eq_listSum, List.finRange, List.map_ofFn]; rfl

private theorem sum_selected {n : Nat} (b : Fin n → Bool) (x : Real) :
    listSum (fun i => if b i then x else 0) (List.finRange n) =
      (((List.ofFn b).count true : Nat) : Real)*x := by
  rw [← sum_places, sum_two_weights]
  grind only

/-- Collect one summand over the top places. A translated thick place contributes the
difference of the two weights only for the class one modulo the base conductor. -/
theorem sum_top_weights (D : ScaleData Real P) (adm : D.Admissible) (ν : Nat) (u v : Real) :
    listSum (fun i => if D.isTop i then
      lambdaClass P.d 1 ν * (if D.isThick (D.shift ν i) then u else v) else 0) (List.finRange D.f) =
      (D.tops : Real) * (lambdaClass P.d 1 ν * v) +
      D.thick * (lambdaClass P.d P.N₀ ν * (u-v)) := by
  let T := List.finRange D.f
  let base := fun i => if D.isTop i then lambdaClass P.d 1 ν * v else 0
  let extra := fun j => if D.isThick j then lambdaClass P.d P.N₀ ν * (u-v) else 0
  have point (i : Fin D.f) :
      (if D.isTop i then lambdaClass P.d 1 ν * (if D.isThick (D.shift ν i) then u else v) else 0) =
      base i + extra (D.shift ν i) := by
    dsimp only [base,extra]
    cases ht : D.isThick (D.shift ν i) with
    | false => cases D.isTop i <;> simp <;> grind only
    | true =>
      have eq := D.isTop_of_shift_thick adm ν i ht
      cases top : D.isTop i with
      | false =>
        have no : ν % P.N₀ ≠ 1 % P.N₀ := fun h => by have := eq.mpr h; simp_all
        simp [lambdaClass, no, Semiring.zero_mul, Semiring.add_zero]
      | true =>
        have yes := eq.mp top
        simp [lambdaClass,yes]
        grind only
  calc
    _ = listSum (fun i => base i + extra (D.shift ν i)) T := listSum_congr_on fun i _ => point i
    _ = listSum base T + listSum extra T := by
      rw [listSum_add, ← listSum_map, listSum_perm extra (D.shift_perm adm ν)]
    _ = _ := by rw [sum_selected, sum_selected]; rfl

/-- The positive part of the gain in one prime-sum term. -/
noncomputable def primeGain (a ν : Nat) (z : Real) : Real :=
  let gain := (a : Real)/(ν : Real) - (a : Real)/z
  if gain ≤ 0 then 0 else gain

noncomputable def weightedPrimeSum (d M a : Nat) (z : Real) : Real :=
  listSum (fun i : Nat => lambdaClass d M (i+1) * primeGain a (i+1) z) (List.range a)

/-- Reindexing the ask sum over top places yields three finite weighted prime sums. -/
theorem askSum_eq_weighted (base : ScaleData Real P) (adm : base.Admissible)
    (coeff : base.lambdaOne = lambdaClass P.d 1) (u : Real := base.logX₁) :
    let D := base.withSecondary u
    D.askSum = D.thick * (weightedPrimeSum P.d P.N₀ D.a D.x - weightedPrimeSum P.d P.N₀ D.a D.x₁) +
      D.tops * weightedPrimeSum P.d 1 D.a D.x₁ := by
  let D := base.withSecondary u
  change D.askSum = D.thick * (weightedPrimeSum P.d P.N₀ D.a D.x - weightedPrimeSum P.d P.N₀ D.a D.x₁) +
    D.tops * weightedPrimeSum P.d 1 D.a D.x₁
  let S := List.finRange D.f
  let J := List.range D.a
  let w (i : Fin D.f) (j : Nat) := if D.isTop i then lambdaClass P.d 1 (j+1) *
    (if D.isThick (D.shift (j+1) i) then primeGain D.a (j+1) D.x else primeGain D.a (j+1) D.x₁) else 0
  have row (i : Fin D.f) : (if D.isTop i then D.primeSum D.a i else 0) = listSum (w i) J := by
    cases top : D.isTop i with
    | false =>
      simpa only [w, top, Bool.false_eq_true, ite_false] using (listSum_zero (A := Real) J).symm
    | true =>
      have hcoeff : D.lambdaOne = lambdaClass P.d 1 := coeff
      simp only [ite_true, primeSum, sum_map_eq_listSum, hcoeff]
      apply listSum_congr_on
      intro j _
      dsimp only [w, nominalWeight, primeGain]
      by_cases thick : D.isThick (D.shift (j+1) i) = true <;> simp [thick,top]
  let v (M : Nat) (z : Real) (j : Nat) := lambdaClass P.d M (j+1) * primeGain D.a (j+1) z
  have col (j : Nat) : listSum (fun i => w i j) S =
      D.tops*v 1 D.x₁ j + D.thick*(v P.N₀ D.x j + -(v P.N₀ D.x₁ j)) := by
    rw [show listSum (fun i => w i j) S = _ from base.sum_top_weights adm (j+1) _ _]
    rw [← (show D.tops = base.tops from rfl), ← (show D.thick = base.thick from rfl)]
    dsimp only [v]; grind only
  unfold askSum
  rw [sum_places, funext row, listSum_swap w, funext col, listSum_add, listSum_scale, listSum_scale, listSum_add,
    listSum_hom (fun x : Real => -x) (by grind only) (by intros; grind only)]
  change (D.tops : Real)*weightedPrimeSum _ _ _ _ + D.thick*(weightedPrimeSum _ _ _ _ + -weightedPrimeSum _ _ _ _) = _
  grind only
end ScaleData


namespace ScaleData
open Kernel.Operators

/-- Clear the cutoff denominator in the exact prime-error identity. -/
theorem weightedPrimeSum_eq (d M a : Nat) {z : Real} (pos : 0 < z) (below : z ≤ (a : Real)) :
    weightedPrimeSum d M a z =
      (a : Real)*(primeError d M z + Real.log z / (totient M : Real) + (logDerivMean d M 1).re) := by
  have nz := Preorder.ne_of_gt (Preorder.lt_of_lt_of_le pos below)
  have h := primeError_eq_sum d M a pos below
  change primeError d M z =
    listSum (fun i : Nat => (lambdaClass d M (i+1) * primeGain a (i+1) z) / (a : Real)) (List.range a) - _ - _ at h
  rw [listSum_hom (fun t : Real => t / (a : Real)) (by grind only) (by intros; grind only [Field.div_eq_mul_inv])] at h
  change primeError d M z = weightedPrimeSum d M a z / (a : Real) - _ - _ at h
  rw [h]
  have := Field.div_mul_cancel (x := weightedPrimeSum d M a z) nz
  grind only

/-- Both real scales lie below the cutoff used in the finite prime sum. -/
theorem scales_le_a (D : ScaleData Real P) (ops : D.ops = realScaleFunctions) (adm : D.Admissible) :
    D.x ≤ (D.a : Real) ∧ D.x₁ ≤ (D.a : Real) := by
  have sn : 0 ≤ (D.s : Real) := (Real.ofRat_le_ofRat _ _).mpr Rat.natCast_nonneg
  have sr := adm.s_le
  have sep := adm.scale.2.2.1
  have last := adm.scale.2.2.2.1
  have xpos : 0 ≤ D.logX := by grind only
  have xone : 1 ≤ D.x := by
    unfold x; rw [ops, ← Real.exp_zero]; exact Real.exp_mono xpos
  have bone : 1 ≤ D.b := by
    unfold b; rw [ops, ← Real.exp_zero]; exact Real.exp_mono (by grind only)
  have xb : D.x₁ ≤ D.b := by
    unfold x₁ b; rw [ops]; exact Real.exp_mono (by grind only)
  have cut := D.le_roundUp ops (D.x*D.b)
  change D.x*D.b ≤ (D.a : Real) at cut
  have h := OrderedRing.mul_le_mul_of_nonneg_left bone (show 0 ≤ D.x by grind only)
  have k := OrderedRing.mul_le_mul_of_nonneg_right xone (show 0 ≤ D.b by grind only)
  grind only

/-- The exact remainder after replacing the secondary logarithmic scale.
The base-modulus constant cancels, and the modulus-one constant is the
Chowla–Selberg normalization of the period. -/
theorem remainder_eq_at_secondary (base : ScaleData Real P) (realData : base.HasRealPrimeData)
    (adm : base.Admissible) (u : Real) (hu : u ≤ base.logB) :
    let D := base.withSecondary u
    D.remainder = (D.a : Real) *
      (D.thick*(primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) +
       D.tops*primeError P.d 1 D.x₁) := by
  let D := base.withSecondary u
  change D.remainder = (D.a : Real) *
    (D.thick*(primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) +
     D.tops*primeError P.d 1 D.x₁)
  obtain ⟨ops,_,coeff,constant,_⟩ := realData
  have cs : D.chowlaSelbergConst = RH.GRH.chowlaSelbergConst P.d := constant
  have bound := (base.scales_le_a ops adm).1
  have ops : D.ops = realScaleFunctions := ops
  have hx : 0 < D.x := by unfold x; rw [ops]; exact Real.exp_pos _
  have hx₁ : 0 < D.x₁ := by unfold x₁; rw [ops]; exact Real.exp_pos _
  have below : D.x₁ ≤ (D.a : Real) := by
    have sn : 0 ≤ (base.s : Real) := (Real.ofRat_le_ofRat _ _).mpr Rat.natCast_nonneg
    have sr := adm.s_le
    have xp : 0 ≤ D.logX := by change 0 ≤ base.logX; grind only
    have xone : 1 ≤ D.x := by unfold x; rw [ops, ← Real.exp_zero]; exact Real.exp_mono xp
    have bp : 0 < D.b := by unfold b; rw [ops]; exact Real.exp_pos _
    have sub : D.x₁ ≤ D.b := by unfold x₁ b; rw [ops]; exact Real.exp_mono hu
    have m := OrderedRing.mul_le_mul_of_nonneg_right xone (Preorder.le_of_lt bp)
    have cut := D.le_roundUp ops (D.x*D.b)
    change D.x*D.b ≤ (D.a : Real) at cut
    grind only
  have lx : Real.log D.x = D.logX := by unfold x; rw [ops]; exact Real.log_exp _
  have lx₁ : Real.log D.x₁ = D.logX₁ := by unfold x₁; rw [ops]; exact Real.log_exp _
  change D.x ≤ (D.a : Real) at bound
  have w : D.askSum = D.thick*(weightedPrimeSum P.d P.N₀ D.a D.x - weightedPrimeSum P.d P.N₀ D.a D.x₁) +
      D.tops*weightedPrimeSum P.d 1 D.a D.x₁ := base.askSum_eq_weighted adm coeff u
  rw [weightedPrimeSum_eq _ _ _ hx bound, weightedPrimeSum_eq _ _ _ hx₁ below,
    weightedPrimeSum_eq _ _ _ hx₁ below, lx, lx₁] at w
  have one : totient 1 = 1 := by decide
  rw [one, Semiring.natCast_one] at w
  rw [re_logDerivMean_one] at w
  have main : (D.tops : Real)*D.mainAsk = (D.a : Real)*Scales.primeMainTerms D := base.tops_mul_mainAsk ops adm u
  apply Scales.remainder_eq D
  constructor
  · rw [w]
    unfold Scales.primeMainTerms
    rw [cs]
    grind only [Field.div_eq_mul_inv]
  · exact main
end ScaleData

/-- At the two original cutoffs, the remainder is the difference of the
weighted prime errors at those cutoffs and the all-classes error at the second. -/
theorem Data.remainder_eq (D : ScaleData Real P) (realData : D.HasRealPrimeData) (adm : D.Admissible) :
    D.remainder = (D.a : Real) *
      (D.thick*(primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) +
       D.tops*primeError P.d 1 D.x₁) := by
  have s := adm.s_le
  have sn : 0 ≤ (D.s : Real) := (Real.ofRat_le_ofRat _ _).mpr Rat.natCast_nonneg
  have x := adm.scale.2.2.1
  have b := adm.scale.2.2.2.1
  exact D.remainder_eq_at_secondary realData adm D.logX₁ (by grind only)



private theorem real_nat_pos {n : Nat} (h : 0 < n) : 0 < (n : Real) :=
  (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr h)

private theorem real_nat_mono {a b : Nat} (h : a ≤ b) : (a : Real) ≤ (b : Real) :=
  (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr h)

theorem quadraticCyclotomicRootDisc_bounds {d N : Nat} (hd : 0 < d) (hN : 0 < N) :
    0 < quadraticCyclotomicRootDisc d N ∧ quadraticCyclotomicRootDisc d N ≤ ((N*d : Nat) : Real) := by
  let f := fun p : Nat => if p ∣ N then Real.log (p : Real) / ((p : Real)-1) else 0
  let C := Kernel.Operators.listSum f (primesBelow (N+1))
  have nonneg : 0 ≤ C := by
    open Kernel.Operators in
    have sum := listSum_mono (f := fun _ => (0:Real)) (g := f) (primesBelow (N+1)) (by
      intro p hp
      have h := (mem_primesBelow.mp hp).2.1
      have pR : 1 < (p : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_lt_natCast.mpr h)
      have log := Real.log_mono_positive (by grind only : (0:Real) < 1) (Preorder.le_of_lt pR)
      rw [Real.log_one] at log
      dsimp only [f]; split
      · rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg log
          (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (by grind only)))
      · grind only)
    rwa [Kernel.Operators.listSum_zero] at sum
  have upper := Real.exp_mono nonneg
  rw [Real.exp_zero] at upper
  have dp := real_nat_pos hd
  have np := real_nat_pos hN
  have sn := Real.sqrt_nonneg (d : Real)
  have sq := Real.sqrt_sq (Preorder.le_of_lt dp)
  have sp : 0 < Real.sqrt (d : Real) := by
    by_cases zero : Real.sqrt (d : Real) = 0
    · rw [zero, Semiring.zero_mul] at sq; grind only
    · grind only
  have d1 : (1 : Real) ≤ (d : Real) := real_nat_mono (show 1 ≤ d from hd)
  have sd : Real.sqrt (d : Real) ≤ (d : Real) := by
    apply LinearOrder.le_of_not_lt
    intro h
    have h1 : 1 < Real.sqrt (d : Real) := Preorder.lt_of_le_of_lt d1 h
    have := OrderedRing.mul_lt_mul_of_pos_right h1 sp
    grind only
  change 0 < Real.sqrt (d : Real) * (N : Real) / Real.exp C ∧ _
  refine ⟨positive_quotient (OrderedRing.mul_pos sp np) (Real.exp_pos C), ?_⟩
  change Real.sqrt (d : Real) * N / Real.exp C ≤ _
  rw [Semiring.natCast_mul]
  have invle := Real.inv_antitone_pos (by grind only : (0:Real) < 1) upper
  rw [Field.inv_one] at invle
  have e := OrderedRing.mul_le_mul_of_nonneg_left invle (Preorder.le_of_lt (OrderedRing.mul_pos sp np))
  have n := OrderedRing.mul_le_mul_of_nonneg_right sd (Preorder.le_of_lt np)
  grind only [Field.div_eq_mul_inv]

namespace ScaleData

private theorem logB_large (D : ScaleData Real P) (adm : D.Admissible) : 100 ≤ D.logB := by
  obtain ⟨e,_,es⟩ := adm.m_pow
  have sn : 1 ≤ D.s := by omega
  have sr : (1:Real) ≤ D.s := real_nat_mono sn
  have := adm.s_le
  have := adm.scale.2.2.1
  have := adm.scale.2.2.2.1
  grind only

private theorem log_g_le (D : ScaleData Real P) (ops : D.ops = realScaleFunctions) (adm : D.Admissible)
    {p : Nat} (hp : p = D.g₀ ∨ p = D.g₁) :
    0 < (p : Real) ∧ Real.log (p : Real) ≤ 11*D.logB := by
  have pr := adm.primes_g p hp
  have pos := real_nat_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) pr.1.1)
  have bp : 0 < D.b := by unfold b; rw [ops]; exact Real.exp_pos _
  have h := (realLogScale.compare pos (positive_power bp 11)).mpr pr.2.2.2.2
  change LogScale.log (p : Real) ≤ LogScale.log (D.b^11) at h
  rw [LogScale.log_pow bp,ledger_log_of_pos pos,ledger_log_of_pos bp,
    show Real.log D.b = D.logB by unfold b; rw [ops]; exact Real.log_exp _] at h
  exact ⟨pos,h⟩

/-- The archimedean scale G is bounded using the two selected primes and the
cyclotomic conductor formula for the root discriminant. -/
theorem G_le (D : ScaleData Real P) (ops : D.ops = realScaleFunctions) (adm : D.Admissible)
    (pi : D.pi = Real.pi) (disc : D.rootDisc = quadraticCyclotomicRootDisc P.d D.N₁) :
    D.G ≤ 33*D.logB := by
  have npos : 0 < D.N₁ := Nat.mul_pos P.N₀_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have rd := quadraticCyclotomicRootDisc_bounds (d := P.d) (Nat.lt_of_lt_of_le (by decide) P.d_prime.1) npos
  rw [← disc] at rd
  have prime := adm.primes_g D.g₀ (Or.inl rfl)
  have conductor : D.N₁*P.d ≤ D.g₀ := by
    apply Nat.le_of_not_gt
    intro h
    have e := prime.2.1
    rw [Nat.mod_eq_of_lt h] at e
    have := prime.1.1
    omega
  have ll := Real.log_mono_positive rd.1 (IsPreorder.le_trans _ _ _ rd.2 (real_nat_mono conductor))
  have l₀ := D.log_g_le ops adm (p := D.g₀) (Or.inl rfl)
  have l₁ := D.log_g_le ops adm (p := D.g₁) (Or.inr rfl)
  have ppos := Real.pi_gt_three
  have lpi := Real.log_mono_positive (by grind only : (0:Real) < 1) (by grind only : 1 ≤ 2*Real.pi)
  rw [Real.log_one] at lpi
  unfold G g
  rw [ops,pi,Semiring.natCast_mul]
  change Real.log ((D.g₀ : Real) * (D.g₁ : Real) * D.rootDisc / (2*Real.pi)) ≤ _
  rw [Real.log_div (OrderedRing.mul_pos (OrderedRing.mul_pos l₀.1 l₁.1) rd.1) (by grind only),
    Real.log_mul (OrderedRing.mul_pos l₀.1 l₁.1) rd.1, Real.log_mul l₀.1 l₁.1]
  grind only

end ScaleData


/-- The real height bound after interpreting the period and the root discriminant.
Stirling's inequality supplies the factorial estimate and the selected level supplies
the level inequality. The remaining budget estimate follows from the scale bounds. -/
theorem Data.heightPerRow_le (D : ScaleData Real P) (realData : D.HasRealPrimeData) (adm : D.Admissible) :
    D.heightPerRow ≤ D.mainHeight - (D.m : Real)*D.remainder + D.budget := by
  obtain ⟨ops,pi,_,_,disc⟩ := realData
  have m := adm.m_mem.2
  rw [ops] at m
  change (D.m : Real) ≤ 2*Real.exp (D.logX/2) at m
  have ap := real_nat_pos (D.a_pos ops)
  have xp : 0 < D.x := by unfold ScaleData.x; rw [ops]; exact Real.exp_pos _
  have lx : Real.log D.x = D.logX := by unfold ScaleData.x; rw [ops]; exact Real.log_exp _
  have xle := (D.scales_le_a ops adm).1
  have logs := Real.log_mono_positive xp xle
  rw [lx] at logs
  have le := Real.exp_mono (show D.logX/2 ≤ Real.log D.a/2 by grind only)
  have rank : (D.m : Real) ≤ 2*Real.exp (Real.log D.a/2) := by grind only
  have ad := Real.add_one_le_exp (Real.log D.a/2)
  have sq : Real.exp (Real.log D.a/2)*Real.exp (Real.log D.a/2) = D.a := by
    rw [← Real.exp_add, show Real.log D.a/2 + Real.log D.a/2 = Real.log D.a by grind only, Real.exp_log ap]
  have mp : 0 ≤ (D.m : Real) := real_nat_mono (Nat.zero_le D.m)
  have ae := Real.exp_pos (Real.log D.a/2)
  have row : (D.m : Real) * (1+Real.log D.a/2) ≤ 2*D.a := by
    have l := OrderedRing.mul_le_mul_of_nonneg_left ad mp
    have r := OrderedRing.mul_le_mul_of_nonneg_right rank (Preorder.le_of_lt ae)
    grind only
  have B := D.logB_large adm
  have G := D.G_le ops adm pi disc
  have blo : 2 + (D.G+15/2*D.logB) ≤ D.logB^3 := by
    have s := OrderedRing.mul_le_mul_of_nonneg_right B (show 0 ≤ D.logB by grind only)
    have t := OrderedRing.mul_le_mul_of_nonneg_right s (show 0 ≤ D.logB by grind only)
    grind only
  have upto : D.tops ≤ D.f := by
    unfold ScaleData.tops
    simpa only [List.length_ofFn] using List.count_le_length (l := List.ofFn D.isTop) (a := true)
  have tops := real_nat_mono upto
  have top0 := real_nat_mono (Nat.zero_le D.tops)
  have g₀ := (adm.primes_g D.g₀ (Or.inl rfl)).1.1
  have g₁ := (adm.primes_g D.g₁ (Or.inr rfl)).1.1
  have rd0 : 0 < D.rootDisc := by
    rw [disc]
    exact (quadraticCyclotomicRootDisc_bounds (Nat.lt_of_lt_of_le (by decide) P.d_prime.1)
      (Nat.mul_pos P.N₀_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))).1
  apply Scales.heightPerRow_cancel D
  constructor
  · rw [ops]; exact Real.stirling_upper _ (D.a_pos ops)
  · exact D.log_period_div_g ops (Nat.mul_pos (by omega) (by omega)) rd0 (pi ▸ Preorder.lt_trans (by grind only) Real.pi_gt_three)
  · exact adm.window.1
  · rw [ops]
    change (D.tops : Real)*((D.m : Real)*(1+Real.log D.a/2) + D.a*(D.G+15/2*D.logB)) ≤
      (D.f : Real)*D.a*D.logB^3
    have ar := OrderedRing.mul_le_mul_of_nonneg_left blo (Preorder.le_of_lt ap)
    have perRow : (D.m : Real)*(1+Real.log D.a/2)+D.a*(D.G+15/2*D.logB) ≤ D.a*D.logB^3 := by grind only
    have up := OrderedRing.mul_le_mul_of_nonneg_left perRow top0
    have wpos := Real.pow_pos_of_pos (show 0 < D.logB by grind only) 3
    have fbound := OrderedRing.mul_le_mul_of_nonneg_right tops (Preorder.le_of_lt (OrderedRing.mul_pos ap wpos))
    grind only

end RH.GRH

namespace RH.GRH
open Lean.Grind Std

/-- At large logarithmic scales exponential growth covers the shifted window and
    absorbs both the fixed totient and the exponentially small window error. -/
theorem eventually_window_scales {ε : Real} (he : 0<ε) (small : ε<1/100) (φ T : Real) :
    ∃ L₀ : Real, ∀ L : Real, L₀≤L →
      0<L ∧ T≤10^6*L ∧ (10^6*L)^2 ≤ Real.exp ((ε/6)*L) ∧
      Real.exp (ε*L)≤Real.exp (10^6*L) ∧
      φ*Real.exp (6*ε*L-L/2)+Real.exp (-(10^6*L)) ≤ Real.exp ((8*ε+1/2-1)*L) := by
  obtain ⟨A,hA,decay⟩ := Real.pow_mul_exp_neg_eventually_lt (c:=ε/6) (ε:=1/10^12)
    (by grind only) (by grind only) 2
  obtain ⟨B,bnd⟩ := Real.exp_unbounded (φ+1)
  let L₀ := A + Real.abs T + Real.abs B/(2*ε) + 1
  have ep : 0<2*ε := by grind only
  have absB := Real.abs_nonneg B
  have absT := Real.abs_nonneg T
  have ratioPos : 0≤Real.abs B/(2*ε) := by
    rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg absB (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ep))
  refine ⟨L₀,fun L hL => ?_⟩
  have lo : A≤L ∧ 0<L ∧ Real.abs T≤L ∧ Real.abs B/(2*ε)≤L := by dsimp [L₀] at hL; grind only
  have Tle : T≤Real.abs T := by unfold Real.abs; split <;> grind only
  have Ble : B≤Real.abs B := by unfold Real.abs; split <;> grind only
  have term := decay L lo.1
  let v := (ε/6)*L
  have vp := Real.exp_pos v
  have poly : (10^6*L)^2 ≤ Real.exp v := by
    change L^2*Real.exp (-v)<1/10^12 at term
    rw [Real.exp_neg] at term
    have scale := OrderedRing.mul_lt_mul_of_pos_right term vp
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt vp),Semiring.mul_one] at scale
    grind only
  have eL := OrderedRing.mul_pos he lo.2.1
  have m₀ := OrderedRing.mul_le_mul_of_nonneg_right (show ε≤10^6 by grind only) (Preorder.le_of_lt lo.2.1)
  have rem := Real.exp_mono (show -(10^6*L)≤6*ε*L-L/2 by grind only)
  have Bm := OrderedRing.mul_le_mul_of_nonneg_right lo.2.2.2 (Preorder.le_of_lt ep)
  rw [Field.div_mul_cancel (Preorder.ne_of_gt ep)] at Bm
  have extra := Real.exp_mono (show B≤2*ε*L by grind only)
  let g := 6*ε*L-L/2
  have gpos := Real.exp_pos g
  have mult := OrderedRing.mul_le_mul_of_nonneg_right (show φ+1≤Real.exp (2*ε*L) by grind only)
    (Preorder.le_of_lt gpos)
  rw [←Real.exp_add,show 2*ε*L+g=(8*ε+1/2-1)*L by dsimp [g]; grind only] at mult
  exact ⟨lo.2.1,by grind only,poly,Real.exp_mono m₀,by dsimp only [g] at mult; grind only⟩

/-- The window bound on the new second scale preserves all three admissibility inequalities. -/
theorem ScaleData.secondaryScale_of_window {P : Parameters} (D : ScaleData Real P)
    (ops : D.ops=realScaleFunctions) (adm : D.Admissible) {u : Real}
    (positive : 0<D.logX) (fits : (10^6*D.logX)^2≤D.logX₁)
    (low : 10^6*D.logX≤u) (high : u≤(10^6*D.logX)^2) : D.SecondaryScale u := by
  have scale := adm.scale
  rw [ops] at scale
  have old := scale.2.2.2
  change 10^6*D.logX₁≤D.logB ∧ 6*Real.log D.logX₁≤Real.log D.logB at old
  have le : u≤D.logX₁ := by grind only
  have logLe := Real.log_mono_positive (show 0<u by grind only) le
  exact ⟨low,by grind only,by grind only⟩

/-- The density lower bound is precisely the upper bound on the window multiplier. -/
theorem ScaleData.window_ratio {P : Parameters} (D : ScaleData Real P) (adm : D.Admissible)
    (bp : 0<D.logB) (density : (D.tops : Real)/D.logB≤D.thick) :
    0<(D.thick : Real) ∧ 0≤(D.tops : Real)/D.thick ∧ (D.tops : Real)/D.thick≤D.logB := by
  have top : 0<D.tops := adm.tops_eq ▸ Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have tp : 0<(D.tops : Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr top)
  have divp : 0<(D.tops : Real)/D.logB := by
    rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos tp (Field.IsOrdered.inv_pos_iff.mpr bp)
  have thick := Preorder.lt_of_lt_of_le divp density
  have m := OrderedRing.mul_le_mul_of_nonneg_right density (Preorder.le_of_lt bp)
  rw [Field.div_mul_cancel (Preorder.ne_of_gt bp)] at m
  refine ⟨thick,?_,(Field.IsOrdered.mul_le_mul_iff_of_pos_right thick).mp ?_⟩
  · rw [Field.div_eq_mul_inv]; exact Preorder.le_of_lt (OrderedRing.mul_pos tp (Field.IsOrdered.inv_pos_iff.mpr thick))
  · rw [Field.div_mul_cancel (Preorder.ne_of_gt thick), CommSemiring.mul_comm]; exact m

/-- After dividing the star budget by m, a and the thick count, its scale is at
    most the totient times exp(6 ε L − L / 2). -/
theorem ScaleData.star_budget_div_le {P : Parameters} (D : ScaleData Real P) (ops : D.ops=realScaleFunctions)
    (adm : D.Admissible) {ε : Real} (budgetScale : D.logB=Real.exp (ε*D.logX))
    (density : (D.tops : Real)/D.logB≤D.thick) :
    D.logB^2*D.budget / ((D.m : Real)*D.a*D.thick) ≤
      (totient P.N₀ : Real)*Real.exp (6*ε*D.logX-D.logX/2) := by
  let L := D.logX
  let E := Real.exp (6*ε*L-L/2)
  let b := D.logB
  have bp : 0<b := by dsimp only [b]; rw [budgetScale]; exact Real.exp_pos _
  have rp := (D.window_ratio adm bp density).1
  have lower := adm.m_mem.1
  rw [ops] at lower
  change Real.exp (L/2) ≤ (D.m : Real) at lower
  have mp := Preorder.lt_of_lt_of_le (Real.exp_pos (L/2)) lower
  have ap : 0<(D.a : Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (D.a_pos ops))
  have eq : (D.f : Real) = (D.tops : Real)*(totient P.N₀ : Real) := by rw [adm.f_eq,Semiring.natCast_mul]
  have ht := OrderedRing.mul_le_mul_of_nonneg_right density (Preorder.le_of_lt bp)
  rw [Field.div_mul_cancel (Preorder.ne_of_gt bp)] at ht
  have hp := Real.pow_pos_of_pos bp 5
  have top := OrderedRing.mul_le_mul_of_nonneg_right ht (Preorder.le_of_lt hp)
  have φp : 0≤(totient P.N₀ : Real) := OrderedRing.natCast_nonneg
  have scale := OrderedRing.mul_le_mul_of_nonneg_right top (OrderedRing.mul_nonneg φp (Preorder.le_of_lt ap))
  have epos : 0<E := Real.exp_pos _
  have denom := OrderedRing.mul_pos (OrderedRing.mul_pos mp ap) rp
  have cover := OrderedRing.mul_le_mul_of_nonneg_right lower (Preorder.le_of_lt epos)
  have exp6 : Real.exp (L/2)*E=b^6 := by
    have nat := Real.rpow_natCast (x:=b) bp 6
    rw [←nat, Real.rpow_of_pos bp, show Real.log b=ε*L by dsimp only [b,L]; rw [budgetScale,Real.log_exp]]
    change Real.exp (L/2)*Real.exp (6*ε*L-L/2) = _
    rw [←Real.exp_add]
    congr 1
    grind only
  rw [exp6] at cover
  have take := OrderedRing.mul_le_mul_of_nonneg_left cover
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg φp (Preorder.le_of_lt ap)) (Preorder.le_of_lt rp))
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right denom).mp
  rw [Field.div_mul_cancel (Preorder.ne_of_gt denom)]
  unfold ScaleData.budget
  rw [eq]
  change b^2*(_*_*b^3)≤_*E*_
  change (D.tops : Real)*b^5*((totient P.N₀ : Real)*D.a)≤(D.thick*b)*b^5*((totient P.N₀ : Real)*D.a) at scale
  grind only

/-- A common eventual threshold for x and log x, with positivity of x. -/
theorem eventually_log_threshold (X L : Real) :
    EventuallyAtTop (fun x => 0<x ∧ X≤x ∧ L≤Real.log x) := by
  refine ⟨Real.abs X+Real.exp L+1,fun x hx => ?_⟩
  have abs := Real.abs_nonneg X
  have ub : X≤Real.abs X := by unfold Real.abs; split <;> grind only
  have ex := Real.exp_pos L
  have xp : 0<x := by grind only
  have large : Real.exp L≤x := by grind only
  have log := Real.log_mono_positive ex large
  rw [Real.log_exp] at log
  exact ⟨xp,by grind only,log⟩

/-- The Phase 2 star budget implies the one-sided prime-error estimate
at every sufficiently large real argument. -/
theorem eventually_primeError_le_rpow_of_star {P : Parameters} (star : StarBound P)
    {ε : Real} (he₆ : 0<ε/6) (small : ε<1/100) :
    EventuallyAtTop fun x => primeError P.d P.N₀ x ≤ x^(8*ε-1/2) := by
  have he : 0<ε := by grind only
  have prime : Near.IsPrime P.d := P.d_prime
  have ⟨seven,cop⟩ := P.seven_coprime
  have polar := isPolar_primeError P.N₀_pos prime seven cop
  have polar₁ := isPolar_primeError (by decide : 0<1) prime seven (Nat.coprime_one_left P.d)
  obtain ⟨T,window⟩ := polar.exists_window_sub_mul_le polar₁
  obtain ⟨X,data⟩ := star ε he small
  obtain ⟨L₀,scales⟩ := eventually_window_scales he small (totient P.N₀ : Real) T
  obtain ⟨Y,threshold⟩ := eventually_log_threshold X L₀
  refine ⟨Y,fun x hx => ?_⟩
  obtain ⟨xp,hX,hL⟩ := threshold x hx
  obtain ⟨D,realData,adm,logX,logB,logX₁,dense,shift⟩ := data x hX
  have ops := realData.1
  have params := scales D.logX (by rwa [logX])
  obtain ⟨Lp,tT,cap,bexp,absorb⟩ := params
  have budgetScale : D.logB=Real.exp (ε*D.logX) := by rw [logX,logB,Real.rpow_of_pos xp]
  have cap₁ : (10^6*D.logX)^2≤D.logX₁ := by rwa [logX₁, Real.rpow_of_pos xp, ←logX]
  have bp : 0<D.logB := by rw [budgetScale]; exact Real.exp_pos _
  obtain ⟨thick,nn,ratio⟩ := D.window_ratio adm bp dense
  have bcap : D.logB≤Real.exp (10^6*D.logX) := budgetScale ▸ bexp
  obtain ⟨u,low,high,near⟩ := window _ tT ((D.tops : Real)/D.thick) nn
    (IsPreorder.le_trans _ _ _ ratio bcap)
  have hseg := D.secondaryScale_of_window ops adm Lp cap₁ low high
  have below : u≤D.logB := by have bound := hseg.2.1; grind only
  let S := D.withSecondary u
  have energy := shift u hseg
  change (S.m : Real)*S.remainder≤S.logB^2*S.budget at energy
  have rem := D.remainder_eq_at_secondary realData adm u below
  have ex : S.x=x := by
    change D.ops.exp D.logX=x
    rw [ops,logX]; exact Real.exp_log xp
  have eu : S.x₁=Real.exp u := by
    change D.ops.exp u=Real.exp u
    rw [ops]; rfl
  change S.remainder = (S.a : Real) * ((D.thick : Real)*(primeError P.d P.N₀ S.x -
    primeError P.d P.N₀ S.x₁) + (D.tops : Real)*primeError P.d 1 S.x₁) at rem
  rw [ex,eu] at rem
  have mp : 0<(S.m : Real) := by
    have h := adm.m_mem.1
    rw [ops] at h
    exact Preorder.lt_of_lt_of_le (Real.exp_pos _) h
  have ap : 0<(S.a : Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (D.a_pos ops))
  have shifted := Scales.window_shift_division mp ap thick rem energy near
  have divide := D.star_budget_div_le ops adm budgetScale dense
  have bound : primeError P.d P.N₀ x ≤ (totient P.N₀ : Real)*Real.exp (6*ε*D.logX-D.logX/2)+Real.exp (-(10^6*D.logX)) := by
    change primeError P.d P.N₀ x ≤D.logB^2*D.budget/((D.m : Real)*D.a*D.thick)+Real.exp (-(10^6*D.logX)) at shifted
    grind only
  rw [Real.rpow_of_pos xp,←logX]
  rw [show 8*ε-1/2=8*ε+1/2-1 by grind only]
  exact IsPreorder.le_trans _ _ _ bound absorb

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

/-- Right-half-plane nonvanishing puts every Dirichlet L-function zero in the
    open critical strip on its midline, by reflecting the lower half. -/
theorem zeros_on_line (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine := by
  intro N hN χ s sp s1 van
  have sn : s≠1 := by intro e; rw [e,one_re] at s1; grind only
  have upper := re_le_half_of_dirichletL_zero h hN χ (Or.inr sn) van
  have tn : 1-s≠1 := by
    intro e; have q := congrArg Complex.re e; rw [sub_re,one_re] at q; grind only
  have reflected := LFunction_one_sub_eq_zero hN χ sp s1 van
  have lower := re_le_half_of_dirichletL_zero h hN χ.conjugate (Or.inr tn) reflected
  rw [sub_re,one_re] at lower
  have half : (1/2:Real)+(1/2)=1 := by grind only
  apply le_antisymm upper
  grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

/-- GRH for Dirichlet characters implies RH for all nontrivial zeta zeros.
Nonvanishing on the line Re s = 1 and reflection place each such zero
inside the open strip, where the modulus-one character gives the claim. -/
theorem zeta_zeros_on_line_of_grh (grh : DirichletLZerosOnLine) : RiemannZetaZerosOnLine := by
  intro s van nontrivial sn
  have upper := re_lt_one_of_zeta_zero sn van
  have z0 : s ≠ 0 := by
    intro same
    rw [same,riemannZeta_zero] at van
    have eq := congrArg Complex.re van
    rw [ofReal_re,zero_re] at eq
    grind only
  have tn : 1-s ≠ 1 := by intro e; apply z0; grind only
  have reflected := zeta_one_sub_eq_zero sn van nontrivial
  have lower := re_lt_one_of_zeta_zero tn reflected
  rw [sub_re,one_re] at lower
  exact grh 1 (by decide) 1 s (by grind only) upper van

/-- Half-plane nonvanishing locates all nontrivial zeta zeros on the critical line. -/
theorem zeta_zeros_on_line (h : DirichletLNonvanishingRightOfHalf) : RiemannZetaZerosOnLine :=
  zeta_zeros_on_line_of_grh (zeros_on_line h)

end RH.GRH
namespace RH.GRH
open Complex Lean.Grind Std

private theorem entireL_zero_of_dirichletL_zero {N : Nat} {χ : DirichletChar N} {s : Complex}
    (pole : χ≠1 ∨ s≠1) (zero : dirichletL χ s=0) : entireL χ s=0 := by
  by_cases hχ : χ=1
  · subst χ
    have sn := pole.resolve_left (fun ne => ne rfl)
    rw [entireL_principal_eq sn,zero,Semiring.mul_zero]
  · rw [entireL_eq_of_nonprincipal hχ,zero]

/-- The Phase 2 estimate for every admissible parameter gives half-plane
nonvanishing after passing to the auxiliary level 18480q. -/
theorem grh_halfPlane_of_star_bound (star : ∀ P : Parameters, StarBound P) :
    DirichletLNonvanishingRightOfHalf := by
  intro q hq χ s hhalf pole zero
  by_cases right : 1≤s.re
  · exact entireL_ne_zero hq χ right (entireL_zero_of_dirichletL_zero pole zero)
  have sn : s≠1 := by intro e; rw [e,one_re] at right; exact right (IsPreorder.le_refl _)
  let M := 18480*q
  let a := 9240*q-1
  have mp : 0<M := Nat.mul_pos (by decide) hq
  have am : a.Coprime M := by
    change a.gcd M=1
    let g := a.gcd M
    have gm : g∣M := Nat.gcd_dvd_right a M
    have ga : g∣a := Nat.gcd_dvd_left a M
    have sq : g∣a^2 := by rw [Nat.pow_succ]; exact Nat.dvd_trans ga (Nat.dvd_mul_left ..)
    have eq := congrArg (fun n : Nat => n%g) (Scales.unit_class_sq_mod q hq)
    change (a^2%M)%g=(1%M)%g at eq
    rw [Nat.mod_mod_of_dvd _ gm,Nat.mod_mod_of_dvd _ gm,Nat.mod_eq_zero_of_dvd sq] at eq
    exact Nat.dvd_one.mp (Nat.dvd_of_mod_eq_zero eq.symm)
  let ε := Scales.epsilon s.re
  let β := 8*ε+1/2
  obtain ⟨ep,small,bp,bs⟩ := Scales.grh_epsilon_choice hhalf
  have data (d : Nat) (prime : Near.IsPrime d) (congr : d%M=a%M) :
      (d%8=7 ∧ M.Coprime d) ∧ ∃ X : Real, ∀ x : Real, X≤x → primeError d M x≤x^(β-1) := by
    have halfM : M/2=9240*q := by dsimp only [M]; omega
    let P : Parameters := ⟨M,d,Nat.dvd_mul_right 18480 q,prime,mp,by rw [halfM]; exact congr⟩
    refine ⟨P.seven_coprime,?_⟩
    have ev := eventually_primeError_le_rpow_of_star (star P) ep small
    have exponent : 8*ε-1/2=β-1 := by dsimp only [β]; grind only
    change ∃ X : Real, ∀ x : Real, X≤x → primeError d M x≤x^(8*ε-1/2) at ev
    rwa [exponent] at ev
  have incl : q∣M := Nat.dvd_mul_left ..
  have nonzero := entireL_ne_zero_of_primeError_le mp bp am data s bs (χ.changeLevel incl)
  apply nonzero
  apply entireL_zero_of_dirichletL_zero (Or.inr sn)
  rw [LFunction_changeLevel hq mp incl χ s pole,zero,Semiring.mul_zero]

end RH.GRH

namespace RH.GRH

/-- Phase 1 reduces GRH for every Dirichlet character to the Phase 2 star inequality. -/
theorem grh_of_star_bound (star : ∀ P : Parameters, StarBound P) : DirichletLZerosOnLine :=
  zeros_on_line (grh_halfPlane_of_star_bound star)

/-- The same star inequality implies RH by specializing GRH to the Riemann zeta function. -/
theorem rh_of_star_bound (star : ∀ P : Parameters, StarBound P) : RiemannZetaZerosOnLine :=
  zeta_zeros_on_line_of_grh (grh_of_star_bound star)

end RH.GRH

#print axioms RH.GRH.grh_halfPlane_of_star_bound
#print axioms RH.GRH.grh_of_star_bound
#print axioms RH.GRH.rh_of_star_bound
