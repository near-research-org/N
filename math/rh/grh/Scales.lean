import Kernel

set_option autoImplicit false

namespace RH.GRH

open Lean.Grind Std
universe u

/-- Scalar arithmetic is polymorphic so that the analytic interpretation can use real logarithms. -/
class Scalar (F : Type u) extends Field F, LE F, LT F, IsLinearOrder F, LawfulOrderLT F,
    OrderedRing F, IsCharP F 0 where
  [decideLE : DecidableLE F]

instance : Scalar Rat where
  toField := inferInstance
  toLE := inferInstance
  toLT := inferInstance
  toIsLinearOrder := inferInstance
  toLawfulOrderLT := inferInstance
  toOrderedRing := inferInstance
  toIsCharP := inferInstance

instance {F : Type u} [s : Scalar F] (a b : F) : Decidable (a ≤ b) := s.decideLE a b

attribute [local instance] Semiring.natCast Ring.intCast

def NatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ k, k ∣ p → k = 1 ∨ k = p

/-- New/Data/Different.lean, Parameters. The congruence is written using natural remainders. -/
structure Parameters where
  (N₀ d : Nat)
  dvd_N₀ : 18480 ∣ N₀
  d_prime : NatPrime d
  N₀_pos : 0 < N₀
  d_congr : d % N₀ = (N₀ / 2 - 1) % N₀

/-- Equivalence with the divisibility fields of New/Data/Different.lean, Parameters.d_congr. -/
theorem Parameters.d_congr_iff {N₀ d : Nat} (positive : 0 < N₀) (divisible : 18480 ∣ N₀) :
    (d % N₀ = (N₀/2-1) % N₀) ↔ (N₀ ∣ 2*(d+1) ∧ ¬ N₀ ∣ d+1) := by
  obtain ⟨q, multiple⟩ := divisible
  have even : N₀ = 2*(N₀/2) := by omega
  have half : 0 < N₀/2 := by omega
  have small := Nat.mod_lt d positive
  have reduce (k : Nat) : N₀ ∣ k*(d+1) ↔ N₀ ∣ k*(d%N₀+1) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, ← Nat.mul_mod_mod k (d+1),
      ← Nat.mod_add_mod d N₀ 1, Nat.mul_mod_mod]
  have one : N₀ ∣ d+1 ↔ N₀ ∣ d%N₀+1 := by simpa using reduce 1
  rw [Nat.mod_eq_of_lt (show N₀/2-1 < N₀ by omega), reduce 2, one]
  constructor
  · intro e
    rw [show d%N₀+1 = N₀/2 by omega, ← even]
    exact ⟨Nat.dvd_refl N₀, fun h => by have := Nat.le_of_dvd half h; omega⟩
  · rintro ⟨h, hn⟩
    have hd : N₀/2 ∣ d%N₀+1 := (Nat.mul_dvd_mul_iff_left (show 0 < 2 by decide)).mp (even ▸ h)
    have ne : d%N₀+1 ≠ N₀ := fun eq => hn (by simpa only [eq] using Nat.dvd_refl N₀)
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
    omega

namespace Scales

law unit_factorization (z : Int) : (2*z-1)^2 = 1 + 4*z*(z-1)

/-- New/Main.lean, New.grh. The square differs from 1 by (18480q)(4620q−1). -/
theorem unit_class_sq_mod (q : Nat) (hq : 1 ≤ q) :
    (9240*q-1)^2 % (18480*q) = 1 % (18480*q) := by
  have hm : 1 ≤ 9240*q := by omega
  have hn : 1 ≤ 4620*q := by omega
  have eq : (9240*q-1)^2 = 1 + (18480*q)*(4620*q-1) := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_pow, Int.natCast_sub hm, Int.natCast_sub hn, Int.natCast_add, Int.natCast_mul]
    have fact := unit_factorization (4620 * (q : Int))
    grind only
  rw [eq, Nat.add_mul_mod_self_left]

end Scales

/-- New/Data/Different.lean, Parameters.instHeegD and Parameters.coprime_N₁_d
    (restricted to N₀). The odd prime d is coprime to both 2 and d+1. -/
theorem Parameters.seven_coprime (P : Parameters) : P.d % 8 = 7 ∧ P.N₀.Coprime P.d := by
  obtain ⟨q, multiple⟩ := P.dvd_N₀
  have positive := P.N₀_pos
  have h8 : 8 ∣ P.N₀ := Nat.dvd_trans (by decide : 8 ∣ 18480) P.dvd_N₀
  have residue := congrArg (· % 8) P.d_congr
  simp only [Nat.mod_mod_of_dvd _ h8] at residue
  have seven : P.d % 8 = 7 := by omega
  have div := (Parameters.d_congr_iff P.N₀_pos P.dvd_N₀).mp P.d_congr
  refine ⟨seven, Nat.Coprime.coprime_dvd_left div.1 (Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩)⟩
  · rw [Nat.Coprime, Nat.gcd_rec, show P.d % 2 = 1 by omega, Nat.gcd_one_left]
  · simp [Nat.Coprime, Nat.add_comm P.d 1]

/-- Operations supplied by the interpretation of real scalars. -/
structure ScaleFunctions (F : Type u) where
  (exp log sqrt : F → F)
  ceilNat : F → Nat

def floorLog3 (s : Nat) : Nat :=
  if h : s < 3 then 0 else floorLog3 (s/3) + 1
termination_by s
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def towerDeg (s : Nat) : Nat := 3^(floorLog3 s + 5) * 2^s

def totient (n : Nat) : Nat := ((List.range n).filter (fun i => decide (i.Coprime n))).length

def factorial (j : Nat) : Nat := ((List.range j).map (· + 1)).prod

/-- Coordinates A+B c₀ in the full ring of integers of ℚ(√−d). The relations
    star c₀=1−c₀ and c₀(1−c₀)=(d+1)/4 are Lib/General/NumberTheory/QuadField.lean,
    star_c₀, c₀_mul_one_sub and different_eq_span_and_adjoin_c₀. -/
def quadraticNorm (d : Nat) (z : Int × Int) : Int :=
  z.1^2 + z.1*z.2 + (((d+1)/4 : Nat) : Int)*z.2^2

/-- Numerical projection of New/Data/AdmissibleData.lean, Data, and the selected prime of
    New/Seesaw/IndexTypes.lean, Data.N. Places are enumerated by Fin f. shift ν σ
    represents placeOfInt(−ν)·σ. lambdaOne is PrimeError.lean's lambdaClass d 1. -/
structure ScaleData (F : Type u) (P : Parameters) where
  ops : ScaleFunctions F
  (logX logX₁ logB c : F)
  (s m r f g₀ g₁ N rowDim : Nat)
  (isThick isTop : Fin f → Bool)
  classOf : Fin f → Nat
  placeDiv : Fin f → Fin f → Fin f
  shift : Nat → Fin f → Fin f
  piG : Int × Int
  lambdaOne : Nat → F
  (chowlaSelbergConst rootDisc pi : F)

variable {F : Type u} [Scalar F] {P : Parameters}

namespace ScaleData
variable (D : ScaleData F P)

abbrev x := D.ops.exp D.logX
abbrev x₁ := D.ops.exp D.logX₁
abbrev b := D.ops.exp D.logB
def k := D.r + 1 - D.m
def t := 5 * D.r
def n (j : Nat) := D.k + j*(D.t+1)
def h₂ := D.r^8
def h := 2*D.h₂
def N₁ := P.N₀ * towerDeg D.s
def Mω := (P.N₀ * P.d)^(D.s + 6)
def roundUp (y : F) := D.N₁ * D.ops.ceilNat (y/D.N₁)
def a := D.roundUp (D.x * D.b)
def b₁ := D.roundUp ((D.a : F) / D.x)
def b₂ := D.roundUp ((D.a : F) / D.x₁)
def thick := (List.ofFn D.isThick).count true
def tops := (List.ofFn D.isTop).count true
def g := D.g₀*D.g₁
def w (j : Nat) (σ : Fin D.f) := (if D.isThick σ then D.b₁ else D.b₂) + j*D.h + D.h₂
def nominalWeight (σ : Fin D.f) : F := D.a / (if D.isThick σ then D.x else D.x₁)
def wBar : F := (List.ofFn (fun σ => D.ops.log (D.nominalWeight σ))).sum / D.f
def bigOmega := D.ops.exp D.chowlaSelbergConst * (2*D.pi / D.rootDisc)
def G := D.ops.log ((D.g : F)*D.rootDisc / (2*D.pi))
def jetSize (j : Nat) : F := D.ops.log (factorial j) - (j : F)*D.ops.log (D.bigOmega/D.g)
def primeSum (y : F) (σ : Fin D.f) : F := ((List.range D.a).map fun i =>
  let ν := i+1
  let gain := y/ν - D.nominalWeight (D.shift ν σ)
  D.lambdaOne ν * (if gain ≤ 0 then 0 else gain)).sum
def dirCost : F := (List.ofFn fun σ => D.jetSize (D.w 0 σ) -
  D.primeSum (D.nominalWeight σ) σ).sum
def askSum : F := (List.ofFn fun σ => if D.isTop σ then D.primeSum D.a σ else 0).sum

/-- New/Endgame/ShortAndEnough.lean, Data.mainHeight, Data.mainAsk and Data.remainder.
    Sum of Ask−mainAsk over the tops is stored in distributed form. -/
@[ton_unfold] def mainHeight : F := (D.m : F)*(D.k : F)*D.dirCost
@[ton_unfold] def mainAsk : F := D.a*(D.ops.log D.a - 1 - D.chowlaSelbergConst - D.wBar)
@[ton_unfold] def remainder : F := D.askSum - (D.tops : F)*D.mainAsk
@[ton_unfold] def budget : F := (D.f : F)*(D.a : F)*D.logB^3
@[ton_unfold] def unitErrL : F := D.logB*D.budget
def log1pb2 : F := D.ops.log (1 + D.b^2)
def logLevelTarget : F := D.m*(D.wBar+D.G) - (D.G+15/2*D.logB)
/-- New/Columns/SizeEstimates.lean, Data.heightPerRow. -/
@[ton_unfold] def heightPerRow : F :=
  D.m*((D.tops : F)*D.jetSize D.a - D.askSum + (D.k : F)*D.dirCost) -
  (D.tops : F)*(D.a : F)*D.ops.log D.N

/-- Scalar conditions in New/Data/AdmissibleData.lean and New/Data/Magnitudes.lean.
    The additional thick-place density bound belongs to exists_data, not to every Data. -/
structure Admissible : Prop where
  scale : 10^12*D.c ≤ D.ops.log D.logB ∧ 100*D.ops.log D.logB ≤ D.logX ∧
    10^6*D.logX ≤ D.logX₁ ∧ 10^6*D.logX₁ ≤ D.logB ∧ 6*D.ops.log D.logX₁ ≤ D.ops.log D.logB
  s_le : (D.s : F) ≤ 32*D.logX
  m_mem : D.ops.exp (D.logX/2) ≤ D.m ∧ (D.m : F) ≤ 2*D.ops.exp (D.logX/2)
  r_mem : D.ops.exp (5*D.logX) ≤ D.r ∧ (D.r : F) ≤ 3*D.ops.exp (5*D.logX)
  m_pow : ∃ e, D.m = 2^(e+1) ∧ D.s = (e+1)*22
  r_pow : ∃ e, D.r = 3^(e+1)
  f_eq : D.f = D.tops * totient P.N₀
  tops_eq : D.tops = towerDeg D.s
  /-- New/Data/Different.lean, placeMulEquiv, placeClass, placeOfInt.
      Each unit residue has exactly one enumerated place. -/
  unitClass : ∀ σ, D.classOf σ < D.N₁ ∧ (D.classOf σ).Coprime D.N₁
  injectiveClass : ∀ σ τ, D.classOf σ = D.classOf τ → σ = τ
  surjectiveClass : ∀ n, n < D.N₁ → n.Coprime D.N₁ → ∃ σ, D.classOf σ = n
  quotientClass : ∀ τ σ, (D.classOf (D.placeDiv τ σ)*D.classOf σ) % D.N₁ = D.classOf τ
  shiftClass : ∀ ν σ, D.classOf (D.shift ν σ) =
    ((if ν.Coprime D.N₁ then D.N₁ - ν % D.N₁ else 1) * D.classOf σ) % D.N₁
  isTop_iff : ∀ σ, D.isTop σ = true ↔ D.classOf σ % P.N₀ = 1 % P.N₀
  thick_eq_neg_one_mod : ∀ M, M ∣ D.N₁ → M ∣ P.N₀*3^(floorLog3 D.s + 5) →
    ∀ σ, D.isThick σ = true → M ∣ D.classOf σ + 1
  /-- New/Data/AdmissibleData.lean, Data.three_term, uses two_pow_dvd_N₁ at 2^(s+1). -/
  three_term : ∀ i j, 0 < i → i < j → j ≤ 324*D.s → ∀ σ τ ρ,
    D.isThick σ = true → D.isThick τ = true → D.isThick ρ = true →
    let M := 2^(D.s+1)
    let ratio := fun y => D.classOf (D.placeDiv y σ) % M
    (ratio τ)^j % M = (ratio ρ)^i % M → ratio τ = 1 % M
  norm_piG : quadraticNorm P.d D.piG = (D.g : Int)
  exists_prime_window : ∀ U : F, 100*D.logB ≤ U → U ≤ (2:F)^D.s → ∃ p,
    NatPrime p ∧ p % (D.Mω^2) = 1 % (D.Mω^2) ∧ U ≤ D.ops.log p ∧ D.ops.log p ≤ U + D.ops.sqrt D.logB
  distinct_g : D.g₀ ≠ D.g₁
  primes_g : ∀ p, p = D.g₀ ∨ p = D.g₁ → NatPrime p ∧ p % (D.N₁*P.d) = 1 ∧
    D.Mω^2 ∣ p-1 ∧ D.b^10 ≤ p ∧ (p : F) ≤ D.b^11
  level : NatPrime D.N ∧ D.N % (D.Mω^2) = 1
  window : D.logLevelTarget ≤ D.ops.log D.N ∧
    D.ops.log D.N ≤ D.logLevelTarget + D.ops.sqrt D.logB

end ScaleData

namespace Scales

/-- The four input estimates in New/Endgame/ShortAndEnough.lean, Data.heightPerRow_le.
    omega_log is the expansion of bigOmega from New/Data/Different.lean. -/
structure LevelLedger (D : ScaleData F P) : Prop where
  stirling : D.ops.log (factorial D.a) ≤ D.a*D.ops.log D.a - D.a + (1 + D.ops.log D.a/2)
  omega_log : D.ops.log (D.bigOmega/D.g) = D.chowlaSelbergConst - D.G
  level : D.logLevelTarget ≤ D.ops.log D.N
  error : (D.tops : F)*(D.m*(1+D.ops.log D.a/2) + D.a*(D.G + 15/2*D.logB)) ≤ D.budget

theorem heightPerRow_cancel (D : ScaleData F P) (h : LevelLedger D) :
    D.heightPerRow ≤ D.mainHeight - (D.m : F)*D.remainder + D.budget := by
  have excess : D.jetSize D.a - D.mainAsk ≤ D.a*(D.wBar + D.G) + (1 + D.ops.log D.a/2) := by
    unfold ScaleData.jetSize ScaleData.mainAsk
    rw [h.omega_log]
    have := h.stirling
    grind only
  have hm := OrderedRing.mul_le_mul_of_nonneg_left excess (OrderedRing.natCast_nonneg (a := D.m))
  have level := OrderedRing.mul_le_mul_of_nonneg_left h.level (OrderedRing.natCast_nonneg (a := D.a))
  unfold ScaleData.logLevelTarget at level
  have cancel : D.m*(D.jetSize D.a-D.mainAsk) - D.a*D.ops.log D.N ≤
      D.m*(1+D.ops.log D.a/2) + D.a*(D.G+15/2*D.logB) := by grind only
  have ledger := OrderedRing.mul_le_mul_of_nonneg_left cancel (OrderedRing.natCast_nonneg (a := D.tops))
  have err := h.error
  unfold ScaleData.heightPerRow ScaleData.remainder ScaleData.mainHeight
  grind only

/-- Shared main terms in the local identities asks and main of
    New/Endgame/ShortAndEnough.lean, Data.remainder_eq. -/
def primeMainTerms (D : ScaleData F P) : F :=
  D.thick*((D.logX-D.logX₁)/(totient P.N₀ : F)) + D.tops*(D.logX₁-1-D.chowlaSelbergConst)

structure PrimeSumLedger (D : ScaleData F P) (R R₀ R₁ : F) : Prop where
  asks : D.askSum = D.a*(D.thick*(R-R₀)+D.tops*R₁+primeMainTerms D)
  main : (D.tops : F)*D.mainAsk = D.a*primeMainTerms D

theorem remainder_eq (D : ScaleData F P) {R R₀ R₁ : F} (h : PrimeSumLedger D R R₀ R₁) :
    D.remainder = D.a*(D.thick*(R-R₀)+D.tops*R₁) := by
  unfold ScaleData.remainder
  rw [h.asks, h.main]
  grind only

/-- Product-formula step of New/Endgame/LongForms.lean, Data.integral_forms_long. -/
theorem product_formula_lower_bound {d V δ b L h_main : F} (_hd : 0 < d)
    (pf : 0 ≤ 2*(V + 2*δ + d*b) + 2*d*(2*L - h_main)) (hb : d*b ≤ d*L) :
    d*(h_main - 3*L) ≤ V + 2*δ := by grind only

/-- New/Main.lean, star_inequality. The missing dimensions multiply a bound on −h only. -/
theorem star_inequality_algebra {d n m rem h_main L b x99 δ log1pb2 budget : F}
    (hd : 0 < d) (hb : 0 < b) (hx : 0 ≤ x99) (n_le : n ≤ d)
    (big : (1-4/b^2)*d ≤ n) (crude : -(h_main-m*rem+L) ≤ b^2*x99)
    (index : δ ≤ 5*d*log1pb2*budget)
    (long : d*(h_main-3*L) ≤ n*(h_main-m*rem+L)+2*δ) :
    m*rem ≤ 4*L + 4*x99 + 10*log1pb2*budget := by
  have bpos : 0 < b^2 := by have := OrderedRing.mul_pos hb hb; grind only
  have bz : b^2 ≠ 0 := by grind only
  have inverse := Field.mul_inv_cancel bz
  have gap : (d-n)*b^2 ≤ 4*d := by
    have := OrderedRing.mul_le_mul_of_nonneg_right big (le_of_lt bpos)
    have clean : (1-4/b^2)*d*b^2 = d*b^2 - 4*d := by grind only [Field.div_eq_mul_inv]
    rw [clean] at this
    grind only
  have missing := OrderedRing.mul_le_mul_of_nonneg_left crude (show 0 ≤ d-n by grind only)
  have loss := OrderedRing.mul_le_mul_of_nonneg_right gap hx
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hd).mp
  grind only

/-- New/Main.lean, eventually_primeError_le_rpow. Divide the signed remainder by three
    strictly positive factors before adding back the selected window. -/
theorem window_shift_division {m a thick tops rem R R₀ R₁ W expNeg : F}
    (hm : 0 < m) (ha : 0 < a) (ht : 0 < thick)
    (eq : rem = a*(thick*(R-R₀)+tops*R₁)) (star : m*rem ≤ W)
    (window : R₀-(tops/thick)*R₁ ≤ expNeg) : R ≤ W/(m*a*thick) + expNeg := by
  have den := OrderedRing.mul_pos (OrderedRing.mul_pos hm ha) ht
  have inv := Field.mul_inv_cancel (show thick ≠ 0 by grind only)
  have bound : R - (R₀-(tops/thick)*R₁) ≤ W/(m*a*thick) := by
    rw [Field.div_eq_mul_inv W]
    apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ den).mpr
    rw [eq] at star
    have clean : (R - (R₀-(tops/thick)*R₁))*(m*a*thick) = m*(a*(thick*(R-R₀)+tops*R₁)) := by
      grind only [Field.div_eq_mul_inv]
    rwa [clean]
  grind only

/-- New/Main.lean, New.grh. Choose ε = (min(Re ρ,1) − 1/2)/51. -/
def epsilon (re : F) : F := ((if re ≤ 1 then re else 1) - 1/2)/51

theorem grh_epsilon_choice {re : F} (h : 1/2 < re) :
    0 < epsilon re/6 ∧ epsilon re < 1/100 ∧ 1/2 < 8*epsilon re+1/2 ∧ 8*epsilon re+1/2 < re := by
  unfold epsilon
  split <;> grind only

#print axioms unit_factorization
#print axioms unit_class_sq_mod
#print axioms Parameters.d_congr_iff
#print axioms Parameters.seven_coprime
#print axioms heightPerRow_cancel
#print axioms remainder_eq
#print axioms product_formula_lower_bound
#print axioms star_inequality_algebra
#print axioms window_shift_division
#print axioms grh_epsilon_choice

end Scales
end RH.GRH
