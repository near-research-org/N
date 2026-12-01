import Kernel
import BSD.EllipticCurve
import BSD.QuaternionBrandt

set_option autoImplicit false

namespace BSD

open Kernel.Operators
open Lean.Grind
open scoped Lean.Grind

/-- Divisibility by square integers greater than one characterizes squarefreeness. -/
def SquarefreeInteger (n : Int) : Prop :=
  ∀ q : Nat, 2 ≤ q → ¬ (((q : Int) * (q : Int)) ∣ n)

def IsFundamentalDiscriminant (d : Int) : Prop :=
  (d % 4 = 1 ∧ SquarefreeInteger d) ∨
  ∃ m : Int, d = 4*m ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ SquarefreeInteger m

structure NegativeFundamentalDiscriminant where
  value : Int
  negative : value < 0
  fundamental : IsFundamentalDiscriminant value

/-- Analytic quantities are supplied in a characteristic-zero field, including a
    faithful embedding of exact quaternionic coefficients. The two order conditions
    say precisely that rank is the order of vanishing at s = 1. -/
structure AnalyticData (E : Weierstrass) (F : Type) [Field F] where
  nonsingular : disc E ≠ 0
  rank : Nat
  derivative : Nat → F
  vanishesBelow : ∀ n, n < rank → derivative n = 0
  firstNonzero : derivative rank ≠ 0
  conductor : Nat
  rootNumber : Rat
  eulerTrace : Nat → Rat
  twistCentral : NegativeFundamentalDiscriminant → F
  baseChangeDerivative : NegativeFundamentalDiscriminant → F
  period : F
  embedRat : Rat → F
  embedZero : embedRat 0 = 0
  embedOne : embedRat 1 = 1
  embedAdd : ∀ x y, embedRat (x+y) = embedRat x + embedRat y
  embedMul : ∀ x y, embedRat (x*y) = embedRat x * embedRat y
  embedInjective : ∀ {x y}, embedRat x = embedRat y → x = y

def RationalPoint (E : Weierstrass) : ECPoint → Prop
  | .infinity => True
  | .affine x y => OnCurve E x y

/-- A bijective enumeration witnesses the actual cardinality of the supplied type. -/
def HasCardinality (X : Type) (n : Nat) : Prop :=
  ∃ enumerate : Fin n → X, (∀ i j, enumerate i = enumerate j → i = j) ∧
    (∀ x, ∃ i, enumerate i = x)

def IsTorsionPoint (E : Weierstrass) (P : ECPoint) : Prop :=
  RationalPoint E P ∧ ∃ n, 0 < n ∧ multiple E P n = .infinity

/-- Laplace expansion along the first row, with empty determinant one. -/
def gramDeterminant {F : Type} [Field F] : {n : Nat} → (Fin n → Fin n → F) → F
  | 0, _ => 1
  | n+1, matrix =>
    let cofactor (i : Fin (n+1)) :=
      let minor (r c : Fin n) := matrix r.succ (if c.val < i.val then c.castSucc else c.succ)
      let value := matrix 0 i * gramDeterminant minor
      if i.val % 2 = 0 then value else -value
    (List.ofFn cofactor).foldl (· + ·) 0

structure AlgebraicData (E : Weierstrass) (F : Type) [Field F] where
  rank : Nat
  coordinates : ECPoint → Vec rank
  coordinatesInfinity : coordinates .infinity = vecZero
  coordinatesAdd : ∀ P Q, RationalPoint E P → RationalPoint E Q →
    coordinates (pointAdd E P Q) = vecAdd (coordinates P) (coordinates Q)
  integralCoordinates : ∀ P, RationalPoint E P → ∀ i, ∃ z : Int, coordinates P i = (z : Rat)
  torsionKernel : ∀ P, RationalPoint E P → (coordinates P = vecZero ↔ IsTorsionPoint E P)
  basis : Fin rank → ECPoint
  basisOnCurve : ∀ i, RationalPoint E (basis i)
  basisCoordinates : ∀ i j, coordinates (basis i) j = if i = j then 1 else 0
  ntPair : ECPoint → ECPoint → F
  ntSymm : ∀ P Q, ntPair P Q = ntPair Q P
  ntAdd : ∀ P Q R, RationalPoint E P → RationalPoint E Q → RationalPoint E R →
    ntPair (pointAdd E P Q) R = ntPair P R + ntPair Q R
  Sha : Type
  shaZero : Sha
  torsionOrder : Nat
  torsionCardinality : HasCardinality {P : ECPoint // IsTorsionPoint E P} torsionOrder
  tamagawa : List Nat
  tamagawaPositive : ∀ c, c ∈ tamagawa → 0 < c

variable {E : Weierstrass} {F : Type} [Field F] {p h : Nat}

def WeakBSD (A : AnalyticData E F) (G : AlgebraicData E F) : Prop := A.rank = G.rank

def FiniteSha (G : AlgebraicData E F) : Prop := ∃ n, HasCardinality G.Sha n

def AlgebraicData.regulator (G : AlgebraicData E F) : F :=
  gramDeterminant fun i j => G.ntPair (G.basis i) (G.basis j)

/-- Cleared leading-term formula, with the derivative (not divided by r!), the
    real period including components, and the product over the finite bad places. -/
def StrongBSD (A : AnalyticData E F) (G : AlgebraicData E F) : Prop :=
  WeakBSD A G ∧ ∃ s, HasCardinality G.Sha s ∧
    A.derivative A.rank * A.embedRat (G.torsionOrder : Rat)^2 =
      A.embedRat (Kernel.Analysis.fact A.rank : Rat) * A.period * A.embedRat (s : Rat) * G.regulator *
        A.embedRat ((G.tamagawa.foldl (· * ·) 1 : Nat) : Rat)

/-- Algebraic rank parity predicts the root sign. For a completed L-function
    the functional equation identifies this parity with that of the analytic order. -/
structure ParityConjecture (A : AnalyticData E F) (G : AlgebraicData E F) : Prop where
  rankParity : A.rank % 2 = G.rank % 2
  rootSign : A.rootNumber = if G.rank % 2 = 0 then 1 else -1

/-- Wiles–BCDT modularity and Eichler–Shimizu–Gross/Jacquet–Langlands transfer,
    expressed at prime conductor in the quaternionic normalization of the bad
    involution (eigenvalue the global sign). The classical weight-two Fricke
    eigenvalue uses the opposite sign. -/
structure ModularityJL (A : AnalyticData E F) (M : BrandtModule p h) (u : Vec h) : Prop where
  primeConductor : HeckePrime p
  level : A.conductor = p
  nonzero : u ≠ vecZero
  heckeEigen : ∀ ℓ, HeckePrime ℓ → ℓ ≠ p → IsEigenvec (M.brandt ℓ) (A.eulerTrace ℓ) u
  atkinEigen : IsEigenvec M.atkinLehner A.rootNumber u

/-- Waldspurger (1981), Gross (1987). Local test-vector factors and all
    normalizations are included in factor D; an obstructed local period can
    have zero factor. Both L-values are in the same analytic coefficient field. -/
structure WaldspurgerGrossLaw (A : AnalyticData E F) (M : BrandtModule p h) (u : Vec h)
    (N : NegativeFundamentalDiscriminant → Vec h) where
  factor : NegativeFundamentalDiscriminant → F
  formula : ∀ D, A.embedRat (genus1Period M u (N D) * genus1Period M u (N D)) =
    factor D * A.derivative 0 * A.twistCentral D

/-- The Gross–Zagier/Zhang formula concerns a point on the quadratic base change.
    Its point type, the selected Heegner point, its height and the nonzero
    normalizing constant are part of this hypothesis. -/
structure GrossZagierLaw (A : AnalyticData E F) where
  discriminant : NegativeFundamentalDiscriminant
  QuadraticPoint : Type
  onBaseChange : QuadraticPoint → Prop
  heegner : QuadraticPoint
  heegnerOnCurve : onBaseChange heegner
  height : QuadraticPoint → F
  constant : F
  constantNe : constant ≠ 0
  formula : height heegner = constant * A.baseChangeDerivative discriminant

/-- Conditional low-rank Euler-system input. In rank zero the auxiliary
    nonvanishing twist is an additional analytic input; the toric-period
    criterion packages the rank-zero Kolyvagin consequence in that channel.
    In rank one the Heegner non-torsion criterion is supplied in height form. -/
structure KolyvaginEulerSystem (A : AnalyticData E F) (G : AlgebraicData E F)
    (toricPeriod : NegativeFundamentalDiscriminant → Rat)
    (localFactor : NegativeFundamentalDiscriminant → F) : Prop where
  auxiliaryTwist : A.derivative 0 ≠ 0 →
    ∃ D, localFactor D ≠ 0 ∧ A.twistCentral D ≠ 0
  rankZero : (∃ D, toricPeriod D ≠ 0) → G.rank = 0 ∧ FiniteSha G
  rankOne : ∀ Z : GrossZagierLaw A, A.rank = 1 → Z.height Z.heegner ≠ 0 →
    G.rank = 1 ∧ FiniteSha G

/-- Matrices of the residual action on E[p] in a chosen basis. Inertia images
    use the same basis as the global image. -/
abbrev ResidualMatrix (p : Nat) := Fin 2 → Fin 2 → Fin p

def ResidualInvertible {p : Nat} (m : ResidualMatrix p) : Prop :=
  (m 0 0).val * (m 1 1).val % p ≠ (m 0 1).val * (m 1 0).val % p

structure ResidualImage (E : Weierstrass) (p : Nat) where
  image : ResidualMatrix p → Prop
  inertia : Nat → ResidualMatrix p → Prop
  invertible : ∀ m, image m → ResidualInvertible m
  inertiaInImage : ∀ q m, inertia q m → image m

private def residualAction {p : Nat} (m : ResidualMatrix p) (v : Fin 2 → Fin p) (i : Fin 2) : Nat :=
  ((m i 0).val * (v 0).val + (m i 1).val * (v 1).val) % p

/-- Each nonzero vector has a Galois conjugate outside the line it spans. -/
def ResidualImage.irreducible {q : Nat} (R : ResidualImage E q) : Prop :=
  ∀ v : Fin 2 → Fin q, ((v 0).val ≠ 0 ∨ (v 1).val ≠ 0) →
    ∃ m, R.image m ∧ (v 0).val * residualAction m v 1 % q ≠ (v 1).val * residualAction m v 0 % q

def ResidualImage.ramified {q : Nat} (R : ResidualImage E q) (ℓ : Nat) : Prop :=
  ∃ m, R.inertia ℓ m ∧ ∃ v i, residualAction m v i ≠ (v i).val

def GoodOrdinary (A : AnalyticData E F) (q : Nat) : Prop :=
  ¬ q ∣ A.conductor ∧ ∃ t : Int, A.eulerTrace q = (t : Rat) ∧ ¬ (q : Int) ∣ t

/-- Skinner–Urban, Theorem 2(b). The ramified prime divides the conductor
    exactly once and has nontrivial residual inertia. -/
def SkinnerUrbanEligible (A : AnalyticData E F) {q : Nat} (R : ResidualImage E q) : Prop :=
  HeckePrime q ∧ 2 < q ∧ GoodOrdinary A q ∧ R.irreducible ∧
    ∃ ℓ, HeckePrime ℓ ∧ ℓ ≠ q ∧ ℓ ∣ A.conductor ∧ ¬ ℓ*ℓ ∣ A.conductor ∧ R.ramified ℓ

/-- The squarefree-conductor case of Wei Zhang, Theorem 1.4. -/
def ZhangOrdinaryEligible (A : AnalyticData E F) {q : Nat} (R : ResidualImage E q) : Prop :=
  HeckePrime q ∧ 5 ≤ q ∧ SquarefreeInteger (A.conductor : Int) ∧ GoodOrdinary A q ∧
    (∀ m : ResidualMatrix q, ResidualInvertible m → R.image m) ∧
    ∀ ℓ, HeckePrime ℓ → ℓ ∣ A.conductor → (ℓ % q = 1 ∨ (ℓ+1) % q = 0) → R.ramified ℓ

/-- Castella–Wan, Theorem A. At a good prime q > 3 supersingularity is
    equivalent to zero Frobenius trace. Semistability means squarefree conductor. -/
def CastellaWanEligible (A : AnalyticData E F) (q : Nat) : Prop :=
  HeckePrime q ∧ 3 < q ∧ SquarefreeInteger (A.conductor : Int) ∧
    ¬ q ∣ A.conductor ∧ A.eulerTrace q = 0

/-- Jetchev–Skinner–Wan, Theorem 1.2.1 for p ≥ 5. The p-part of the
    rank-one leading-term formula is an equality up to a rational p-adic unit.
    A.period incorporates the real component factor. -/
def JetchevSkinnerWanPPart (A : AnalyticData E F) (G : AlgebraicData E F)
    {q : Nat} (R : ResidualImage E q) : Prop :=
  HeckePrime q → 5 ≤ q → SquarefreeInteger (A.conductor : Int) → (¬ q ∣ A.conductor) →
    R.irreducible → A.rank = 1 → ∃ (s d : Nat) (n : Int), HasCardinality G.Sha s ∧
      (¬ (q : Int) ∣ n) ∧ (¬ q ∣ d) ∧
      A.embedRat (d : Rat) * A.derivative 1 * A.embedRat (G.torsionOrder : Rat)^2 =
        A.embedRat (n : Rat) * A.period * A.embedRat (s : Rat) * G.regulator *
          A.embedRat ((G.tamagawa.foldl (· * ·) 1 : Nat) : Rat)

/-- The eligible low-corank channel supplies its published analytic converse.
    Kummer's lower bound and the rank-one Gross–Zagier–Kolyvagin implication
    connect the Selmer and analytic statements back to Mordell–Weil rank. -/
structure PConverseIwasawa (A : AnalyticData E F) (G : AlgebraicData E F) where
  prime : Nat
  residual : ResidualImage E prime
  selCorank : Nat
  zeroEligible : selCorank = 0 → SkinnerUrbanEligible A residual
  oneEligible : selCorank = 1 → ZhangOrdinaryEligible A residual ∨ CastellaWanEligible A prime
  rankZeroConverse : SkinnerUrbanEligible A residual → A.derivative 0 = 0 → 1 ≤ selCorank
  rankOneConverse : (ZhangOrdinaryEligible A residual ∨ CastellaWanEligible A prime) →
    selCorank = 1 → A.rank = 1
  kummerBound : G.rank ≤ selCorank
  rankOneControl : A.rank = 1 → G.rank = 1

variable {A : AnalyticData E F} {G : AlgebraicData E F} {M : BrandtModule p h}
  {u : Vec h} {N : NegativeFundamentalDiscriminant → Vec h}

theorem sota_closes_rank0 (W : WaldspurgerGrossLaw A M u N)
    (K : KolyvaginEulerSystem A G (fun D => genus1Period M u (N D)) W.factor)
    (central : A.derivative 0 ≠ 0) :
    A.rank = 0 ∧ WeakBSD A G ∧ FiniteSha G := by
  have rank : A.rank = 0 := by
    by_cases h0 : A.rank = 0
    · exact h0
    · exact False.elim (central (A.vanishesBelow 0 (by omega)))
  obtain ⟨D, loc, twist⟩ := K.auxiliaryTwist central
  have hPeriod : genus1Period M u (N D) ≠ 0 := by
    intro hz
    have eqn := W.formula D
    rw [hz, Rat.mul_zero, A.embedZero] at eqn
    grind only
  have ⟨alg, sha⟩ := K.rankZero ⟨D, hPeriod⟩
  exact ⟨rank, rank.trans alg.symm, sha⟩

theorem sota_closes_rank1 {P : NegativeFundamentalDiscriminant → Rat}
    {C : NegativeFundamentalDiscriminant → F} (Z : GrossZagierLaw A)
    (K : KolyvaginEulerSystem A G P C) (rank : A.rank = 1)
    (deriv : A.baseChangeDerivative Z.discriminant ≠ 0) : WeakBSD A G ∧ FiniteSha G := by
  have heightNe : Z.height Z.heegner ≠ 0 := by
    rw [Z.formula]
    have hc := Z.constantNe
    grind only
  have ⟨alg, sha⟩ := K.rankOne Z rank heightNe
  exact ⟨rank.trans alg.symm, sha⟩

theorem sota_pconverse_rank_le1 (C : PConverseIwasawa A G) (hs : C.selCorank ≤ 1) :
    WeakBSD A G := by
  by_cases hz : C.selCorank = 0
  · have alg := C.kummerBound
    have ha : A.rank = 0 := by
      by_cases ha : A.rank = 0
      · exact ha
      · have positive := C.rankZeroConverse (C.zeroEligible hz) (A.vanishesBelow 0 (by omega))
        omega
    exact ha.trans (by omega)
  · have ho : C.selCorank = 1 := by omega
    have ha := C.rankOneConverse (C.oneEligible ho) ho
    exact ha.trans (C.rankOneControl ha).symm

theorem genus1Period_vanishes (W : WaldspurgerGrossLaw A M u N) (hr : 2 ≤ A.rank)
    (D : NegativeFundamentalDiscriminant) : genus1Period M u (N D) = 0 := by
  have eqn := W.formula D
  rw [A.vanishesBelow 0 (by omega), Semiring.mul_zero, Semiring.zero_mul, ← A.embedZero] at eqn
  have hz := A.embedInjective eqn
  exact (Rat.mul_eq_zero.mp hz).elim id id

theorem rank2_forces_even_atkinLehner (jl : ModularityJL A M u) (parity : ParityConjecture A G)
    (hr : A.rank = 2) : A.rootNumber = 1 ∧ opMulVec M.atkinLehner u = u := by
  have heven : G.rank % 2 = 0 := by rw [← parity.rankParity, hr]
  have sign : A.rootNumber = 1 := by simp [parity.rootSign, heven]
  have eigen := jl.atkinEigen
  rw [IsEigenvec, sign] at eigen
  refine ⟨sign, eigen.trans ?_⟩
  funext i
  exact Rat.one_mul _

#print axioms sota_closes_rank0
#print axioms sota_closes_rank1
#print axioms sota_pconverse_rank_le1
#print axioms genus1Period_vanishes
#print axioms rank2_forces_even_atkinLehner


/-! Rational span consists of finite combinations, including the empty sum. -/

inductive Genus1Span {h : Nat} (N : NegativeFundamentalDiscriminant → Vec h) : Vec h → Prop where
  | zero : Genus1Span N vecZero
  | generator (D : NegativeFundamentalDiscriminant) : Genus1Span N (N D)
  | add {v z : Vec h} : Genus1Span N v → Genus1Span N z → Genus1Span N (vecAdd v z)
  | scale (c : Rat) {v : Vec h} : Genus1Span N v → Genus1Span N (vecScale c v)

section Periods
variable {E : Weierstrass} {F : Type} [Lean.Grind.Field F]
variable {p h : Nat} {A : AnalyticData E F} {M : BrandtModule p h} {u : Vec h}
variable {N : NegativeFundamentalDiscriminant → Vec h}

theorem rank_ge2_genus1_blind_spot (W : WaldspurgerGrossLaw A M u N) (hr : 2 ≤ A.rank) :
    (∀ D, genus1Period M u (N D) = 0) ∧
    (∀ v, Genus1Span N v → wDot M.w u v = 0) := by
  refine ⟨genus1Period_vanishes W hr, ?_⟩
  intro v hv
  induction hv with
  | zero => exact wDot_zero_right M.w u
  | generator D => exact genus1Period_vanishes W hr D
  | add _ _ hv hz => rw [wDot_add_right, hv, hz, Rat.zero_add]
  | scale c _ hv => rw [wDot_scale_right, hv, Rat.mul_zero]

/-- Special Bessel periods of a normalized Yoshida lift. The published formula
in Furusawa–Morimoto (JEMS 2021, DOI 10.4171/JEMS/1034) concerns a Bessel
period, which can involve a class-group sum of Fourier coefficients. Applying
it to a chosen Brandt vector requires the separate identification below.
The normalization includes the measure, adjoint value and local factors. -/
structure BochererFurusawaMorimotoLaw (A : AnalyticData E F) (M : BrandtModule p h)
    (u : Vec h) (N2 : Gram2 → Vec h) where
  bessel : Gram2 → F
  central : F
  twistedCentral : Gram2 → F
  normalization : Gram2 → F
  periodIdentification : ∀ T, bessel T = A.embedRat (genus2Period M u N2 T)
  specialBesselFormula : ∀ T, bessel T * bessel T = normalization T * central * twistedCentral T

/-- Height/derivative comparison for a specified sign-minus triple product
and its projected Gross–Kudla–Schoen cycle. The choice of admissible classes
and normalization is part of an input to this interface. -/
structure DiagonalCycleLaw (E : Weierstrass) (F Cycle : Type) [Lean.Grind.Field F] where
  height : Cycle → F
  tripleProductDerivative : Cycle → F
  localFactor : Cycle → F
  heightFormula : ∀ z, height z = localFactor z * tripleProductDerivative z

/-- Stark–Heegner points over a real quadratic field. Bertolini–Darmon (2009)
give rationality for specified genus-character combinations. Darmon–Rotger
(arXiv:2207.01310, Theorems A and B) construct Selmer lifts in a different
eligible character family and give a criterion via the weight derivative.
Each input indexes its own family. -/
structure DarmonPointLaw (E : Weierstrass) (F Character GlobalPoint LocalPoint SelmerClass : Type)
    [Lean.Grind.Field F] where
  localPoint : Character → LocalPoint
  localZero : LocalPoint
  localize : GlobalPoint → LocalPoint
  genusCharacter : Character → Prop
  genusDescent : ∀ χ, genusCharacter χ → ∃ P, localize P = localPoint χ
  eligibleSelmerCharacter : Character → Prop
  selmerLocalization : SelmerClass → LocalPoint
  selmerLift : ∀ χ, eligibleSelmerCharacter χ → ∃ κ, selmerLocalization κ = localPoint χ
  weightDerivative : Character → F
  localNonvanishing : ∀ χ, eligibleSelmerCharacter χ → weightDerivative χ ≠ 0 →
    localPoint χ ≠ localZero

variable {N2 : Gram2 → Vec h}

theorem yoshida_twist_nonzero (B : BochererFurusawaMorimotoLaw A M u N2) (T : Gram2)
    (hn : genus2Period M u N2 T ≠ 0) : B.twistedCentral T ≠ 0 := by
  intro hz
  have eq := B.specialBesselFormula T
  rw [hz, Lean.Grind.Semiring.mul_zero] at eq
  have hb : B.bessel T = 0 := by grobner
  rw [B.periodIdentification] at hb
  exact hn (A.embedInjective (hb.trans A.embedZero.symm))

theorem genus2_escapes_genus1_span (W : WaldspurgerGrossLaw A M u N) (hr : 2 ≤ A.rank)
    (T : Gram2) (hn : genus2Period M u N2 T ≠ 0) :
    ¬ Genus1Span N (N2 T) ∧
    ∀ B : BochererFurusawaMorimotoLaw A M u N2, B.twistedCentral T ≠ 0 := by
  exact ⟨fun hs => hn ((rank_ge2_genus1_blind_spot W hr).2 _ hs), fun B => yoshida_twist_nonzero B T hn⟩

end Periods

/-- Affine rational points carry the equation of their own curve. -/
structure RationalAffinePoint (E : Weierstrass) where
  x : Rat
  y : Rat
  onCurve : OnCurve E x y

def RationalAffinePoint.point {E : Weierstrass} (P : RationalAffinePoint E) : ECPoint :=
  .affine P.x P.y

def IndependentPair {r : Nat} (u v : Vec r) : Prop :=
  ∀ s t : Rat, vecAdd (vecScale s u) (vecScale t v) = vecZero → s = 0 ∧ t = 0

theorem independentPair_rank_ge_two {r : Nat} {u v : Vec r} (hi : IndependentPair u v) :
    2 ≤ r := by
  cases r with
  | zero =>
    have eq : vecAdd (vecScale 1 u) (vecScale 0 v) = vecZero := funext fun i => Fin.elim0 i
    have impossible := (hi 1 0 eq).1
    exact False.elim ((by decide : (1 : Rat) ≠ 0) impossible)
  | succ n =>
    cases n with
    | succ k => omega
    | zero =>
      have cross : vecAdd (vecScale (v 0) u) (vecScale (-(u 0)) v) = vecZero := by
        funext i
        have i0 : i = 0 := Fin.ext (by omega)
        subst i
        change v 0 * u 0 + -(u 0) * v 0 = 0
        ton_prove
      have hv := (hi _ _ cross).1
      have eq : vecAdd (vecScale 0 u) (vecScale 1 v) = vecZero := by
        funext i
        have i0 : i = 0 := Fin.ext (by omega)
        subst i
        change 0 * u 0 + 1 * v 0 = 0
        rw [hv]
        ton_prove
      exact False.elim ((by decide : (1 : Rat) ≠ 0) (hi _ _ eq).2)

section Frontier
variable {E : Weierstrass} {F : Type} [Lean.Grind.Field F] [LT F]
variable {p h : Nat} {A : AnalyticData E F} {G : AlgebraicData E F}
variable {M : BrandtModule p h} {u : Vec h} {N2 : Gram2 → Vec h}

def pairRegulator (G : AlgebraicData E F) (P Q : RationalAffinePoint E) : F :=
  G.ntPair P.point P.point * G.ntPair Q.point Q.point -
    G.ntPair P.point Q.point * G.ntPair P.point Q.point

theorem pairRegulator_rat {G : AlgebraicData E Rat} (P Q : RationalAffinePoint E) :
    pairRegulator G P Q =
      reg2 (G.ntPair P.point P.point) (G.ntPair P.point Q.point) (G.ntPair Q.point Q.point) := rfl

/-- Open rank-two inputs, separated into nonvanishing, point construction and
the Euler-system upper bound. The cycle branch accepts a nonzero height of a
specified diagonal cycle. The Bessel branch uses a twisted Yoshida value. -/
structure Rank2FrontierBridge [LE F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
    (A : AnalyticData E F) (G : AlgebraicData E F)
    (M : BrandtModule p h) (u : Vec h) (N2 : Gram2 → Vec h)
    (B : BochererFurusawaMorimotoLaw A M u N2) (P Q : RationalAffinePoint E) where
  Cycle : Type
  diagonal : DiagonalCycleLaw E F Cycle
  nonvanishing : A.rank = 2 → opMulVec M.atkinLehner u = u →
    (∃ T, genus2Period M u N2 T ≠ 0) ∨ (∃ z, diagonal.height z ≠ 0)
  constructPoints : A.rank = 2 →
    ((∃ T, B.twistedCentral T ≠ 0) ∨ (∃ z, diagonal.tripleProductDerivative z ≠ 0)) →
    IndependentPair (G.coordinates P.point) (G.coordinates Q.point) ∧ 0 < pairRegulator G P Q
  eulerSystemUpperBound : A.rank = 2 →
    IndependentPair (G.coordinates P.point) (G.coordinates Q.point) → G.rank ≤ 2

variable [LE F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]

theorem rank2_frontier_reduction (jl : ModularityJL A M u) (parity : ParityConjecture A G)
    (B : BochererFurusawaMorimotoLaw A M u N2)
    (P Q : RationalAffinePoint E) (bridge : Rank2FrontierBridge A G M u N2 B P Q)
    (hr : A.rank = 2) :
    WeakBSD A G ∧ G.rank = 2 ∧ IndependentPair (G.coordinates P.point) (G.coordinates Q.point) ∧
      0 < pairRegulator G P Q := by
  have evenSign := (rank2_forces_even_atkinLehner jl parity hr).2
  have signal : (∃ T, B.twistedCentral T ≠ 0) ∨ (∃ z, bridge.diagonal.tripleProductDerivative z ≠ 0) := by
    rcases bridge.nonvanishing hr evenSign with ⟨T, ht⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨T, yoshida_twist_nonzero B T ht⟩
    · refine Or.inr ⟨z, fun hzero => hz ?_⟩
      rw [bridge.diagonal.heightFormula, hzero, Lean.Grind.Semiring.mul_zero]
  obtain ⟨ind, pos⟩ := bridge.constructPoints hr signal
  have lower := independentPair_rank_ge_two ind
  have upper := bridge.eulerSystemUpperBound hr ind
  have eq : G.rank = 2 := by omega
  exact ⟨hr.trans eq.symm, eq, ind, pos⟩

def E389a_P₁ : RationalAffinePoint E389a := ⟨-1, 1, E389a_generators.1⟩
def E389a_P₂ : RationalAffinePoint E389a := ⟨0, 0, E389a_generators.2⟩

theorem E389a_sota_dossier {A : AnalyticData E389a F} {G : AlgebraicData E389a F}
    {M : BrandtModule 389 h} (jl : ModularityJL A M u) (parity : ParityConjecture A G)
    (B : BochererFurusawaMorimotoLaw A M u N2)
    (bridge : Rank2FrontierBridge A G M u N2 B E389a_P₁ E389a_P₂) (hr : A.rank = 2) :
    OnCurve E389a (-1) 1 ∧ OnCurve E389a 0 0 ∧ finSum M.w = 97 / 6 ∧ WeakBSD A G ∧
      IndependentPair (G.coordinates (.affine (-1) 1)) (G.coordinates (.affine 0 0)) ∧
      0 < pairRegulator G E389a_P₁ E389a_P₂ := by
  obtain ⟨weak, _, ind, pos⟩ := rank2_frontier_reduction jl parity B _ _ bridge hr
  exact ⟨E389a_P₁.onCurve, E389a_P₂.onCurve, M.mass.trans eichler_mass_389, weak, ind, pos⟩

end Frontier

#print axioms rank_ge2_genus1_blind_spot
#print axioms yoshida_twist_nonzero
#print axioms genus2_escapes_genus1_span
#print axioms independentPair_rank_ge_two
#print axioms pairRegulator_rat
#print axioms rank2_frontier_reduction
#print axioms E389a_sota_dossier

end BSD
