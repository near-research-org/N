import Kernel
import GRH.Scales

set_option autoImplicit false

namespace GRH.Background

open Lean.Grind
attribute [local instance] Semiring.natCast

/-! Interfaces at the boundary of the compact proof. A datum in each layer fixes the
upstream ambient objects (CM field, rank, level, coefficients, measure or place).
The fields quantify over the variables that remain after this specialization. Source
paths below are relative to grh-compact/src/Lib/ unless they start with New/. -/

abbrev Point (F : Type) := F × F
variable {F : Type} [Scalar F]

def reflect (s : Point F) : Point F := (1 - s.1, -s.2)
def cmul (z w : Point F) : Point F := (z.1*w.1-z.2*w.2, z.1*w.2+z.2*w.1)
def csub (z w : Point F) : Point F := (z.1-w.1, z.2-w.2)
def cdiv (z w : Point F) : Point F :=
  let u := cmul z (w.1, -w.2)
  let n := w.1^2 + w.2^2
  (u.1/n, u.2/n)

def Eventually (p : F → Prop) := ∃ t, ∀ x, t ≤ x → p x
def UnitClass (a M : Nat) := ∃ b, (a*b) % M = 1 % M

/-- Operations used in the source interpretation of real/complex analysis and characters.
The list enumerates the finite character group exactly once, including imprimitive characters.
The analytic order belongs to the entire continuation with its principal pole removed. -/
structure AnalyticModel (F : Type) [Scalar F] where
  ops : ScaleFunctions F
  rpow : F → F → F
  floorNat : F → Nat
  floor_spec : ∀ x, 0 ≤ x → (floorNat x : F) ≤ x ∧ x < (floorNat x : F) + 1
  Character : Nat → Type
  characters : (N : Nat) → List (Character N)
  (noDuplicates : ∀ N, (characters N).Nodup) (enumerates : ∀ {N} (χ : Character N), χ ∈ characters N)
  principal : (N : Nat) → Character N
  charValue : {N : Nat} → Character N → Nat → Point F
  inverse : {N : Nat} → Character N → Character N
  primitive : {N : Nat} → Character N → Prop
  quadTwist : {N : Nat} → Character N → (d : Nat) → Character (N*d)
  (entireL LFunction gammaFactor : {N : Nat} → Character N → Point F → Point F)
  zeta : Point F → Point F
  cexp : Point F → Point F
  (logDeriv : (Point F → Point F) → Point F → Point F) (analyticOrder : (Point F → Point F) → Point F → Nat)
  measurable : (F → F) → Prop
  meromorphic : (Point F → Point F) → Prop
  analyticAt : (Point F → Point F) → Point F → Prop
  integralIoiZero : (F → Point F) → Point F
  puncturedLimit : (Point F → Point F) → Point F → Point F → Prop

/-- General/NumberTheory/QuadField.lean, chiK_eq_legendreSym; for the odd primes in the proof. -/
def chiK (d n : Nat) : F :=
  if n % d = 0 then 0 else if (List.range d).any (fun k => k^2 % d == n % d) then 1 else -1

noncomputable def vonMangoldt (ops : ScaleFunctions F) (n : Nat) : F := by
  classical
  exact if h : ∃ p, NatPrime p ∧ ∃ k : Nat, 0 < k ∧ n = p^k then ops.log (h.choose : F) else 0

/-- New/Endgame/PrimeError.lean, lambdaClass and lambdaSum. -/
noncomputable def AnalyticModel.lambdaClass (A : AnalyticModel F) (d M n : Nat) : F :=
  if n % M = 1 % M then vonMangoldt A.ops n * (1 - chiK d n) else 0

noncomputable def AnalyticModel.lambdaSum (A : AnalyticModel F) (d M r : Nat) (x : F) : F :=
  ((List.range (A.floorNat x)).map fun i =>
    let n : Nat := i + 1
    A.lambdaClass d M n / (n : F) * (n : F)^r).foldl (· + ·) 0 / x^r

/-- New/Endgame/PrimeError.lean, logDerivMean specialized to its real part at 1. -/
def AnalyticModel.logDerivMeanOne (A : AnalyticModel F) (d M : Nat) : F :=
  (((A.characters M).map fun χ => (A.logDeriv (A.entireL (A.quadTwist χ d)) (1,0)).1
    - (A.logDeriv (A.entireL χ) (1,0)).1).foldl (· + ·) 0 - 1) / (totient M : F)

/-- New/Endgame/PrimeError.lean, primeError and the residue in isPolar_primeError. -/
noncomputable def AnalyticModel.primeError (A : AnalyticModel F) (d M : Nat) (x : F) : F :=
  A.lambdaSum d M 0 x - A.lambdaSum d M 1 x - A.ops.log x / (totient M : F) - A.logDerivMeanOne d M

def AnalyticModel.residue (A : AnalyticModel F) (d M : Nat) (s : Point F) : Point F :=
  let orderSum := ((A.characters M).map fun χ => (A.analyticOrder (A.entireL χ) s : F)
    - (A.analyticOrder (A.entireL (A.quadTwist χ d)) s : F)).foldl (· + ·) 0
  cdiv (orderSum / (totient M : F), 0) (cmul s (reflect s))

/-- Analytic/Landau/PolarLandau.lean, IsPolar. The punctured limit records the residue. -/
def Polar (A : AnalyticModel F) (E : F → F) (r : Point F → Point F) : Prop :=
  A.measurable E ∧ ∃ (C : F) (Φ : Point F → Point F), A.meromorphic Φ ∧
    (∀ v, 0 ≤ v → - (C * A.ops.exp v) ≤ E v ∧ E v ≤ C * A.ops.exp v) ∧
    (∀ s : Point F, 2 < s.1 → Φ s = A.integralIoiZero (fun v =>
      cmul (E v, 0) (A.cexp (cmul (reflect s) (v, 0))))) ∧
    (∀ s : Point F, 1 ≤ s.1 → A.analyticAt (fun z => cmul (csub z (1,0)) (Φ z)) s) ∧
    ∀ ρ : Point F, 0 < ρ.1 → A.puncturedLimit (fun z => cmul (csub z ρ) (Φ z)) ρ (r ρ)

/-- grh-compact/src/Lib/Analytic/ (5 files, 702 lines). The final two source bridges
are proved in New/Endgame, the Dirichlet reflection in Lib/General. -/
structure Analytic (A : AnalyticModel F) : Prop where
  /-- General/NumberTheory/QuadField.lean, entireL. The pole of the principal
  character is removed by multiplying by s−1 and continuing at s=1. -/
  entireL_nonprincipal : ∀ {N} (χ : A.Character N), χ ≠ A.principal N → A.entireL χ = A.LFunction χ
  entireL_principal : ∀ N s, N ≠ 0 → s ≠ (1,0) →
    A.entireL (A.principal N) s = cmul (csub s (1,0)) (A.LFunction (A.principal N) s)
  /-- Analytic/Landau/PolarLandau.lean, quadTwist_apply for n ≥ 0. -/
  quadTwist_apply : ∀ {N} (χ : A.Character N) d n, NatPrime d → d ≠ 2 →
    A.charValue (A.quadTwist χ d) n = cmul (A.charValue χ n) (chiK d n,0)
  /-- Analytic/Landau/PolarLandau.lean, entireL_ne_zero, tendsto_sub_mul_logDeriv_entireL. -/
  entireL_ne_zero : ∀ {N} (χ : A.Character N) (s : Point F), N ≠ 0 → 1 ≤ s.1 → A.entireL χ s ≠ (0,0)
  order_zero_iff : ∀ {N} (χ : A.Character N) s, N ≠ 0 →
    (A.analyticOrder (A.entireL χ) s = 0 ↔ A.entireL χ s ≠ (0,0))
  /-- Analytic/Landau/PolarLandau.lean, IsPolar.landau. -/
  landau : ∀ {E r β}, Polar A E r → 0 < β → (∀ x, β < x → 0 ≤ (r (x,0)).1) →
    Eventually (fun v => E v ≤ A.ops.exp ((β-1)*v)) → ∀ ρ : Point F, β < ρ.1 → r ρ = (0,0)
  /-- Analytic/QuadraticTwist/ZeroFreeTwist.lean, exists_entireL_quadTwist_ne_zero. -/
  exists_entireL_quadTwist_ne_zero : ∀ {M a β} (y : F), M ≠ 0 → 1/2 < β → UnitClass a M →
    (∀ d, NatPrime d → d % M = a % M → d % 8 = 7 ∧ M.Coprime d) →
    ∃ d, NatPrime d ∧ d % M = a % M ∧ ∀ (χ : A.Character M) (s : Point F),
      β ≤ s.1 → -y ≤ s.2 → s.2 ≤ y → A.entireL (A.quadTwist χ d) s ≠ (0,0)
  /-- New/Endgame/PrimeError.lean, isPolar_primeError. -/
  isPolar_primeError : ∀ (d M : Nat), NatPrime d → M ≠ 0 → d % 8 = 7 → M.Coprime d →
    Polar A (fun v => A.primeError d M (A.ops.exp v)) (A.residue d M)
  /-- New/Endgame/OneSidedCriterion.lean, IsPolar.exists_window_sub_mul_le. -/
  exists_window_sub_mul_le : ∀ {E E' r r'}, Polar A E r → Polar A E' r' →
    Eventually fun t => ∀ X, 0 ≤ X → X ≤ A.ops.exp t →
      ∃ u, t ≤ u ∧ u ≤ t^2 ∧ E u - X*E' u ≤ A.ops.exp (-t)
  /-- General/NumberTheory/ZeroSymmetry.lean, LFunction_one_sub_eq_zero. -/
  LFunction_one_sub_eq_zero : ∀ {N} (χ : A.Character N) (s : Point F), N ≠ 0 → s.1 ≠ 0 → s ≠ (1,0) →
    A.LFunction χ s = (0,0) → A.gammaFactor χ s = (0,0) ∨ A.LFunction (A.inverse χ) (reflect s) = (0,0)
  /-- New/Main.lean, New.zeros_on_line uses DirichletCharacter.gammaFactor and
  Complex.Gammaℝ_ne_zero_of_re_pos. -/
  gamma_ne_zero : ∀ {N} (χ : A.Character N) (s : Point F), 0 < s.1 → A.gammaFactor χ s ≠ (0,0)

/-- grh-compact/src/Lib/General/ (82 files, 8,382 lines).
General/Algebra/BlockFittingBound.lean, exists_rows_addVal_det_le. Ambient ψ is a
surjection to matrices over a DVR, p is nonzero, and N and Z are the source submodules. -/
structure General where
  (Row ResidueVector ResidueSubmodule : Type)
  rowCount : Nat
  inN : Row → Prop
  annihilates : Row → ResidueVector → Prop
  contains : ResidueSubmodule → ResidueVector → Prop
  (length : ResidueSubmodule → Nat)
  valP : Nat
  detValLe : (Fin rowCount → Row) → Nat → Prop
  exists_rows_addVal_det_le : ∀ Z b, b < valP → length Z ≤ b → (∀ w, (∀ t, inN t → annihilates t w) → contains Z w) →
    ∃ B, (∀ i, inN (B i)) ∧ detValLe B b

/-- grh-compact/src/Lib/Cyclotomic/ (5 files, 875 lines).
Cyclotomic/OddSha/OddShaBound.lean, exists_length_shaOdd_le. For E ⊆ ℚ(ζ_N),
O ranges over the ℓ-adic integer rings containing the required roots of unity. -/
structure Cyclotomic where
  (classNumber : Nat) (subfieldOf : Nat → Prop)
  IntegerRing : Nat → Type
  enoughRoots : {ℓ : Nat} → IntegerRing ℓ → Nat → Prop
  shaLengthLe : {ℓ : Nat} → IntegerRing ℓ → Nat → Nat → Nat → Prop
  addVal : {ℓ : Nat} → IntegerRing ℓ → Nat → Nat
  exists_length_shaOdd_le : ∀ N t, N ≠ 0 → subfieldOf N → ∃ X : Nat,
    X ≠ 0 ∧ X ≤ 2^(4*(N+t+3)^27)*classNumber ∧ ∀ ℓ, NatPrime ℓ →
    ∀ O : IntegerRing ℓ, enoughRoots O N → ∀ e, e < t → ∀ n, shaLengthLe O e n (addVal O X)

/-- grh-compact/src/Lib/ClassField/ (55 files, 6,713 lines).
ClassField/HeckeCharacter/SplittingCharExists.lean, nonempty_splittingChar, for a
stably unramified CM field. ClassField/HeckeCharacter/CharacterConjugates.lean, exists_mem_tameChars, extends
characters of the U(1) quotient by rational and integral points. -/
structure ClassField where
  (Elt Unit SplittingChar UOne QuotientCharacter TameCharacter : Type)
  finiteOrder : Elt → Prop
  (value starValue : Unit → Elt)
  typeProductOne : Unit → Prop
  mul : Elt → Elt → Elt
  nonempty_splittingChar : (∀ y, finiteOrder y → ∃ δ, typeProductOne δ ∧
    mul y (starValue δ) = value δ) → Nonempty SplittingChar
  Value : Type
  (onQuotient : QuotientCharacter → UOne → Value) (onUOne : TameCharacter → UOne → Value)
  exists_mem_tameChars : ∀ χ, ∃ μ, ∀ u, onUOne μ u = onQuotient χ u
  /-- ClassField/LocalDuality/CrystallineDuality.lean, IsPotCrys.index_mul_index_dual
  for a paired lattice and its Tate dual at ℓ. -/
  (ell latticeRank decompositionIndex : Nat)
  ell_prime : NatPrime ell
  (crysCocycleIndex dualCocycleIndex : Nat → Nat)
  index_mul_index_dual : ∀ m, crysCocycleIndex m * dualCocycleIndex m = ((ell^m)^latticeRank)^(2+decompositionIndex)

/-- grh-compact/src/Lib/CM/ (11 files, 1,868 lines).
CM/FormalGroup/FormalHeight.lean, CMLattice.chowla_selberg and
CMLattice.one_le_norm_coeff_translatedWp_nonsplit. Both refer to the same CM lattice. -/
structure CM (A : AnalyticModel F) where
  d : Nat
  (prime : NatPrime d) (seven : d % 8 = 7)
  (Period Embedding IntegralSeries : Type)
  (area : Embedding → F)
  (finiteNorm : Nat → Period → F) (infiniteNorm : Embedding → Period → F)
  (pi chowlaSelbergConst : F)
  chowla_selberg : ∃ u, (∀ p, NatPrime p → finiteNorm p u = 1) ∧
    ∀ σ, area σ * infiniteNorm σ u ^ 2 = pi * A.ops.exp chowlaSelbergConst * (2*pi/A.ops.sqrt (d : F))
  derivativeCoeffNorm : IntegralSeries → Nat → Nat → F
  wpCoeffNorm : Nat → Nat → F
  one_le_norm_coeff_translatedWp_nonsplit : ∀ p, NatPrime p →
    (∀ f, derivativeCoeffNorm f p (p-1) < 1) → 1 ≤ wpCoeffNorm p (p-1) ∧ chiK (F := F) d p ≠ 1

/-- grh-compact/src/Lib/Adelic/ (56 files, 7,171 lines).
Adelic/CuspForms/DeltaForms.lean, freeLevelEquiv and finrank_levelSpace_smoothFormRep.
Evaluation uses representatives of Γ∖G/K at a level with trivial stabilizers. -/
structure Adelic where
  (Coset Form Coefficient : Type)
  (cosetCount formDim coefficientDim : Nat)
  eval : Form → Coset → Coefficient
  trivialStabilizer : Coset → Prop
  freeLevelEquiv : (∀ c, trivialStabilizer c) →
    (∀ f g, eval f = eval g → f = g) ∧ ∀ values, ∃ f, eval f = values
  finrank_levelSpace_smoothFormRep : (∀ c, trivialStabilizer c) → formDim = cosetCount*coefficientDim

/-- grh-compact/src/Lib/LocalGL/ (23 files, 3,220 lines).
LocalGL/Green/CuspidalAtScalars.lean, card_GL_eq_prod; LocalGL/Green/LabelDegree.lean,
labelChar_degree_bounds. Q is the residue field cardinality. -/
structure LocalGL (F : Type) [Scalar F] where
  (Q rank groupOrder : Nat)
  Label : Type
  degree : Label → Point F
  card_GL_eq_prod : groupOrder = ((List.range rank).map (fun i => Q^i * (Q^(i+1)-1))).prod
  labelChar_degree_bounds : ∀ c, 0 ≤ (degree c).1 ∧
    (1 - (rank : F)/(Q : F))/(Q : F)^rank ≤ ((degree c).1^2+(degree c).2^2)/(groupOrder : F)

  /-- LocalGL/TaylorWiles/AuxPlaceOperators.lean, exists_higman_operator, at fixed
  auxiliary places, for an embedded finite subgroup Δ of the residual symmetry group. -/
  Endomorphism : Type
  (conjugate : Nat → Endomorphism → Endomorphism)
  embeddedGroup : List Nat → Prop
  (sumEnd : List Endomorphism → Endomorphism)
  stabilizerMultiple : Endomorphism
  exists_higman_operator : ∀ Δ, embeddedGroup Δ → ∃ Ψ,
    sumEnd (Δ.map (fun g => conjugate g Ψ)) = stabilizerMultiple

/-- grh-compact/src/Lib/GLn/ (16 files, 1,740 lines).
GLn/Dual/ClassSum.lean, weylNormSq_cartanProduct, on complementary blocks of a
mixed Cartan component. GLn/Branching/Branching.lean, exists_dual_isometry (Gram identities). -/
structure GLn (F : Type) [Scalar F] where
  (Pos Neg Mixed Lattice DualLattice : Type)
  cartanProduct : Pos → Neg → Mixed
  (normPos : Pos → F) (normNeg : Neg → F) (normMixed : Mixed → F)
  (gram : Lattice → Lattice → Int) (dualGram : DualLattice → DualLattice → Int)
  (add : Lattice → Lattice → Lattice) (dualAdd : DualLattice → DualLattice → DualLattice)
  (permVector : Lattice) (dualPermVector : DualLattice)
  IntegralChange : Type
  inverseTransposeSchur : IntegralChange → Lattice → Lattice
  shiftedWeyl : IntegralChange → DualLattice → DualLattice
  weylNormSq_cartanProduct : ∀ y η, normMixed (cartanProduct y η) = normPos y * normNeg η
  exists_dual_isometry : ∃ (J : DualLattice → Lattice) (K : Lattice → DualLattice),
    (∀ x, J (K x) = x) ∧ (∀ y, K (J y) = y) ∧ (∀ y z, gram (J y) (J z) = dualGram y z) ∧
    (∀ y z, J (dualAdd y z) = add (J y) (J z)) ∧ J dualPermVector = permVector ∧
    ∀ g y, inverseTransposeSchur g (J y) = J (shiftedWeyl g y)

/-- grh-compact/src/Lib/DiscreteSeries/ (50 files, 6,047 lines).
DiscreteSeries/Holomorphic/HolomorphicMinor.lean,
IsHolOfWeight.integral_mul_conj_holMinorsPi. Fix the signed real group, the order
with positives first and the dominant weights. The functional integrates F·conj(m). -/
structure DiscreteSeries (F : Type) [Scalar F] where
  Form : Type
  (holOfWeight integrableProduct : Form → Prop)
  (productIntegral atIdentity : Form → Point F)
  minorNormSqIntegral : F
  integral_mul_conj_holMinorsPi : ∀ f, holOfWeight f → integrableProduct f →
    productIntegral f = cmul (minorNormSqIntegral,0) (atIdentity f)

/-- grh-compact/src/Lib/Shimura/ (52 files, 8,489 lines).
Shimura/ComplexTheta/PeriodVanishing.lean, period_eq_zero. The period integrates
over the second block of n₁ ⊕ n₂ at a fixed level supported on T. -/
structure Shimura (F : Type) [Scalar F] where
  (Form FirstBlock : Type)
  (continuous invariantUnderGamma hasLevel descentsVanish : Form → Prop)
  period : Form → FirstBlock → Point F
  period_eq_zero : ∀ Y, continuous Y → invariantUnderGamma Y → hasLevel Y → descentsVanish Y →
    ∀ h₁, period Y h₁ = (0,0)

/-- grh-compact/src/Lib/Cohomology/ (45 files, 7,124 lines).
Cohomology/PointClass/GaloisRep.lean, linearIndepOn_hodgeTateMap_pointClass. At
degree d on the projective charted variety, coefficients in the algebraically closed
p-adic ground field are detected on every finite family of distinct point classes. -/
structure Cohomology where
  (PointClass Coefficient HodgeClass : Type)
  (zeroCoeff : Coefficient) (zeroHodge : HodgeClass)
  hodgeTateMap : PointClass → HodgeClass
  linearCombination : {k : Nat} → (Fin k → Coefficient) → (Fin k → HodgeClass) → HodgeClass
  linearIndepOn_hodgeTateMap_pointClass : ∀ {k} (v : Fin k → PointClass) (a : Fin k → Coefficient),
    (∀ i j, v i = v j → i = j) → linearCombination a (fun i => hodgeTateMap (v i)) = zeroHodge →
    ∀ i, a i = zeroCoeff

/-- grh-compact/src/Lib/PadicHodge/ (37 files, 5,867 lines).
PadicHodge/Crystalline/GoodCriterion.lean, isGoodAt_iff. Good means unramified
away from ℓ and crystalline above ℓ. The polynomial X−1 must kill every inertia element. -/
structure PadicHodge where
  (Rep Place GroupElement Polynomial : Type)
  (goodAt finiteTypeAt : Rep → Place → Prop)
  inertia : Place → GroupElement → Prop
  kills : Rep → Place → GroupElement → Polynomial → Prop
  xMinusOne : Polynomial
  isGoodAt_iff : ∀ r A, goodAt r A ↔ finiteTypeAt r A ∧ ∀ s, inertia A s → kills r A s xMinusOne

/-- grh-compact/src/Lib/PadicComparison/ (24 files, 3,517 lines).
PadicComparison/CrystallineFrobenius/CrystallineCohomology.lean, exists_period_map.
Fix p, degree, flat period ring pair and coefficient comparison. The domains are
base-changed étale cohomology and the targets cohomology on p-adic test objects. -/
structure PadicComparison where
  Scheme : Type
  (Etale TestCohom : Scheme → Type)
  Morphism : Scheme → Scheme → Type
  (proper charted : Scheme → Prop)
  pullEtale : ∀ {W Y}, Morphism W Y → Etale Y → Etale W
  pullTest : ∀ {W Y}, Morphism W Y → TestCohom Y → TestCohom W
  /-- Admissible twists encode g, σ, β and the period-coefficient identity of exists_period_map. -/
  Twist : Type
  (twistEtale : ∀ Y, Twist → Etale Y → Etale Y) (twistTest : ∀ Y, Twist → TestCohom Y → TestCohom Y)
  exists_period_map : ∃ J : ∀ Y, Etale Y → TestCohom Y,
    (∀ W Y (f : Morphism W Y) x, J W (pullEtale f x) = pullTest f (J Y x)) ∧
    (∀ Y t x, J Y (twistEtale Y t x) = twistTest Y t (J Y x)) ∧
    ∀ Y, proper Y → charted Y → (∀ x y, J Y x = J Y y → x = y) ∧ ∀ z, ∃ x, J Y x = z

/-- grh-compact/src/Lib/GaloisRep/ (32 files, 4,321 lines).
GaloisRep/Main/SphericalAllRanks.lean, sphericalCompat_std, expanded using
GaloisRep/Main/AttachedDefs.lean, Attached and SphericalCompat. Fix ℓ, CM field, nonempty
index set of rank n and standard definite space. The same local predicates come from PadicHodge. -/
structure GaloisRep (F : Type) [Scalar F] (H : PadicHodge) where
  (Form Weight FinPlace JumpMultiset : Type)
  (rank : Nat)
  formsOfWeight : Form → Weight → Prop
  eigen : Form → (FinPlace → H.Polynomial) → Prop
  fixedByMaxCompact : Form → FinPlace → Prop
  overPlace : H.Place → FinPlace → Prop
  geometricFrob : H.Place → FinPlace → H.GroupElement → Prop
  hasHeckePolyAt : Form → FinPlace → H.Polynomial → Prop
  jumps : Weight → Nat → JumpMultiset
  hasJumpsAt : H.Rep → H.Place → JumpMultiset → Prop
  (continuous traceNondegenerate : H.Rep → Prop)
  mostFrobenii : (FinPlace → H.GroupElement → Prop) → Prop
  coefficientDistance : H.Rep → H.GroupElement → H.Polynomial → Nat → F
  sphericalCompat_std : ∀ w P κ f, formsOfWeight f κ → eigen f P →
    let attached := fun r => continuous r ∧ traceNondegenerate r ∧ ∀ η : F, 0 < η →
      mostFrobenii (fun v s => ∀ i, coefficientDistance r s (P v) i ≤ η)
    (∃ r, attached r) ∧ ∀ r, attached r → fixedByMaxCompact f w → ∀ A, overPlace A w →
      H.goodAt r A ∧ hasJumpsAt r A (jumps κ rank) ∧
      ∀ Q, hasHeckePolyAt f w Q → ∀ s, geometricFrob A w s → H.kills r A s Q

  /-- GaloisRep/LocalGlobal/TypeFrobenius.lean, hecke_eq_frob_on_parahoricEigenspace.
  Fix split w away from ℓ and an eigensystem. F is geometric Frobenius, T is
  the inertia matrix minus 1, and U is the Hecke operator for diag(ϖ,1,…,1). -/
  (LocalMatrix LocalCharacter : Type)
  charAtUnit : LocalCharacter → Point F
  cpower : Point F → Nat → Point F
  parahoric : LocalCharacter → Form → Prop
  aevalU : H.Polynomial → Form → Form
  (traceTM : LocalMatrix → Point F) (traceGFTM : H.Polynomial → LocalMatrix → Point F)
  smulForm : Point F → Form → Form
  hecke_eq_frob_on_parahoricEigenspace : ∀ χ, charAtUnit χ ≠ (0,0) →
    cpower (charAtUnit χ) (factorial rank) ≠ (1,0) → ∀ y, parahoric χ y → ∀ G M,
    smulForm (traceTM M) (aevalU G y) = smulForm (traceGFTM G M) y

/-- grh-compact/src/Lib/SiegelWeil/ (13 files, 2,312 lines).
SiegelWeil/Formula/SiegelWeilFormula.lean, siegel_weil. For the complete splitting
of rank 2p, theta integrates over the target quotient to its mass times the sum of
the zero terms of all source Lagrangians (the convergent range). -/
structure SiegelWeil (A : AnalyticModel F) where
  (p targetRank : Nat) (Datum Lagrangian : Type)
  zeroTerm : Lagrangian → Datum → Point F
  normZeroTerm : Lagrangian → F
  summable : (Lagrangian → F) → Prop
  tsum : (Lagrangian → Point F) → Point F
  integrableTheta : Datum → Prop
  thetaIntegral : Datum → Point F
  mass : F
  siegel_weil : 2*p < targetRank → summable normZeroTerm ∧ ∀ f, integrableTheta f ∧
    thetaIntegral f = cmul (mass,0) (tsum (fun L => zeroTerm L f))

  /-- SiegelWeil/Mass/MassRatio.lean, abs_log_mass_ratio_sub_le. -/
  (numInfPlaces : Nat) (rootDiscr pi : F)
  massByRank : Nat → F
  abs_log_mass_ratio_sub_le : ∀ (j u : Nat), 8*numInfPlaces ≤ 2^u → 4*u+12 ≤ j →
    let error := A.ops.log (massByRank (j+1)) - A.ops.log (massByRank j) -
      (numInfPlaces : F)*(((j : F)+1/2)*A.ops.log rootDiscr + A.ops.log (factorial j : F) -
        ((j : F)+1)*A.ops.log (2*pi));
    -(2/(2:F)^u) ≤ error ∧ error ≤ 2/(2:F)^u

/-- grh-compact/src/Lib/Weil/ (67 files, 9,502 lines).
Weil/CompactLift/RallisFormula.lean, rallis_inner_product_euler. Fix a real edge;
sharp data include the characters, finite test vector and its level J.
The Petersson pairing of the lifted forms is the convergent coset sum. -/
structure Weil (F : Type) [Scalar F] where
  (sourceRank targetRank : Nat) (Form LiftedForm SharpDatum Coset : Type)
  (zeroForm : Form) (zeroLift : LiftedForm)
  hasLevel : SharpDatum → Form → Prop
  sharpMass : SharpDatum → Point F
  lift : SharpDatum → Form → LiftedForm
  pairing : LiftedForm → LiftedForm → Point F
  term : SharpDatum → Form → Form → Coset → Point F
  hasSum : (Coset → Point F) → Point F → Prop
  rallis_inner_product_euler : 2*sourceRank < targetRank → ∃ c : Point F, c ≠ (0,0) ∧
    ∀ D y, hasLevel D y → (lift D y = zeroLift → y = zeroForm) ∧ ∀ z,
      hasSum (fun γ => cmul (cmul c (sharpMass D)) (term D z y γ)) (pairing (lift D z) (lift D y))

  /-- Weil/CompactLift/RallisFormula.lean, seesaw_periods. Fix the two edge
  families, y, f and their finite weighted period sums Λ. For each polynomial
  spanning the top, the source-period relation holds at *every* real translate
  and the finite kernels match at *every* pair of group elements. The target
  period sum then has a single proportionality factor for all indices. -/
  (Polynomial Mate Translate Index PairPoint : Type)
  spansTop : (Polynomial → Prop) → Prop
  matchedSourceKernel : Polynomial → Mate → PairPoint → Point F
  matchedTargetKernel : Polynomial → PairPoint → Point F
  liftedPeriodSum : Mate → Translate → Index → Point F
  descentPeriodSum : Translate → Index → Point F
  seesaw_periods : ∀ c : Index → Point F, spansTop (fun p => ∃ m,
    (∀ r, ∃ β, ∀ i, liftedPeriodSum m r i = cmul β (c i)) ∧
    ∀ z, matchedTargetKernel p z = matchedSourceKernel p m z) →
    ∀ r, ∃ β, ∀ i, descentPeriodSum r i = cmul β (c i)

end GRH.Background

namespace GRH

open Background

/-- The sixteen source layers at the typed interface. The CM normalization and
analytic error share the scalar operations; crystalline compatibility and attached
representations share their places, representations and annihilating polynomials. -/
structure BackgroundBundle (F : Type) [Scalar F] where
  model : AnalyticModel F
  analytic : Analytic model
  general : General
  cyclotomic : Cyclotomic
  classField : ClassField
  cm : CM model
  adelic : Adelic
  localGL : LocalGL F
  gln : GLn F
  discreteSeries : DiscreteSeries F
  shimura : Shimura F
  cohomology : Cohomology
  padicHodge : PadicHodge
  padicComparison : PadicComparison
  galoisRep : GaloisRep F padicHodge
  siegelWeil : SiegelWeil model
  weil : Weil F

end GRH
