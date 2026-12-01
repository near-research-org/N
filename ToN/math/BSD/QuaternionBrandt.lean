import Kernel

/-! Quaternion arithmetic in the basis `1,i,j,ij`, with `i² = -a`, `j² = -b`,
and the prime-level Brandt module with reciprocal full-unit weights. -/

set_option autoImplicit false

namespace BSD

@[ext] structure QuatAB (a b : Rat) where
  re : Rat
  i : Rat
  j : Rat
  k : Rat
  deriving DecidableEq, Repr

@[ton_unfold] def qabAdd {a b : Rat} (x y : QuatAB a b) : QuatAB a b :=
  ⟨x.re + y.re, x.i + y.i, x.j + y.j, x.k + y.k⟩

@[ton_unfold] def qabSub {a b : Rat} (x y : QuatAB a b) : QuatAB a b :=
  ⟨x.re - y.re, x.i - y.i, x.j - y.j, x.k - y.k⟩

@[ton_unfold] def qabNeg {a b : Rat} (x : QuatAB a b) : QuatAB a b :=
  ⟨-x.re, -x.i, -x.j, -x.k⟩

@[ton_unfold] def qabScale {a b : Rat} (s : Rat) (x : QuatAB a b) : QuatAB a b :=
  ⟨s * x.re, s * x.i, s * x.j, s * x.k⟩

@[ton_unfold] def qabMul (a b : Rat) (x y : QuatAB a b) : QuatAB a b :=
  ⟨x.re * y.re - a * x.i * y.i - b * x.j * y.j - a * b * x.k * y.k,
   x.re * y.i + x.i * y.re + b * (x.j * y.k - x.k * y.j),
   x.re * y.j + x.j * y.re + a * (x.k * y.i - x.i * y.k),
   x.re * y.k + x.k * y.re + x.i * y.j - x.j * y.i⟩

@[ton_unfold] def qabConj {a b : Rat} (x : QuatAB a b) : QuatAB a b :=
  ⟨x.re, -x.i, -x.j, -x.k⟩

@[ton_unfold] def qabDot (a b : Rat) (x y : QuatAB a b) : Rat :=
  x.re * y.re + a * x.i * y.i + b * x.j * y.j + a * b * x.k * y.k

@[ton_unfold] def qabNorm (a b : Rat) (x : QuatAB a b) : Rat := qabDot a b x x

@[ton_unfold] def qabTrace {a b : Rat} (x : QuatAB a b) : Rat := 2 * x.re

@[ton_unfold] def PureQ {a b : Rat} (x : QuatAB a b) : Prop := x.re = 0

law qabNorm_mul (a b : Rat) (x y : QuatAB a b) :
    qabNorm a b (qabMul a b x y) = qabNorm a b x * qabNorm a b y

law qabMul_assoc (a b : Rat) (x y z : QuatAB a b) :
    qabMul a b (qabMul a b x y) z = qabMul a b x (qabMul a b y z)

law qabConj_mul (a b : Rat) (x y : QuatAB a b) :
    qabConj (qabMul a b x y) = qabMul a b (qabConj y) (qabConj x)

law qabMul_conj (a b : Rat) (x : QuatAB a b) :
    qabMul a b x (qabConj x) = ⟨qabNorm a b x, 0, 0, 0⟩

law qabNorm_conj (a b : Rat) (x : QuatAB a b) :
    qabNorm a b (qabConj x) = qabNorm a b x

law qabNorm_nonneg (a b : Rat) (x : QuatAB a b) given (0 ≤ a) (0 ≤ b) :
    0 ≤ qabNorm a b x

law genus2_gram_nonneg (a b : Rat) (x y : QuatAB a b)
    given (0 ≤ a) (0 ≤ b) (PureQ x) (PureQ y) :
    0 ≤ 4 * qabNorm a b x * qabNorm a b y - (2 * qabDot a b x y) ^ 2

open Kernel.Operators

/-- Trial-divisor definition used at prime Hecke indices. -/
abbrev HeckePrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Fin n, 2 ≤ d.val → n % d.val ≠ 0

structure BrandtModule (p h : Nat) where
  w : Vec h
  wPos : AllPos w
  mass : finSum w = ((p : Rat) - 1) / 24
  brandt : Nat → Op h
  brandtSelfAdjoint : ∀ n, IsSelfAdjoint w (brandt n)
  brandtCommute : ∀ m n, OpCommute (brandt m) (brandt n)
  atkinLehner : Op h
  atkinSelfAdjoint : IsSelfAdjoint w atkinLehner
  atkinInvolution : IsInvolution atkinLehner
  atkinCommute : ∀ n, OpCommute atkinLehner (brandt n)
  eisenstein : ∀ ℓ, HeckePrime ℓ → ℓ ≠ p → IsEigenvec (brandt ℓ) ((ℓ : Rat) + 1) (constVec 1)

variable {p h : Nat}

theorem cusp_orthog_eisenstein (M : BrandtModule p h) {ℓ : Nat} (hp : HeckePrime ℓ) (hg : ℓ ≠ p)
    {u : Vec h} {a : Rat} (he : IsEigenvec (M.brandt ℓ) a u) (hd : a ≠ (ℓ : Rat) + 1) :
    wDot M.w u (constVec 1) = 0 :=
  selfAdjoint_eigenvecs_orthog (M.brandtSelfAdjoint ℓ) he (M.eisenstein ℓ hp hg) hd

theorem distinct_eigenforms_orthog (M : BrandtModule p h) {ℓ : Nat} {a b : Rat} {u v : Vec h}
    (hu : IsEigenvec (M.brandt ℓ) a u) (hv : IsEigenvec (M.brandt ℓ) b v) (hd : a ≠ b) :
    wDot M.w u v = 0 := selfAdjoint_eigenvecs_orthog (M.brandtSelfAdjoint ℓ) hu hv hd

theorem atkinLehner_plus_minus_orthog (M : BrandtModule p h) {u v : Vec h}
    (hu : IsEigenvec M.atkinLehner 1 u) (hv : IsEigenvec M.atkinLehner (-1) v) :
    wDot M.w u v = 0 := selfAdjoint_eigenvecs_orthog M.atkinSelfAdjoint hu hv (by decide +kernel)

theorem atkinLehner_decomp (M : BrandtModule p h) (v : Vec h) :
    ∃ u t, v = vecAdd u t ∧ IsEigenvec M.atkinLehner 1 u ∧ IsEigenvec M.atkinLehner (-1) t ∧
      wDot M.w u t = 0 ∧ ∀ u' t', v = vecAdd u' t' → IsEigenvec M.atkinLehner 1 u' →
        IsEigenvec M.atkinLehner (-1) t' → u = u' ∧ t = t' := by
  obtain ⟨u, t, hv, hu, ht, horth⟩ := involution_decomp M.atkinSelfAdjoint M.atkinInvolution v
  refine ⟨u, t, hv, hu, ht, horth, ?_⟩
  intro u' t' hv' hu' ht'
  exact involution_decomp_unique hv hu ht hv' hu' ht'

def genus1Period (M : BrandtModule p h) (u embeddingCounts : Vec h) : Rat :=
  wDot M.w u embeddingCounts

/-- Positive binary Gram form with off-diagonal entry `b2 / 2`. -/
structure Gram2 where
  a : Rat
  b2 : Rat
  c : Rat
  positiveA : 0 < a
  positiveDet : 0 < 4 * a * c - b2 * b2

def genus2Period (M : BrandtModule p h) (u : Vec h) (N2 : Gram2 → Vec h) (T : Gram2) : Rat :=
  wDot M.w u (N2 T)

/-! ## The level-eleven Hecke family

In the eigenbasis `(1,1)`, `(2,-3)`, the two eigenvalues are the Eisenstein
divisor sum away from 11 and the coefficient of `η(z)²η(11z)²`. Computing
the eta product to degree `n-1` makes every positive Hecke index available.
-/

private def pairVec (a b : Rat) : Vec 2 := fun i => if i = 0 then a else b

private def pairMatrix (a b c d : Rat) : Op 2 := fun i => if i = 0 then pairVec a b else pairVec c d

private theorem pairVec_zero (a b : Rat) : pairVec a b 0 = a := rfl
private theorem pairVec_one (a b : Rat) : pairVec a b 1 = b := rfl
private theorem pairMatrix_zero (a b c d : Rat) : pairMatrix a b c d 0 = pairVec a b := rfl
private theorem pairMatrix_one (a b c d : Rat) : pairMatrix a b c d 1 = pairVec c d := rfl

private def weight11 : Vec 2 := pairVec (1/4) (1/6)

def cuspVec11 : Vec 2 := pairVec 2 (-3)

/-- Multiply a truncated polynomial, in ascending coefficient order, by `1 - q^k`. -/
private def multiplyEtaFactor (coeffs : List Int) (k : Nat) : List Int :=
  coeffs.zipWith (· - ·) (List.replicate k 0 ++ coeffs)

def level11CuspCoefficient : Nat → Int
  | 0 => 0
  | n + 1 =>
    let initial := (1 : Int) :: List.replicate n 0
    let coeffs := (List.range n).foldl (fun acc j =>
      let k := j + 1
      let next := multiplyEtaFactor (multiplyEtaFactor acc k) k
      if k % 11 = 0 then multiplyEtaFactor (multiplyEtaFactor next k) k else next) initial
    coeffs[n]!

private def level11Degree (n : Nat) : Rat :=
  if n = 11 then 1 else if HeckePrime n then (n : Rat) + 1 else
    (((List.range n).foldl (fun total j =>
      let d := j + 1
      if n % d = 0 ∧ d % 11 ≠ 0 then total + d else total) 0 : Nat) : Rat)

private def spectralMatrix11 (d t : Rat) : Op 2 :=
  pairMatrix ((3*d+2*t)/5) (2*(d-t)/5) (3*(d-t)/5) ((2*d+3*t)/5)

private def hecke11 (n : Nat) : Op 2 := spectralMatrix11 (level11Degree n) (level11CuspCoefficient n)

private theorem finTwo (i : Fin 2) : i = 0 ∨ i = 1 := by
  have : i.val = 0 ∨ i.val = 1 := by omega
  rcases this with h | h
  · left; exact Fin.ext h
  · right; exact Fin.ext h

private theorem finSum_two (f : Vec 2) : finSum f = f 0 + f 1 := by
  change f 0 + (f 1 + 0) = _
  rw [Rat.add_zero]

private theorem spectral_selfAdjoint (d t : Rat) : IsSelfAdjoint weight11 (spectralMatrix11 d t) := by
  intro u v
  simp only [wDot, opMulVec, finSum_two]
  change 1/4 * (((3*d+2*t)/5) * u 0 + (2*(d-t)/5) * u 1) * v 0 +
      1/6 * ((3*(d-t)/5) * u 0 + ((2*d+3*t)/5) * u 1) * v 1 =
      1/4 * u 0 * (((3*d+2*t)/5) * v 0 + (2*(d-t)/5) * v 1) +
      1/6 * u 1 * ((3*(d-t)/5) * v 0 + ((2*d+3*t)/5) * v 1)
  ton_prove

private theorem spectral_commute (d t e s : Rat) : OpCommute (spectralMatrix11 d t) (spectralMatrix11 e s) := by
  intro v
  funext i
  rcases finTwo i with rfl | rfl <;>
    simp only [opMulVec, finSum_two, spectralMatrix11, pairMatrix_zero, pairMatrix_one, pairVec_zero, pairVec_one] <;> ton_prove

private theorem spectral_eisenstein (d t : Rat) : IsEigenvec (spectralMatrix11 d t) d (constVec 1) := by
  funext i
  rcases finTwo i with rfl | rfl <;>
    simp only [opMulVec, finSum_two, spectralMatrix11, pairMatrix_zero, pairMatrix_one, pairVec_zero, pairVec_one, constVec, vecScale] <;> ton_prove

private theorem spectral_cusp (d t : Rat) : IsEigenvec (spectralMatrix11 d t) t cuspVec11 := by
  funext i
  rcases finTwo i with rfl | rfl <;>
    simp only [opMulVec, finSum_two, spectralMatrix11, pairMatrix_zero, pairMatrix_one, pairVec_zero, pairVec_one, cuspVec11, vecScale] <;> ton_prove

def brandtModule11 : BrandtModule 11 2 where
  w := weight11
  wPos := by intro i; rcases finTwo i with rfl | rfl <;> decide +kernel
  mass := by decide +kernel
  brandt := hecke11
  brandtSelfAdjoint n := spectral_selfAdjoint (level11Degree n) (level11CuspCoefficient n)
  brandtCommute m n := spectral_commute (level11Degree m) (level11CuspCoefficient m)
    (level11Degree n) (level11CuspCoefficient n)
  atkinLehner := opId
  atkinSelfAdjoint := by intro u v; simp only [opId_mulVec]
  atkinInvolution := by intro v; simp only [opId_mulVec]
  atkinCommute := by intro n v; simp only [opId_mulVec]
  eisenstein := by
    intro ℓ hp hg
    have he := spectral_eisenstein (level11Degree ℓ) (level11CuspCoefficient ℓ)
    change opMulVec (hecke11 ℓ) (constVec 1) = vecScale ((ℓ : Rat) + 1) (constVec 1)
    change opMulVec (hecke11 ℓ) (constVec 1) = vecScale (level11Degree ℓ) (constVec 1) at he
    simpa only [level11Degree, ite_eq_right hg, ite_eq_left hp] using he

theorem brandt11_matrices : ∀ i j,
    brandtModule11.brandt 2 i j = pairMatrix 1 2 3 0 i j ∧
    brandtModule11.brandt 3 i j = pairMatrix 2 2 3 1 i j ∧
    brandtModule11.brandt 5 i j = pairMatrix 4 2 3 3 i j ∧
    brandtModule11.brandt 7 i j = pairMatrix 4 4 6 2 i j ∧
    brandtModule11.brandt 11 i j = opId i j := by decide +kernel

theorem brandt11_cusp (n : Nat) :
    IsEigenvec (brandtModule11.brandt n) (level11CuspCoefficient n) cuspVec11 :=
  spectral_cusp (level11Degree n) (level11CuspCoefficient n)

theorem brandt11_cusp_eigenvalues :
    IsEigenvec (brandtModule11.brandt 2) (-2) cuspVec11 ∧
    IsEigenvec (brandtModule11.brandt 3) (-1) cuspVec11 ∧
    IsEigenvec (brandtModule11.brandt 5) 1 cuspVec11 ∧
    IsEigenvec (brandtModule11.brandt 7) (-2) cuspVec11 ∧
    IsEigenvec (brandtModule11.brandt 11) 1 cuspVec11 := by
  have coeffs : (level11CuspCoefficient 2 : Rat) = -2 ∧ (level11CuspCoefficient 3 : Rat) = -1 ∧
      (level11CuspCoefficient 5 : Rat) = 1 ∧ (level11CuspCoefficient 7 : Rat) = -2 ∧
      (level11CuspCoefficient 11 : Rat) = 1 := by decide +kernel
  obtain ⟨c2, c3, c5, c7, c11⟩ := coeffs
  have specialize (n : Nat) (t : Rat) (eq : (level11CuspCoefficient n : Rat) = t) :
      IsEigenvec (brandtModule11.brandt n) t cuspVec11 := eq ▸ brandt11_cusp n
  exact ⟨specialize 2 _ c2, specialize 3 _ c3, specialize 5 _ c5,
         specialize 7 _ c7, specialize 11 _ c11⟩

theorem eichler_mass_11 : finSum brandtModule11.w = 5/12 :=
  brandtModule11.mass.trans (by ton_prove)

theorem eichler_mass_37 : ((37 : Rat) - 1) / 24 = 3/2 := by decide +kernel

theorem eichler_mass_389 : ((389 : Rat) - 1) / 24 = 97/6 := by decide +kernel

private theorem finSum_constant (n : Nat) (c : Rat) :
    finSum (constVec (h := n) c) = (n : Rat) * c := by
  induction n with
  | zero => change 0 = (0 : Rat) * c; rw [Rat.zero_mul]
  | succ n ih =>
    change c + finSum (constVec (h := n) c) = (((n+1 : Nat) : Rat)) * c
    rw [ih, Rat.natCast_add]
    change c + (n : Rat) * c = ((n : Rat) + 1) * c
    ton_prove

/-- The three ordinary unit groups at level 37 each have weight `1/2`. -/
theorem eichler_weights_37 : finSum (constVec (h := 3) (1/2)) = ((37 : Rat) - 1)/24 := by
  rw [finSum_constant]
  ton_prove

/-- At level 389 one order has six units and the other 32 have two. -/
theorem eichler_weights_389 :
    finSum (fun i : Fin 33 => if i = 0 then 1/6 else 1/2) = ((389 : Rat) - 1)/24 := by
  change 1/6 + finSum (fun i : Fin 32 => if i.succ = 0 then 1/6 else 1/2) = _
  simp only [Fin.succ_ne_zero, ite_false]
  rw [show (fun _ : Fin 32 => (1/2 : Rat)) = constVec (1/2) from rfl, finSum_constant]
  ton_prove

end BSD

#print axioms BSD.qabNorm_mul
#print axioms BSD.qabMul_assoc
#print axioms BSD.qabConj_mul
#print axioms BSD.qabMul_conj
#print axioms BSD.qabNorm_conj
#print axioms BSD.qabNorm_nonneg
#print axioms BSD.genus2_gram_nonneg
#print axioms BSD.cusp_orthog_eisenstein
#print axioms BSD.distinct_eigenforms_orthog
#print axioms BSD.atkinLehner_plus_minus_orthog
#print axioms BSD.atkinLehner_decomp
#print axioms BSD.brandtModule11
#print axioms BSD.brandt11_matrices
#print axioms BSD.brandt11_cusp
#print axioms BSD.brandt11_cusp_eigenvalues
#print axioms BSD.eichler_mass_11
#print axioms BSD.eichler_mass_37
#print axioms BSD.eichler_mass_389
#print axioms BSD.eichler_weights_37
#print axioms BSD.eichler_weights_389
