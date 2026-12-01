import grh.RealComplex

/-! Local Artin induction for a cubic permutation character and analytic continuation
of its finite Euler-product identity. The arithmetic realization is an input. -/

set_option autoImplicit false

namespace RH.ERH.NonCM

open RH.GRH RH.GRH.Complex Lean.Grind Std

/-- Frobenius acting on the three cubic embeddings, in dihedral coordinates.
The rotation subgroup is the cyclic cubic extension of the quadratic resolvent. -/
inductive Frobenius where
  | one | r | rr | c | rc | rrc
  deriving DecidableEq, Repr

def action : Frobenius → Fin 3 → Fin 3
  | .one, x => x
  | .r, x => x + 1
  | .rr, x => x + 2
  | .c, x => -x
  | .rc, x => 1-x
  | .rrc, x => 2-x

/-- The order-three additive character is exchanged with its inverse by conjugation.
Every character pulled through a conjugation-invariant norm is invariant. -/
theorem cubicCharacter_not_norm {A : Type} (norm : Fin 3 → A)
    (conj : ∀ x, norm (-x) = norm x) (psi : A → Fin 3) :
    ¬ ∀ x, psi (norm x) = x := by
  intro h
  have e := (h (-(1 : Fin 3))).symm.trans ((congrArg psi (conj 1)).trans (h 1))
  exact (by decide : -(1 : Fin 3) ≠ 1) e

/-- Columns are the actions on the basis 1, ζ of the Eisenstein lattice,
where ζ² = −1−ζ. The reflection acts by complex conjugation. -/
structure Matrix2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def induced : Frobenius → Matrix2
  | .one => ⟨1,0,0,1⟩
  | .r   => ⟨0,-1,1,-1⟩
  | .rr  => ⟨-1,1,-1,0⟩
  | .c   => ⟨1,-1,0,-1⟩
  | .rc  => ⟨0,1,1,0⟩
  | .rrc => ⟨-1,0,-1,1⟩

def matrixMul (m n : Matrix2) : Matrix2 :=
  ⟨m.a*n.a+m.b*n.c, m.a*n.b+m.b*n.d, m.c*n.a+m.d*n.c, m.c*n.b+m.d*n.d⟩

@[ton_law] law dihedral_relations :
    matrixMul (induced .rr) (induced .r) = induced .one ∧
    matrixMul (induced .r) (induced .r) = induced .rr ∧
    matrixMul (induced .c) (induced .c) = induced .one ∧
    matrixMul (matrixMul (induced .c) (induced .r)) (induced .c) = induced .rr

/-- Send the three permuted basis vectors to 1, ζ, ζ² in the Eisenstein lattice.
Their sum is zero and the first two form its integral basis. -/
def rootVector : Fin 3 → Int × Int
  | 0 => (1,0)
  | 1 => (0,1)
  | _ => (-1,-1)

@[ton_law] theorem cubic_intertwining (g : Frobenius) (i : Fin 3) :
    rootVector (action g i) =
      ((induced g).a*(rootVector i).1+(induced g).b*(rootVector i).2,
       (induced g).c*(rootVector i).1+(induced g).d*(rootVector i).2) := by
  revert i
  cases g <;> decide

/-- Unramified cycle types and the two types of nontrivial inertia.
Transposition inertia has two orbits and trivial residual action on them.
Three-cycle or full inertia acts transitively. -/
inductive LocalType where
  | unramified (g : Frobenius)
  | inertiaTwo
  | transitiveInertia

def residueDegrees : LocalType → List Nat
  | .unramified .one => [1,1,1]
  | .unramified .r | .unramified .rr => [3]
  | .unramified .c | .unramified .rc | .unramified .rrc => [1,2]
  | .inertiaTwo => [1,1]
  | .transitiveInertia => [1]

def cubicPolynomial (t : LocalType) (X : Complex) : Complex :=
  ((residueDegrees t).map (fun f => 1-X^f)).prod

/-- det(1−Xg) on the inertia-invariant part of the induced character. -/
def heckePolynomial : LocalType → Complex → Complex
  | .unramified g, X =>
    (1-((induced g).a : Complex)*X)*(1-((induced g).d : Complex)*X) -
      ((induced g).b : Complex)*((induced g).c : Complex)*X*X
  | .inertiaTwo, X => 1-X
  | .transitiveInertia, _ => 1

@[ton_law] theorem cubic_local_induction (t : LocalType) (X : Complex) :
    cubicPolynomial t X = (1-X)*heckePolynomial t X := by
  cases t with
  | unramified g => cases g <;> simp [cubicPolynomial, residueDegrees, heckePolynomial, induced,
      Semiring.pow_succ, Semiring.pow_zero] <;> grind only
  | inertiaTwo | transitiveInertia =>
    simp [cubicPolynomial, residueDegrees, heckePolynomial, Semiring.pow_succ, Semiring.pow_zero] <;> grind only

/-- Partial Euler products over the same finite places, with multiplicities. -/
noncomputable def eulerPart (localPoly : Nat → Complex) (places : List Nat) : Complex :=
  (places.map fun p => (localPoly p)⁻¹).prod

@[ton_law] theorem cubic_finite_induction (t : Nat → LocalType) (X : Nat → Complex) (S : List Nat) :
    eulerPart (fun p => cubicPolynomial (t p) (X p)) S =
      eulerPart (fun p => 1-X p) S * eulerPart (fun p => heckePolynomial (t p) (X p)) S := by
  induction S with
  | nil => simp [eulerPart, Semiring.mul_one]
  | cons p ps ih =>
    simp only [eulerPart, List.map_cons, List.prod_cons] at ih ⊢
    rw [cubic_local_induction, Field.inv_mul, ih]
    grind only

/-- The three separate Euler realizations on Re(s)>1 and holomorphy of the
pole-cleared functions on Re(s)>1/2. In an arithmetic instance kZ and qZ are
(s−1) times the Dedekind and rational zeta functions. -/
structure CubicEulerRealization (kZ qZ rayL : Complex → Complex) where
  localType : Nat → LocalType
  places : Nat → List Nat
  variableAt : Complex → Nat → Complex
  cubicEuler (s) (_ : 1 < s.re) : SeqLimit (fun n => (s-1) *
    eulerPart (fun p => cubicPolynomial (localType p) (variableAt s p)) (places n)) (kZ s)
  rationalEuler (s) (_ : 1 < s.re) : SeqLimit (fun n => (s-1) *
    eulerPart (fun p => 1-variableAt s p) (places n)) (qZ s)
  rayEuler (s) (_ : 1 < s.re) : SeqLimit (fun n =>
    eulerPart (fun p => heckePolynomial (localType p) (variableAt s p)) (places n)) (rayL s)
  cubicHol : AnalyticOn kZ (fun s => 1/2 < s.re)
  rationalHol : AnalyticOn qZ (fun s => 1/2 < s.re)
  rayHol : AnalyticOn rayL (fun s => 1/2 < s.re)

theorem cubic_artin_factorization {kZ qZ rayL : Complex → Complex}
    (H : CubicEulerRealization kZ qZ rayL) (s : Complex) (hs : 1/2 < s.re) :
    kZ s = qZ s * rayL s := by
  have right (z : Complex) (hz : 1 < z.re) : kZ z = qZ z * rayL z := by
    have A := H.cubicEuler z hz
    simp only [cubic_finite_induction, ← Semiring.mul_assoc] at A
    exact A.unique ((H.rationalEuler z hz).mul (H.rayEuler z hz))
  let D := fun w => kZ w + (-1)*(qZ w*rayL w)
  have analytic : AnalyticOn D (fun w => 1/2 < w.re) := fun w hw =>
    (H.cubicHol w hw).add (((H.rationalHol w hw).mul (H.rayHol w hw)).mul_left (-1))
  have loc : LocallyZeroAt D (ofReal 2) := by
    refine ⟨1, by grind only, fun w near => ?_⟩
    have co := (coordinates_le_cNorm (w-ofReal 2)).1.1
    rw [sub_re, ofReal_re] at co
    dsimp [D]
    rw [right w (by grind only)]
    grind only
  have e := identity_on_halfPlane analytic (z := ofReal 2) (by rw [ofReal_re]; grind only) loc s hs
  dsimp [D] at e
  grind only

/-- A family of CM ray characters is represented by its pole-cleared L-functions. -/
def CMRayClassNonvanishingRightOfHalf {C : Type} (L : C → Complex → Complex) : Prop :=
  ∀ χ s, 1/2 < s.re → L χ s ≠ 0

theorem cubic_nonvanishing_of_cm_ray {C : Type} {L : C → Complex → Complex}
    {kZ qZ : Complex → Complex} (χ : C) (H : CubicEulerRealization kZ qZ (L χ))
    (hQ : ∀ s : Complex, 1/2 < s.re → qZ s ≠ 0)
    (hCM : CMRayClassNonvanishingRightOfHalf L) (s : Complex) (hs : 1/2 < s.re) : kZ s ≠ 0 := by
  rw [cubic_artin_factorization H s hs]
  intro h
  exact (Field.of_mul_eq_zero h).elim (hQ s hs) (hCM χ s hs)

/-- The defining cubic of the motivating example has no rational root:
the valuation of 2 has residue one modulo three. -/
theorem no_rational_cube_two (q : Rat) : q^3 ≠ 2 := by
  intro h
  have nq : q ≠ 0 := by intro z; rw [z] at h; grind only
  have prime : Near.IsPrime 2 := ⟨by decide, fun d hd => by
    have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
    have nz : d ≠ 0 := by intro z; simp [z] at hd
    omega⟩
  have v := Kernel.Ledger.padicValRat_pow prime nq 3
  rw [h] at v
  have two : Kernel.Ledger.padicValRat 2 2 = 1 := by decide +kernel
  rw [two] at v
  omega

/-- The power basis 1, α, α² with α³=2. -/
structure PureCubic where
  a : Rat
  b : Rat
  c : Rat
  deriving DecidableEq

namespace PureCubic

def add (x y : PureCubic) : PureCubic := ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩
def sub (x y : PureCubic) : PureCubic := ⟨x.a-y.a, x.b-y.b, x.c-y.c⟩
def mul (x y : PureCubic) : PureCubic :=
  ⟨x.a*y.a+2*(x.b*y.c+x.c*y.b), x.a*y.b+x.b*y.a+2*x.c*y.c, x.a*y.c+x.b*y.b+x.c*y.a⟩
def zero : PureCubic := ⟨0,0,0⟩
def alpha : PureCubic := ⟨0,1,0⟩

/-- In the splitting algebra represent u+ζv by the pair (u,v). -/
abbrev Split := PureCubic × PureCubic
def splitMul (x y : Split) : Split :=
  (sub (mul x.1 y.1) (mul x.2 y.2),
   sub (add (mul x.1 y.2) (mul x.2 y.1)) (mul x.2 y.2))
def conjugate (x : Split) : Split := (sub x.1 x.2, sub zero x.2)
def realEmbedding (x : PureCubic) : Split := (x,zero)
def rotatedEmbedding (x : PureCubic) : Split := (⟨x.a,0,-x.c⟩, ⟨0,x.b,-x.c⟩)

theorem rotated_mul (x y : PureCubic) :
    rotatedEmbedding (mul x y) = splitMul (rotatedEmbedding x) (rotatedEmbedding y) := by
  simp only [rotatedEmbedding, splitMul, add, sub, mul, Prod.mk.injEq, PureCubic.mk.injEq]
  grind only

theorem conjugate_mul (x y : Split) :
    conjugate (splitMul x y) = splitMul (conjugate x) (conjugate y) := by
  simp only [conjugate, splitMul, add, sub, mul, zero, Prod.mk.injEq, PureCubic.mk.injEq]
  grind only

/-- No common conjugate of α exists for the real and rotated embedding.
This gives an explicit central-conjugation obstruction inside the splitting algebra. -/
theorem alpha_no_common_conjugate :
    ¬ ∃ y : PureCubic, realEmbedding y = conjugate (realEmbedding alpha) ∧
      rotatedEmbedding y = conjugate (rotatedEmbedding alpha) := by
  rintro ⟨y, real, rotated⟩
  have ey : y=alpha := by
    have e := congrArg Prod.fst real
    change y = ⟨0-0,1-0,0-0⟩ at e
    rw [e]
    simp only [alpha, PureCubic.mk.injEq]
    grind only
  subst y
  have impossible := congrArg (fun b : Split => b.2.b) rotated
  change (1 : Rat) = 0-1 at impossible
  grind only

end PureCubic

/-- All three unramified cycle types are visible among the good primes
5, 7 and 31. These computations count roots of the actual cubic modulo p. -/
def rootsMod (p : Nat) : List Nat := (List.range p).filter fun a => a^3 % p == 2%p

law cubic_good_prime_examples :
    rootsMod 5 = [3] ∧ rootsMod 7 = [] ∧ rootsMod 31 = [4,7,20]

end RH.ERH.NonCM
