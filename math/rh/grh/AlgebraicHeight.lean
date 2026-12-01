import grh.Arithmetic

/-! Product-formula descent for an auxiliary algebraic scalar. Count all d
embeddings at each rational place, including repeated local absolute values.
No global product formula for the extension is assumed. -/

set_option autoImplicit false
namespace RH.GRH.AlgebraicHeight
open Lean.Grind Std Kernel.Operators

/-- The matrices represent multiplication on a rational basis of size d.
In a field, a nonzero element acts by an invertible matrix. -/
structure RegularModel (A : Type) (d : Nat) where
  (zero one : A)
  mul : A → A → A
  matrix : A → OpOver Rat d
  positiveDegree : 0 < d
  matrix_one : matrix one = opId
  matrix_mul : ∀ x y, matrix (mul x y) = opComp (matrix x) (matrix y)
  leftInverse : ∀ x, x ≠ zero → ∃ xi, mul xi x = one
  mul_one : ∀ x, mul x one = x

variable {A : Type} {d : Nat}

def RegularModel.norm (R : RegularModel A d) (x : A) : Rat := opDet (R.matrix x)

@[ton_fold] theorem RegularModel.norm_one (R : RegularModel A d) : R.norm R.one = 1 := by
  rw [RegularModel.norm,R.matrix_one,opDet_id]

@[ton_fold] theorem RegularModel.norm_mul (R : RegularModel A d) (x y : A) :
    R.norm (R.mul x y) = R.norm x * R.norm y := by
  rw [RegularModel.norm,R.matrix_mul,opDet_comp]; rfl

theorem RegularModel.norm_nonzero (R : RegularModel A d) {x : A} (hx : x ≠ R.zero) : R.norm x ≠ 0 := by
  obtain ⟨xi,hi⟩ := R.leftInverse x hx
  have eq := congrArg R.norm hi
  rw [R.norm_mul,R.norm_one] at eq
  intro zero
  rw [zero,Rat.mul_zero] at eq
  exact (by decide : (0:Rat) ≠ 1) eq

inductive Place where
  | arch
  | finite (p : Nat) (hp : Near.IsPrime p)

noncomputable def Place.rationalAbs : Place → Rat → Real
  | .arch, q => Real.abs (Real.ofRat q)
  | .finite p _, q => padicNorm p q

theorem Place.positive (v : Place) {q : Rat} (hq : q ≠ 0) : 0 < v.rationalAbs q := by
  cases v with
  | arch =>
    have hn : Real.ofRat q ≠ 0 := fun h => hq (Real.ofRat_inj.mp h)
    change 0 < Real.abs (Real.ofRat q)
    unfold Real.abs
    split <;> grind only
  | finite p hp => exact (Real.ofRat_lt_ofRat _ _).mpr (Kernel.Ledger.primeNorm_pos hp hq)

/-- The absolute values of the d conjugates at a single place. Identification
of their product with the rational determinant norm is local input. -/
structure ConjugatePlace (R : RegularModel A d) (v : Place) where
  value : Fin d → A → Real
  nonnegative : ∀ i x, 0 ≤ value i x
  conjugateProduct : ∀ x, ((List.finRange d).map (fun i => value i x)).prod = v.rationalAbs (R.norm x)

private theorem sum_log {I : Type} (xs : List I) (f : I → Real) (hn : ∀ i, 0 ≤ f i)
    (hp : 0 < (xs.map f).prod) :
    Real.log (xs.map f).prod = listSum (fun i => Real.log (f i)) xs := by
  induction xs with
  | nil => exact Real.log_one
  | cons x xs ih =>
    change 0 < f x * (xs.map f).prod at hp
    have left : 0 < f x := by
      have := hn x; apply Classical.byContradiction; intro no
      have zero : f x = 0 := by grind only
      rw [zero,Semiring.zero_mul] at hp; grind only
    have right : 0 < (xs.map f).prod := by
      apply Classical.byContradiction; intro no
      have m := OrderedRing.mul_le_mul_of_nonneg_left (show (xs.map f).prod ≤ 0 by grind only) (hn x)
      rw [Semiring.mul_zero] at m; grind only
    change Real.log (f x * (xs.map f).prod) = Real.log (f x) + _
    rw [Real.log_mul left right, ih right]

/-- The sum of the d individual log-postings is the posting of the rational
norm, before any bound on a conjugate is imposed. -/
theorem conjugate_log_sum {R : RegularModel A d} {v : Place} (V : ConjugatePlace R v)
    {x : A} (hx : x ≠ R.zero) :
    listSum (fun i => Real.log (V.value i x)) (List.finRange d) = Real.log (v.rationalAbs (R.norm x)) := by
  have h := V.conjugateProduct x
  rw [← h]
  exact (sum_log _ _ (fun i => V.nonnegative i x) (h ▸ v.positive (R.norm_nonzero hx))).symm

/-- Sum over all embeddings at p, with value zero at nonprime indices. -/
noncomputable def finiteLogSum {R : RegularModel A d} (P : ∀ v, ConjugatePlace R v) (x : A) (p : Nat) : Real := by
  classical
  exact if hp : Near.IsPrime p then listSum (fun i => Real.log ((P (.finite p hp)).value i x)) (List.finRange d) else 0

/-- The global sum over archimedean and finite embeddings vanishes as soon
as the finite cutoff contains the rational norm numerator and denominator. -/
theorem conjugate_product_formula {R : RegularModel A d} (P : ∀ v, ConjugatePlace R v)
    {x : A} (hx : x ≠ R.zero) {M : Nat} (hM : max (R.norm x).num.natAbs (R.norm x).den < M) :
    listSum (fun i => Real.log ((P .arch).value i x)) (List.finRange d) +
      listSum (finiteLogSum P x) (primesBelow M) = 0 := by
  rw [conjugate_log_sum (P .arch) hx]
  have changePlaces : listSum (finiteLogSum P x) (primesBelow M) =
      listSum (fun p => Real.log (padicNorm p (R.norm x))) (primesBelow M) := by
    apply listSum_congr_on
    intro p hp
    have prime := (mem_primesBelow.mp hp).2
    rw [finiteLogSum,dite_eq_left prime]
    exact conjugate_log_sum (P (.finite p prime)) hx
  rw [changePlaces]
  exact log_product_formula (R.norm_nonzero hx) hM

/-- A uniform bound on all conjugates bounds the averaged logarithm of the
rational determinant norm at this place. -/
theorem averaged_norm_bound {R : RegularModel A d} {v : Place} (V : ConjugatePlace R v)
    {x : A} (hx : x ≠ R.zero) {b : Real} (bound : ∀ i, V.value i x ≤ Real.exp b) :
    Real.log (v.rationalAbs (R.norm x)) / (d : Real) ≤ b := by
  have pos := v.positive (R.norm_nonzero hx)
  have product := V.conjugateProduct x
  have eq := sum_log (List.finRange d) (fun i => V.value i x) (fun i => V.nonnegative i x) (product ▸ pos)
  rw [product] at eq
  have each (i : Fin d) : 0 < V.value i x := by
    have nn := V.nonnegative i x
    apply Classical.byContradiction
    intro no
    have zero : V.value i x = 0 := by grind only
    have member : (0:Real) ∈ (List.finRange d).map (fun j => V.value j x) :=
      List.mem_map.mpr ⟨i,List.mem_finRange _,zero⟩
    have vanish {L : List Real} (h : (0:Real) ∈ L) : L.prod = 0 := by
      induction L with
      | nil => contradiction
      | cons y ys ih =>
        rcases List.mem_cons.mp h with rfl | rest
        · exact Semiring.zero_mul _
        · rw [List.prod_cons,ih rest,Semiring.mul_zero]
    rw [← product,vanish member] at pos
    grind only
  have upper := listSum_mono (List.finRange d) (g := fun _ => b) (fun i _ => by
    have h := Real.log_mono_positive (each i) (bound i)
    rwa [Real.log_exp] at h)
  rw [← eq,listSum_const,List.length_finRange] at upper
  have dp : 0 < (d:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr R.positiveDegree)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right dp).mp
  rw [Field.div_mul_cancel (Preorder.ne_of_gt dp),CommSemiring.mul_comm b]
  exact upper

/-- The place-indexed family may use a different algebra element at each
embedding. The auxiliary scalar H is the same at every embedding and place. -/
def HeightLe {R : RegularModel A d} (P : ∀ v, ConjugatePlace R v)
    (c : Real) (y : ∀ p : Nat, Near.IsPrime p → Fin d → A) : Prop :=
  ∃ H : A, H ≠ R.zero ∧ ∃ (a : Real) (e : Nat → Real) (start : Nat),
    (∀ i, (P .arch).value i H ≤ Real.exp a) ∧
    (∀ p hp i, (P (.finite p hp)).value i (R.mul H (y p hp i)) ≤ Real.exp (e p)) ∧
    ∀ M, start ≤ M → a + listSum e (primesBelow M) ≤ c

/-- The nonzero rational norm has a product formula. Average over the d
conjugates, combine the uniform bounds above each place, and clear d. -/
theorem HeightLe.nonneg {R : RegularModel A d} {P : ∀ v, ConjugatePlace R v} {c : Real}
    (h : HeightLe P c (fun _ _ _ => R.one)) : 0 ≤ c := by
  obtain ⟨H,nz,a,e,start,arch,finite,cost⟩ := h
  let N := R.norm H
  let M := max start (max N.num.natAbs N.den + 1)
  have pf := log_product_formula (M := M) (R.norm_nonzero nz) (by change max N.num.natAbs N.den < M; dsimp [M]; omega)
  have dp : 0 < (d:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr R.positiveDegree)
  have post (v : Place) (b : Real) (h : ∀ i, (P v).value i H ≤ Real.exp b) :
      Real.log (v.rationalAbs N) ≤ (d:Real)*b := by
    have bnd := OrderedRing.mul_le_mul_of_nonneg_right (averaged_norm_bound (P v) nz h) (Preorder.le_of_lt dp)
    rw [Field.div_mul_cancel (Preorder.ne_of_gt dp)] at bnd
    change Real.log (v.rationalAbs N) ≤ _
    rw [CommSemiring.mul_comm]; exact bnd
  have ha := post .arch a arch
  change Real.log (Real.abs (Real.ofRat N)) ≤ _ at ha
  have hp : ∀ p ∈ primesBelow M, Real.log (padicNorm p N) ≤ (d:Real)*e p := by
    intro p hm
    have prime := (mem_primesBelow.mp hm).2
    exact post (.finite p prime) (e p) (fun i => by simpa only [R.mul_one] using finite p prime i)
  have hs := listSum_mono (primesBelow M) hp
  rw [listSum_scale] at hs
  have lim := OrderedRing.mul_le_mul_of_nonneg_left (cost M (by dsimp [M]; omega)) (Preorder.le_of_lt dp)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left dp).mp
  change Real.log (Real.abs (Real.ofRat N)) + listSum (fun p => Real.log (padicNorm p N)) (primesBelow M) = 0 at pf
  grind only

/-- Rational coordinates on the algebra ℚ[i] with the basis (1,i). -/
@[ext] structure Gaussian where
  (a b : Rat)

namespace Gaussian

def mul (x y : Gaussian) : Gaussian := ⟨x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a⟩
def matrix (x : Gaussian) : Op 2 :=
  fun i j => if i = 0 then (if j = 0 then x.a else -x.b) else (if j = 0 then x.b else x.a)

/-- Applying this matrix to (c,d) gives the two coordinates of x(c+di). -/
theorem matrix_action (x y : Gaussian) :
    opMulVec (matrix x) (fun i : Fin 2 => if i=0 then y.a else y.b) =
      fun i => if i=0 then (mul x y).a else (mul x y).b := by
  funext i
  have cases2 (j : Fin 2) : j=0 ∨ j=1 := by omega
  rcases cases2 i with rfl|rfl <;> simp [opMulVec,finSum,matrix,mul] <;> grind only

theorem matrix_mul (x y : Gaussian) : matrix (mul x y) = opComp (matrix x) (matrix y) := by
  funext i j
  have cases2 (t : Fin 2) : t=0 ∨ t=1 := by omega
  rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;>
    simp [opComp,finSum,matrix,mul] <;> grind only

def model : RegularModel Gaussian 2 where
  zero := ⟨0,0⟩
  one := ⟨1,0⟩
  mul := mul
  matrix := matrix
  positiveDegree := by decide
  matrix_one := by
    funext i j
    have cases2 (t : Fin 2) : t=0 ∨ t=1 := by omega
    rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;> decide
  matrix_mul := matrix_mul
  leftInverse x hx := by
    let N := x.a*x.a+x.b*x.b
    have hn : N ≠ 0 := by
      intro z
      change x.a*x.a+x.b*x.b = 0 at z
      have aa := OrderedRing.sq_nonneg (a := x.a)
      have bb := OrderedRing.sq_nonneg (a := x.b)
      apply hx
      apply Gaussian.ext
      · by_cases h : x.a=0
        · exact h
        · have := OrderedRing.sq_pos h; grind only
      · by_cases h : x.b=0
        · exact h
        · have := OrderedRing.sq_pos h; grind only
    refine ⟨⟨x.a/N,-x.b/N⟩,?_⟩
    have cancel := Field.mul_inv_cancel hn
    change (x.a*x.a+x.b*x.b)*N⁻¹=1 at cancel
    apply Gaussian.ext <;> simp only [mul,Field.div_eq_mul_inv] <;> grind only
  mul_one x := by apply Gaussian.ext <;> simp [mul] <;> grind only

@[ton_fold] theorem norm_eq (x : Gaussian) : model.norm x = x.a*x.a+x.b*x.b := by
  change opDet (matrix x) = _
  rw [opDet_two_dim]; simp [matrix]; grind only

/-- Evaluation at a root of −1. The two conjugates use opposite choices of
that root, and their product is independent of the extension field. -/
structure RootAt (v : Place) (B : Type) [Field B] where
  embed : Rat → B
  add : ∀ a b, embed (a+b) = embed a + embed b
  mul : ∀ a b, embed (a*b) = embed a * embed b
  root : B
  rootSquare : root*root = -1
  size : B → Real
  size_nonneg : ∀ z, 0 ≤ size z
  size_mul : ∀ z w, size (z*w) = size z * size w
  restrict : ∀ q, size (embed q) = v.rationalAbs q

def positiveEmbedding {v : Place} {B : Type} [Field B] (U : RootAt v B) (x : Gaussian) : B :=
  U.embed x.a + U.root*U.embed x.b

def negativeEmbedding {v : Place} {B : Type} [Field B] (U : RootAt v B) (x : Gaussian) : B :=
  U.embed x.a - U.root*U.embed x.b

theorem conjugate_product {v : Place} {B : Type} [Field B] (U : RootAt v B) (x : Gaussian) :
    positiveEmbedding U x * negativeEmbedding U x = U.embed (model.norm x) := by
  simp only [positiveEmbedding,negativeEmbedding,norm_eq,U.add,U.mul]
  have root := U.rootSquare
  grind only

/-- Multiplicativity of a local size and its rational restriction suffice to
derive the conjugate-product identity for this quadratic algebra. -/
noncomputable def conjugates {v : Place} {B : Type} [Field B] (U : RootAt v B) :
    ConjugatePlace model v where
  value i x := U.size (if i=0 then positiveEmbedding U x else negativeEmbedding U x)
  nonnegative i x := U.size_nonneg _
  conjugateProduct x := by
    change U.size (positiveEmbedding U x) * (U.size (negativeEmbedding U x) * 1) = _
    rw [Semiring.mul_one,←U.size_mul,conjugate_product,U.restrict]

/-- The actual pair of archimedean embeddings of ℚ(i) into the Phase 1 complex field. -/
noncomputable def archRoot : RootAt .arch Complex where
  embed q := Complex.ofReal (Real.ofRat q)
  add a b := by rw [Real.ofRat_add,Complex.ofReal_add]
  mul a b := by rw [Real.ofRat_mul,Complex.ofReal_mul]
  root := Complex.I
  rootSquare := by apply Complex.ext <;> simp [Complex.I] <;> grind only
  size := Complex.cNorm
  size_nonneg := Complex.cNorm_nonneg
  size_mul := Complex.cNorm_mul
  restrict := fun q => Complex.cNorm_ofReal _

/-- Only the local arithmetic realization remains to be chosen at p. All finite
conjugate-product identities follow from a root and an extension of |·|_p. -/
noncomputable def places (finite : ∀ p : Nat, ∀ hp : Near.IsPrime p, ConjugatePlace model (.finite p hp)) :
    ∀ v, ConjugatePlace model v
  | .arch => conjugates archRoot
  | .finite p hp => finite p hp

#print axioms matrix_action
#print axioms norm_eq
#print axioms conjugate_product
#print axioms archRoot
#print axioms conjugate_product_formula
#print axioms HeightLe.nonneg
end Gaussian
end RH.GRH.AlgebraicHeight
