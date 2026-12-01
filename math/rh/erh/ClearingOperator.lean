import grh.CongruenceFrame

/-! Finite lattice model of the integral clearing endomorphism in ERH's
`New.Selmer.DenominatorLe`. The ambient and test lattices have integral
coordinates, and their pairing is given by integral diagonal weights. -/

set_option autoImplicit false

namespace RH.ERH.ClearingOperator
open Lean.Grind Std Kernel Kernel.Operators Kernel.Ledger
attribute [local instance] Max.leftLeaningOfLE

variable {K F : Type} [Scalar K] [Scalar F] (v : UltrametricNorm K F)
variable {k h : Nat}

def IntegralVec {n : Nat} (x : VecOver K n) : Prop := ∀ i, v.norm (x i) ≤ 1

private law integral_mul {x y : K} (hx : v.norm x ≤ 1) (hy : v.norm y ≤ 1) :
    v.norm (x*y) ≤ 1

private theorem integral_sum {n : Nat} (x : VecOver K n) (hx : IntegralVec v x) :
    v.norm (finSum x) ≤ 1 := by
  induction n with
  | zero => change v.norm 0 ≤ 1; rw [v.norm_zero]; grind only
  | succ n ih =>
    exact le_trans (v.norm_add_le_max ..)
      (max_le_iff.mpr ⟨hx 0, ih (fun i => x i.succ) (fun i => hx i.succ)⟩)

theorem integral_pairing (w a b : VecOver K h) (hw : IntegralVec v w)
    (ha : IntegralVec v a) (hb : IntegralVec v b) : v.norm (wDot w a b) ≤ 1 :=
  integral_sum v _ (fun i => integral_mul v (integral_mul v (hw i) (ha i)) (hb i))

/-- Apply Λ to the coordinates of the projected vector, then include the result
in the ambient space. This presents an endomorphism on the projection space. -/
def cleared (w : VecOver K h) (u : Fin k → VecOver K h) (Λ : OpOver K k)
    (y : VecOver K h) : VecOver K h :=
  frameProjection w u (opComp Λ (opInverse (gram w u))) y

/-- In an integral model, the clearing endomorphism must both return the
projection to the ambient lattice and pass every integral pairing test. -/
def Clears (w : VecOver K h) (u : Fin k → VecOver K h) (Λ : OpOver K k) : Prop :=
  ∀ y : VecOver K h, IntegralVec v y →
    IntegralVec v (cleared w u Λ y) ∧
      ∀ z : VecOver K h, IntegralVec v z → v.norm (wDot w z (cleared w u Λ y)) ≤ 1

/-- Multiplicative version of the source determinant threshold exp(−d r β).
The scalar t measures a lower bound on the norm of the clearing determinant. -/
def DenominatorLe (w : VecOver K h) (u : Fin k → VecOver K h) (t : F) : Prop :=
  ∃ Λ : OpOver K k, t ≤ v.norm (opDet Λ) ∧ Clears v w u Λ

/-- G times the coordinates of a projected test vector is exactly the column
of raw pairings with the frame. -/
@[ton_fold] theorem gram_clears_coordinates (w : VecOver K h) (u : Fin k → VecOver K h)
    (regular : opDet (gram w u) ≠ 0) (y : VecOver K h) :
    opMulVec (gram w u) (frameCoordinates w u (opInverse (gram w u)) y) =
      fun i => wDot w (u i) y := by
  unfold frameCoordinates
  rw [← opComp_mulVec,opComp_inverse _ regular,opId_mulVec]

@[ton_fold] theorem cleared_by_gram (w : VecOver K h) (u : Fin k → VecOver K h)
    (regular : opDet (gram w u) ≠ 0) (y : VecOver K h) :
    cleared w u (gram w u) y = linearCombination (fun i => wDot w (u i) y) u := by
  simp only [cleared,frameProjection,frameCoordinates,opComp_inverse _ regular,opId_mulVec]

theorem gram_clears (w : VecOver K h) (u : Fin k → VecOver K h)
    (regular : opDet (gram w u) ≠ 0) (hw : IntegralVec v w) (hu : ∀ i, IntegralVec v (u i)) :
    Clears v w u (gram w u) := by
  intro y hy
  rw [cleared_by_gram w u regular]
  have image : IntegralVec v (linearCombination (fun i => wDot w (u i) y) u) := fun j =>
    integral_sum v _ (fun i => integral_mul v (integral_pairing v w _ _ hw (hu i) hy) (hu i j))
  exact ⟨image, fun z hz => integral_pairing v w _ _ hw hz image⟩

/-- Working in frame coordinates charges one factor |det G|, regardless of k. -/
theorem denominatorLe_of_discriminant (w : VecOver K h) (u : Fin k → VecOver K h)
    (regular : opDet (gram w u) ≠ 0) (hw : IntegralVec v w) (hu : ∀ i, IntegralVec v (u i))
    {t : F} (budget : t ≤ v.norm (opDet (gram w u))) : DenominatorLe v w u t :=
  ⟨gram w u,budget,gram_clears v w u regular hw hu⟩

/-- With an arbitrary clearing endomorphism inserted, the full projected
test minor acquires its determinant exactly once in the numerator. -/
theorem cleared_minor_balance (w : VecOver K h) (u y z : Fin k → VecOver K h)
    (Λ : OpOver K k) (regular : opDet (gram w u) ≠ 0) :
    opDet (gram w u) *
      opDet (projectedPairing w u y z (opComp Λ (opInverse (gram w u)))) =
      opDet Λ * opDet (crossGram w y u) * opDet (crossGram w z u) := by
  have eq := congrArg opDet (opComp_inverse _ regular)
  rw [opDet_comp,opDet_id] at eq
  rw [projectedPairing_factor,opDet_comp,opDet_comp,opDet_comp,opDet_transpose]
  grind only

/-- A pair of integral full-rank test families with unit mixed determinants
forces every clearing endomorphism to pay at least the Gram discriminant loss. -/
theorem clears_det_le_discriminant (w : VecOver K h) (u y z : Fin k → VecOver K h)
    (regular : opDet (gram w u) ≠ 0) (iy : ∀ i, IntegralVec v (y i)) (iz : ∀ i, IntegralVec v (z i))
    (uy : v.norm (opDet (crossGram w y u)) = 1) (uz : v.norm (opDet (crossGram w z u)) = 1)
    {Λ : OpOver K k} (clear : Clears v w u Λ) : v.norm (opDet Λ) ≤ v.norm (opDet (gram w u)) := by
  have eq := congrArg v.norm (cleared_minor_balance w u y z Λ regular)
  rw [v.norm_mul, v.norm_mul, v.norm_mul, uy, uz, Semiring.mul_one, Semiring.mul_one] at eq
  rw [← eq]
  have integral := v.opDet_le_one (projectedPairing w u y z (opComp Λ (opInverse (gram w u))))
    (fun i j => (clear (z j) (iz j)).2 (y i) (iy i))
  simpa only [Semiring.mul_one] using
    OrderedRing.mul_le_mul_of_nonneg_left integral (v.norm_nonneg (opDet (gram w u)))

/-- Under the unit tests, |det G| is the optimal attainable lower threshold. -/
theorem denominatorLe_iff_of_unit_tests (w : VecOver K h) (u y z : Fin k → VecOver K h)
    (regular : opDet (gram w u) ≠ 0) (hw : IntegralVec v w) (hu : ∀ i, IntegralVec v (u i))
    (iy : ∀ i, IntegralVec v (y i)) (iz : ∀ i, IntegralVec v (z i))
    (uy : v.norm (opDet (crossGram w y u)) = 1) (uz : v.norm (opDet (crossGram w z u)) = 1)
    (t : F) : DenominatorLe v w u t ↔ t ≤ v.norm (opDet (gram w u)) :=
  ⟨fun ⟨_,bound,clear⟩ => le_trans bound (clears_det_le_discriminant v w u y z regular iy iz uy uz clear),
   denominatorLe_of_discriminant v w u regular hw hu⟩

/-- Rational p-integral lattices give the advertised clearing witness at every
prime, with the actual local discriminant as its determinant norm. -/
theorem rat_prime_clearing (p : Nat) (hp : Near.IsPrime p) (w : Vec h) (u : Fin k → Vec h)
    (regular : opDet (gram w u) ≠ 0) (hw : ∀ j, primeNorm p (w j) ≤ 1)
    (hu : ∀ i j, primeNorm p (u i j) ≤ 1) :
    DenominatorLe (padicNorm p hp) w u (primeNorm p (opDet (gram w u))) :=
  denominatorLe_of_discriminant (padicNorm p hp) w u regular hw hu (le_refl _)


open RH.GRH.CongruenceFrame in
/-- Every odd prime has definite integral quaternion lines on which even an
optimally chosen clearing endomorphism misses the prescribed threshold p^(−n). -/
theorem no_uniform_hurwitz_clearing (p : Nat) (hp : Near.IsPrime p) (odd : p%2=1) (n : Nat) :
    ∃ q : QuatZ, 0 < Near.qNorm2 q ∧
      ¬ DenominatorLe (padicNorm p hp) weight (latticeLine q) ((p^n : Nat) : Rat)⁻¹ := by
  obtain ⟨q,pos,unit,loss⟩ := (unbounded_compression_at_odd_prime p hp odd).2 n
  have nw : q.w ≠ 0 := fun e => unit (e ▸ Int.dvd_zero _)
  have nwQ : (q.w : Rat) ≠ 0 := by exact_mod_cast nw
  have nN : Near.qNorm2 q ≠ 0 := Int.ne_of_gt pos
  have nNQ : ((Near.qNorm2 q : Int) : Rat) ≠ 0 := by exact_mod_cast nN
  have valw : padicValInt p q.w = 0 := padicValNat_of_not_dvd (mt Int.ofNat_dvd_left.mpr unit)
  have unitAxis : primeNorm p (opDet (crossGram weight axis (latticeLine q))) = 1 := by
    rw [line_pairing,primeNorm_intCast nw,valw,Nat.pow_zero]; exact Field.inv_one
  rw [compressed_axis_det q nN,padicValRat_div hp (mt (Field.of_pow_eq_zero _ _) nwQ) nNQ,
    padicValRat_pow hp nwQ] at loss
  simp [padicValRat,valw] at loss
  have integral (r : QuatZ) : ∀ i, IntegralVec (padicNorm p hp) (latticeLine r i) := by
    intro i j
    unfold latticeLine
    split <;> exact (padicNorm p hp).norm_int_le_one _
  have weightInt : IntegralVec (padicNorm p hp) weight := fun _ =>
    le_of_eq (padicNorm p hp).norm_one
  refine ⟨q,pos,fun h => ?_⟩
  have bound := (denominatorLe_iff_of_unit_tests (padicNorm p hp) weight (latticeLine q) axis axis
    (line_discriminant q ▸ nNQ) weightInt (integral q) (integral _) (integral _) unitAxis unitAxis _).mp h
  change _ ≤ primeNorm p (opDet (gram weight (latticeLine q))) at bound
  rw [line_discriminant,primeNorm_intCast nN] at bound
  have ppos : 0 < p := by have := hp.1; omega
  have hpows := Nat.pow_lt_pow_right (by have := hp.1; omega : 1 < p)
    (show n < padicValInt p (Near.qNorm2 q) by omega)
  have hpos (m : Nat) : 0 < ((p^m : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.pow_pos ppos)
  have upper := Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt (hpos (padicValInt p (Near.qNorm2 q))))
  rw [Field.inv_mul_cancel (Rat.ne_of_gt (hpos (padicValInt p (Near.qNorm2 q))))] at upper
  have le := Rat.mul_le_mul_of_nonneg_left upper (Rat.le_of_lt (hpos n))
  rw [← Rat.mul_assoc,Field.mul_inv_cancel (Rat.ne_of_gt (hpos n)),Rat.one_mul,Rat.mul_one] at le
  exact Nat.not_le_of_lt hpows (Rat.natCast_le_natCast.mp le)

#print axioms no_uniform_hurwitz_clearing
#print axioms gram_clears
#print axioms denominatorLe_iff_of_unit_tests
#print axioms rat_prime_clearing

end RH.ERH.ClearingOperator
