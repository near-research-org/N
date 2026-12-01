import Kernel.Ledger

/-! Weighted rational frames model the definite, scalar-valued part of the
Rallis pairing. These identities concern the projection appearing in the
finite-dimensional determinant, before any automorphic realization. -/

set_option autoImplicit false
namespace RH.GRH.CongruenceFrame

open Lean.Grind Kernel Kernel.Operators Kernel.Ledger

variable {F : Type} [Scalar F] {h k : Nat}

/-- When the auxiliary generators are in the projection frame, their mixed
Gram matrix factors through the Gram matrix of that frame. -/
@[ton_fold] theorem crossGram_in_span (w : VecOver F h) (u : Fin k → VecOver F h)
    (C : OpOver F k) : crossGram w (frameChange C u) u = opComp C (gram w u) := by
  funext i j
  exact wDot_linearCombination_left w (C i) u (u j)

/-- For equal-sized frames, containment of the generating vectors in the
projected space removes the projection loss, even for singular generators. -/
law compressed_det_in_span (w : VecOver F h) (u : Fin k → VecOver F h) (C : OpOver F k)
    (hu : opDet (gram w u) ≠ 0) :
    opDet (compressedGramOp w u (frameChange C u) (opInverse (gram w u))) =
      opDet (gram w (frameChange C u))

/-- Coordinates of an integral quaternion in the four-square lattice. -/
def latticeLine (q : QuatZ) : Fin 1 → Vec 4 := fun _ i =>
  match i.val with
  | 0 => q.w
  | 1 => q.x
  | 2 => q.y
  | _ => q.z

/-- The ordinary Euclidean form on the four coordinates. -/
abbrev weight : Vec 4 := fun _ => 1

/-- The auxiliary generator is the real quaternion unit. -/
abbrev axis : Fin 1 → Vec 4 := latticeLine ⟨1, 0, 0, 0⟩

@[ton_fold] theorem line_discriminant (q : QuatZ) :
    opDet (gram weight (latticeLine q)) = ((Near.qNorm2 q : Int) : Rat) := by
  rw [opDet_one_dim]
  change 1 * (q.w : Rat) * q.w + (1 * (q.x : Rat) * q.x +
    (1 * (q.y : Rat) * q.y + (1 * (q.z : Rat) * q.z + 0))) = _
  simp only [Near.qNorm2, Near.qDot, Rat.intCast_add, Rat.intCast_mul]
  grind only

@[ton_fold] theorem line_pairing (q : QuatZ) :
    opDet (crossGram weight axis (latticeLine q)) = (q.w : Rat) := by
  rw [opDet_one_dim]
  change 1 * 1 * (q.w : Rat) + (1 * 0 * q.x + (1 * 0 * q.y + (1 * 0 * q.z + 0))) = _
  grind only

/-- The projection denominator is the line discriminant divided out of the
squared mixed pairing. This identity also covers a zero mixed pairing. -/
theorem compressed_axis_det (q : QuatZ) (hq : Near.qNorm2 q ≠ 0) :
    opDet (compressedGramOp weight (latticeLine q) axis (opInverse (gram weight (latticeLine q)))) =
      (q.w : Rat)^2 / ((Near.qNorm2 q : Int) : Rat) := by
  have hn : ((Near.qNorm2 q : Int) : Rat) ≠ 0 := by exact_mod_cast hq
  have e := compressedGramOp_det_of_nonzero weight (latticeLine q) axis (line_discriminant q ▸ hn)
  rw [line_discriminant, line_pairing] at e
  rw [Field.div_eq_mul_inv, ← e]
  grind only [Field.mul_inv_cancel hn]

/-- The direct Gram of the fixed generator is one. At every odd prime, the
compressed determinant on integral lines in the same positive definite space
has valuations tending to minus infinity. The generator pairs with each line
by a local unit, so separation holds. -/
theorem unbounded_compression_at_odd_prime (p : Nat) (hp : Near.IsPrime p) (odd : p % 2 = 1) :
    opDet (gram weight axis) = 1 ∧ ∀ n : Nat, ∃ q : QuatZ,
      0 < Near.qNorm2 q ∧ ¬ (p : Int) ∣ q.w ∧
      padicValRat p (opDet (compressedGramOp weight (latticeLine q) axis
        (opInverse (gram weight (latticeLine q))))) ≤ -((n + 1 : Nat) : Int) := by
  refine ⟨by rw [line_discriminant]; decide, ?_⟩
  obtain ⟨x, y, w, _, tower⟩ := quat_collapse_odd_prime_tower p hp odd
  intro n
  obtain ⟨residue, divides, _⟩ := tower n
  let q : QuatZ := ⟨w n, x, y, 0⟩
  have unit : ¬ (p : Int) ∣ q.w := by
    intro hd
    have h := Int.dvd_sub hd residue
    change (p : Int) ∣ w n - (w n - 1) at h
    rw [show w n - (w n - 1) = 1 by omega] at h
    have := Int.le_of_dvd (by decide : (0 : Int) < 1) h
    have := hp.1
    omega
  have wn : q.w ≠ 0 := fun e => unit (e ▸ Int.dvd_zero _)
  have positive : 0 < Near.qNorm2 q := by
    have ws : 0 < q.w * q.w := by
      by_cases h : 0 < q.w
      · exact Int.mul_pos h h
      · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    have xs := Int.sq_nonneg q.x
    have ys := Int.sq_nonneg q.y
    rw [Int.pow_succ, Int.pow_one] at xs ys
    change 0 < q.w * q.w + q.x * q.x + q.y * q.y + 0 * 0
    omega
  have valw : padicValRat p (q.w : Rat) = 0 := by
    simp [padicValRat, padicValInt, padicValNat_of_not_dvd (mt Int.ofNat_dvd_left.mpr unit)]
  have div : ((p^(n+1) : Nat) : Int) ∣ Near.qNorm2 q := by
    simpa [Near.qNorm2, Near.qDot, q] using divides
  have lower : n+1 ≤ padicValInt p (Near.qNorm2 q) :=
    (prime_pow_dvd_iff_le_padicValNat (by have := hp.1; omega) (by omega) _).mp
      (Int.ofNat_dvd_left.mp div)
  have wn' : (q.w : Rat) ≠ 0 := by exact_mod_cast wn
  have hn' : ((Near.qNorm2 q : Int) : Rat) ≠ 0 := by exact_mod_cast (Int.ne_of_gt positive)
  refine ⟨q, positive, unit, ?_⟩
  rw [compressed_axis_det q (Int.ne_of_gt positive),
    padicValRat_div hp (mt (Field.of_pow_eq_zero _ _) wn') hn', padicValRat_pow hp wn', valw]
  simp [padicValRat]
  omega

/-- Rational finite-dimensional form of the full-rank projected test minor
in New/Selmer/FitTwists.lean. The integral mixed pairings can involve two
different families. The local discriminant costs exactly one factor in the
bound, regardless of the rank. -/
theorem tested_minor_discriminant_bound (p : Nat) (hp : Near.IsPrime p)
    (w : Vec h) (u y z : Fin k → Vec h) (hu : opDet (gram w u) ≠ 0)
    (hy : ∀ i j, primeNorm p (crossGram w y u i j) ≤ 1)
    (hz : ∀ i j, primeNorm p (crossGram w z u i j) ≤ 1) :
    primeNorm p (opDet (projectedPairing w u y z (opInverse (gram w u)))) ≤
      (primeNorm p (opDet (gram w u)))⁻¹ := by
  have eq := congrArg (primeNorm p)
    (projectedPairing_det_balance w u y z _ (opComp_inverse _ hu))
  rw [primeNorm_mul hp, primeNorm_mul hp] at eq
  have hy' := (padicNorm p hp).opDet_le_one _ hy
  have hz' := (padicNorm p hp).opDet_le_one _ hz
  change primeNorm p (opDet (crossGram w y u)) ≤ 1 at hy'
  change primeNorm p (opDet (crossGram w z u)) ≤ 1 at hz'
  have h := Rat.mul_le_mul_of_nonneg_right hy' (primeNorm_nonneg p (opDet (crossGram w z u)))
  rw [Rat.one_mul] at h
  have hprod := Rat.le_trans h hz'
  rw [← eq] at hprod
  have pos := primeNorm_pos hp hu
  have step := Rat.mul_le_mul_of_nonneg_left hprod (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rwa [← Rat.mul_assoc, Field.inv_mul_cancel (Rat.ne_of_gt pos), Rat.one_mul, Rat.mul_one] at step

/-- A locally unimodular definite lattice has no denominator cost for
any two test families whose pairings with the lattice are integral. -/
theorem tested_minor_unimodular (p : Nat) (hp : Near.IsPrime p) (w : Vec h)
    (u y z : Fin k → Vec h) (unit : primeNorm p (opDet (gram w u)) = 1)
    (hy : ∀ i j, primeNorm p (crossGram w y u i j) ≤ 1)
    (hz : ∀ i j, primeNorm p (crossGram w z u i j) ≤ 1) :
    primeNorm p (opDet (projectedPairing w u y z (opInverse (gram w u)))) ≤ 1 := by
  have hu : opDet (gram w u) ≠ 0 := by
    intro hzero
    rw [hzero, primeNorm_zero] at unit
    exact (by decide : (0 : Rat) ≠ 1) unit
  simpa only [unit, Field.inv_one] using tested_minor_discriminant_bound p hp w u y z hu hy hz

end RH.GRH.CongruenceFrame
