import Kernel.Ledger.Adelic
import Kernel.Ledger.Ultrametric

/-! The rational prime factors in the product formula are actual non-Archimedean
absolute values. Divisibility proves the strong triangle inequality on integers,
and clearing a common denominator transports it to every pair of rationals. -/

set_option autoImplicit false
namespace Kernel.Ledger
open Lean.Grind Std
private theorem rat_max_left_leaning (a b : Rat) : max a b = if b ≤ a then a else b := by
  rw [Rat.max_def]; split <;> split <;> grind only

local instance : LawfulOrderLeftLeaningMax Rat := .of_eq rat_max_left_leaning

@[ton_law] theorem primeNorm_nonneg (p : Nat) (q : Rat) : 0 ≤ primeNorm p q := by
  unfold primeNorm
  split
  · exact Rat.le_refl
  · exact Rat.zpow_nonneg Rat.natCast_nonneg

@[ton_law] theorem primeNorm_pos {p : Nat} (hp : Near.IsPrime p) {q : Rat} (hq : q ≠ 0) :
    0 < primeNorm p q := by
  rw [primeNorm, ite_eq_right hq]
  exact Rat.zpow_pos (Rat.natCast_pos.mpr (by have := hp.1; omega))

@[ton_fold] theorem primeNorm_intCast {p : Nat} {z : Int} (hz : z ≠ 0) :
    primeNorm p (z : Rat) = ((p ^ padicValInt p z : Nat) : Rat)⁻¹ := by
  have nz : (z : Rat) ≠ 0 := by exact_mod_cast hz
  rw [primeNorm, ite_eq_right nz, padicValRat, Rat.num_intCast, Rat.den_intCast,
    padicValNat_one, Int.natCast_zero, Int.sub_zero, Rat.zpow_neg, Rat.zpow_natCast, Rat.natCast_pow]

/-- Divisibility of both summands by the common prime power survives addition.
At a nonzero sum its order is therefore at least the minimum input order. -/
theorem padicValInt_add_ge_min {p : Nat} (hp : 1 < p) {a b : Int}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : a + b ≠ 0) :
    min (padicValInt p a) (padicValInt p b) ≤ padicValInt p (a+b) := by
  let k := min (padicValInt p a) (padicValInt p b)
  have atOrder (z : Int) (nz : z ≠ 0) : ((p^k : Nat) : Int) ∣ z ↔ k ≤ padicValInt p z :=
    Int.ofNat_dvd_left.trans (prime_pow_dvd_iff_le_padicValNat hp (by omega) k)
  exact (atOrder _ hs).mp (Int.dvd_add ((atOrder _ ha).mpr (Nat.min_le_left ..))
    ((atOrder _ hb).mpr (Nat.min_le_right ..)))

/-- Clearing a common denominator reduces the rational ultrametric inequality
to divisibility of integral numerators. The valuation at zero is unused. -/
@[ton_law] theorem padicValRat_add_ge_min {p : Nat} (hp : Near.IsPrime p) {a b : Rat}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b ≠ 0) :
    min (padicValRat p a) (padicValRat p b) ≤ padicValRat p (a+b) := by
  let D : Rat := (a.den : Rat) * (b.den : Rat)
  let i := a.num*(b.den : Int)
  let j := b.num*(a.den : Int)
  have den (q : Rat) : (q.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero q.den_nz))
  have hD : D ≠ 0 := fun h => (Field.of_mul_eq_zero h).elim (den a) (den b)
  have integral (q : Rat) : q*(q.den : Rat) = q.num := by
    have e := (Rat.mkRat_eq_div q.num q.den).symm.trans (Rat.mkRat_self q)
    calc q*(q.den : Rat) = ((q.num:Rat)/(q.den:Rat))*(q.den:Rat) := congrArg (·*(q.den:Rat)) e.symm
         _ = q.num := Field.div_mul_cancel (den q)
  have hi : a*D = (i:Rat) := by
    have e := integral a
    dsimp only [D, i]; rw [Rat.intCast_mul, Rat.intCast_natCast, ← Rat.mul_assoc, e]
  have hj : b*D = (j:Rat) := by
    have e := integral b
    dsimp only [D, j]; rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_comm (a.den:Rat), ← Rat.mul_assoc, e]
  have hij : (a+b)*D = ((i+j : Int):Rat) := by rw [Rat.add_mul, hi, hj, Rat.intCast_add]
  have inz (x : Rat) (z : Int) (h : x ≠ 0) (e : x*D = (z:Rat)) : z ≠ 0 := by
    intro hz
    rw [hz, Rat.intCast_zero] at e
    exact (Field.of_mul_eq_zero e).elim h hD
  have cast (z : Int) : padicValRat p (z:Rat) = (padicValInt p z : Int) := by
    simp [padicValRat]
  have hsum := padicValInt_add_ge_min (p := p) (by have := hp.1; omega) (inz _ _ ha hi) (inz _ _ hb hj) (inz _ _ hs hij)
  have ka := padicValRat_mul hp ha hD
  have kb := padicValRat_mul hp hb hD
  have ks := padicValRat_mul hp hs hD
  rw [hi, cast] at ka
  rw [hj, cast] at kb
  rw [hij, cast] at ks
  omega

/-- The strong triangle inequality at a finite rational prime. -/
@[ton_law] theorem primeNorm_add_le_max {p : Nat} (hp : Near.IsPrime p) (a b : Rat) :
    primeNorm p (a+b) ≤ max (primeNorm p a) (primeNorm p b) := by
  have pos : 0 < p := by have := hp.1; omega
  have rp : (p:Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr pos)
  by_cases ha : a = 0
  · rw [ha, Rat.zero_add]; exact right_le_max .. 
  by_cases hb : b = 0
  · rw [hb, Rat.add_zero]; exact left_le_max ..
  by_cases hs : a+b = 0
  · rw [hs, primeNorm_zero]; exact le_trans (primeNorm_nonneg p a) (left_le_max ..)
  have hmin := padicValRat_add_ge_min hp ha hb hs
  have mono {u v : Int} (h : u ≤ v) : (p:Rat)^u ≤ (p:Rat)^v := by
    let k := (v-u).toNat
    have hk : v = u+(k:Int) := by dsimp only [k]; omega
    have power : ((1:Nat):Rat) ≤ ((p^k : Nat):Rat) := Rat.natCast_le_natCast.mpr (Nat.one_le_pow _ _ pos)
    rw [Rat.natCast_pow, Semiring.natCast_one] at power
    rw [hk, Field.zpow_add rp, Field.zpow_natCast]
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left power (Rat.zpow_nonneg (n:=u) Rat.natCast_nonneg)
  simp only [primeNorm, ite_eq_right ha, ite_eq_right hb, ite_eq_right hs]
  by_cases h : padicValRat p a ≤ padicValRat p b
  · exact le_trans (mono (by omega)) (left_le_max ..)
  · exact le_trans (mono (by omega)) (right_le_max ..)

/-- The p-adic place used in rational product balance, packaged for the finite
maximum and averaging laws. -/
def padicNorm (p : Nat) (hp : Near.IsPrime p) : UltrametricNorm Rat Rat where
  norm := primeNorm p
  norm_zero := primeNorm_zero p
  norm_one := primeNorm_one p
  norm_nonneg := primeNorm_nonneg p
  norm_mul := fun _ _ => primeNorm_mul hp
  norm_add_le_max x y := by
    have h := primeNorm_add_le_max hp x y
    rw [rat_max_left_leaning] at h
    exact h

end Kernel.Ledger
