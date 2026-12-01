import grh.CongruenceFrame
import grh.Arithmetic

/-! The exact common denominator of the full-rank projected minors for two
finite test families. The mixed-minor contents account for nonprimitive
tests. All local costs of this rational denominator sum to its real logarithm. -/

set_option autoImplicit false
namespace RH.GRH.TestedDenominators

open Lean.Grind Kernel.Operators Kernel.Ledger

/-- Content of integer readings indexed by an arbitrary finite list. -/
def content {I : Type} (reading : I → Int) : List I → Nat
  | [] => 0
  | i :: rest => (reading i).natAbs.gcd (content reading rest)

theorem dvd_scaled_content {I : Type} (reading : I → Int) (is : List I) (d m : Nat) :
    d ∣ m * content reading is ↔ ∀ i ∈ is, d ∣ m * (reading i).natAbs := by
  induction is with
  | nil => simp [content]
  | cons i tail ih =>
    simp only [content, ← Nat.gcd_mul_left, Nat.dvd_gcd_iff, ih, List.forall_mem_cons]

/-- Removing the part of the Gram determinant already supplied by all
products of mixed minors gives the least common denominator. -/
def denominator (D left right : Nat) : Nat := D / D.gcd (left*right)

theorem denominator_dvd_iff (D left right m : Nat) (pos : 0 < D) :
    denominator D left right ∣ m ↔ D ∣ m * (left*right) := by
  let g := D.gcd (left*right)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pos
  have fac : g * (D/g) = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  change D/g ∣ m ↔ _
  rw [← Nat.mul_dvd_mul_iff_left gp,fac]
  rw [Nat.mul_comm g m]
  exact Nat.dvd_mul_gcd_iff_dvd_mul

private theorem denominator_tests {I J : Type} (a : I → Int) (b : J → Int) (is : List I)
    (js : List J) (D m : Nat) (pos : 0 < D) :
    denominator D (content a is) (content b js) ∣ m ↔
      ∀ i ∈ is, ∀ j ∈ js, (D:Int) ∣ (m:Int)*a i*b j := by
  rw [denominator_dvd_iff _ _ _ _ pos]
  simp only [Int.ofNat_dvd_left,Int.natAbs_mul,Int.natAbs_natCast]
  rw [show m*(content a is*content b js)=(m*content b js)*content a is by grind only,
      dvd_scaled_content]
  exact forall_congr' fun i => forall_congr' fun _ =>
    (show (m*content b js)*(a i).natAbs = (m*(a i).natAbs)*content b js by grind only) ▸
      dvd_scaled_content b js D (m*(a i).natAbs)

private theorem integral_multiple_iff (D m : Nat) (hD : 0 < D) (a b : Int) (v : Rat)
    (eq : (D:Rat)*v=(a:Rat)*b) :
    (∃ z : Int, (m:Rat)*v=(z:Rat)) ↔ (D:Int) ∣ (m:Int)*a*b := by
  have nz : (D:Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hD)
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    have q : (m:Rat)*a*b=D*(z:Rat) := by rw [← hz]; grind only
    exact_mod_cast q
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    have q : (m:Rat)*a*b=D*(z:Rat) := by exact_mod_cast hz
    have inverse := Field.inv_mul_cancel nz
    have balance : (D:Rat) * ((m:Rat)*v) = D*(z:Rat) := by grind only
    have cancel := congrArg (fun t : Rat => (D:Rat)⁻¹*t) balance
    simpa only [← Rat.mul_assoc,inverse,Rat.one_mul] using cancel

/-- For any integer multiplier m, all projected determinants become
integers exactly when the computed denominator divides m. Repetitions,
empty test families and zero pairings are allowed. -/
theorem clears_projected_iff {h k : Nat} {I J : Type}
    (w : Vec h) (u : Fin k → Vec h) (Y : I → Fin k → Vec h) (Z : J → Fin k → Vec h)
    (is : List I) (js : List J) (D m : Nat) (hD : 0 < D) (a : I → Int) (b : J → Int)
    (gramDet : opDet (gram w u)=(D:Rat))
    (left : ∀ i∈is, opDet (crossGram w (Y i) u)=(a i:Rat))
    (right : ∀ j∈js, opDet (crossGram w (Z j) u)=(b j:Rat)) :
    (∀ i∈is, ∀ j∈js, ∃ z : Int, (m:Rat) *
      opDet (projectedPairing w u (Y i) (Z j) (opInverse (gram w u)))=(z:Rat)) ↔
      denominator D (content a is) (content b js) ∣ m := by
  have regular : opDet (gram w u) ≠ 0 := gramDet ▸ Rat.ne_of_gt (Rat.natCast_pos.mpr hD)
  rw [denominator_tests _ _ _ _ _ _ hD]
  apply forall_congr'; intro i
  apply forall_congr'; intro hi
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  apply integral_multiple_iff _ _ hD
  simpa only [gramDet,left i hi,right j hj] using
    projectedPairing_det_balance w u (Y i) (Z j) _ (opComp_inverse _ regular)

/-- For rational data the numerator recovers the integer when a reading is integral. -/
private theorem eq_num {v : Rat} (h : ∃ z : Int, v=(z:Rat)) : v=(v.num:Rat) := by
  obtain ⟨z,rfl⟩ := h; rfl

private theorem integral_sum {h : Nat} (v : Fin h → Rat) (entry : ∀ i, ∃ z : Int, v i=(z:Rat)) :
    ∃ z : Int, finSum v=(z:Rat) := by
  induction h with
  | zero => exact ⟨0,rfl⟩
  | succ h ih =>
    obtain ⟨z,head⟩ := entry 0
    obtain ⟨t,tail⟩ := ih (fun i => v i.succ) (fun i => entry i.succ)
    exact ⟨z+t,by simp only [finSum,head,tail,Rat.intCast_add]⟩

private theorem integral_cofactor {I : Type} (xs : List I) (v : I → Rat)
    (hv : ∀ i, ∃ z : Int, v i=(z:Rat)) (f : List I → Rat)
    (hf : ∀ l, ∃ z : Int, f l=(z:Rat)) : ∃ z : Int, cofactor v f xs=(z:Rat) := by
  induction xs generalizing f with
  | nil => exact ⟨0,rfl⟩
  | cons i xs ih =>
    obtain ⟨a,ha⟩ := hv i
    obtain ⟨b,hb⟩ := hf xs
    obtain ⟨c,hc⟩ := ih (fun l => f (i::l)) (fun l => hf (i::l))
    exact ⟨a*b-c,by simp only [cofactor,ha,hb,hc,Rat.intCast_mul,Rat.intCast_sub]⟩

private theorem integral_minor {I J : Type} (A : I → J → Rat)
    (entries : ∀ i j, ∃ z : Int, A i j=(z:Rat)) (ys : List J) (xs : List I) :
    ∃ z : Int, minor A ys xs=(z:Rat) := by
  induction ys generalizing xs with
  | nil => cases xs <;> first | exact ⟨1,rfl⟩ | exact ⟨0,rfl⟩
  | cons j ys ih => exact integral_cofactor xs _ (entries · j) _ ih

abbrev intFrame {h k : Nat} (v : Fin k → Fin h → Int) : Fin k → Vec h :=
  fun i j => (v i j : Rat)

theorem mixed_integral {h k : Nat} (w : Fin h → Int) (a b : Fin k → Fin h → Int) :
    ∃ z : Int, opDet (crossGram (fun i => (w i:Rat)) (intFrame a) (intFrame b))=(z:Rat) :=
  integral_minor _ (fun i j => integral_sum _ (fun x =>
    ⟨w x*a i x*b j x,by simp only [Rat.intCast_mul]⟩)) _ _

/-- For actual integer coordinates no mixed-minor integrality data need be
supplied. The sign hypothesis selects the positive definite Gram case. -/
theorem integral_frame_denominator {h k : Nat} {I J : Type} (w : Fin h → Int)
    (u : Fin k → Fin h → Int) (Y : I → Fin k → Fin h → Int) (Z : J → Fin k → Fin h → Int)
    (is : List I) (js : List J) (m : Nat)
    (positive : 0 < opDet (gram (fun j => (w j:Rat)) (intFrame u))) :
    let mixed := fun v => (opDet (crossGram (fun j => (w j:Rat)) (intFrame v) (intFrame u))).num
    let D := (mixed u).natAbs
    (∀ i∈is, ∀ j∈js, ∃ z : Int, (m:Rat)*opDet (projectedPairing (fun j => (w j:Rat))
      (intFrame u) (intFrame (Y i)) (intFrame (Z j))
      (opInverse (gram (fun j => (w j:Rat)) (intFrame u))))=(z:Rat)) ↔
      denominator D (content (fun i => mixed (Y i)) is) (content (fun j => mixed (Z j)) js) ∣ m := by
  dsimp only
  let G := opDet (gram (fun j => (w j:Rat)) (intFrame u))
  have eq : G=(G.num:Rat) := eq_num (mixed_integral w u u)
  have gt : 0 < (G.num:Rat) := eq ▸ positive
  have pos : 0 < G.num := by exact_mod_cast gt
  have sign : (G.num.natAbs:Int)=G.num := Int.natAbs_of_nonneg (by omega)
  apply clears_projected_iff _ _ _ _ _ _ _ _ (Int.natAbs_pos.mpr (by omega : G.num ≠ 0))
  · change G=(G.num.natAbs:Rat)
    exact eq.trans (by exact_mod_cast sign.symm)
  · exact fun i _ => eq_num (mixed_integral w (Y i) u)
  · exact fun j _ => eq_num (mixed_integral w (Z j) u)

/-- An arbitrary invertible rational reparametrization leaves the tested
determinant unchanged, even when it enlarges the Gram discriminant. -/
theorem projected_det_frame_change {h k : Nat} (w : Vec h) (u y z : Fin k → Vec h)
    (C : Op k) (regular : opDet (gram w u) ≠ 0) (invertible : opDet C ≠ 0) :
    opDet (projectedPairing w (frameChange C u) y z (opInverse (gram w (frameChange C u)))) =
      opDet (projectedPairing w u y z (opInverse (gram w u))) := by
  have mix (v : Fin k → Vec h) : crossGram w v (frameChange C u) =
      opComp (crossGram w v u) (opTranspose C) := by
    funext i j
    change wDot w (v i) (linearCombination (C j) u) = finSum _
    rw [wDot_linearCombination_right]; exact finSum_congr (fun _ => Rat.mul_comm ..)
  have nz : opDet C^2 * opDet (gram w u) ≠ 0 := fun e =>
    (Field.of_mul_eq_zero e).elim (mt (Field.of_pow_eq_zero _ _) invertible) regular
  have changed : opDet (gram w (frameChange C u)) ≠ 0 := gram_volume_factor w u C ▸ nz
  have a := projectedPairing_det_balance w (frameChange C u) y z _ (opComp_inverse _ changed)
  have b := projectedPairing_det_balance w u y z _ (opComp_inverse _ regular)
  rw [gram_volume_factor,mix y,mix z,opDet_comp,opDet_comp,opDet_transpose] at a
  let t := opDet C^2 * opDet (gram w u)
  have balance : t*opDet (projectedPairing w (frameChange C u) y z (opInverse (gram w (frameChange C u)))) =
      t*opDet (projectedPairing w u y z (opInverse (gram w u))) := by dsimp [t]; grind only
  have cancel := congrArg (fun v : Rat => t⁻¹*v) balance
  simpa only [← Rat.mul_assoc,Field.inv_mul_cancel (show t≠0 from nz),Rat.one_mul] using cancel

/-- All local valuations of the least clearing multiplier have total cost
exactly its logarithm, including primes where the two contents cancel loss. -/
theorem total_log_cost (D left right : Nat) (hD : 0 < D) :
    primeLogSum (primesBelow (D+1)) (denominator D left right) =
      Real.log (denominator D left right : Nat) := by
  apply log_nat_prime_sum (Nat.div_gcd_pos_of_pos_left _ hD)
  exact Nat.lt_succ_of_le (Nat.div_le_self ..)

#print axioms clears_projected_iff
#print axioms total_log_cost
end RH.GRH.TestedDenominators
