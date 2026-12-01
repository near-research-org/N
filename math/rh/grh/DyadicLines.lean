import grh.TestedDenominators

/-! At two the four-square form prevents unbounded denominators for tested
projections onto quaternion lines. The optimal uniform norm bound is four. -/

set_option autoImplicit false
namespace RH.GRH.DyadicLines
open Lean.Grind Std Kernel Kernel.Ledger Kernel.Operators RH.GRH.CongruenceFrame

attribute [local instance] Max.leftLeaningOfLE

law two_prime : Near.IsPrime 2

def PrimitiveAtTwo (q : QuatZ) : Prop :=
  ¬(q.w%2=0 ∧ q.x%2=0 ∧ q.y%2=0 ∧ q.z%2=0)

private theorem scale_norm (s : Int) (q : QuatZ) :
    Near.qNorm2 (Near.qScale s q) = s*s*Near.qNorm2 q := by
  simp only [Near.qScale,Near.qNorm2,Near.qDot]; grind only

/-- Dividing even coordinates together leaves a primitive integral generator
of the same rational line. Strict descent uses the ordinary positive norm. -/
theorem primitive_generator (q : QuatZ) (pos : 0 < Near.qNorm2 q) :
    ∃ r : QuatZ, ∃ s : Int, 0<s ∧ PrimitiveAtTwo r ∧ q=Near.qScale s r := by
  by_cases primitive : PrimitiveAtTwo q
  · exact ⟨q,1,by decide,primitive,by cases q; simp [Near.qScale]⟩
  · have even : q.w%2=0 ∧ q.x%2=0 ∧ q.y%2=0 ∧ q.z%2=0 := Classical.byContradiction primitive
    let h : QuatZ := ⟨q.w/2,q.x/2,q.y/2,q.z/2⟩
    have eq : q=Near.qScale 2 h := by
      cases q; congr <;> dsimp [Near.qScale,h] at * <;> omega
    have size : Near.qNorm2 q=4*Near.qNorm2 h := eq ▸ scale_norm 2 h
    obtain ⟨r,s,hs,prim,hr⟩ := primitive_generator h (by omega)
    refine ⟨r,2*s,by omega,prim,?_⟩
    calc q = Near.qScale 2 h := eq
         _ = Near.qScale (2*s) r := by rw [hr]; cases r; simp [Near.qScale,Int.mul_assoc]
termination_by (Near.qNorm2 q).natAbs
decreasing_by
  change (Near.qNorm2 h).natAbs < (Near.qNorm2 q).natAbs
  omega

theorem primitive_discriminant (q : QuatZ) (prim : PrimitiveAtTwo q) :
    padicValInt 2 (Near.qNorm2 q) ≤ 2 := by
  have h : ¬ (8:Int) ∣ Near.qNorm2 q :=
    fun d => prim (quat_no_collapse_mod_8 q (Int.emod_eq_zero_of_dvd d))
  have nz : Near.qNorm2 q ≠ 0 := fun e => h (e ▸ Int.dvd_zero _)
  have no : ¬ 2^3 ∣ (Near.qNorm2 q).natAbs := fun d => h (Int.ofNat_dvd_left.mpr d)
  exact Nat.le_of_lt_succ (Nat.lt_of_not_ge
    (fun d => no ((prime_pow_dvd_iff_le_padicValNat (by decide : 1<2) (Int.natAbs_pos.mpr nz) 3).mpr d)))

private theorem frame_scale (s : Int) (q : QuatZ) :
    latticeLine (Near.qScale s q)=frameChange (fun _ _ => (s:Rat)) (latticeLine q) := by
  funext i j
  change latticeLine (Near.qScale s q) i j = (s:Rat)*latticeLine q 0 j+0
  simp only [latticeLine,Near.qScale,Rat.intCast_mul,Rat.add_zero]
  split <;> rfl

private theorem test_integral (q : QuatZ) (v : Fin 1 → Vec 4)
    (hv : ∀ i j, primeNorm 2 (v i j) ≤ 1) :
    ∀ i j, primeNorm 2 (crossGram weight v (latticeLine q) i j) ≤ 1 := by
  let ν := Kernel.Ledger.padicNorm 2 two_prime
  have mul (a b : Rat) (ha : primeNorm 2 a≤1) (hb : primeNorm 2 b≤1) :
      primeNorm 2 (a*b)≤1 := by
    rw [primeNorm_mul two_prime]
    have h := Rat.mul_le_mul_of_nonneg_right ha (primeNorm_nonneg 2 b)
    rw [Rat.one_mul] at h; exact Rat.le_trans h hb
  have sum {h : Nat} (a : Fin h → Rat) (ha : ∀ i, primeNorm 2 (a i)≤1) :
      primeNorm 2 (finSum a)≤1 := by
    induction h with
    | zero => rw [finSum,primeNorm_zero]; decide
    | succ h ih =>
      apply Rat.le_trans (ν.norm_add_le_max _ _)
      let head := primeNorm 2 (a 0)
      let tail := primeNorm 2 (finSum (fun i => a i.succ))
      change (if tail ≤ head then head else tail) ≤ 1
      split <;> first | exact ha 0 | exact ih _ (fun i => ha i.succ)
  intro i j
  apply sum; intro x
  change primeNorm 2 (1*v i x*latticeLine q j x)≤1
  rw [Rat.one_mul]
  apply mul _ _ (hv i x)
  unfold latticeLine; split <;> exact ν.norm_int_le_one _

/-- Every pair of dyadically integral test vectors costs at most 2² on
every integral quaternion line, regardless of the content of its generator. -/
theorem all_lines_bound (q : QuatZ) (pos : 0<Near.qNorm2 q) (y z : Fin 1 → Vec 4)
    (hy : ∀ i j, primeNorm 2 (y i j)≤1) (hz : ∀ i j, primeNorm 2 (z i j)≤1) :
    primeNorm 2 (opDet (projectedPairing weight (latticeLine q) y z
      (opInverse (gram weight (latticeLine q))))) ≤ 4 := by
  obtain ⟨r,s,hs,prim,eq⟩ := primitive_generator q pos
  have nr : Near.qNorm2 r≠0 := by intro e; rw [eq,scale_norm,e,Int.mul_zero] at pos; omega
  have reg : opDet (gram weight (latticeLine r))≠0 := by rw [line_discriminant]; exact_mod_cast nr
  have inv : opDet (fun _ _ : Fin 1 => (s:Rat))≠0 := by
    rw [opDet_one_dim]; exact_mod_cast (Int.ne_of_gt hs)
  rw [eq,frame_scale,TestedDenominators.projected_det_frame_change _ _ _ _ _ reg inv]
  apply Rat.le_trans (tested_minor_discriminant_bound 2 two_prime _ _ _ _ reg
    (test_integral _ _ hy) (test_integral _ _ hz))
  rw [line_discriminant,primeNorm_intCast nr,Field.inv_inv]
  have := primitive_discriminant r prim
  have cases : padicValInt 2 (Near.qNorm2 r)=0 ∨ padicValInt 2 (Near.qNorm2 r)=1 ∨
      padicValInt 2 (Near.qNorm2 r)=2 := by omega
  rcases cases with h|h|h <;> rw [h] <;> decide

def rationalLine (q : Algebra.QuatQ) : Fin 1 → Vec 4 := fun _ i =>
  match i.val with
  | 0 => q.w
  | 1 => q.x
  | 2 => q.y
  | _ => q.z

/-- Clearing the four coordinate denominators transfers the uniform bound
to every rational quaternion line. -/
theorem rational_line_bound (q : Algebra.QuatQ) (pos : 0<Algebra.qNorm2 q)
    (y z : Fin 1 → Vec 4) (hy : ∀ i j, primeNorm 2 (y i j)≤1) (hz : ∀ i j, primeNorm 2 (z i j)≤1) :
    primeNorm 2 (opDet (projectedPairing weight (rationalLine q) y z
      (opInverse (gram weight (rationalLine q))))) ≤ 4 := by
  obtain ⟨D,hd,a,ha⟩ := integralSpin_clear_denominators q
  have dpos : 0<(D:Rat) := Rat.natCast_pos.mpr hd
  have qa : 0<Near.qNorm2 a := by
    apply Rat.intCast_pos.mp
    rw [← integralSpin_norm,ha,Algebra.qNorm2_scale]
    exact Rat.mul_pos (Rat.mul_pos dpos dpos) pos
  have basis : latticeLine a = frameChange (fun _ _ => (D:Rat)) (rationalLine q) := by
    funext i j
    change latticeLine a i j=(D:Rat)*rationalLine q 0 j+0
    simp only [latticeLine,rationalLine,Rat.add_zero]
    have bound := j.isLt
    have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
    rcases cases with e|e|e|e <;> rw [e]
    · exact congrArg Algebra.QuatQ.w ha
    · exact congrArg Algebra.QuatQ.x ha
    · exact congrArg Algebra.QuatQ.y ha
    · exact congrArg Algebra.QuatQ.z ha
  have reg : opDet (gram weight (rationalLine q))≠0 := by
    rw [opDet_one_dim]
    change 1*q.w*q.w+(1*q.x*q.x+(1*q.y*q.y+(1*q.z*q.z+0))) ≠ 0
    change 0 < q.w*q.w+q.x*q.x+q.y*q.y+q.z*q.z at pos
    grind only
  have inv : opDet (fun _ _ : Fin 1 => (D:Rat))≠0 := by rw [opDet_one_dim]; exact Rat.ne_of_gt dpos
  have bound := all_lines_bound a qa y z hy hz
  rwa [basis,TestedDenominators.projected_det_frame_change _ _ _ _ _ reg inv] at bound

theorem bound_attained : primeNorm 2 (opDet (projectedPairing weight (latticeLine ⟨1,1,1,1⟩)
    axis axis (opInverse (gram weight (latticeLine ⟨1,1,1,1⟩))))) = 4 := by
  let q : QuatZ := ⟨1,1,1,1⟩
  have norm : opDet (gram weight (latticeLine q))=4 := line_discriminant q
  have mix : opDet (crossGram weight axis (latticeLine q))=1 := line_pairing q
  have eq := projectedPairing_det_balance weight (latticeLine q) axis axis _
    (opComp_inverse _ (norm ▸ (by decide : (4:Rat)≠0)))
  rw [norm,mix] at eq
  have value : opDet (projectedPairing weight (latticeLine q) axis axis
      (opInverse (gram weight (latticeLine q))))=1/4 := by grind only
  change primeNorm 2 _=4
  rw [value,primeNorm,ite_eq_right (by grind only : (1/4:Rat)≠0)]
  change (2:Rat)^(-(padicValRat 2 (1/4)))=4
  have val : padicValRat 2 (1/4) = -2 := by
    rw [show (1/4:Rat)=(1:Nat)/(4:Nat) by rfl,padicValRat_div_nat two_prime (by decide) (by decide)]
    change (padicValNat 2 1 : Int)-(padicValNat 2 (2^2) : Int) = -2
    rw [padicValNat_one,padicValNat_prime_pow two_prime two_prime]; decide
  rw [val]; change (2:Rat)^2=4; rfl

#print axioms all_lines_bound
#print axioms bound_attained
end RH.GRH.DyadicLines
