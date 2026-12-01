import grh.DyadicLines

/-! The two-dimensional discriminant of the four-square form at 2. The
self-dual and anti-self-dual three-square expressions bound every Plücker
coordinate, without choosing a basis of the saturated plane lattice. -/

set_option autoImplicit false
namespace RH.GRH.DyadicPlanes
open Lean.Grind Std Kernel Kernel.Operators Kernel.Ledger
private abbrev two_prime := DyadicLines.two_prime

local notation "ν" => primeNorm 2
local instance : LawfulOrderLeftLeaningMax Rat := .of_eq (fun a b => by
  rw [Rat.max_def]; split <;> split <;> grind only)

private theorem sum_three_mod_four (x y z : Int) (h : 4 ∣ x^2+y^2+z^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have sq (a : Int) : (a*a)%4=(a%2) := by
    rw [Int.mul_emod]
    have r : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
    rcases r with r|r|r|r <;> rw [r] <;> omega
  simp only [Semiring.pow_two] at h
  have sx := sq x
  have sy := sq y
  have sz := sq z
  omega

private theorem integer_ternary (x y z : Int) :
    ν (x:Rat)^2 ≤ 2*ν ((x^2+y^2+z^2:Int):Rat) := by
  by_cases hx : x=0
  · subst x
    simp only [Rat.intCast_zero,primeNorm_zero,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.zero_mul]
    have := primeNorm_nonneg 2 ((0^2+y^2+z^2:Int):Rat)
    grind only
  let s := x^2+y^2+z^2
  by_cases hd : 4 ∣ s
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := sum_three_mod_four x y z hd
    have lt : a.natAbs < x.natAbs := by
      have pos : a.natAbs ≠ 0 := by omega
      rw [ha,Int.natAbs_mul]; change _ < 2*a.natAbs; omega
    have ih := integer_ternary a b c
    rw [ha,hb,hc]
    rw [show (2*a)^2+(2*b)^2+(2*c)^2=4*(a^2+b^2+c^2) by grind only]
    simp only [Rat.intCast_mul,primeNorm_mul two_prime]
    change (ν 2*ν (a:Rat))^2 ≤ 2*(ν 4*ν ((a^2+b^2+c^2:Int):Rat))
    rw [show ν 2=1/2 by decide +kernel, show ν 4=1/4 by decide +kernel]
    grind only
  · have snz : s ≠ 0 := fun e => hd (e ▸ Int.dvd_zero _)
    have val : padicValInt 2 s < 2 := by
      have cover := prime_pow_dvd_iff_le_padicValNat (p:=2) (n:=s.natAbs) (by decide) (by omega) 2
      have abs : ¬ 4 ∣ s.natAbs := fun d => hd (Int.ofNat_dvd_left.mpr d)
      change padicValNat 2 s.natAbs < 2
      omega
    have bound : ν (x:Rat) ≤ 1 := (Kernel.Ledger.padicNorm 2 two_prime).norm_int_le_one x
    have pos := primeNorm_nonneg 2 (x:Rat)
    change ν (x:Rat)^2 ≤ 2*ν (s:Rat)
    rw [primeNorm_intCast snz]
    have sq := Rat.mul_le_mul_of_nonneg_right bound pos
    rw [Rat.one_mul] at sq
    rcases (show padicValInt 2 s=0 ∨ padicValInt 2 s=1 by omega) with e|e
    · rw [e,show (2:Rat)*(((2^0:Nat):Rat))⁻¹=2 by decide +kernel]; grind only
    · rw [e,show (2:Rat)*(((2^1:Nat):Rat))⁻¹=1 by decide +kernel]; grind only
termination_by x.natAbs

theorem ternary_bound (x y z : Rat) : ν x^2 ≤ 2*ν (x^2+y^2+z^2) := by
  obtain ⟨d,pos,a,eq⟩ := integralSpin_clear_denominators ⟨x,y,z,0⟩
  have ex : (a.w:Rat)=d*x := congrArg Kernel.Algebra.QuatQ.w eq
  have ey : (a.x:Rat)=d*y := congrArg Kernel.Algebra.QuatQ.x eq
  have ez : (a.y:Rat)=d*z := congrArg Kernel.Algebra.QuatQ.y eq
  have h := integer_ternary a.w a.x a.y
  simp only [Rat.intCast_add,Rat.intCast_pow,ex,ey,ez] at h
  rw [show (d*x)^2+((d:Rat)*y)^2+((d:Rat)*z)^2=(d:Rat)^2*(x^2+y^2+z^2) by grind only] at h
  rw [primeNorm_mul two_prime,primeNorm_mul two_prime,primeNorm_pow two_prime] at h
  have vp := primeNorm_pos two_prime (show (d:Rat)≠0 by exact_mod_cast (Nat.ne_of_gt pos))
  apply Rat.le_of_mul_le_mul_left (c:=ν (d:Rat)^2)
  · grind only
  · rw [Semiring.pow_two]; exact Rat.mul_pos vp vp

private theorem hodge_bound (a f b c d e G : Rat)
    (hp : G=(a+f)^2+b^2+c^2) (hm : G=(a-f)^2+d^2+e^2) : ν a^2 ≤ 8*ν G := by
  have plus := ternary_bound (a+f) b c
  have minus := ternary_bound (a-f) d e
  rw [← hp] at plus
  rw [← hm] at minus
  have halves := primeNorm_add_le_max two_prime (a+f) (a-f)
  rw [show a+f+(a-f)=2*a by grind only,primeNorm_mul two_prime,show ν 2=1/2 by decide +kernel] at halves
  have pos := primeNorm_nonneg 2 a
  rcases le_max.mp halves with H|H
  · have l := Rat.mul_le_mul_of_nonneg_right H (primeNorm_nonneg 2 (a+f))
    have r := Rat.mul_le_mul_of_nonneg_left H (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤1/2) pos)
    grind only
  · have l := Rat.mul_le_mul_of_nonneg_right H (primeNorm_nonneg 2 (a-f))
    have r := Rat.mul_le_mul_of_nonneg_left H (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤1/2) pos)
    grind only

abbrev PlaneFrame := Fin 2 → Vec 4

def minor (u : PlaneFrame) (i j : Fin 4) := u 0 i * u 1 j - u 0 j * u 1 i

/-- Coordinates of the exterior product, in order 01,02,03,12,13,23. -/
def plucker (u : PlaneFrame) (i : Fin 6) : Rat := match i.val with
  | 0 => minor u 0 1 | 1 => minor u 0 2 | 2 => minor u 0 3
  | 3 => minor u 1 2 | 4 => minor u 1 3 | _ => minor u 2 3

theorem plucker_relation (u : PlaneFrame) :
    plucker u 0*plucker u 5-plucker u 1*plucker u 4+plucker u 2*plucker u 3=0 := by
  change minor u 0 1*minor u 2 3-minor u 0 2*minor u 1 3+minor u 0 3*minor u 1 2=0
  unfold minor; grind only

private abbrev w := CongruenceFrame.weight

/-- Cauchy–Binet for two independent plane frames and the four-square pairing. -/
theorem mixed_exterior (u y : PlaneFrame) : opDet (crossGram w y u) =
    listSum (fun i => plucker y i*plucker u i) (List.finRange 6) := by
  rw [opDet_two_dim]
  let dot (f g : Vec 4) := f 0*g 0 + (f 1*g 1 + (f 2*g 2 + f 3*g 3))
  have eq (f g : Vec 4) : wDot w f g = dot f g := by
    change 1*f 0*g 0+(1*f 1*g 1+(1*f 2*g 2+(1*f 3*g 3+0)))=_
    unfold dot; grind only
  simp only [crossGram,eq]
  change dot _ _*dot _ _-dot _ _*dot _ _ =
    minor y 0 1*minor u 0 1+(minor y 0 2*minor u 0 2+(minor y 0 3*minor u 0 3+
    (minor y 1 2*minor u 1 2+(minor y 1 3*minor u 1 3+(minor y 2 3*minor u 2 3+0)))))
  unfold dot minor; grind only

/-- The dyadic Gram determinant controls every squared Plücker coordinate,
uniformly over all rational bases. -/
theorem gram_controls_minor (u : PlaneFrame) (i : Fin 6) :
    ν (plucker u i)^2 ≤ 8*ν (opDet (gram w u)) := by
  let a := plucker u 0
  let b := plucker u 1
  let c := plucker u 2
  let d := plucker u 3
  let e := plucker u 4
  let f := plucker u 5
  let G := opDet (gram w u)
  have pl : a*f-b*e+c*d=0 := plucker_relation u
  have square : G=a*a+(b*b+(c*c+(d*d+(e*e+(f*f+0))))) := mixed_exterior u u
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hodge_bound a f (b-e) (c+d) (b+e) (c-d) G (by grind only) (by grind only)
  · exact hodge_bound b e (a-f) (c-d) (a+f) (c+d) G (by grind only) (by grind only)
  · exact hodge_bound c d (a+f) (b-e) (a-f) (b+e) G (by grind only) (by grind only)
  · exact hodge_bound d c (a+f) (b-e) (a-f) (b+e) G (by grind only) (by grind only)
  · exact hodge_bound e b (a-f) (c-d) (a+f) (c+d) G (by grind only) (by grind only)
  · exact hodge_bound f a (b-e) (c+d) (b+e) (c-d) G (by grind only) (by grind only)

/-- A unit minor in a 2-saturated frame bounds its Gram valuation by 3. -/
theorem saturated_discriminant (u : PlaneFrame) (unit : ∃ i, ν (plucker u i)=1) :
    (1/8:Rat) ≤ ν (opDet (gram w u)) := by
  obtain ⟨i,hi⟩ := unit
  have h := gram_controls_minor u i
  rw [hi] at h
  grind only

private theorem integral_plucker (u : PlaneFrame) (h : ∀ i j, ν (u i j) ≤ 1) (i : Fin 6) :
    ν (plucker u i) ≤ 1 := by
  have prod (a b : Rat) (ha : ν a ≤ 1) (hb : ν b ≤ 1) : ν (a*b) ≤ 1 := by
    rw [primeNorm_mul two_prime]
    have le := Rat.mul_le_mul_of_nonneg_right ha (primeNorm_nonneg 2 b)
    simpa only [Rat.one_mul] using Rat.le_trans le (by simpa only [Rat.one_mul] using hb)
  have neg (a : Rat) : ν (-a) = ν a := (Kernel.Ledger.padicNorm 2 two_prime).norm_neg a
  have atMinor (j k : Fin 4) : ν (minor u j k) ≤ 1 := by
    unfold minor
    rw [Rat.sub_eq_add_neg]
    apply Rat.le_trans (primeNorm_add_le_max two_prime ..)
    rw [neg]
    exact max_le_iff.mpr ⟨prod _ _ (h ..) (h ..),prod _ _ (h ..) (h ..)⟩
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> exact atMinor _ _

private theorem mixed_control (u y : PlaneFrame) (h : ∀ i j, ν (y i j)≤1) :
    ∃ i : Fin 6, ν (opDet (crossGram w y u)) ≤ ν (plucker u i) := by
  obtain ⟨i,_,le⟩ := ultrametric_pigeonhole_exists (Kernel.Ledger.padicNorm 2 two_prime) (List.finRange 6)
    (plucker y) (plucker u) (by decide +kernel)
  rw [mixed_exterior]
  refine ⟨i,Rat.le_trans le ?_⟩
  change ν (plucker y i)*ν (plucker u i) ≤ ν (plucker u i)
  have H := Rat.mul_le_mul_of_nonneg_right (integral_plucker y h i) (primeNorm_nonneg 2 (plucker u i))
  simpa only [Rat.one_mul] using H

/-- Every nonsingular rational plane in the four-square space has at most
three bits of loss on a full-rank determinant of locally integral tests. -/
theorem projected_plane_bound (u y z : PlaneFrame) (hu : opDet (gram w u)≠0)
    (hy : ∀ i j, ν (y i j)≤1) (hz : ∀ i j, ν (z i j)≤1) :
    ν (opDet (projectedPairing w u y z (opInverse (gram w u)))) ≤ 8 := by
  obtain ⟨a,ya⟩ := mixed_control u y hy
  obtain ⟨b,zb⟩ := mixed_control u z hz
  let M := plucker u a
  let N := plucker u b
  have am : ν M^2 ≤ 8*ν (opDet (gram w u)) := gram_controls_minor u a
  have bm : ν N^2 ≤ 8*ν (opDet (gram w u)) := gram_controls_minor u b
  have m : ν M * ν N ≤ 8*ν (opDet (gram w u)) := by
    by_cases h : ν M ≤ ν N
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h (primeNorm_nonneg 2 N)) (by simpa only [Semiring.pow_two] using bm)
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by grind only : ν N ≤ ν M) (primeNorm_nonneg 2 M)) (by simpa only [Semiring.pow_two] using am)
  have balance := congrArg ν (projectedPairing_det_balance w u y z _ (opComp_inverse _ hu))
  simp only [primeNorm_mul two_prime] at balance
  apply Rat.le_of_mul_le_mul_right (c:=ν (opDet (gram w u))) _ (primeNorm_pos two_prime hu)
  rw [Rat.mul_comm (ν (opDet (projectedPairing w u y z (opInverse (gram w u))))),balance]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ya (primeNorm_nonneg 2 _))
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left zb (primeNorm_nonneg 2 M)) m)

/-- A saturated frame with minors (1,1,2,0,1,1) has discriminant 8. -/
def sharpPlane : PlaneFrame := fun i j => match i.val,j.val with
  | 0,0 => 1 | 0,3 => -1 | 1,1 => 1 | 1,2 => 1 | 1,3 => 2 | _,_ => 0

def coordinatePlane : PlaneFrame := fun i j => if i.val=j.val then 1 else 0

theorem sharp_plane :
    plucker sharpPlane 0=1 ∧ opDet (gram w sharpPlane)=8 ∧
    opDet (projectedPairing w sharpPlane coordinatePlane coordinatePlane
      (opInverse (gram w sharpPlane)))=1/8 ∧
    ν (opDet (projectedPairing w sharpPlane coordinatePlane coordinatePlane
      (opInverse (gram w sharpPlane))))=8 := by
  have G : opDet (gram w sharpPlane)=8 := by rw [opDet_two_dim]; decide +kernel
  have C : opDet (crossGram w coordinatePlane sharpPlane)=1 := by rw [opDet_two_dim]; decide +kernel
  have nz : opDet (gram w sharpPlane)≠0 := by rw [G]; decide +kernel
  have balance := projectedPairing_det_balance w sharpPlane coordinatePlane coordinatePlane _ (opComp_inverse _ nz)
  rw [G,C] at balance
  refine ⟨by decide +kernel,G,?_,?_⟩
  · grind only
  · rw [show opDet (projectedPairing w sharpPlane coordinatePlane coordinatePlane (opInverse (gram w sharpPlane)))=1/8 by grind only]
    decide +kernel

abbrev HyperplaneFrame := Fin 3 → Vec 4

private def threeColumns (u : HyperplaneFrame) (j k l : Fin 4) : Op 3 :=
  fun i t => match t.val with | 0 => u i j | 1 => u i k | _ => u i l

/-- Unsigned complementary minors. The common alternating signs cancel in
the mixed dot product. -/
def complementary (u : HyperplaneFrame) : Algebra.QuatQ :=
  ⟨opDet (threeColumns u 1 2 3),opDet (threeColumns u 0 2 3),
   opDet (threeColumns u 0 1 3),opDet (threeColumns u 0 1 2)⟩

private def det3 (A : Op 3) := A 0 0*(A 1 1*A 2 2-A 1 2*A 2 1) -
  A 0 1*(A 1 0*A 2 2-A 1 2*A 2 0) + A 0 2*(A 1 0*A 2 1-A 1 1*A 2 0)

private theorem opDet3 (A : Op 3) : opDet A=det3 A := by
  change A 0 0*(A 1 1*(A 2 2*1-0)-(A 2 1*(A 1 2*1-0)-0))-
    (A 1 0*(A 0 1*(A 2 2*1-0)-(A 2 1*(A 0 2*1-0)-0))-
    (A 2 0*(A 0 1*(A 1 2*1-0)-(A 1 1*(A 0 2*1-0)-0))-0))=_
  unfold det3; grind only

private def normalLine (u : HyperplaneFrame) := DyadicLines.rationalLine (complementary u)

/-- Rank-three mixed Cauchy–Binet, written as a one-dimensional Gram
determinant in the fourth exterior coordinate space. -/
theorem hyperplane_mixed (u y : HyperplaneFrame) :
    opDet (crossGram w y u)=opDet (crossGram w (normalLine y) (normalLine u)) := by
  rw [opDet3,opDet_one_dim]
  let dot (f g : Vec 4) := f 0*g 0+(f 1*g 1+(f 2*g 2+f 3*g 3))
  have weighted (f g : Vec 4) : wDot w f g=dot f g := by
    change 1*f 0*g 0+(1*f 1*g 1+(1*f 2*g 2+(1*f 3*g 3+0)))=_
    unfold dot; grind only
  simp only [det3,crossGram,weighted,dot]
  change _ = opDet (threeColumns y 1 2 3)*opDet (threeColumns u 1 2 3)+
    (opDet (threeColumns y 0 2 3)*opDet (threeColumns u 0 2 3)+
    (opDet (threeColumns y 0 1 3)*opDet (threeColumns u 0 1 3)+
     opDet (threeColumns y 0 1 2)*opDet (threeColumns u 0 1 2)))
  simp only [opDet3,det3,threeColumns,show (0:Fin 3).val=0 from rfl,
    show (1:Fin 3).val=1 from rfl,show (2:Fin 3).val=2 from rfl]
  grind only

private theorem normal_test_integral (u : HyperplaneFrame) (h : ∀ i j, ν (u i j)≤1) :
    ∀ i j, ν (normalLine u i j)≤1 := by
  have all (a b c : Fin 4) : ν (opDet (threeColumns u a b c)) ≤ 1 := by
    apply (Kernel.Ledger.padicNorm 2 two_prime).opDet_le_one
    intro i j
    have cases : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases cases with rfl|rfl|rfl <;> exact h i _
  intro i j
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> exact all _ _ _

/-- For arbitrary rational hyperplane frames and locally integral tests,
the determinant has dyadic norm at most four. -/
theorem projected_hyperplane_bound (u y z : HyperplaneFrame) (hu : opDet (gram w u)≠0)
    (hy : ∀ i j, ν (y i j)≤1) (hz : ∀ i j, ν (z i j)≤1) :
    ν (opDet (projectedPairing w u y z (opInverse (gram w u)))) ≤ 4 := by
  have eqGram : opDet (gram w u)=opDet (gram w (normalLine u)) := hyperplane_mixed u u
  have nr := eqGram ▸ hu
  have normEq : opDet (gram w (normalLine u))=Algebra.qNorm2 (complementary u) := by
    rw [opDet_one_dim]
    let q := complementary u
    change 1*q.w*q.w+(1*q.x*q.x+(1*q.y*q.y+(1*q.z*q.z+0))) =
      q.w*q.w+q.x*q.x+q.y*q.y+q.z*q.z
    grind only
  have positive := Algebra.qNorm2_nonneg (complementary u)
  have nz := normEq ▸ nr
  have pos : 0<Algebra.qNorm2 (complementary u) := by grind only
  have bound := DyadicLines.rational_line_bound (complementary u) pos
    (normalLine y) (normalLine z) (normal_test_integral y hy) (normal_test_integral z hz)
  have b := projectedPairing_det_balance w u y z _ (opComp_inverse _ hu)
  have c := projectedPairing_det_balance w (normalLine u) (normalLine y) (normalLine z) _ (opComp_inverse _ nr)
  rw [eqGram,hyperplane_mixed u y,hyperplane_mixed u z] at b
  have equal := congrArg (fun t => (opDet (gram w (normalLine u)))⁻¹*t) (b.trans c.symm)
  simp only [←Rat.mul_assoc,Field.inv_mul_cancel nr,Rat.one_mul] at equal
  rw [equal]; exact bound

def sharpHyperplane : HyperplaneFrame := fun i j => if i.val=j.val ∨ j.val=3 then 1 else 0

def coordinateHyperplane : HyperplaneFrame := fun i j => if i.val=j.val then 1 else 0

theorem sharp_hyperplane :
    opDet (gram w sharpHyperplane)=4 ∧
    opDet (projectedPairing w sharpHyperplane coordinateHyperplane coordinateHyperplane
      (opInverse (gram w sharpHyperplane)))=1/4 ∧
    ν (opDet (projectedPairing w sharpHyperplane coordinateHyperplane coordinateHyperplane
      (opInverse (gram w sharpHyperplane))))=4 := by
  have G : opDet (gram w sharpHyperplane)=4 := by rw [opDet3]; decide +kernel
  have C : opDet (crossGram w coordinateHyperplane sharpHyperplane)=1 := by rw [opDet3]; decide +kernel
  have nz : opDet (gram w sharpHyperplane)≠0 := by rw [G]; decide +kernel
  have eq := projectedPairing_det_balance w sharpHyperplane coordinateHyperplane coordinateHyperplane _
    (opComp_inverse _ nz)
  rw [G,C] at eq
  have value : opDet (projectedPairing w sharpHyperplane coordinateHyperplane coordinateHyperplane
      (opInverse (gram w sharpHyperplane))) = 1/4 := by grind only
  exact ⟨G,value,by rw [value]; decide +kernel⟩

/-- In full ambient rank, the Gram denominator cancels identically. -/
theorem full_rank_determinant {n : Nat} (u y z : Op n)
    (hu : opDet (gram (fun _ => (1:Rat)) u) ≠ 0) :
    opDet (projectedPairing (fun _ => 1) u y z (opInverse (gram (fun _ => 1) u))) =
      opDet y * opDet z := by
  let weight : Vec n := fun _ => 1
  have mixed (a b : Op n) : opDet (crossGram weight a b) = opDet a * opDet b := by
    have eq : crossGram weight a b = opComp a (opTranspose b) := by
      funext i j
      apply finSum_congr
      intro k
      change 1*a i k*b j k=a i k*b j k
      rw [Rat.one_mul]
    rw [eq,opDet_comp,opDet_transpose]
  have g : opDet (gram weight u)=opDet u*opDet u := mixed u u
  have eq := projectedPairing_det_balance weight u y z _ (opComp_inverse _ hu)
  rw [mixed,mixed] at eq
  have rhs : (opDet y*opDet u)*(opDet z*opDet u)=opDet (gram weight u)*(opDet y*opDet z) := by
    rw [g]; grind only
  have h := congrArg (fun t => (opDet (gram weight u))⁻¹*t) (eq.trans rhs)
  have nz : opDet (gram weight u) ≠ 0 := hu
  simpa only [←Rat.mul_assoc,Field.inv_mul_cancel nz,Rat.one_mul] using h

end RH.GRH.DyadicPlanes
