import grh.RamifiedFrames

/-! Exact common-denominator count for the source and target determinant charges. -/
set_option autoImplicit false
namespace RH.GRH.MixedCost
open Lean.Grind Std Kernel.Operators RamifiedFrames
variable {m top : Nat}

def step (p : Nat) (c : Edge m top) := p^(top-c.exponent.val)
def cols (N : Nat) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (v : Fin m) :=
  JetDivisibility.columnCounts N (κ v) (ex v)

def singleLeft (p N : Nat) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (c : Edge m top) : Bool :=
  decide (step p c*(cols N κ ex c.source).singles ≤
    p^top*((cols N κ ex c.target).otherColumns+(cols N κ ex c.target).singles))

def bulkLeft (p N : Nat) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (c : Edge m top) : Bool :=
  decide (step p c*(cols N κ ex c.source).otherBoxes ≤ p^top*(cols N κ ex c.target).otherBoxes)

def sourceCharge (p N : Nat) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (c : Edge m top) (h : Nat) :=
  if h=1 then (if !ex c.source && singleLeft p N κ ex c then step p c else 0)
  else step p c+(if bulkLeft p N κ ex c then h*step p c else 0)

def targetCharge (p N : Nat) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (c : Edge m top) (h : Nat) :=
  (if (decide (h≠1) || !ex c.target) && !singleLeft p N κ ex c then p^top else 0) +
  (if decide (h≠1) && !bulkLeft p N κ ex c then h*p^top else 0)

def localCharge (p N : Nat) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (c : Edge m top)
    (v : Fin m) (h : Nat) :=
  (if v=c.source then sourceCharge p N κ ex c h else 0) +
  (if v=c.target then targetCharge p N κ ex c h else 0)

private def single (κ : Nat → Nat) (ex : Bool) (h : Nat) := if h=1 && !ex then κ h else 0
private def other (κ : Nat → Nat) (h : Nat) := if h=1 then 0 else κ h
private def boxes (κ : Nat → Nat) (h : Nat) := if h=1 then 0 else h*κ h

private theorem toSum {I : Type} (f : I → Nat) (l : List I) : listSum f l=(l.map f).sum := by
  induction l <;> simp [listSum, *]

private theorem by_height_source (p N : Nat) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (c : Edge m top) :
    listSum (fun h => sourceCharge p N κ ex c h*κ c.source h) (List.range N) =
      (if singleLeft p N κ ex c then step p c else 0)*(cols N κ ex c.source).singles+
      step p c*(cols N κ ex c.source).otherColumns+
      (if bulkLeft p N κ ex c then step p c else 0)*(cols N κ ex c.source).otherBoxes := by
  have point (h : Nat) : sourceCharge p N κ ex c h*κ c.source h =
      (if singleLeft p N κ ex c then step p c else 0)*single (κ c.source) (ex c.source) h+
      step p c*other (κ c.source) h+(if bulkLeft p N κ ex c then step p c else 0)*boxes (κ c.source) h := by
    cases sl : singleLeft p N κ ex c <;> cases bl : bulkLeft p N κ ex c <;> cases e : ex c.source <;>
      by_cases hh : h=1 <;> simp [sourceCharge,single,other,boxes,sl,bl,e,hh] <;> grind only
  rw [listSum_congr_on (fun h _ => point h)]
  simp only [listSum_add,listSum_scale,toSum]
  rfl

private theorem by_height_target (p N : Nat) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (c : Edge m top) :
    listSum (fun h => targetCharge p N κ ex c h*κ c.target h) (List.range N) =
      (if singleLeft p N κ ex c then 0 else p^top)*((cols N κ ex c.target).otherColumns+(cols N κ ex c.target).singles)+
      (if bulkLeft p N κ ex c then 0 else p^top)*(cols N κ ex c.target).otherBoxes := by
  have point (h : Nat) : targetCharge p N κ ex c h*κ c.target h =
      (if singleLeft p N κ ex c then 0 else p^top)*(other (κ c.target) h+single (κ c.target) (ex c.target) h)+
      (if bulkLeft p N κ ex c then 0 else p^top)*boxes (κ c.target) h := by
    cases sl : singleLeft p N κ ex c <;> cases bl : bulkLeft p N κ ex c <;> cases e : ex c.target <;>
      by_cases hh : h=1 <;> simp [targetCharge,single,other,boxes,sl,bl,e,hh] <;> grind only
  rw [listSum_congr_on (fun h _ => point h)]
  simp only [listSum_add,listSum_scale,toSum]
  rfl

theorem step_mul (p : Nat) (c : Edge m top) : step p c*p^c.exponent.val=p^top := by
  rw [step,←Nat.pow_add,show top-c.exponent.val+c.exponent.val=top by have := c.exponent.isLt; omega]

private theorem scaled_minimum {k d P : Nat} (factor : k*d=P) (kd : 0<k) (dd : 0<d) (a b : Nat) :
    ((min (k*a) (P*b) : Nat):Rat)=(P:Rat)*min ((a:Rat)/(d:Rat)) (b:Rat) := by
  have positive : 0<(d:Rat) := Rat.natCast_pos.mpr dd
  have normalize : (P:Rat)*((a:Rat)/d)=((k*a:Nat):Rat) := by
    rw [←factor,Rat.natCast_mul,Rat.natCast_mul,Field.div_eq_mul_inv]
    grind only [Field.mul_inv_cancel (Rat.ne_of_gt positive)]
  have test : (a:Rat)/d≤b ↔ k*a≤P*b := by
    rw [Kernel.Algebra.rat_div_le_iff positive,←Rat.natCast_mul,Rat.natCast_le_natCast,←factor,
      Nat.mul_assoc,Nat.mul_comm d b,Nat.mul_le_mul_left_iff kd]
  by_cases h : k*a≤P*b
  · rw [Nat.min_eq_left h,Rat.min_def,ite_eq_left (test.mpr h),normalize]
  · rw [Nat.min_eq_right (by omega : P*b≤k*a),Rat.min_def,ite_eq_right (mt test.mp h),Rat.natCast_mul]

private theorem edge_budget (p N : Nat) (hp : 0<p) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool)
    (c : Edge m top) :
    ((listSum (fun h => sourceCharge p N κ ex c h*κ c.source h) (List.range N) +
      listSum (fun h => targetCharge p N κ ex c h*κ c.target h) (List.range N) : Nat):Rat) =
      (p:Rat)^top*JetDivisibility.couplingCount p c.exponent.val (cols N κ ex c.source) (cols N κ ex c.target) := by
  let s := cols N κ ex c.source
  let t := cols N κ ex c.target
  let k := step p c
  let P := p^top
  let d := p^c.exponent.val
  have chooseMin (u v : Nat) : (if decide (k*u≤P*v) then k else 0)*u+
      (if decide (k*u≤P*v) then 0 else P)*v=min (k*u) (P*v) := by
    by_cases le : k*u≤P*v
    · simp [le,Nat.min_eq_left le]
    · simp [le,Nat.min_eq_right (by omega : P*v≤k*u)]
  have left := chooseMin s.singles (t.otherColumns+t.singles)
  have right := chooseMin s.otherBoxes t.otherBoxes
  have natural : listSum (fun h => sourceCharge p N κ ex c h*κ c.source h) (List.range N)+
      listSum (fun h => targetCharge p N κ ex c h*κ c.target h) (List.range N) =
      min (k*s.singles) (P*(t.otherColumns+t.singles))+k*s.otherColumns+
      min (k*s.otherBoxes) (P*t.otherBoxes) := by
    rw [by_height_source,by_height_target]
    change ((if decide (k*s.singles≤P*(t.otherColumns+t.singles)) then k else 0)*s.singles+
      k*s.otherColumns+(if decide (k*s.otherBoxes≤P*t.otherBoxes) then k else 0)*s.otherBoxes)+
      ((if decide (k*s.singles≤P*(t.otherColumns+t.singles)) then 0 else P)*(t.otherColumns+t.singles)+
      (if decide (k*s.otherBoxes≤P*t.otherBoxes) then 0 else P)*t.otherBoxes)=_
    omega
  have factor : k*d=P := step_mul p c
  have kp : 0<k := Nat.pow_pos hp
  have dp : 0<d := Nat.pow_pos hp
  have line : ((k*s.otherColumns : Nat):Rat)=(P:Rat)*((s.otherColumns:Rat)/(d:Rat)) := by
    rw [←factor,Rat.natCast_mul,Rat.natCast_mul,Field.div_eq_mul_inv]
    grind only [Field.mul_inv_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr dp))]
  rw [natural,Rat.natCast_add,Rat.natCast_add,scaled_minimum factor kp dp,scaled_minimum factor kp dp,line]
  change _=(p:Rat)^top*(min ((s.singles:Rat)/(p:Rat)^c.exponent.val) ((t.otherColumns+t.singles:Nat):Rat)+
    (s.otherColumns:Rat)/(p:Rat)^c.exponent.val+min ((s.otherBoxes:Rat)/(p:Rat)^c.exponent.val) (t.otherBoxes:Rat))
  simp only [P,d,Rat.natCast_pow]; grind only

private theorem indicator (v : Fin m) (z : Nat) :
    listSum (fun i => if i=v then z else 0) (List.finRange m)=z := by
  have go (l : List (Fin m)) (nd : l.Nodup) :
      listSum (fun i => if i=v then z else 0) l=if v∈l then z else 0 := by
    induction l with
    | nil => simp [listSum]
    | cons a l ih =>
      have n := List.nodup_cons.mp nd
      by_cases h : a=v
      · subst v; simp [listSum,ih n.2,n.1]
      · simp [listSum,ih n.2,h,Ne.symm h]
  rw [go _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]

private theorem at_height (p N : Nat) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool)
    (c : Edge m top) (h : Nat) :
    listSum (fun v => localCharge p N κ ex c v h*κ v h) (List.finRange m)=
      sourceCharge p N κ ex c h*κ c.source h+targetCharge p N κ ex c h*κ c.target h := by
  let s := sourceCharge p N κ ex c h
  let t := targetCharge p N κ ex c h
  have summand (v : Fin m) : localCharge p N κ ex c v h*κ v h =
      (if v=c.source then s*κ c.source h else 0)+(if v=c.target then t*κ c.target h else 0) := by
    by_cases a : v=c.source <;> by_cases b : v=c.target <;>
      simp [localCharge,s,t,a,b,Nat.add_mul] <;> grind only
  rw [listSum_congr_on (fun v _ => summand v),listSum_add,indicator,indicator]

private theorem at_edge (p N : Nat) (hp : 0<p) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool)
    (c : Edge m top) :
    ((listSum (fun v => listSum (fun h => localCharge p N κ ex c v h*κ v h) (List.range N))
      (List.finRange m):Nat):Rat)=(p:Rat)^top*
      JetDivisibility.couplingCount p c.exponent.val (cols N κ ex c.source) (cols N κ ex c.target) := by
  rw [listSum_swap,listSum_congr_on (fun h _ => at_height p N κ ex c h),listSum_add]
  exact edge_budget p N hp κ ex c

/-- Summing the finite row charges, with their multiplicities, gives exactly
the original coupling count after multiplying by the common denominator. -/
theorem exact_budget (p N : Nat) (hp : 0<p) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool)
    (edges : List (Edge m top)) :
    ((listSum (fun v => listSum (fun h => listSum (fun c => localCharge p N κ ex c v h) edges * κ v h)
        (List.range N)) (List.finRange m):Nat):Rat) =
      (p:Rat)^top*listSum (fun c => JetDivisibility.couplingCount p c.exponent.val
        (cols N κ ex c.source) (cols N κ ex c.target)) edges := by
  induction edges with
  | nil => simp only [listSum,Nat.zero_mul,listSum_zero,show ((0:Nat):Rat)=0 from rfl,Rat.mul_zero]
  | cons c edges ih =>
    simp only [listSum,Nat.add_mul,listSum_add,Rat.natCast_add,Rat.mul_add,at_edge p N hp κ ex c,ih]

end RH.GRH.MixedCost
