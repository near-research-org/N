import grh.Arithmetic

/-! Integer frames for simultaneous Frobenius orthogonality modulo a prime. The Frobenius
is on the source row, so each source/exponent gives a linear test on the target lattice.
Elementary column replacement gives a target frame of determinant p per effective test.
The target lattice is integral over ℤ. Over the ramified valuation ring of ℂₚ, the source
construction also trades fractional valuations across the two endpoints of a coupling. -/
set_option autoImplicit false
namespace RH.GRH.NullFrames
open Lean.Grind Std Kernel.Operators

/-- Integral row operations. A step adds kᵢ copies of the pivot row to row i,
including the pivot itself. -/
inductive Frame (h : Nat) where
  | id
  | step (previous : Frame h) (j : Fin h) (k : Fin h → Int)

/-- Apply the same frame to any integral table, including the identity matrix. -/
def Frame.act {h : Nat} {I : Type} : Frame h → (Fin h → I → Int) → Fin h → I → Int
  | .id, Y => Y
  | .step A j k, Y => fun i x => A.act Y i x+k i*A.act Y j x

def Frame.matrix {h : Nat} (A : Frame h) : OpOver Rat h :=
  fun i j => (A.act (fun r c : Fin h => if r=c then 1 else 0) i j : Rat)

@[ton_fold] theorem Frame.matrix_id (h : Nat) : (Frame.id (h:=h)).matrix = opId := by
  funext i j; by_cases e : i=j <;> simp [Frame.matrix,Frame.act,opId,e]

private def updateMatrix {h : Nat} (j : Fin h) (k : Fin h → Int) : OpOver Rat h :=
  fun i c => opId i c+(k i : Rat)*opId j c

private theorem det_update {h : Nat} (j : Fin h) (k : Fin h → Int) :
    opDet (updateMatrix j k) = 1+(k j : Rat) := by
  let v := fun i => (opId j i : Rat)+(k i:Rat)
  have eq : updateMatrix j k = opTranspose (replaceRow opId j v) := by
    funext i c
    by_cases e : c=j
    · subst c; by_cases t : i=j
      · subst i; simp [updateMatrix,v,opTranspose,replaceRow,opId]
      · simp [updateMatrix,v,opTranspose,replaceRow,opId,t,Ne.symm t]
    · by_cases t : i=c
      · subst i; simp [updateMatrix,v,opTranspose,replaceRow,opId,e,Ne.symm e,Rat.add_zero]
      · simp [updateMatrix,v,opTranspose,replaceRow,opId,e,Ne.symm e,t,Ne.symm t,Rat.add_zero]
  rw [eq,opDet_transpose,opDet_replaceRow_linear]
  have cof (i : Fin h) : opDet (replaceRow (opId (F:=Rat)) j (opId i)) = opId j i := by
    by_cases e : i=j
    · subst i
      have same : replaceRow (opId (F:=Rat)) j (opId j) = opId := by
        funext a b; by_cases en : a=j <;> simp [replaceRow,en]
      rw [same,opDet_id]; simp [opId]
    · rw [opDet_repeated_row _ _ _ e]; simp [opId,Ne.symm e]
  have dot := congrFun (opId_mulVec v) j
  rw [← show v j=1+(k j:Rat) by simp [v,opId],← dot]
  apply finSum_congr
  intro i; rw [cof]; exact Rat.mul_comm ..

private theorem update_apply {h : Nat} (j : Fin h) (k : Fin h → Int) (y : Fin h → Rat) (i : Fin h) :
    opMulVec (updateMatrix j k) y i = y i+(k i:Rat)*y j := by
  change finSum (fun m => (opId i m+(k i:Rat)*opId j m)*y m) = _
  rw [finSum_congr (g:=fun m => opId i m*y m+(k i:Rat)*(opId j m*y m)) (fun _ => by grind only),
    finSum_add,finSum_scale]
  rw [← congrFun (opId_mulVec y) i,← congrFun (opId_mulVec y) j]; rfl

private theorem matrix_step {h : Nat} (A : Frame h) (j : Fin h) (k : Fin h → Int) :
    (A.step j k).matrix = opComp (updateMatrix j k) A.matrix := by
  funext i c
  change ((A.act _ i c + k i*A.act _ j c : Int) : Rat) = _
  rw [Rat.intCast_add,Rat.intCast_mul]
  let y := fun i => A.matrix i c
  change y i+(k i:Rat)*y j=finSum (fun m => (opId i m+(k i:Rat)*opId j m)*y m)
  exact (update_apply j k y i).symm

/-- An integer linear test on integral rows. -/
structure Test (I : Type) where
  eval : (I → Int) → Int
  addScaled : ∀ (u v : I → Int) (s : Int), eval (fun i => u i+s*v i) = eval u+s*eval v

/-- Raise each entry of the source row to p^e before pairing with the target. -/
def frobeniusTest {I : Type} (xs : List I) (p e : Nat) (source : I → Int) : Test I where
  eval target := listSum (fun x => (source x)^(p^e)*target x) xs
  addScaled u v s := by
    rw [← listSum_scale, ← listSum_add]
    exact listSum_congr_on fun _ _ => by grind only

private theorem pivot_inverse {p : Nat} (hp : Near.IsPrime p) {x : Int} (hx : ¬(p:Int) ∣ x) :
    ∃ s t : Int, s*x + t*p = 1 := by
  have cd : x.natAbs.gcd p = 1 := (hp.2 _ (Nat.gcd_dvd_right ..)).resolve_right fun eq =>
    hx (Int.ofNat_dvd_left.mpr (eq ▸ Nat.gcd_dvd_left x.natAbs p))
  have bz := bezoutCoefficients_gcd x.natAbs p
  rw [cd] at bz
  change _= (1 : Int) at bz
  rcases Int.natAbs_eq x with e | e
  · exact ⟨_,_,by simpa only [← e] using bz⟩
  · refine ⟨-(bezoutCoefficients x.natAbs p).1, (bezoutCoefficients x.natAbs p).2, ?_⟩
    rw [e,Int.neg_mul_neg]; simpa using bz

/-- Impose one test on an existing frame. If it already vanishes the index cost is zero.
Otherwise Bezout gives a pivot and simultaneous elimination of all remaining rows. -/
private theorem impose {h p : Nat} {I : Type} (hp : Near.IsPrime p) (Y : Fin h → I → Int)
    (A : Frame h) (f : Test I) : ∃ B : Frame h, ∃ s : Nat, s ≤ 1 ∧
    opDet B.matrix = (p:Rat)^s * opDet A.matrix ∧
    (∀ i, (p:Int) ∣ f.eval (B.act Y i)) ∧
    ∀ g : Test I, (∀ i, (p:Int) ∣ g.eval (A.act Y i)) → ∀ i, (p:Int) ∣ g.eval (B.act Y i) := by
  by_cases already : ∀ i, (p:Int) ∣ f.eval (A.act Y i)
  · exact ⟨A,0,by decide,by simp,already,fun _ H => H⟩
  · obtain ⟨j,miss⟩ := Classical.not_forall.mp already
    let a := fun i => f.eval (A.act Y i)
    obtain ⟨s,t,bez⟩ := pivot_inverse hp miss
    let k := fun i => if i=j then (p:Int)-1 else -a i*s
    refine ⟨A.step j k,1,by decide,?_,?_,?_⟩
    · rw [matrix_step,opDet_comp,det_update]
      simp [k,Rat.intCast_sub]; change (1+((p:Rat)-1))*_=_; grind only
    · intro i
      change (p:Int) ∣ f.eval (fun x => A.act Y i x+k i*A.act Y j x)
      rw [f.addScaled]; change (p:Int) ∣ a i+k i*a j
      change s*a j+t*p=1 at bez
      by_cases eq : i=j
      · subst i; refine ⟨a j,?_⟩; simp [k]; grind only
      · refine ⟨a i*t,?_⟩; simp [k,eq]; grind only
    · intro g H i
      change (p:Int) ∣ g.eval (fun x => A.act Y i x+k i*A.act Y j x)
      rw [g.addScaled]
      exact Int.dvd_add (H i) (Int.dvd_mul_of_dvd_right (H j))

/-- Arbitrarily many tests, arbitrary target height. A test that vanishes on the current
frame leaves it unchanged. The determinant pays at most one prime per listed test. -/
theorem exists_null_frame {h p : Nat} {I : Type} (hp : Near.IsPrime p)
    (Y : Fin h → I → Int) (tests : List (Test I)) :
    ∃ A : Frame h, ∃ s ≤ tests.length, opDet A.matrix = (p:Rat)^s ∧
      ∀ f ∈ tests, ∀ i, (p:Int) ∣ f.eval (A.act Y i) := by
  induction tests with
  | nil =>
    refine ⟨.id,0,Nat.le_refl 0,?_,by simp⟩
    rw [Frame.matrix_id,opDet_id,Rat.pow_zero]
  | cons f fs ih =>
    obtain ⟨A,s,hs,det,good⟩ := ih
    obtain ⟨B,t,ht,dm,now,old⟩ := impose hp Y A f
    refine ⟨B,t+s,by simp; omega,?_,?_⟩
    · rw [dm,det,Semiring.pow_add]
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact now
      · exact old g (good g hmem)

#print axioms exists_null_frame
end RH.GRH.NullFrames

namespace RH.GRH.NullFrames
open Lean.Grind Std Kernel.Operators

/-- The table defined by elementary integer row operations is exactly the matrix
acting on the original rows, after embedding the integral entries into ℚ. -/
theorem Frame.act_eq_mulVec {h : Nat} {I : Type} (A : Frame h) (Y : Fin h → I → Int) (x : I) :
    (fun i => (A.act Y i x : Rat)) = opMulVec A.matrix (fun i => (Y i x : Rat)) := by
  induction A with
  | id =>
    rw [Frame.matrix_id,opId_mulVec]; rfl
  | step A j k ih =>
    rw [matrix_step,opComp_mulVec,← ih]; funext i
    rw [update_apply]; change ((_+_*_:Int):Rat)=_
    rw [Rat.intCast_add,Rat.intCast_mul]

private theorem preserves {h p : Nat} {I : Type} (A : Frame h) (Y : Fin h → I → Int)
    (g : Test I) (initial : ∀ i, (p:Int) ∣ g.eval (Y i)) :
    ∀ i, (p:Int) ∣ g.eval (A.act Y i) := by
  induction A with
  | id => exact initial
  | step A j k ih =>
    intro i
    change (p:Int) ∣ g.eval (fun x => A.act Y i x+k i*A.act Y j x)
    rw [g.addScaled]; exact Int.dvd_add (ih i) (Int.dvd_mul_of_dvd_right (ih j))

private def residual {I : Type} (f : Test I) (gs : List (Test I)) (coeff : Test I → Int) : Test I where
  eval u := f.eval u-listSum (fun g => coeff g*g.eval u) gs
  addScaled u v s := by
    rw [f.addScaled]
    rw [listSum_congr_on (g:=fun g : Test I => coeff g*g.eval u+s*(coeff g*g.eval v))
      (fun g _ => by rw [g.addScaled]; grind only),listSum_add,listSum_scale]
    grind only

/-- A generating list for the row signatures over F_p. Coefficients are chosen per
test and need only represent its evaluations on the original h rows. -/
def Generates {h p : Nat} {I : Type} (Y : Fin h → I → Int)
    (generators tests : List (Test I)) : Prop :=
  ∀ f ∈ tests, ∃ coeff : Test I → Int, ∀ i,
    (p:Int) ∣ f.eval (Y i)-listSum (fun g => coeff g*g.eval (Y i)) generators

/-- Rank-sensitive simultaneous elimination. Any r generators of the *actual residues*
of the test rows cost at most r prime factors in the determinant. This also applies
when there are arbitrarily many redundant Frobenius sources or derivative orders. -/
theorem exists_null_frame_of_generators {h p : Nat} {I : Type} (hp : Near.IsPrime p)
    (Y : Fin h → I → Int) (generators tests : List (Test I))
    (span : Generates (p:=p) Y generators tests) :
    ∃ A : Frame h, ∃ s ≤ generators.length, opDet A.matrix = (p:Rat)^s ∧
      ∀ f ∈ tests, ∀ i, (p:Int) ∣ f.eval (A.act Y i) := by
  have sum_dvd {p : Nat} {S : Type} (xs : List S) (v : S → Int)
      (hv : ∀ x ∈ xs, (p:Int) ∣ v x) : (p:Int) ∣ listSum v xs := by
    induction xs with
    | nil => exact Int.dvd_zero _
    | cons x xs ih => exact Int.dvd_add (hv x (by simp)) (ih fun y hy => hv y (by simp [hy]))
  obtain ⟨A,s,bound,det,good⟩ := exists_null_frame hp Y generators
  refine ⟨A,s,bound,det,fun f hf i => ?_⟩
  obtain ⟨coeff,rel⟩ := span f hf
  have equality := preserves (p:=p) A Y (residual f generators coeff) rel i
  have rest := sum_dvd (p:=p) generators (fun g => coeff g*g.eval (A.act Y i))
    (fun g hg => Int.dvd_mul_of_dvd_right (good g hg i))
  simpa [residual] using Int.dvd_add equality rest

/-- The integer determinant cost for one target at every specified directed
Frobenius coupling p^e. Its exponent is bounded by the number of residual
generators irrespective of the number of source rows or target row dimension. -/
theorem exists_frobenius_null_frame {h p : Nat} {I : Type} (hp : Near.IsPrime p)
    (points : List I) (Y : Fin h → I → Int) (sources : List (Nat × (I → Int))) (gens : List (Test I))
    (span : Generates (p:=p) Y gens (sources.map fun v => frobeniusTest points p v.1 v.2)) :
    ∃ A : Frame h, ∃ s ≤ gens.length, opDet A.matrix = (p:Rat)^s ∧
      ∀ v ∈ sources, ∀ i, (p:Int) ∣ listSum (fun x => (v.2 x)^(p^v.1)*A.act Y i x) points := by
  obtain ⟨A,s,hs,det,allTests⟩ := exists_null_frame_of_generators hp Y gens _ span
  exact ⟨A,s,hs,det,fun v hv => allTests _ (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩

#print axioms Frame.act_eq_mulVec
#print axioms exists_frobenius_null_frame
end RH.GRH.NullFrames

namespace RH.GRH.NullFrames
open Lean.Grind Std Kernel.Operators

private def scaleRows {h : Nat} (p : Nat) : List (Fin h) → Frame h
  | [] => .id
  | j::js => .step (scaleRows p js) j fun i => if i=j then (p:Int)-1 else 0

private theorem scaleRows_act {h : Nat} {I : Type} (p : Nat) (js : List (Fin h))
    (nd : js.Nodup) (Y : Fin h → I → Int) (i : Fin h) (x : I) :
    (scaleRows p js).act Y i x = if i ∈ js then (p:Int)*Y i x else Y i x := by
  induction js with
  | nil => simp [scaleRows,Frame.act]
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases e : i=j
    · subst j; simp [scaleRows,Frame.act,ih tail,fresh]; grind only
    · simp [scaleRows,Frame.act,ih tail,e]

private theorem det_scaleRows {h : Nat} (p : Nat) (js : List (Fin h)) :
    opDet (scaleRows p js).matrix = (p:Rat)^js.length := by
  induction js with
  | nil =>
    change opDet (Frame.id (h:=h)).matrix = _; rw [Frame.matrix_id,opDet_id]; rfl
  | cons j js ih =>
    rw [scaleRows,matrix_step,opDet_comp,det_update,ih]
    simp only [ite_true,Rat.intCast_sub,Rat.intCast_one,List.length_cons,Rat.pow_succ]
    change (1+((p:Rat)-1))*_=_; grind only

/-- No generating family needs to be supplied to use the sharp bound. A single frame
works and its index exponent is at most both h and the length of *every* generating
list of the residue row signatures. This includes zero, repeated, and dependent rows. -/
theorem exists_rank_bounded_null_frame {h p : Nat} {I : Type} (hp : Near.IsPrime p)
    (Y : Fin h → I → Int) (tests : List (Test I)) :
    ∃ A : Frame h, ∃ s ≤ h, opDet A.matrix = (p:Rat)^s ∧
      (∀ f ∈ tests, ∀ i, (p:Int) ∣ f.eval (A.act Y i)) ∧
      ∀ gens, Generates (p:=p) Y gens tests → s ≤ gens.length := by
  let valid := fun s : Nat => ∃ A : Frame h, opDet A.matrix = (p:Rat)^s ∧
      ∀ f ∈ tests, ∀ i, (p:Int) ∣ f.eval (A.act Y i)
  have keeps : valid h := by
    let all := List.finRange h
    refine ⟨scaleRows p all,by simpa [all] using det_scaleRows p all,?_⟩
    intro f _ i
    have eq : (scaleRows p all).act Y i = fun x => (p:Int)*Y i x := by
      funext x; rw [scaleRows_act p all (List.nodup_finRange _)]; simp [all]
    have zero := f.addScaled (fun _ => 0) (fun _ => 0) 1
    simp only [Int.mul_zero,Int.add_zero,Int.one_mul] at zero
    have z : f.eval (fun _ => 0) = 0 := by omega
    rw [eq]
    have scaled := f.addScaled (fun _ => 0) (Y i) (p:Int)
    simp only [Int.zero_add,z] at scaled
    exact ⟨_,scaled⟩
  obtain ⟨s,⟨A,det,killed⟩,minimal⟩ := Real.least_nat (P:=valid) ⟨h,keeps⟩
  refine ⟨A,s,minimal h keeps,det,killed,?_⟩
  intro gens span
  obtain ⟨B,t,ht,dm,kill⟩ := exists_null_frame_of_generators hp Y gens tests span
  exact Nat.le_trans (minimal t ⟨B,dm,kill⟩) ht

#print axioms exists_rank_bounded_null_frame
end RH.GRH.NullFrames
