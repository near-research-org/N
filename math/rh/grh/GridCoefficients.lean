import grh.CongruenceAttack

/-! Simultaneous coefficient extraction on finite Cartesian residue grids.
The point may be shared by many multivariate polynomials. Each coordinate
needs more nodes than the sum of the degree bounds in that coordinate. -/

set_option autoImplicit false
namespace RH.GRH.GridCoefficients
open Lean.Grind Std Kernel Kernel.Operators Kernel.Ledger RH.GRH.Congruence

attribute [local instance] Max.leftLeaningOfLE

universe u v w
variable {K : Type u} [Field K] {F : Type v} [Scalar F] {I : Type w}

@[reducible] def Polynomial (K : Type u) : Nat → Type u
  | 0 => K
  | d+1 => List (Polynomial K d)

def evaluate : {d : Nat} → Polynomial K d → (Fin d → K) → K
  | 0,c,_ => c
  | d+1,P,x => evalPoly (P.map fun q => @evaluate d q (fun i => x i.succ)) (x 0)

def coefficients : {d : Nat} → Polynomial K d → List K
  | 0,c => [c]
  | d+1,P => P.flatMap (@coefficients d)

def Fits : {d : Nat} → Polynomial K d → (Fin d → Nat) → Prop
  | 0,_,_ => True
  | d+1,P,degrees => P.length-1 ≤ degrees 0 ∧ ∀ q∈P, @Fits d q (fun i => degrees i.succ)

private def zeroPoly : (d : Nat) → Polynomial K d
  | 0 => 0
  | _+1 => []

private theorem nat_sum_mono (xs : List I) (f g : I → Nat) (h : ∀ i∈xs, f i≤g i) :
    listSum f xs≤listSum g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih => exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

/-- A large coefficient in each row survives evaluation at one common
grid point. Residue fields and coefficient fields may have any characteristic. -/
theorem simultaneous {d : Nat} (v : UltrametricNorm K F) (rows : List I) (P : I → Polynomial K d)
    (degrees : I → Fin d → Nat) (grid : Fin d → List K) (B : I → F)
    (shape : ∀ j∈rows, Fits (P j) (degrees j))
    (large : ∀ j∈rows, ∃ c∈coefficients (P j), B j≤v.norm c)
    (size : ∀ i, listSum (fun j => degrees j i) rows < (grid i).length)
    (integral : ∀ i x, x∈grid i → v.norm x≤1)
    (separated : ∀ i, (grid i).Pairwise fun a b => v.norm (b-a)=1) :
    ∃ x : Fin d → K, (∀ i, x i∈grid i) ∧ ∀ j∈rows, B j≤v.norm (evaluate (P j) x) := by
  classical
  induction d with
  | zero =>
    refine ⟨Fin.elim0,fun i => i.elim0,?_⟩
    intro j hj; obtain ⟨c,hc,bc⟩ := large j hj
    change c∈[P j] at hc; simpa only [evaluate,List.mem_singleton.mp hc] using bc
  | succ d ih =>
    have sub (j : I) (hj : j∈rows) : ∃ q∈P j, ∃ c∈coefficients q, B j≤v.norm c := by
      obtain ⟨c,hc,b⟩ := large j hj
      obtain ⟨q,hq,cq⟩ := List.mem_flatMap.mp hc
      exact ⟨q,hq,c,cq,b⟩
    let Q (j : I) : Polynomial K d := if hj : j∈rows then (sub j hj).choose else zeroPoly d
    have chosen (j : I) (hj : j∈rows) : Q j∈P j ∧ ∃ c∈coefficients (Q j), B j≤v.norm c := by
      simpa only [Q,dite_eq_left hj] using (sub j hj).choose_spec
    obtain ⟨y,hy,good⟩ := ih Q (fun j i => degrees j i.succ) (fun i => grid i.succ)
      (fun j hj => (shape j hj).2 _ (chosen j hj).1) (fun j hj => (chosen j hj).2)
      (fun i => size i.succ) (fun i => integral i.succ) (fun i => separated i.succ)
    let cs (j : I) := (P j).map fun q => evaluate q y
    obtain ⟨a,ha,values⟩ := simultaneous_large_evaluations v rows cs B (grid 0) (integral 0)
      (separated 0) (fun j hj => ⟨evaluate (Q j) y,List.mem_map.mpr ⟨Q j,(chosen j hj).1,rfl⟩,good j hj⟩)
      (Nat.lt_of_le_of_lt (nat_sum_mono _ _ _ (fun j hj => by simpa only [cs,List.length_map] using (shape j hj).1)) (size 0))
    refine ⟨Fin.cases a y,?_,?_⟩
    · exact Fin.cases ha hy
    · intro j hj; simpa only [evaluate,Fin.cases_zero,Fin.cases_succ,cs] using values j hj

private theorem maximum_coefficient (v : UltrametricNorm K F) (xs : List K) (hn : xs≠[]) :
    ∃ z∈xs, ∀ c∈xs, v.norm c≤v.norm z := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases empty : xs=[]
    · subst xs; exact ⟨a,by simp,by simp⟩
    · obtain ⟨b,hb,maxb⟩ := ih empty
      by_cases h : v.norm a≤v.norm b
      · exact ⟨b,by simp [hb],fun c hc => (List.mem_cons.mp hc).elim (fun eq => eq ▸ h) (maxb c)⟩
      · exact ⟨a,by simp,fun c hc => (List.mem_cons.mp hc).elim (fun eq => eq ▸ le_refl _)
          (fun tail => le_trans (maxb c tail) (le_of_not_ge h))⟩

/-- For a finite family, one point bounds every coefficient of every
nonempty coefficient list by the corresponding polynomial evaluation. -/
theorem all_coefficients {d : Nat} (v : UltrametricNorm K F) (rows : List I) (P : I → Polynomial K d)
    (degrees : I → Fin d → Nat) (grid : Fin d → List K)
    (shape : ∀ j∈rows, Fits (P j) (degrees j))
    (present : ∀ j∈rows, coefficients (P j)≠[])
    (size : ∀ i, listSum (fun j => degrees j i) rows < (grid i).length)
    (integral : ∀ i x, x∈grid i → v.norm x≤1)
    (separated : ∀ i, (grid i).Pairwise fun a b => v.norm (b-a)=1) :
    ∃ x : Fin d → K, (∀ i, x i∈grid i) ∧
      ∀ j∈rows, ∀ c∈coefficients (P j), v.norm c≤v.norm (evaluate (P j) x) := by
  classical
  let z (j : I) := if h : j∈rows then (maximum_coefficient v _ (present j h)).choose else 0
  have chosen (j : I) (h : j∈rows) : z j∈coefficients (P j) ∧
      ∀ c∈coefficients (P j), v.norm c≤v.norm (z j) := by
    simpa only [z,dite_eq_left h] using (maximum_coefficient v _ (present j h)).choose_spec
  obtain ⟨x,hx,h⟩ := simultaneous v rows P degrees grid (fun j => v.norm (z j)) shape
    (fun j hj => ⟨z j,(chosen j hj).1,le_refl _⟩) size integral separated
  exact ⟨x,hx,fun j hj c hc => le_trans ((chosen j hj).2 c hc) (h j hj)⟩

private theorem nested_upper {d : Nat} (v : UltrametricNorm K F) (P : Polynomial K d)
    (x : Fin d → K) (integral : ∀ i, v.norm (x i)≤1)
    (B : F) (positive : 0≤B) (bounded : ∀ c∈coefficients P, v.norm c≤B) :
    v.norm (evaluate P x)≤B := by
  induction d with
  | zero => exact bounded P (by simp [coefficients])
  | succ d ih =>
    have horner (xs : List K) (bound : ∀ c∈xs, v.norm c≤B) : v.norm (evalPoly xs (x 0))≤B := by
      induction xs with
      | nil => simpa only [evalPoly,v.norm_zero] using positive
      | cons c cs rest =>
        apply le_trans (v.norm_add_le_max ..)
        apply max_le_iff.mpr
        refine ⟨bound _ (List.mem_cons_self ..),?_⟩
        rw [v.norm_mul]
        have h := OrderedRing.mul_le_mul_of_nonneg_right (integral 0) (v.norm_nonneg (evalPoly cs (x 0)))
        exact le_trans (by simpa only [Semiring.one_mul] using h) (rest fun a ha => bound a (by simp [ha]))
    apply horner
    intro c hc; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    exact ih q _ (fun i => integral i.succ) (fun z hz => bounded z (List.mem_flatMap.mpr ⟨q,hq,hz⟩))

/-- At one common point every polynomial attains its coefficient maximum.
All other integral inputs, including points outside the finite grid, have
no larger value for any of the rows. -/
theorem common_maximum {d : Nat} (v : UltrametricNorm K F) (rows : List I) (P : I → Polynomial K d)
    (degrees : I → Fin d → Nat) (grid : Fin d → List K)
    (shape : ∀ j∈rows, Fits (P j) (degrees j))
    (present : ∀ j∈rows, coefficients (P j)≠[])
    (size : ∀ i, listSum (fun j => degrees j i) rows < (grid i).length)
    (integral : ∀ i x, x∈grid i → v.norm x≤1)
    (separated : ∀ i, (grid i).Pairwise fun a b => v.norm (b-a)=1) :
    ∃ x : Fin d → K, (∀ i, x i∈grid i) ∧ ∀ j∈rows,
      (∃ c∈coefficients (P j), v.norm (evaluate (P j) x)=v.norm c) ∧
      ∀ y : Fin d → K, (∀ i, v.norm (y i)≤1) → v.norm (evaluate (P j) y)≤v.norm (evaluate (P j) x) := by
  obtain ⟨x,hx,good⟩ := all_coefficients v rows P degrees grid shape present size integral separated
  refine ⟨x,hx,fun j hj => ?_⟩
  obtain ⟨c,hc,maxc⟩ := maximum_coefficient v _ (present j hj)
  have h := nested_upper v (P j) x (fun i => integral i _ (hx i)) _ (v.norm_nonneg c) maxc
  exact ⟨⟨c,hc,le_antisymm h (good j hj c hc)⟩,fun y hy =>
    nested_upper v _ y hy _ (v.norm_nonneg _) (good j hj)⟩

#print axioms all_coefficients
#print axioms common_maximum
end RH.GRH.GridCoefficients
