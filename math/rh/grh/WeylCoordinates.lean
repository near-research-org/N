import grh.FrameJets
import grh.CongruenceAttack

/-! Coefficient extraction for flag-minor products on a two-letter row
alphabet. A height-two column must be (0,1). The singleton entries following
the rectangles are a weakly increasing sequence of zeros and ones. -/
set_option autoImplicit false
namespace RH.GRH.WeylCoordinates
open Lean.Grind Kernel.Operators JetDivisibility FrameJets DifferentialPolynomial
attribute [local instance] Ring.intCast
universe u
variable {R : Type u} [CommRing R]

/-- The three possible nonempty flag columns on two ordered letters. -/
inductive Column where | full | zero | one deriving DecidableEq

def Column.indices : Column → List Nat × List Nat
  | .full => ([0,1],[0,1]) | .zero => ([0],[0]) | .one => ([1],[0])

private def diag : Column → Word
  | .full => [0,3] | .zero => [0] | .one => [2]

/-- Matrix variables are numbered 2i+j; the four labels are independent. -/
def entry (i j : Nat) := 2*i+j

/-- The coefficient pairing on the signed differential words. -/
private def readWords (A : Operator) (f : Word → R) : R :=
  listSum (fun t => (t.1:R)*f t.2) A

private theorem read_compose (A B : Operator) (f : Word → R) :
    readWords (compose A B) f=readWords A (fun u => readWords B (fun v => f (u++v))) := by
  unfold compose readWords; rw [listSum_flatMap]
  apply listSum_congr_on; rintro ⟨a,u⟩ _
  rw [listSum_map,←listSum_scale]; apply listSum_congr_on; rintro ⟨b,v⟩ _
  change ((a*b:Int):R)*f (u++v)=(a:R)*((b:R)*f (u++v))
  rw [Ring.intCast_mul,Semiring.mul_assoc]

private theorem read_variable_symbol (A : Operator) (f : Monomial → R) :
    (symbol variableSymbol A).read f=readWords A (fun w => f (monomial w)) := by
  rw [symbol,read_listSum,readWords]; apply listSum_congr_on; rintro ⟨c,w⟩ _
  change (constant (c:R)*(w.map variableSymbol).prod).read f=_
  rw [read_constant_mul,variable_word]; change (c:R)*(1*f _)=_; rw [Semiring.one_mul]

private theorem column_read (c : Column) (f : Word → R) (off : ∀ w, 1∈w → f w=0) :
    readWords (minorTerms entry c.indices.1 c.indices.2) f = f (diag c) := by
  cases c with
  | full =>
    change ((1:Int):R)*f [0,3]+(((-1:Int):R)*f [1,2]+0)=f [0,3]
    rw [off [1,2] (by decide),Ring.intCast_one]; grind only
  | zero =>
    change ((1:Int):R)*f [0]+0=f [0]
    rw [Ring.intCast_one,Semiring.one_mul,Semiring.add_zero]
  | one =>
    change ((1:Int):R)*f [2]+0=f [2]
    rw [Ring.intCast_one,Semiring.one_mul,Semiring.add_zero]

private theorem read_flags (cs : List Column) (f : Word → R) (off : ∀ w, 1∈w → f w=0) :
    readWords (schurOperator entry (cs.map Column.indices)) f=f (cs.flatMap diag) := by
  induction cs generalizing f with
  | nil => change ((1:Int):R)*f []+0=f []; rw [Ring.intCast_one,Semiring.one_mul,Semiring.add_zero]
  | cons c cs ih =>
    change readWords (compose (minorTerms entry c.indices.1 c.indices.2) (schurOperator entry (cs.map Column.indices))) f=_
    rw [read_compose]
    have body (u : Word) : readWords (schurOperator entry (cs.map Column.indices)) (fun v => f (u++v)) =
        f (u++cs.flatMap diag) := ih _ (fun w h => off (u++w) (List.mem_append.mpr (.inr h)))
    rw [funext body]
    exact column_read c _ (fun w h => off (w++cs.flatMap diag) (List.mem_append.mpr (.inl h)))

/-- There are k full columns and q singleton columns. The parameter i
counts the ones in the latter, hence ranges from zero through q. Increasing
k appends the corresponding full determinant twist. -/
def tableau (k q : Nat) (i : Fin (q+1)) : List Column :=
  List.replicate k .full ++ List.replicate (q-i.val) .zero ++ List.replicate i.val .one

/-- Strictly increasing full columns and weakly increasing singleton entries
give exactly the canonical shapes used here. -/
theorem rank_two_tableau_shape (full : List (Fin 2 → Fin 2)) (singles : List (Fin 2))
    (strict : ∀ c∈full, (c 0).val<(c 1).val) (sorted : singles.Pairwise (fun a b => a.val≤b.val)) :
    ∃ i : Fin (singles.length+1), (tableau full.length singles.length i).map Column.indices =
      (full.map fun c => ([(c 0).val,(c 1).val],[0,1])) ++
      (singles.map fun a => ([a.val],[0])) := by
  let I : Fin (singles.length+1) := ⟨singles.count 1,Nat.lt_succ_of_le List.count_le_length⟩
  refine ⟨I,?_⟩
  have fulls : (full.map fun c => ([(c 0).val,(c 1).val],([0,1]:List Nat)))=
      List.replicate full.length Column.full.indices := by
    apply List.eq_replicate_iff.mpr
    refine ⟨List.length_map _,?_⟩
    rintro _ h; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    have lo := strict c hc; have hi := (c 1).isLt
    rw [show (c 0).val=0 by omega,show (c 1).val=1 by omega]; rfl
  have order (xs : List (Fin 2)) (ok : xs.Pairwise (fun a b => a.val≤b.val)) :
      xs=List.replicate (xs.length-xs.count 1) 0 ++ List.replicate (xs.count 1) 1 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ⟨head,tail⟩ := List.pairwise_cons.mp ok
      by_cases zero : a=0
      · subst a
        rw [List.count_cons_of_ne (by decide : (0:Fin 2)≠1),List.length_cons,
          show xs.length+1-xs.count 1=(xs.length-xs.count 1)+1 by have h := List.count_le_length (a:=(1:Fin 2)) (l:=xs); omega,
          List.replicate_succ,List.cons_append,←ih tail]
      · have hi := a.isLt; have a1 : a=1 := Fin.ext (by change a.val=1; have : a.val≠0 := fun h => zero (Fin.ext h); omega)
        subst a; have eq : xs=List.replicate xs.length 1 := List.eq_replicate_of_mem (fun b hb => by
          have h := head b hb; have l := b.isLt; apply Fin.ext; change 1≤b.val at h; change b.val=1; omega)
        have count := congrArg (List.count (1:Fin 2)) eq
        rw [List.count_replicate_self] at count
        rw [List.count_cons_self,count,List.length_cons,Nat.sub_self,List.replicate_zero,List.nil_append,List.replicate_succ,←eq]
  have singleEq := congrArg (List.map (fun a : Fin 2 => ([a.val],[0]))) (order singles sorted)
  rw [List.map_append,List.map_replicate,List.map_replicate] at singleEq
  simp only [tableau,List.map_append,List.map_replicate,fulls,singleEq,List.append_assoc]
  rfl

def pivotWord (k q : Nat) (i : Fin (q+1)) : Word := (tableau k q i).flatMap diag

/-- The genuine flag polynomial, as the product of the kernel's minors
in the two-by-two matrix of distinct variables. -/
def flagPolynomial (k q : Nat) (i : Fin (q+1)) : DifferentialPolynomial R :=
  (((tableau k q i).map Column.indices).map fun m =>
    minor (fun row col => variableSymbol (R:=R) (entry row col)) m.2 m.1).prod

private theorem no_off (cs : List Column) : 1∉cs.flatMap diag := by
  intro h; obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp h
  cases c <;> simp [diag] at hc

private theorem pivot_count (k q : Nat) (i : Fin (q+1)) : (pivotWord k q i).count 2=i.val := by
  have count_blocks (c : Column) (n : Nat) :
      ((List.replicate n c).flatMap diag).count 2 = n*((diag c).count 2) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.replicate_succ,List.flatMap_cons,List.count_append,ih,Nat.succ_mul]; omega
  simp only [pivotWord,tableau,List.flatMap_append,List.count_append,count_blocks,
    show (diag .full).count 2=0 by decide,show (diag .zero).count 2=0 by decide,show (diag .one).count 2=1 by decide,
    Nat.mul_zero,Nat.mul_one,Nat.zero_add]

private theorem pivot_distinct {k q : Nat} {i j : Fin (q+1)}
    (eq : monomial (pivotWord k q i)=monomial (pivotWord k q j)) : i=j := by
  have per : (pivotWord k q i).Perm (pivotWord k q j) := Quotient.exact eq
  have h := List.perm_iff_count.mp per 2
  rw [pivot_count,pivot_count] at h
  exact Fin.ext h

/-- Coefficient of a commuting monomial in a native differential polynomial. -/
noncomputable def coefficient (P : DifferentialPolynomial R) (m : Monomial) : R := by
  classical exact P.read (fun x => if x=m then 1 else 0)

/-- The selected ordinary monomial coefficients form the identity matrix,
in every shape and over every commutative coefficient ring. -/
theorem flag_coefficient (k q : Nat) (i j : Fin (q+1)) :
    coefficient (flagPolynomial (R:=R) k q i) (monomial (pivotWord k q j)) = if i=j then 1 else 0 := by
  classical
  let m := monomial (pivotWord k q j)
  let f (x : Monomial) : R := if x=m then 1 else 0
  have off (w : Word) (h : 1∈w) : f (monomial w)=0 := by
    apply ite_eq_right
    intro eq
    have per : w.Perm (pivotWord k q j) := Quotient.exact eq
    exact no_off _ (per.mem_iff.mp h)
  change ((((tableau k q i).map Column.indices).map fun a => minor (fun row col => variableSymbol (R:=R) (entry row col)) a.2 a.1).prod).read f=_
  rw [←symbol_schur,read_variable_symbol,read_flags _ _ off]
  change (if monomial (pivotWord k q i)=monomial (pivotWord k q j) then (1:R) else 0)=_
  by_cases eq : i=j
  · subst i; simp
  · have ne : monomial (pivotWord k q i)≠monomial (pivotWord k q j) := fun e => eq (pivot_distinct e)
    rw [ite_eq_right eq,ite_eq_right ne]

/-- A general linear combination of the actual flag-minor products. -/
def combination (k q : Nat) (x : Fin (q+1) → R) : DifferentialPolynomial R :=
  listSum (fun i => constant (x i)*flagPolynomial k q i) (List.finRange (q+1))

/-- Every tableau coordinate is an ordinary monomial coefficient of the
combination. The same pivot works after any common determinant twist. -/
theorem rank_two_coordinate (k q : Nat) (x : Fin (q+1) → R) (j : Fin (q+1)) :
    coefficient (combination k q x) (monomial (pivotWord k q j))=x j := by
  classical
  unfold coefficient combination; rw [read_listSum]
  let delta (i : Fin (q+1)) := if i=j then x j else 0
  have eq (i : Fin (q+1)) : (constant (x i)*flagPolynomial k q i).read
      (fun a => if a=monomial (pivotWord k q j) then 1 else 0)=delta i := by
    rw [read_constant_mul]
    change x i * coefficient (flagPolynomial k q i) (monomial (pivotWord k q j))=_
    rw [flag_coefficient]; by_cases h : i=j <;> simp [delta,h,Semiring.mul_one,Semiring.mul_zero]
  rw [funext eq]
  have single (xs : List (Fin (q+1))) (nd : xs.Nodup) :
      listSum delta xs= if j∈xs then x j else 0 := by
    induction xs with
    | nil => simp [listSum]
    | cons a xs ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      by_cases h : a=j
      · subst a; simp [listSum,delta,fresh,ih tail,Semiring.add_zero]
      · simp [listSum,delta,h,Ne.symm h,ih tail,AddCommMonoid.zero_add]
  rw [single _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange j)]

/-- Coefficient membership in any additive subgroup, or any predicate at
all, transfers to every rank-two tableau coordinate. -/
theorem rank_two_coord_mem (k q : Nat) (x : Fin (q+1) → R) (P : DifferentialPolynomial R)
    (expansion : combination k q x=P) (A : R → Prop) (bounded : ∀ m, A (coefficient P m)) :
    ∀ i, A (x i) := fun i => (rank_two_coordinate k q x i) ▸ (expansion ▸ bounded _)

/-- Evaluation of each commuting monomial at the lower unipotent matrix
with diagonal (1,1), upper-right entry 0 and lower-left entry t. -/
def unipotentTest (t : R) : Monomial → R :=
  Quotient.lift (fun w => if 1∈w then 0 else t^(w.count 2)) (by
    intro a b eq
    have p : a.Perm b := eq
    by_cases one : 1∈a
    · rw [ite_eq_left one,ite_eq_left (p.mem_iff.mp one)]
    · rw [ite_eq_right one,ite_eq_right (fun h => one (p.mem_iff.mpr h)), List.perm_iff_count.mp p 2])

/-- On every raw monomial this is ordinary evaluation, by the product of
the specialized matrix entries. Variable labels outside the block map to one. -/
theorem unipotent_monomial (t : R) (w : Word) :
    unipotentTest t (monomial w)=
      (w.map fun a => if a=1 then 0 else if a=2 then t else 1).prod := by
  change (if 1∈w then 0 else t^(w.count 2))=_
  induction w with
  | nil => simp [Semiring.pow_zero]
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,←ih]
    by_cases one : a=1
    · subst a; simp [Semiring.zero_mul]
    by_cases two : a=2
    · subst a; by_cases has : 1∈w <;> simp [has,Semiring.pow_succ,Semiring.mul_zero,CommSemiring.mul_comm]
    · by_cases has : 1∈w <;> simp [one,Ne.symm one,two,has,Semiring.one_mul,List.count_cons_of_ne two]

def unipotentValue (P : DifferentialPolynomial R) (t : R) : R := P.read (unipotentTest t)

theorem unipotent_flag (k q : Nat) (i : Fin (q+1)) (t : R) :
    unipotentValue (flagPolynomial k q i) t=t^i.val := by
  have off (w : Word) (h : 1∈w) : unipotentTest t (monomial w)=0 := ite_eq_left h
  unfold unipotentValue flagPolynomial
  rw [←symbol_schur,read_variable_symbol,read_flags _ _ off]
  change (if 1∈pivotWord k q i then 0 else t^((pivotWord k q i).count 2))=t^i.val
  rw [ite_eq_right (show 1∉pivotWord k q i from no_off _),pivot_count]

private theorem sum_powers {S : Type _} [Field S] {n : Nat} (x : Fin n → S) (t : S) :
    listSum (fun i : Fin n => x i*t^i.val) (List.finRange n)=
      Congruence.evalPoly ((List.finRange n).map x) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,listSum,listSum_map,Congruence.evalPoly]
    change x 0*t^0+listSum (fun i : Fin n => x i.succ*t^(i.val+1)) (List.finRange n)=_
    have step (i : Fin n) : x i.succ*t^(i.val+1)=t*(x i.succ*t^i.val) := by rw [Semiring.pow_succ]; grind only
    rw [funext step,listSum_scale,ih (fun i => x i.succ),Semiring.pow_zero,Semiring.mul_one]; rfl

/-- On lower unipotent matrices the entire flag polynomial becomes the
ordinary univariate polynomial whose coefficients are its tableau coordinates. -/
theorem unipotent_combination {S : Type _} [Field S] (k q : Nat) (x : Fin (q+1) → S) (t : S) :
    unipotentValue (combination k q x) t=Congruence.evalPoly ((List.finRange (q+1)).map x) t := by
  unfold combination unipotentValue
  rw [read_listSum,←sum_powers]; apply listSum_congr_on; intro i _
  rw [read_constant_mul]; exact congrArg (x i*·) (unipotent_flag k q i t)

/-- A bound for the evaluated rank-two flag combination on q+1 or more
distinct integral residue classes bounds every tableau coordinate, with
no factor depending on the modulus, determinant twist, or number of boxes. -/
theorem rank_two_coord_of_evaluations {K F : Type _} [Field K] [Kernel.Scalar F]
    (v : Kernel.Ledger.UltrametricNorm K F) (k q : Nat) (x : Fin (q+1) → K) (grid : List K)
    (H : F) (size : q<grid.length) (integral : ∀ t∈grid, v.norm t≤1)
    (separated : grid.Pairwise fun a b => v.norm (b-a)=1)
    (bound : ∀ t∈grid, v.norm (unipotentValue (combination k q x) t)≤H) :
    ∀ i, v.norm (x i)≤H := by
  intro i
  let cs := (List.finRange (q+1)).map x
  obtain ⟨t,ht,all⟩ := Congruence.simultaneous_large_evaluations v [()] (fun _ => cs) (fun _ => v.norm (x i))
    grid integral separated (fun _ _ => ⟨x i,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,Std.le_refl _⟩)
    (by simpa [listSum,cs] using size)
  have one := all () (List.mem_singleton.mpr rfl)
  exact Std.le_trans one ((unipotent_combination k q x t) ▸ bound t ht)

#print axioms rank_two_coord_of_evaluations

#print axioms rank_two_coord_mem
end RH.GRH.WeylCoordinates
