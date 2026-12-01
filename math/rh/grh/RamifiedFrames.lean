import grh.JetDivisibility
import Kernel.Ledger.Powers

/-! Simultaneous integral Frobenius frames with a common ramification root. -/

set_option autoImplicit false
namespace RH.GRH.RamifiedFrames
open Lean.Grind Std Kernel.Operators
open Kernel.Ledger (pow_mul)

/-- The vertices index places or place-height pairs. The Frobenius exponent
is bounded by top so that every cost has common denominator p^top. -/
structure Edge (m top : Nat) where
  source : Fin m
  target : Fin m
  exponent : Fin (top+1)

def active {m top : Nat} (height : Fin m → Nat) (exempt : Fin m → Bool) (c : Edge m top) : Bool :=
  !(height c.source == 1 && (exempt c.source || (height c.target == 1 && exempt c.target)))

private def sourceStep {m top : Nat} (p : Nat) (c : Edge m top) : Nat := p^(top-c.exponent.val)

private theorem sourceStep_mul {m top : Nat} (p : Nat) (c : Edge m top) :
    sourceStep p c*p^c.exponent.val=p^top := by
  rw [sourceStep,← Nat.pow_add,show top-c.exponent.val+c.exponent.val=top by have := c.exponent.isLt; omega]

def edgeCost {m top : Nat} (p : Nat) (w : Fin m → Nat) (c : Edge m top) : Nat :=
  min (sourceStep p c*w c.source) (p^top*w c.target)

private def choice {m top : Nat} (p : Nat) (w : Fin m → Nat) (c : Edge m top) : Fin m × Nat :=
  if sourceStep p c*w c.source ≤ p^top*w c.target then (c.source,sourceStep p c) else (c.target,p^top)

private def charge {m top : Nat} (p : Nat) (w : Fin m → Nat) (c : Edge m top) (v : Fin m) : Nat :=
  if v=(choice p w c).1 then (choice p w c).2 else 0

private theorem charge_covers {m top : Nat} (p : Nat) (w : Fin m → Nat) (c : Edge m top) :
    p^top ≤ charge p w c c.source*p^c.exponent.val+charge p w c c.target := by
  unfold charge choice
  split <;> simp only [ite_true]
  · rw [sourceStep_mul]; omega
  · omega

private theorem delta {m : Nat} (ls : List (Fin m)) (nd : ls.Nodup) (v : Fin m) (z : Nat) :
    listSum (fun i => if i=v then z else 0) ls=if v∈ls then z else 0 := by
  induction ls with
  | nil => simp [listSum]
  | cons a l ih =>
    have n := List.nodup_cons.mp nd
    by_cases h : a=v
    · subst v; simp [listSum,ih n.2,n.1]
    · simp [listSum,h,Ne.symm h,ih n.2]

private theorem charge_cost {m top : Nat} (p : Nat) (w : Fin m → Nat) (c : Edge m top) :
    listSum (fun v => charge p w c v*w v) (List.finRange m)=edgeCost p w c := by
  have choice_cost {m top : Nat} (p : Nat) (w : Fin m → Nat) (c : Edge m top) :
      (choice p w c).2*w (choice p w c).1=edgeCost p w c := by
    unfold choice edgeCost
    split <;> rename_i h <;> simp [Nat.min_def,h] <;> omega
  rw [←choice_cost]
  exact (listSum_congr_on (g:=fun v => if v=(choice p w c).1 then (choice p w c).2*w (choice p w c).1 else 0)
    (fun v _ => by by_cases h : v=(choice p w c).1 <;> simp [charge,h])).trans
    (by rw [delta _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)])

private theorem mem_le_sum {I : Type} (f : I → Nat) {x : I} {ls : List I} (mem : x∈ls) :
    f x ≤ listSum f ls := by
  induction ls with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · change f x≤f x+_; omega
    · have := ih h; change f x≤f a+_; omega

/-- Scalar exponent at a vertex, adding the costs of the edges assigned to it. -/
def vertexPower {m top : Nat} (p : Nat) (w : Fin m → Nat) (edges : List (Edge m top)) (v : Fin m) : Nat :=
  listSum (fun c => charge p w c v) edges

theorem weighted_cost {m top : Nat} (p : Nat) (w : Fin m → Nat) (edges : List (Edge m top)) :
    listSum (fun v => vertexPower p w edges v*w v) (List.finRange m)=listSum (edgeCost p w) edges := by
  induction edges with
  | nil => simp only [vertexPower,listSum,Nat.zero_mul,listSum_zero]
  | cons c l ih =>
    have expand v : vertexPower p w (c::l) v*w v = charge p w c v*w v+vertexPower p w l v*w v :=
      Nat.add_mul ..
    rw [listSum_congr_on (fun v _ => expand v),listSum_add,charge_cost,ih]; rfl

theorem covers {m top : Nat} (p : Nat) (w : Fin m → Nat) (edges : List (Edge m top))
    {c : Edge m top} (mem : c∈edges) :
    p^top ≤ vertexPower p w edges c.source*p^c.exponent.val+vertexPower p w edges c.target := by
  exact Nat.le_trans (charge_covers p w c)
    (Nat.add_le_add (Nat.mul_le_mul_right _ (mem_le_sum (fun e => charge p w e c.source) mem)) (mem_le_sum (fun e => charge p w e c.target) mem))

/-- A tilted Frobenius pairing of two rows across the coordinate list. -/
def pairing {A I : Type} [CommRing A] (xs : List I) (d : Nat) (Y Z : I → A) : A :=
  listSum (fun i => (Y i)^d*Z i) xs

private theorem pairing_scale {A I : Type} [CommRing A] (xs : List I) (d : Nat) (Y Z : I → A) (s t : A) :
    pairing xs d (fun i => s*Y i) (fun i => t*Z i) = (s^d*t)*pairing xs d Y Z := by
  unfold pairing; rw [←listSum_scale]
  apply listSum_congr_on
  intro i _
  rw [CommSemiring.mul_pow]; grind only

private theorem product_powers {A V : Type} [CommRing A] (r : A) (f : V → Nat) (vs : List V) :
    (vs.map fun v => r^(f v)).prod=r^(listSum f vs) := by
  induction vs with
  | nil => simp [listSum,Semiring.pow_zero]
  | cons a l ih => simp only [List.map_cons,List.prod_cons,listSum,ih,Semiring.pow_add]

/-- The diagonal entries of the frame are all equal to s. -/
def diagonalFrame {A : Type} [CommRing A] (s : A) {h : Nat} (i j : Fin h) : A :=
  if i=j then s else 0

/-- The kernel cofactor determinant, specialized to an arbitrary
commutative coefficient ring. -/
abbrev minor {A I : Type} [CommRing A] (M : I → I → A) := Kernel.Operators.minor M
abbrev det {A : Type} [CommRing A] {h : Nat} (M : Fin h → Fin h → A) := Kernel.Operators.opDet M

private theorem cofactor_zero {A I : Type} [CommRing A] (v : I → A) (f : List I → A)
    (xs : List I) (hz : ∀ i∈xs, v i=0) : cofactor v f xs=0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons i l ih =>
    simp only [cofactor,hz i (by simp),ih _ (fun a h => hz a (by simp [h]))]; grind only

theorem det_diagonal {A : Type} [CommRing A] (s : A) (h : Nat) :
    det (diagonalFrame s (h:=h))=s^h := by
  have row (xs : List (Fin h)) (nd : xs.Nodup) :
      Kernel.Operators.minor (diagonalFrame s) xs xs=s^xs.length := by
    induction xs with
    | nil => simp [Kernel.Operators.minor,Semiring.pow_zero]
    | cons a l ih =>
      have n := List.nodup_cons.mp nd
      simp only [Kernel.Operators.minor,cofactor,diagonalFrame,ite_true]
      rw [cofactor_zero _ _ _ (fun i hi => ite_eq_right (show i≠a by intro e;exact n.1 (e ▸ hi)))]
      rw [ih n.2,List.length_cons,Semiring.pow_succ]; grind only
  simpa only [det,Kernel.Operators.opDet,List.length_finRange] using row (List.finRange h) (List.nodup_finRange h)

private theorem diagRow {A : Type} [CommRing A] {h : Nat} (s : A) (i : Fin h) (v : Fin h → A) :
    listSum (fun j => diagonalFrame s i j*v j) (List.finRange h)=s*v i := by
  have aux (ls : List (Fin h)) (nd : ls.Nodup) :
      listSum (fun j => diagonalFrame s i j*v j) ls=if i∈ls then s*v i else 0 := by
    induction ls with
    | nil => simp [listSum]
    | cons a l ih =>
      have n := List.nodup_cons.mp nd
      simp only [listSum,ih n.2]
      by_cases h : i=a
      · subst a; simp [diagonalFrame,n.1,AddCommMonoid.add_zero]
      · simp [diagonalFrame,h,Semiring.zero_mul,AddCommMonoid.zero_add]
  simpa only [ite_eq_left (List.mem_finRange _)] using aux (List.finRange h) (List.nodup_finRange _)

def rowAction {A I : Type} [CommRing A] {h : Nat} (M : Fin h → Fin h → A) (Y : Fin h → I → A)
    (i : Fin h) (x : I) : A := listSum (fun j => M i j*Y j x) (List.finRange h)

def weight {m : Nat} (height κ : Fin m → Nat) (v : Fin m) := height v*κ v

/-- A single matrix at every vertex simultaneously clears all required pairings.
The determinant identity clears the common denominator p^top in the cost.
The residue test allows any target commutative ring, including nonreduced targets. -/
theorem simultaneous_frames {A I : Type} [CommRing A] {m top : Nat}
    (p : Nat) (height κ : Fin m → Nat) (exempt : Fin m → Bool) (edges : List (Edge m top))
    (Y : (v : Fin m) → Fin (height v) → I → A) (xs : List I) (θ r : A) (root : r^(p^top)=θ) :
    let live := edges.filter (active height exempt)
    ∃ M : (v : Fin m) → Fin (height v) → Fin (height v) → A,
      ((List.finRange m).map fun v => (det (M v))^(κ v)).prod^(p^top)=θ^(listSum (edgeCost p (weight height κ)) live) ∧
      ∀ c∈edges, active height exempt c=true → ∀ i j, ∃ q : A,
        pairing xs (p^c.exponent.val) (rowAction (M c.source) (Y c.source) i)
          (rowAction (M c.target) (Y c.target) j)=θ*q := by
  intro live
  let w := weight height κ
  let power := vertexPower p w live
  let s := fun v => r^(power v)
  refine ⟨fun v => diagonalFrame (s v),?_,?_⟩
  · have eq v : det (diagonalFrame (s v) (h:=height v))^(κ v)=r^(power v*w v) := by
      rw [det_diagonal]; change ((r^power v)^height v)^κ v=r^(power v*(height v*κ v)); rw [← pow_mul,← pow_mul]
    rw [List.map_congr_left (fun v _ => eq v),product_powers,weighted_cost,←root,←pow_mul,
      ←pow_mul,Nat.mul_comm]
  · intro c mem on i j
    have le := covers p w live (List.mem_filter.mpr ⟨mem,on⟩)
    let E := power c.source*p^c.exponent.val+power c.target
    have es : E=p^top+(E-p^top) := by change p^top ≤ E at le;omega
    let z := pairing xs (p^c.exponent.val) (Y c.source i) (Y c.target j)
    refine ⟨r^(E-p^top)*z,?_⟩
    have row (v : Fin m) (j : Fin (height v)) :
        rowAction (diagonalFrame (s v)) (Y v) j=fun a => s v*Y v j a := by
      funext a; exact diagRow (s v) j (fun h => Y v h a)
    rw [row,row,pairing_scale]
    change ((r^power c.source)^(p^c.exponent.val)*r^power c.target)*z=_
    rw [←pow_mul,←Semiring.pow_add,show power c.source*p^c.exponent.val+power c.target=E by rfl,
      show r^E=r^(p^top)*r^(E-p^top) by conv => lhs; rw [es,Semiring.pow_add],root,Semiring.mul_assoc]


/-- Divisibility by θ forces vanishing after every map that kills θ.
Only the multiplicative and zero-preserving parts of a ring homomorphism
are needed, so arbitrary characteristic-p residue rings are included. -/
def vanishesModulo {A : Type} [CommRing A] (θ x : A) : Prop :=
  ∀ (B : Type) [CommRing B] (g : A → B), g 0=0 → (∀ u v, g (u*v)=g u*g v) → g θ=0 → g x=0

theorem vanishes_of_factor {A : Type} [CommRing A] {θ x : A} (dvd : ∃ q, x=θ*q) :
    vanishesModulo θ x := by
  obtain ⟨q,rfl⟩ := dvd
  intro B _ g _ mul kill
  rw [mul,kill,Semiring.zero_mul]

/-- Enumerate every source and every target height over its specified partner place. -/
def placeEdges {m top : Nat} {Φ : Type} [DecidableEq Φ] (place : Fin m → Φ)
    (pr : Nat → Φ → Φ) (powers : List (Fin (top+1))) : List (Edge m top) :=
  powers.flatMap fun e => (List.finRange m).flatMap fun s =>
    (((List.finRange m).filter fun t => place t=pr e.val (place s)).map fun t => ⟨s,t,e⟩)

theorem placeEdges_mem {m top : Nat} {Φ : Type} [DecidableEq Φ] (place : Fin m → Φ)
    (pr : Nat → Φ → Φ) (powers : List (Fin (top+1))) {s t : Fin m} {e : Fin (top+1)}
    (he : e∈powers) (partner : place t=pr e.val (place s)) : ⟨s,t,e⟩∈placeEdges place pr powers :=
  List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr ⟨s,List.mem_finRange _,
    List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [partner]⟩,rfl⟩⟩⟩

/-- At once for every power, place, pair of heights, and pair of rows.
A vertex is a place-height pair and may carry any multiplicity. -/
theorem simultaneous_at_places {A I Φ : Type} [CommRing A] [DecidableEq Φ] {m top : Nat}
    (p : Nat) (place : Fin m → Φ) (pr : Nat → Φ → Φ) (powers : List (Fin (top+1)))
    (height κ : Fin m → Nat) (ex : Φ → Bool) (Y : (v : Fin m) → Fin (height v) → I → A)
    (xs : List I) (θ r : A) (root : r^(p^top)=θ) :
    let edges := placeEdges place pr powers
    let live := edges.filter (active height (ex ∘ place))
    ∃ M : (v : Fin m) → Fin (height v) → Fin (height v) → A,
      ((List.finRange m).map fun v => (det (M v))^(κ v)).prod^(p^top)=θ^(listSum (edgeCost p (weight height κ)) live) ∧
      ∀ e∈powers, ∀ s t, place t=pr e.val (place s) →
        ¬(height s=1 ∧ (ex (place s)=true ∨ height t=1 ∧ ex (place t)=true)) →
        ∀ i j, vanishesModulo θ (pairing xs (p^e.val) (rowAction (M s) (Y s) i) (rowAction (M t) (Y t) j)) := by
  intro edges live
  obtain ⟨M,cost,kills⟩ := simultaneous_frames p height κ (ex ∘ place) edges Y xs θ r root
  refine ⟨M,cost,fun e he s t eq required i j => vanishes_of_factor
    (kills ⟨s,t,e⟩ (placeEdges_mem place pr powers he eq) ?_ i j)⟩
  simp [active,Function.comp_def] at *; grind only

private theorem cost_factor {m top : Nat} (p : Nat) (κ : Fin m → Nat) (c : Edge m top) :
    edgeCost p κ c=sourceStep p c*min (κ c.source) (p^c.exponent.val*κ c.target) := by
  rw [edgeCost,←sourceStep_mul p c,Nat.mul_assoc]
  by_cases le : κ c.source ≤ p^c.exponent.val*κ c.target
  · rw [Nat.min_eq_left le, Nat.min_eq_left (Nat.mul_le_mul_left _ le)]
  · have ge : p^c.exponent.val*κ c.target ≤ κ c.source := by omega
    rw [Nat.min_eq_right ge,Nat.min_eq_right (Nat.mul_le_mul_left _ ge)]

private theorem cost_singles {m top : Nat} {p : Nat} (positive : 0<p) (κ : Fin m → Nat) (c : Edge m top) :
    (edgeCost p κ c : Rat)=(p:Rat)^top * JetDivisibility.couplingCount p c.exponent.val
      ⟨κ c.source,0,0⟩ ⟨κ c.target,0,0⟩ := by
  rw [cost_factor,Rat.natCast_mul,←JetDivisibility.couplingCount_singles positive,
    Rat.mul_comm (JetDivisibility.couplingCount ..),←Rat.mul_assoc,←Rat.natCast_pow,←Rat.natCast_mul,sourceStep_mul,
    Rat.natCast_pow]

/-- The exact height-one total of the upstream couplingCount. At exempt
places the multiplicity used by the count is zero. -/
def singlesBudget {m top : Nat} (p : Nat) (κ : Fin m → Nat) (ex : Fin m → Bool) (edges : List (Edge m top)) : Rat :=
  listSum (fun c => JetDivisibility.couplingCount p c.exponent.val
    ⟨if ex c.source then 0 else κ c.source,0,0⟩ ⟨if ex c.target then 0 else κ c.target,0,0⟩) edges

theorem exact_singles_budget {m top p : Nat} (positive : 0<p) (κ : Fin m → Nat) (ex : Fin m → Bool)
    (edges : List (Edge m top)) :
    ((listSum (edgeCost p (weight (fun _ => 1) κ)) (edges.filter (active (fun _ => 1) ex)) : Nat) : Rat)=
    (p:Rat)^top*singlesBudget p κ ex edges := by
  let v := fun i => if ex i then 0 else κ i
  have row (c : Edge m top) :
      (if active (fun _ => 1) ex c then edgeCost p (weight (fun _ => 1) κ) c else 0)=edgeCost p v c := by
    cases hs : ex c.source <;> cases ht : ex c.target <;>
      simp [active,v,weight,edgeCost,hs,ht]
  rw [listSum_filter,listSum_congr_on (fun c _ => row c)]
  unfold singlesBudget
  rw [←listSum_scale,←listSum_hom (fun n : Nat => (n:Rat)) (by rfl) Rat.natCast_add]
  exact listSum_congr_on (fun c _ => cost_singles positive v c)

/-- Height-one endpoint at all places and Frobenius powers. The product of
determinants has exactly the cleared upstream budget even for θ=0.
The matrices work for arbitrary input rows and under every residue map. -/
theorem all_height_one {A I : Type} [CommRing A] {m top p : Nat} (positive : 0<p)
    (pr : Nat → Fin m → Fin m) (powers : List (Fin (top+1))) (κ : Fin m → Nat) (ex : Fin m → Bool)
    (Y : Fin m → Fin 1 → I → A) (xs : List I) (θ r : A) (root : r^(p^top)=θ) :
    let edges := placeEdges id pr powers
    ∃ (M : Fin m → Fin 1 → Fin 1 → A) (cost : Nat),
      (cost : Rat)=(p:Rat)^top*singlesBudget p κ ex edges ∧
      ((List.finRange m).map fun v => (det (M v))^(κ v)).prod^(p^top)=θ^cost ∧
      ∀ e∈powers, ∀ s, ex s=false → ex (pr e.val s)=false →
        ∀ i j, vanishesModulo θ (pairing xs (p^e.val) (rowAction (M s) (Y s) i)
          (rowAction (M (pr e.val s)) (Y (pr e.val s)) j)) := by
  intro edges
  obtain ⟨M,cost,kill⟩ := simultaneous_at_places p id pr powers (fun _ => 1) κ ex Y xs θ r root
  refine ⟨M,_,exact_singles_budget positive κ ex edges,cost,fun e he s hs ht =>
    kill e he s _ rfl ?_⟩
  simp [hs,ht]


private theorem other_boxes_eq {m : Nat} (N : Nat) (κ : Fin m → Nat → Nat) (single : ∀ s, κ s 1=0) (s : Fin m) :
    (JetDivisibility.columnCounts N (κ s) true).otherBoxes=listSum (fun h => h*κ s h) (List.range N) := by
  have sum_map_nat {V : Type} (f : V → Nat) (vs : List V) :
      listSum f vs=(vs.map f).sum := by induction vs <;> simp [listSum, *]
  rw [sum_map_nat]
  unfold JetDivisibility.columnCounts
  apply congrArg List.sum
  exact List.map_congr_left (fun h _ => by by_cases e : h=1 <;> simp [e,single s])

private theorem no_singles (N : Nat) (κ : Nat → Nat) :
    (JetDivisibility.columnCounts N κ true).singles=0 := by
  simp only [JetDivisibility.columnCounts,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false]
  induction List.range N with
  | nil => rfl
  | cons h l ih => simp [ih]

private theorem upper_count {m top : Nat} {p : Nat} (hp : 0<p) (N : Nat)
    (κ : Fin m → Nat → Nat) (c : Edge m top) :
    let cols := fun s => JetDivisibility.columnCounts N (κ s) true
    ((edgeCost p (fun s => (cols s).otherBoxes) c : Nat) : Rat) ≤
      (p:Rat)^top*JetDivisibility.couplingCount p c.exponent.val (cols c.source) (cols c.target) := by
  have single_formula (p e a b : Nat) :
      JetDivisibility.couplingCount p e ⟨a,0,0⟩ ⟨b,0,0⟩=min ((a:Rat)/(p:Rat)^e) (b:Rat) := by
    have zero : (0:Rat)/(p:Rat)^e=0 := by rw [Field.div_eq_mul_inv,Rat.zero_mul]
    simp [JetDivisibility.couplingCount,zero,Rat.min_def,Rat.add_zero]
  intro cols
  rw [cost_singles hp,single_formula]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg Rat.natCast_nonneg)
  have h0 (s) : (cols s).singles=0 := no_singles N (κ s)
  have pos : 0<(p:Rat)^c.exponent.val := Rat.pow_pos (Rat.natCast_pos.mpr hp)
  have nonneg : 0≤((cols c.source).otherColumns:Rat)/(p:Rat)^c.exponent.val :=
    by rw [Field.div_eq_mul_inv];exact Rat.mul_nonneg Rat.natCast_nonneg (Field.IsOrdered.inv_nonneg_iff.mpr (Rat.le_of_lt pos))
  have zero : (0:Rat)/(p:Rat)^c.exponent.val=0 := by rw [Field.div_eq_mul_inv,Rat.zero_mul]
  simp only [JetDivisibility.couplingCount,h0,Nat.add_zero,show ((0:Nat):Rat)=0 by rfl,zero,
    Rat.min_def,ite_eq_left (Rat.natCast_nonneg (a:=(cols c.target).otherColumns)),Rat.zero_add]
  grind only

private law sum_le {V : Type} (vs : List V) (a b : V → Rat) (h : ∀ v∈vs, a v≤b v) :
    listSum a vs ≤ listSum b vs

/-- Full higher-column flags when no height-one column has positive
multiplicity. A single scalar works across all heights at each place. Its
determinant cost pays the minimum total box weight per edge, hence fits
the original couplingCount bound. Even rows of multiplicity zero are cleared. -/
theorem all_higher_columns {A I : Type} [CommRing A] {m top p : Nat} (positive : 0<p)
    (N : Nat) (pr : Nat → Fin m → Fin m) (powers : List (Fin (top+1)))
    (κ : Fin m → Nat → Nat) (single : ∀ s, κ s 1=0) (Y : (v : Fin m) → (h : Nat) → Fin h → I → A)
    (xs : List I) (θ r : A) (root : r^(p^top)=θ) :
    let edges := placeEdges id pr powers
    let cols := fun s => JetDivisibility.columnCounts N (κ s) true
    ∃ (M : (v : Fin m) → (h : Nat) → Fin h → Fin h → A) (cost : Nat),
      (cost:Rat)≤(p:Rat)^top*listSum (fun c : Edge m top =>
        JetDivisibility.couplingCount p c.exponent.val (cols c.source) (cols c.target)) edges ∧
      ((List.finRange m).map fun v => ((List.range N).map fun h => (det (M v h))^(κ v h)).prod).prod^(p^top)=θ^cost ∧
      ∀ e∈powers, ∀ s h h' i j, vanishesModulo θ (pairing xs (p^e.val) (rowAction (M s h) (Y s h) i)
        (rowAction (M (pr e.val s) h') (Y (pr e.val s) h') j)) := by
  intro edges cols
  let w := fun s => (cols s).otherBoxes
  let power := vertexPower p w edges
  let a := fun s => r^(power s)
  refine ⟨fun s _ => diagonalFrame (a s),listSum (edgeCost p w) edges,?_,?_,?_⟩
  · rw [←listSum_hom (fun n : Nat => (n:Rat)) (by rfl) Rat.natCast_add,←listSum_scale]
    exact sum_le edges _ _ (fun c _ => upper_count positive N κ c)
  · have atPlace (s : Fin m) : ((List.range N).map fun h => (det (diagonalFrame (a s) (h:=h)))^(κ s h)).prod=
        r^(power s*w s) := by
      have row h : (det (diagonalFrame (a s) (h:=h)))^(κ s h)=r^(power s*(h*κ s h)) := by
        rw [det_diagonal]; change ((r^power s)^h)^κ s h=_;rw [←pow_mul,←pow_mul]
      rw [List.map_congr_left (fun h _ => row h),product_powers,listSum_scale,← other_boxes_eq N κ single s]
    rw [List.map_congr_left (fun s _ => atPlace s),product_powers,weighted_cost,←root,←pow_mul,←pow_mul,Nat.mul_comm]
  · intro e he s h h' i j
    let c : Edge m top := ⟨s,pr e.val s,e⟩
    have le := covers p w edges (c:=c) (placeEdges_mem id pr powers he rfl)
    let E := power s*p^e.val+power (pr e.val s)
    have es : E=p^top+(E-p^top) := by change p^top ≤ E at le;omega
    let z := pairing xs (p^e.val) (Y s h i) (Y (pr e.val s) h' j)
    apply vanishes_of_factor
    refine ⟨r^(E-p^top)*z,?_⟩
    have row (v : Fin m) (k : Nat) (j : Fin k) :
        rowAction (diagonalFrame (a v)) (Y v k) j=fun x => a v*Y v k j x := by
      funext x; exact diagRow (a v) j (fun j => Y v k j x)
    rw [row,row,pairing_scale]
    change ((r^power s)^(p^e.val)*r^power (pr e.val s))*z=_
    rw [←pow_mul,←Semiring.pow_add,show power s*p^e.val+power (pr e.val s)=E by rfl,
      show r^E=r^(p^top)*r^(E-p^top) by conv => lhs; rw [es,Semiring.pow_add],root,Semiring.mul_assoc]


/-- A multiplicative measurement, such as a nonarchimedean norm, turns the
cleared determinant identity into an equality of measured determinant products. -/
theorem measured_cost {A : Type} [CommRing A] (ν : A → Rat) (one : ν 1=1)
    (mul : ∀ a b, ν (a*b)=ν a*ν b) (ds : List A) (θ : A) (D C : Nat) (eq : ds.prod^D=θ^C) :
    (ds.map ν).prod^D=(ν θ)^C := by
  have pow (a : A) (n : Nat) : ν (a^n)=(ν a)^n := by
    induction n with
    | zero => simp only [Semiring.pow_zero,one]
    | succ n ih => rw [Semiring.pow_succ,mul,ih,Rat.pow_succ]
  have prod (ds : List A) : ν ds.prod=(ds.map ν).prod := by
    induction ds with
    | nil => exact one
    | cons a l ih => simp only [List.prod_cons,List.map_cons,mul];rw [ih]
  rw [←prod ds,←pow,eq,pow]

/-- For integral θ, any larger cleared integer budget gives the usual lower
norm inequality: |θ|^B ≤ (∏ |det|)^D, even when θ is zero. -/
theorem measured_bound {A : Type} [CommRing A] (ν : A → Rat) (one : ν 1=1)
    (mul : ∀ a b, ν (a*b)=ν a*ν b) (ds : List A) (θ : A) (D C B : Nat)
    (eq : ds.prod^D=θ^C) (integral : 0≤ν θ ∧ ν θ≤1) (budget : C≤B) :
    (ν θ)^B≤(ds.map ν).prod^D := by
  rw [measured_cost ν one mul ds θ D C eq]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le budget
  have le (n : Nat) : (ν θ)^n ≤ 1 := by
    induction n with
    | zero => rw [Rat.pow_zero];exact Rat.le_refl
    | succ n ih =>
      rw [Rat.pow_succ];exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih integral.1)
        (by rw [Rat.one_mul];exact integral.2)
  rw [Semiring.pow_add]
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (le b) (Rat.pow_nonneg integral.1)

/-- Add multiples of one pivot row to all rows simultaneously. -/
def pivotFrame {A : Type} [CommRing A] {h : Nat} (j : Fin h) (k : Fin h → A) (i l : Fin h) : A :=
  diagonalFrame 1 i l + diagonalFrame (k i) j l

private theorem cofactor_body_zero {A I : Type} [CommRing A] (v : I → A) (f : List I → A)
    (xs : List I) (hz : ∀ ys, f ys=0) : cofactor v f xs=0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons x l ih => rw [cofactor,ih _ (fun t => hz (x::t)),hz];grind only

private theorem cofactor_zero_row {A I : Type} [CommRing A] {j : I} (v : I → A) (f : List I → A)
    (xs : List I) (mem : j∈xs) (vj : v j=0) (hz : ∀ ys, j∈ys → f ys=0) : cofactor v f xs=0 := by
  induction xs generalizing f with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp mem with rfl|member
    · simp only [cofactor,vj,cofactor_body_zero _ _ l (fun ys => hz _ (List.mem_cons_self ..))];grind only
    · rw [cofactor,hz l member,ih _ member (fun ys h => hz _ (List.mem_cons_of_mem a h))];grind only

private theorem minor_zero_row {A I : Type} [CommRing A] (M : I → I → A) (js xs : List I) (j : I)
    (mem : j∈xs) (hz : ∀ k∈js, M j k=0) : Kernel.Operators.minor M js xs=0 := by
  induction js generalizing xs with
  | nil => cases xs <;> first | contradiction | rfl
  | cons a l ih =>
    exact cofactor_zero_row _ _ xs mem (hz _ (List.mem_cons_self ..))
      (fun ys h => ih ys h (fun k hk => hz k (List.mem_cons_of_mem _ hk)))

theorem det_pivotFrame {A : Type} [CommRing A] {h : Nat} (j : Fin h) (k : Fin h → A) :
    det (pivotFrame j k)=1+k j := by
  have aux (xs : List (Fin h)) (nd : xs.Nodup) :
      Kernel.Operators.minor (pivotFrame j k) xs xs=if j∈xs then 1+k j else 1 := by
    induction xs with
    | nil => simp [Kernel.Operators.minor]
    | cons a l ih =>
      have n := List.nodup_cons.mp nd
      rw [Kernel.Operators.minor,cofactor,ih n.2]
      by_cases e : a=j
      · subst a
        rw [cofactor_body_zero _ _ l (fun ys => minor_zero_row _ l (j::ys) j (List.mem_cons_self ..)
          (fun c hc => by simp [pivotFrame,diagonalFrame,show j≠c by intro e;exact n.1 (e ▸ hc),AddCommMonoid.zero_add]))]
        simp [pivotFrame,diagonalFrame,n.1,Semiring.mul_one] <;> grind only
      · rw [cofactor_zero _ _ _ (fun i hi => by
          have ne : i≠a := fun eq => n.1 (eq ▸ hi)
          simp [pivotFrame,diagonalFrame,ne,Ne.symm e,AddCommMonoid.zero_add])]
        simp [pivotFrame,diagonalFrame,Ne.symm e,AddCommMonoid.add_zero,Semiring.one_mul] <;> grind only
  simpa only [det,Kernel.Operators.opDet,ite_eq_left (List.mem_finRange _)] using aux (List.finRange h) (List.nodup_finRange h)

private theorem pivot_row {A I : Type} [CommRing A] {h : Nat} (j : Fin h) (k : Fin h → A)
    (Y : Fin h → I → A) (i : Fin h) :
    rowAction (pivotFrame j k) Y i=fun x => Y i x+k i*Y j x := by
  funext x
  unfold rowAction pivotFrame
  simp only [Semiring.right_distrib,listSum_add,diagRow,Semiring.one_mul]

/-- A single linear constraint at arbitrary height costs one determinant
factor. It suffices that the chosen pivot value divides all other tested
values; this includes vanishing pivots when the test already vanishes. -/
theorem one_linear_test {A I : Type} [CommRing A] {h : Nat} (θ : A) (Y : Fin h → I → A)
    (L : (I → A) → A) (lin : ∀ x y a, L (fun i => x i+a*y i)=L x+a*L y)
    (j : Fin h) (div : ∀ i, ∃ u, L (Y i)=u*L (Y j)) :
    ∃ M : Fin h → Fin h → A, det M=θ ∧ ∀ i, ∃ q, L (rowAction M Y i)=θ*q := by
  let u := fun i => (div i).choose
  let k := fun i => if i=j then θ-1 else -(u i)
  refine ⟨pivotFrame j k,?_,fun i => ?_⟩
  · rw [det_pivotFrame];simp only [k,ite_true];grind only
  · rw [pivot_row,lin]
    by_cases e : i=j
    · subst i;exact ⟨L (Y j),by simp only [k,ite_true];grind only⟩
    · exact ⟨0,by simp only [k,ite_eq_right e];have := (div i).choose_spec;change L (Y i)=u i*L (Y j) at this;grind only⟩

/-- In a valuation ring each two elements are comparable for divisibility.
Every nonempty finite family consequently has an admissible pivot. -/
theorem valuation_pivot {A : Type} [CommRing A] (total : ∀ a b : A,
    (∃ u,a=u*b) ∨ (∃ v,b=v*a)) {h : Nat} (a : Fin (h+1) → A) :
    ∃ j, ∀ i, ∃ q, a i=q*a j := by
  have go (xs : List (Fin (h+1))) (j : Fin (h+1)) :
      ∃ k, (∃ q,a j=q*a k) ∧ ∀ i∈xs, ∃ q,a i=q*a k := by
    induction xs generalizing j with
    | nil => exact ⟨j,⟨1,(Semiring.one_mul _).symm⟩,by simp⟩
    | cons i l ih =>
      obtain ⟨k,⟨u,uj⟩,tail⟩ := ih j
      rcases total (a i) (a k) with d | ⟨w,eq⟩
      · exact ⟨k,⟨u,uj⟩,fun t mem => (List.mem_cons.mp mem).elim (fun h => h ▸ d) (tail t)⟩
      · refine ⟨i,⟨u*w,by rw [uj,eq,Semiring.mul_assoc]⟩,fun t mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl|mt
        · exact ⟨1,(Semiring.one_mul _).symm⟩
        · obtain ⟨q,e⟩ := tail t mt;exact ⟨q*w,by rw [e,eq,Semiring.mul_assoc]⟩
  obtain ⟨k,_,all⟩ := go (List.finRange _) 0
  exact ⟨k,fun i => all i (List.mem_finRange _)⟩


/-- In the mixed-height case of one powered source row and a target of
arbitrary positive height, one linear test suffices. Its determinant pays
θ exactly once across the entire target, independently of its height. -/
theorem mixed_frobenius_test {A I : Type} [CommRing A] (total : ∀ a b : A,
    (∃ u,a=u*b) ∨ (∃ v,b=v*a)) {h : Nat} (Y : Fin (h+1) → I → A)
    (xs : List I) (p e : Nat) (source : I → A) (θ : A) :
    ∃ M : Fin (h+1) → Fin (h+1) → A, det M=θ ∧ ∀ i,
      vanishesModulo θ (pairing xs (p^e) source (rowAction M Y i)) := by
  let L := pairing xs (p^e) source
  have lin (a b : I → A) (t : A) : L (fun x => a x+t*b x)=L a+t*L b := by
    unfold L pairing
    rw [←listSum_scale,←listSum_add]
    exact listSum_congr_on fun _ _ => by grind only
  obtain ⟨j,div⟩ := valuation_pivot total (fun i => L (Y i))
  obtain ⟨M,det,kills⟩ := one_linear_test θ Y L lin j div
  exact ⟨M,det,fun i => vanishes_of_factor (kills i)⟩

end RH.GRH.RamifiedFrames
