import grh.MixedCost
import Kernel.Ledger.Powers
import grh.MixedDet
import grh.FrameFrobenius

/-! Shared valuation-ring frames for arbitrary families of mixed-height columns. -/
set_option autoImplicit false
namespace RH.GRH.MixedFrames
open Lean.Grind Std Kernel.Operators RamifiedFrames
open Kernel.Ledger (pow_mul)

open MixedDet (compose)

private def Multiple {A : Type} [CommRing A] (a x : A) : Prop := ∃ q, x=a*q

private theorem sum_multiple {A I : Type} [CommRing A] (a : A) (f k : I → A) (xs : List I)
    (h : ∀ x∈xs, Multiple a (f x)) : Multiple a (listSum (fun i => k i*f i) xs) := by
  induction xs with
  | nil => exact ⟨0,(Semiring.mul_zero _).symm⟩
  | cons i l ih =>
    obtain ⟨u,hu⟩ := h i (by simp)
    obtain ⟨v,hv⟩ := ih (fun j hj => h j (by simp [hj]))
    exact ⟨k i*u+v,by change k i*f i+_=_;rw [hu,hv];grind only⟩

/-- A linear test on the coefficients of an integral frame row. -/
private structure Test (A : Type) [CommRing A] (h : Nat) where
  eval : (Fin h → A) → A
  linear : ∀ x y t, eval (fun j => x j+t*y j)=eval x+t*eval y

private theorem Test.sum {A : Type} [CommRing A] {h : Nat} (f : Test A h)
    (M N : OpOver A h) (i : Fin h) : f.eval (compose M N i)=
      listSum (fun k => M i k*f.eval (N k)) (List.finRange h) := by
  have aux (xs : List (Fin h)) : f.eval (fun j => listSum (fun k => M i k*N k j) xs)=
      listSum (fun k => M i k*f.eval (N k)) xs := by
    induction xs with
    | nil =>
      have eq := f.linear (fun _ => 0) (fun _ => 0) 1
      simp only [Semiring.mul_zero,AddCommMonoid.zero_add,Semiring.one_mul] at eq
      change f.eval (fun _ => 0)=0;grind only
    | cons k l ih =>
      simp only [listSum]
      rw [show (fun j => M i k*N k j+listSum (fun u => M i u*N u j) l) =
        fun j => listSum (fun u => M i u*N u j) l+M i k*N k j by funext j;grind only,f.linear,ih]
      grind only
  exact aux _

private inductive Job (A : Type) [CommRing A] (h : Nat) where
  | scalar (k : Nat)
  | linear (k : Nat) (f : Test A h)

private def Job.cost {A : Type} [CommRing A] {h : Nat} : Job A h → Nat
  | .scalar k => h*k
  | .linear k _ => k

private def Job.holds {A : Type} [CommRing A] {h : Nat} (r : A) (M : OpOver A h) : Job A h → Prop
  | .scalar k => ∀ i j, Multiple (r^k) (M i j)
  | .linear k f => ∀ i, Multiple (r^k) (f.eval (M i))

private theorem Job.preserve {A : Type} [CommRing A] {h : Nat} (r : A) (L M : OpOver A h)
    (job : Job A h) (old : job.holds r M) : job.holds r (compose L M) := by
  cases job with
  | scalar k => exact fun i j => sum_multiple (r^k) (fun u => M u j) (L i) _ (fun u _ => old u j)
  | linear k f => intro i;rw [f.sum];exact sum_multiple (r^k) _ (L i) _ (fun u _ => old u)

/-- Simultaneous intersection of a finite list of row constraints. A scalar
constraint costs the whole height, a linear test costs at most one factor. -/
private theorem collect {A : Type} [CommRing A] {h : Nat} (total : ∀ a b : A,
    (∃ u,a=u*b) ∨ (∃ u,b=u*a)) (r : A) (jobs : List (Job A h)) :
    ∃ (M : OpOver A h) (C : Nat), C≤listSum Job.cost jobs ∧ det M=r^C ∧ ∀ j∈jobs,j.holds r M := by
  induction jobs with
  | nil =>
    exact ⟨diagonalFrame 1,0,Nat.le_refl 0,by rw [det_diagonal,Semiring.one_pow,Semiring.pow_zero],by simp⟩
  | cons j js ih =>
    obtain ⟨M,C,bound,dm,good⟩ := ih
    have extend (L : OpOver A h) (s : Nat) (dl : det L=r^s) (le : s≤j.cost)
        (fresh : j.holds r (compose L M)) :
        ∃ (M : OpOver A h) (C : Nat), C≤listSum Job.cost (j::js) ∧ det M=r^C ∧
          ∀ q∈j::js,q.holds r M := by
      refine ⟨compose L M,s+C,Nat.add_le_add le bound,?_,?_⟩
      · rw [MixedDet.compose_det,dl,dm,Semiring.pow_add]
      · intro q mem;rcases List.mem_cons.mp mem with rfl|t
        · exact fresh
        · exact q.preserve r L M (good q t)
    cases j with
    | scalar k =>
      apply extend (diagonalFrame (r^k)) (h*k) (by rw [det_diagonal,Nat.mul_comm,pow_mul]) (Nat.le_refl _)
      intro i j
      apply sum_multiple (r^k) (fun u => diagonalFrame (r^k) i u) (fun u => M u j) (List.finRange h) _ |>.elim
      · intro q eq;refine ⟨q,?_⟩
        exact (listSum_congr_on (fun _ _ => CommSemiring.mul_comm ..)).trans eq
      · intro u _;by_cases e : i=u
        · exact ⟨1,by simp [diagonalFrame,e,Semiring.mul_one]⟩
        · exact ⟨0,by simp [diagonalFrame,e,Semiring.mul_zero]⟩
    | linear k f =>
      cases h with
      | zero =>
        exact ⟨M,C,Nat.le_trans bound (Nat.le_add_left ..),dm,fun q mem => (List.mem_cons.mp mem).elim
          (fun e => e ▸ (fun i => Fin.elim0 i : Job.holds r M (.linear k f))) (good q)⟩
      | succ h =>
        obtain ⟨i,div⟩ := valuation_pivot total (fun i => f.eval (M i))
        obtain ⟨L,dl,now⟩ := one_linear_test (r^k) M f.eval f.linear i div
        exact extend L k dl (Nat.le_refl _) now


/-- A unital ring map to the independently chosen residue ring. -/
structure RingMap (A B : Type) [CommRing A] [CommRing B] where
  toFun : A → B
  zero : toFun 0=0
  one : toFun 1=1
  add : ∀ x y,toFun (x+y)=toFun x+toFun y
  mul : ∀ x y,toFun (x*y)=toFun x*toFun y

private theorem RingMap.pow {A B : Type} [CommRing A] [CommRing B] (g : RingMap A B) (x : A) (n : Nat) :
    g.toFun (x^n)=(g.toFun x)^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero,g.one]
  | succ n ih => rw [Semiring.pow_succ,g.mul,ih,Semiring.pow_succ]

private theorem RingMap.kills {A B : Type} [CommRing A] [CommRing B] (g : RingMap A B) {a z : A}
    (kill : g.toFun a=0) (h : Multiple a z) : g.toFun z=0 := by
  obtain ⟨q,rfl⟩ := h;rw [g.mul,kill,Semiring.zero_mul]

private def row {A I : Type} [CommRing A] {h : Nat} (u : Fin h → A) (Y : Fin h → I → A) (x : I) : A :=
  listSum (fun j => u j*Y j x) (List.finRange h)

private def rowTest {A I : Type} [CommRing A] {h : Nat} (xs : List I) (Y : Fin h → I → A)
    (b : I → A) : Test A h where
  eval u := listSum (fun x => row u Y x*b x) xs
  linear u v t := by
    have each x : row (fun j => u j+t*v j) Y x=row u Y x+t*row v Y x := by
      unfold row;rw [←listSum_scale,←listSum_add];exact listSum_congr_on fun _ _ => by grind only
    rw [←listSum_scale,←listSum_add];apply listSum_congr_on;intro x _
    rw [each];grind only

/-- Coordinates and column multiplicities at the places. Only the coordinates
of the single partner row need roots, and only for the powers being tested. -/
structure Data (A I : Type) (m top : Nat) where
  p : Nat
  N : Nat
  multiplicity : Fin m → Nat → Nat
  exempt : Fin m → Bool
  points : List I
  coordinates : (s : Fin m) → (h : Nat) → Fin h → I → A
  roots : Fin (top+1) → Fin m → I → A

variable {A I : Type} [CommRing A] {m top : Nat}

private def Data.sourceJobs (H : Data A I m top) (c : Edge m top) (h : Nat) : List (Job A h) :=
  let k := MixedCost.step H.p c
  if h=1 then
    if !H.exempt c.source && MixedCost.singleLeft H.p H.N H.multiplicity H.exempt c then [.scalar k] else []
  else [.linear k (rowTest H.points (H.coordinates c.source h) (H.roots c.exponent c.target))] ++
    (if MixedCost.bulkLeft H.p H.N H.multiplicity H.exempt c then [.scalar k] else [])

private def Data.targetJobs (H : Data A I m top) (c : Edge m top) (h : Nat) : List (Job A h) :=
  let k := H.p^top
  (if (decide (h≠1) || !H.exempt c.target) && !MixedCost.singleLeft H.p H.N H.multiplicity H.exempt c then
    [.linear k (rowTest H.points (H.coordinates c.target h) (fun x => (H.coordinates c.source 1 0 x)^H.p^c.exponent.val))] else []) ++
  (if decide (h≠1) && !MixedCost.bulkLeft H.p H.N H.multiplicity H.exempt c then [.scalar k] else [])

private def Data.jobs (H : Data A I m top) (c : Edge m top) (v : Fin m) (h : Nat) : List (Job A h) :=
  (if v=c.source then H.sourceJobs c h else []) ++ (if v=c.target then H.targetJobs c h else [])

private theorem Data.job_cost (H : Data A I m top) (c : Edge m top) (v : Fin m) (h : Nat) :
    listSum Job.cost (H.jobs c v h)=MixedCost.localCharge H.p H.N H.multiplicity H.exempt c v h := by
  have s : listSum Job.cost (H.sourceJobs c h)=MixedCost.sourceCharge H.p H.N H.multiplicity H.exempt c h := by
    unfold Data.sourceJobs MixedCost.sourceCharge
    by_cases e : h=1
    · subst h;simp only [ite_true];split <;> simp [listSum,Job.cost]
    · simp only [ite_eq_right e,listSum_append];split <;> simp [listSum,Job.cost]
  have t : listSum Job.cost (H.targetJobs c h)=MixedCost.targetCharge H.p H.N H.multiplicity H.exempt c h := by
    unfold Data.targetJobs MixedCost.targetCharge
    rw [listSum_append];split <;> split <;> simp [listSum,Job.cost]
  unfold Data.jobs MixedCost.localCharge
  rw [listSum_append];split <;> split <;> simp only [s,t,listSum]

private theorem Data.all_costs (H : Data A I m top) (edges : List (Edge m top)) (v : Fin m) (h : Nat) :
    listSum Job.cost (edges.flatMap fun c => H.jobs c v h)=
      listSum (fun c => MixedCost.localCharge H.p H.N H.multiplicity H.exempt c v h) edges := by
  rw [listSum_flatMap];exact listSum_congr_on (fun c _ => H.job_cost c v h)

private theorem scalar_row {h : Nat} (a : A) (M : OpOver A h) (Y : Fin h → I → A)
    (div : ∀ i j,Multiple a (M i j)) (i : Fin h) (x : I) : Multiple a (rowAction M Y i x) := by
  obtain ⟨q,eq⟩ := sum_multiple a (M i) (fun j => Y j x) (List.finRange h) (fun j _ => div i j)
  exact ⟨q,(listSum_congr_on (fun _ _ => CommSemiring.mul_comm ..)).trans eq⟩

private theorem step_power (p : Nat) (c : Edge m top) (r θ : A) (root : r^p^top=θ) :
    (r^MixedCost.step p c)^(p^c.exponent.val)=θ := by
  rw [←pow_mul,MixedCost.step,←Nat.pow_add,show top-c.exponent.val+c.exponent.val=top by have := c.exponent.isLt;omega,root]

private theorem source_scalar (H : Data A I m top) (c : Edge m top) (r θ : A) (root : r^H.p^top=θ)
    (source target : I → A) (div : ∀ x,Multiple (r^MixedCost.step H.p c) (source x)) :
    Multiple θ (pairing H.points (H.p^c.exponent.val) source target) := by
  have each x : Multiple θ ((source x)^(H.p^c.exponent.val)) := by
    obtain ⟨q,eq⟩ := div x
    exact ⟨_,by rw [eq,CommSemiring.mul_pow,step_power H.p c r θ root]⟩
  obtain ⟨q,eq⟩ := sum_multiple θ _ target H.points (fun x _ => each x)
  exact ⟨q,(listSum_congr_on (fun _ _ => CommSemiring.mul_comm ..)).trans eq⟩

private theorem target_scalar (xs : List I) (d : Nat) (θ : A) (source target : I → A)
    (div : ∀ x,Multiple θ (target x)) : Multiple θ (pairing xs d source target) :=
  sum_multiple θ target (fun x => (source x)^d) xs (fun x _ => div x)

private theorem row_one (M : OpOver A 1) (Y : Fin 1 → I → A) (i : Fin 1) :
    rowAction M Y i = fun x => M i 0*Y 0 x := by
  funext x; change M i 0*Y 0 x+0=_;rw [AddCommMonoid.add_zero]

private theorem pullback (H : Data A I m top) (hp : Near.IsPrime H.p) (c : Edge m top) (source : I → A)
    (r θ : A) (root : r^H.p^top=θ)
    (lift : ∀ x∈H.points,(H.roots c.exponent c.target x)^(H.p^c.exponent.val)=H.coordinates c.target 1 0 x)
    (null : Multiple (r^(MixedCost.step H.p c)) (listSum (fun x => source x*H.roots c.exponent c.target x) H.points))
    {B : Type} [CommRing B] [IsCharP B H.p] (g : RingMap A B) (kill : g.toFun θ=0) :
    g.toFun (pairing H.points (H.p^c.exponent.val) source (H.coordinates c.target 1 0))=0 := by
  let d := H.p^c.exponent.val
  let f := fun x => source x*H.roots c.exponent c.target x
  have factor : Multiple θ ((listSum f H.points)^d) := by
    obtain ⟨q,eq⟩ := null
    exact ⟨q^d,by change _=(_ : A);rw [show listSum f H.points=(r^MixedCost.step H.p c)*q from eq,
      CommSemiring.mul_pow,step_power H.p c r θ root]⟩
  have z := g.kills kill factor
  rw [g.pow,←listSum_hom g.toFun g.zero g.add,frobenius_listSum hp c.exponent.val] at z
  unfold pairing;rw [←listSum_hom g.toFun g.zero g.add]
  apply Eq.trans _ z
  apply listSum_congr_on;intro x hx
  simp only [f,g.mul,CommSemiring.mul_pow,g.pow,←g.pow (H.roots c.exponent c.target x),lift x hx]


private theorem clear_edge (H : Data A I m top) (hp : Near.IsPrime H.p) (c : Edge m top) (r θ : A)
    (root : r^(H.p^top)=θ)
    (lift : ∀ x∈H.points, (H.roots c.exponent c.target x)^(H.p^c.exponent.val)=H.coordinates c.target 1 0 x)
    (M : (v : Fin m) → (h : Nat) → OpOver A h)
    (atSource : ∀ h j, j∈H.sourceJobs c h → j.holds r (M c.source h))
    (atTarget : ∀ h j, j∈H.targetJobs c h → j.holds r (M c.target h))
    {B : Type} [CommRing B] [IsCharP B H.p] (g : RingMap A B) (kill : g.toFun θ=0)
    (h h' : Nat) (i : Fin h) (j : Fin h')
    (required : ¬(h=1 ∧ (H.exempt c.source=true ∨ h'=1 ∧ H.exempt c.target=true))) :
    g.toFun (pairing H.points (H.p^c.exponent.val)
      (rowAction (M c.source h) (H.coordinates c.source h) i)
      (rowAction (M c.target h') (H.coordinates c.target h') j))=0 := by
  have pair_target_mult (xs : List I) (d : Nat) (a : A) (s t : I → A) :
      pairing xs d s (fun x => a*t x)=a*pairing xs d s t := by
    unfold pairing;rw [←listSum_scale];exact listSum_congr_on fun _ _ => by grind only
  have pair_source_mult (xs : List I) (d : Nat) (a : A) (s t : I → A) :
      pairing xs d (fun x => a*s x) t=a^d*pairing xs d s t := by
    unfold pairing;rw [←listSum_scale];apply listSum_congr_on;intro x _
    rw [CommSemiring.mul_pow];grind only
  let result := g.toFun (pairing H.points (H.p^c.exponent.val)
    (rowAction (M c.source h) (H.coordinates c.source h) i)
    (rowAction (M c.target h') (H.coordinates c.target h') j))=0
  have leftScalar (job : Job.scalar (MixedCost.step H.p c)∈H.sourceJobs c h) : _ :=
    g.kills kill (source_scalar H c r θ root _ (rowAction (M c.target h') (H.coordinates c.target h') j)
      (scalar_row _ _ (H.coordinates c.source h) (atSource h _ job) i))
  have rightScalar (job : Job.scalar (H.p^top)∈H.targetJobs c h') : result := by
    have hh := atTarget h' _ job
    change ∀ u v, Multiple (r^(H.p^top)) (M c.target h' u v) at hh
    rw [root] at hh
    exact g.kills kill (target_scalar H.points (H.p^c.exponent.val) θ
      (rowAction (M c.source h) (H.coordinates c.source h) i) _ (scalar_row _ _ (H.coordinates c.target h') hh j))
  by_cases hs : h=1
  · subst h
    have ex : H.exempt c.source=false := by cases e : H.exempt c.source <;> simp_all
    cases left : MixedCost.singleLeft H.p H.N H.multiplicity H.exempt c with
    | true => exact leftScalar (by simp [Data.sourceJobs,ex,left])
    | false =>
      let test := rowTest H.points (H.coordinates c.target h') (fun x => H.coordinates c.source 1 0 x ^ H.p^c.exponent.val)
      have allowed : (decide (h'≠1) || !H.exempt c.target)=true := by
        by_cases he : h'=1
        · have en : H.exempt c.target=false := by cases e : H.exempt c.target <;> simp_all
          simp [he,en]
        · simp [he]
      have job : Job.linear (H.p^top) test∈H.targetJobs c h' := by
        unfold Data.targetJobs;rw [allowed,left];simp [test]
      have hh := atTarget h' _ job j
      change Multiple (r^(H.p^top)) (listSum
        (fun x => rowAction (M c.target h') (H.coordinates c.target h') j x*(H.coordinates c.source 1 0 x)^H.p^c.exponent.val) H.points) at hh
      rw [root] at hh
      have en := g.kills kill hh
      rw [row_one,pair_source_mult,g.mul]
      rw [show pairing H.points (H.p^c.exponent.val) (H.coordinates c.source 1 0)
        (rowAction (M c.target h') (H.coordinates c.target h') j)=_ from
        listSum_congr_on (fun _ _ => CommSemiring.mul_comm ..),en,Semiring.mul_zero]
  · by_cases ht : h'=1
    · subst h'
      let test := rowTest H.points (H.coordinates c.source h) (H.roots c.exponent c.target)
      have job : Job.linear (MixedCost.step H.p c) test∈H.sourceJobs c h := by simp [Data.sourceJobs,hs,test]
      have hh := atSource h _ job i
      rw [row_one,pair_target_mult,g.mul,pullback H hp c (rowAction (M c.source h) (H.coordinates c.source h) i) r θ root lift hh g kill,Semiring.mul_zero]
    · cases bulk : MixedCost.bulkLeft H.p H.N H.multiplicity H.exempt c with
      | true => exact leftScalar (by simp [Data.sourceJobs,hs,bulk])
      | false => exact rightScalar (by simp [Data.targetJobs,ht,bulk])

private theorem sum_mono_nat {V : Type} (l : List V) (a b : V → Nat) (h : ∀ v∈l,a v≤b v) :
    listSum a l ≤ listSum b l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons v l ih => exact Nat.add_le_add (h _ (by simp)) (ih fun w hw => h _ (by simp [hw]))

private theorem product_powers {V : Type} (r : A) (f : V → Nat) (vs : List V) :
    (vs.map fun v => r^(f v)).prod=r^(listSum f vs) := by
  induction vs with
  | nil => simp [listSum,Semiring.pow_zero]
  | cons a l ih => simp only [List.map_cons,List.prod_cons,listSum,ih,Semiring.pow_add]

/-- A single matrix for every place and column height. Simultaneous
Frobenius pairings vanish in every characteristic-p residue ring killing θ.
The integer determinant loss meets the original couplingCount budget for
arbitrary mixtures of column heights and exemptions. -/
theorem exists_null_coupling_frames (H : Data A I m top) (hp : Near.IsPrime H.p)
    (total : ∀ a b : A,(∃ u,a=u*b) ∨ (∃ u,b=u*a))
    (pr : Nat → Fin m → Fin m) (powers : List (Fin (top+1))) (θ r : A) (root : r^(H.p^top)=θ)
    (lifts : ∀ e∈powers, ∀ v x, x∈H.points → (H.roots e v x)^(H.p^e.val)=H.coordinates v 1 0 x) :
    let edges := placeEdges id pr powers
    let cols := MixedCost.cols H.N H.multiplicity H.exempt
    ∃ (M : (v : Fin m) → (h : Nat) → OpOver A h) (C : Nat),
      (C:Rat)≤(H.p:Rat)^top*listSum (fun c : Edge m top =>
        JetDivisibility.couplingCount H.p c.exponent.val (cols c.source) (cols c.target)) edges ∧
      ((List.finRange m).map fun v => ((List.range H.N).map fun h =>
        (det (M v h))^(H.multiplicity v h)).prod).prod^(H.p^top)=θ^C ∧
      ∀ (B : Type) [CommRing B] [IsCharP B H.p] (g : RingMap A B), g.toFun θ=0 →
        ∀ e∈powers, ∀ v h h' i j,
        ¬(h=1 ∧ (H.exempt v=true ∨ h'=1 ∧ H.exempt (pr e.val v)=true)) →
        g.toFun (pairing H.points (H.p^e.val) (rowAction (M v h) (H.coordinates v h) i)
          (rowAction (M (pr e.val v) h') (H.coordinates (pr e.val v) h') j))=0 := by
  intro edges cols
  let jobs v h := edges.flatMap fun c => H.jobs c v h
  have make v h := collect total r (jobs v h)
  let M v h := (make v h).choose
  let C v h := (make v h).choose_spec.choose
  have spec v h := (make v h).choose_spec.choose_spec
  let actual := listSum (fun v => listSum (fun h => C v h*H.multiplicity v h) (List.range H.N)) (List.finRange m)
  refine ⟨M,actual,?_,?_,?_⟩
  · rw [←MixedCost.exact_budget H.p H.N (by have := hp.1;omega) H.multiplicity H.exempt edges]
    apply Rat.natCast_le_natCast.mpr
    apply sum_mono_nat;intro v _
    apply sum_mono_nat;intro h _
    apply Nat.mul_le_mul_right
    rw [←H.all_costs]
    exact (spec v h).1
  · have atPlace v : ((List.range H.N).map fun h => (det (M v h))^(H.multiplicity v h)).prod=
        r^(listSum (fun h => C v h*H.multiplicity v h) (List.range H.N)) := by
      have each h : (det (M v h))^(H.multiplicity v h)=r^(C v h*H.multiplicity v h) := by
        rw [pow_mul,show det (M v h)=r^C v h from (spec v h).2.1]
      rw [List.map_congr_left (fun h _ => each h),product_powers]
    rw [List.map_congr_left (fun v _ => atPlace v),product_powers,←root,←pow_mul,←pow_mul,Nat.mul_comm]
  · intro B _ _ g kill e he v h h' i j required
    let c : Edge m top := ⟨v,pr e.val v,e⟩
    have ec : c∈edges := placeEdges_mem id pr powers he rfl
    apply clear_edge H hp c r θ root (fun x hx => lifts e he _ x hx) M _ _ g kill h h' i j required
    · intro k job hj
      exact (spec c.source k).2.2 job (List.mem_flatMap.mpr ⟨c,ec,by simp [Data.jobs,hj]⟩)
    · intro k job hj
      exact (spec c.target k).2.2 job (List.mem_flatMap.mpr ⟨c,ec,by simp [Data.jobs,hj]⟩)


private theorem one_partner {v : Fin m} :
    (List.finRange m).filter (fun t => decide (t=v))=[v] := by
  have eq (xs : List (Fin m)) (nd : xs.Nodup) : xs.filter (fun t => decide (t=v))=if v∈xs then [v] else [] := by
    induction xs with
    | nil => simp
    | cons a l ih =>
      have n := List.nodup_cons.mp nd
      by_cases e : a=v
      · subst v;simp [ih n.2,n.1]
      · simp [e,Ne.symm e,ih n.2]
  simpa only [ite_eq_left (List.mem_finRange _)] using eq (List.finRange m) (List.nodup_finRange _)

private theorem sum_edges {V : Type} [Semiring V] (f : Edge m top → V)
    (pr : Nat → Fin m → Fin m) (powers : List (Fin (top+1))) :
    listSum f (placeEdges id pr powers)=listSum (fun e => listSum (fun s => f ⟨s,pr e.val s,e⟩) (List.finRange m)) powers := by
  simp only [placeEdges,id_eq,one_partner,List.map_cons,List.map_nil,listSum_flatMap,listSum,
    AddCommMonoid.add_zero]

private theorem map_pow {F : Type} [Kernel.Scalar F] (ν : A → F) (one : ν 1=1)
    (mul : ∀ a b,ν (a*b)=ν a*ν b) (a : A) (n : Nat) : ν (a^n)=(ν a)^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero,one]
  | succ n ih => rw [Semiring.pow_succ,mul,ih,Semiring.pow_succ]

private theorem map_product {F : Type} [Kernel.Scalar F] (ν : A → F) (one : ν 1=1)
    (mul : ∀ a b,ν (a*b)=ν a*ν b) (xs : List A) : ν xs.prod=(xs.map ν).prod := by
  induction xs with
  | nil => exact one
  | cons a l ih => simp only [List.prod_cons,List.map_cons,mul,ih]

private theorem pow_budget {F : Type} [Kernel.Scalar F] (x : F) (lo : 0≤x) (hi : x≤1) (C E : Nat) (le : C≤E) :
    x^E ≤ x^C := by
  have nn (n : Nat) : 0≤x^n := by
    induction n with
    | zero => rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
    | succ n ih => rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih lo
  have upper (n : Nat) : x^n≤1 := by
    induction n with
    | zero => rw [Semiring.pow_zero];exact le_refl _
    | succ n ih =>
      rw [Semiring.pow_succ];exact le_trans (OrderedRing.mul_le_mul_of_nonneg_right ih lo)
        (by rw [Semiring.one_mul];exact hi)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Semiring.pow_add]
  simpa only [Semiring.mul_one] using OrderedRing.mul_le_mul_of_nonneg_left (upper b) (nn C)

/-- Valuation-ring form of the full mixed-height theorem. Roots of every
p^top-th power equation supply all smaller Frobenius roots. E is exactly
p^top times the sum over the prescribed powers and all places. The lower
norm inequality is cleared of rational exponents, with real-valued norms
allowed and no division by θ. -/
theorem valuation_null_coupling_frames {F : Type} [Kernel.Scalar F]
    (p N : Nat) (hp : Near.IsPrime p) (κ : Fin m → Nat → Nat) (ex : Fin m → Bool)
    (pr : Nat → Fin m → Fin m) (powers : List (Fin (top+1)))
    (Y : (s : Fin m) → (h : Nat) → Fin h → I → A) (xs : List I) (θ : A)
    (total : ∀ a b : A,(∃ u,a=u*b) ∨ (∃ u,b=u*a)) (closed : ∀ x : A, ∃ z,z^(p^top)=x)
    (ν : A → F) (one : ν 1=1) (mul : ∀ a b,ν (a*b)=ν a*ν b) (integral : 0≤ν θ ∧ ν θ≤1) :
    let cols := MixedCost.cols N κ ex
    ∃ (M : (v : Fin m) → (h : Nat) → OpOver A h) (E : Nat),
      (E:Rat)=(p:Rat)^top*listSum (fun e => listSum (fun s =>
        JetDivisibility.couplingCount p e.val (cols s) (cols (pr e.val s))) (List.finRange m)) powers ∧
      (ν θ)^E ≤ ((List.finRange m).map fun v => ((List.range N).map fun h =>
        (ν (det (M v h)))^(κ v h)).prod).prod^(p^top) ∧
      ∀ (B : Type) [CommRing B] [IsCharP B p] (g : RingMap A B), g.toFun θ=0 →
        ∀ e∈powers, ∀ v h h' i j, ¬(h=1 ∧ (ex v=true ∨ h'=1 ∧ ex (pr e.val v)=true)) →
        g.toFun (pairing xs (p^e.val) (rowAction (M v h) (Y v h) i)
          (rowAction (M (pr e.val v) h') (Y (pr e.val v) h') j))=0 := by
  intro cols
  let H : Data A I m top := ⟨p,N,κ,ex,xs,Y,fun e v x =>
    (closed (Y v 1 0 x)).choose^(p^(top-e.val))⟩
  let edges := placeEdges id pr powers
  obtain ⟨M,C,bound,eq,kill⟩ := exists_null_coupling_frames H hp total pr powers θ
    (closed θ).choose (closed θ).choose_spec (fun e _ v x _ =>
      step_power p (⟨v,v,e⟩ : Edge m top) _ _ (closed (Y v 1 0 x)).choose_spec)
  let E := listSum (fun v => listSum (fun h => listSum (fun c => MixedCost.localCharge p N κ ex c v h) edges*κ v h)
    (List.range N)) (List.finRange m)
  have eb := MixedCost.exact_budget p N (by have := hp.1;omega) κ ex edges
  change (E:Rat)=_ at eb
  have le : C≤E := Rat.natCast_le_natCast.mp (by rw [eb];exact bound)
  refine ⟨M,E,eb.trans (congrArg ((p:Rat)^top*·) (sum_edges _ pr powers)),?_,kill⟩
  have norm := congrArg ν eq
  change ν (((List.finRange m).map fun v => ((List.range N).map fun h =>
    (det (M v h))^(κ v h)).prod).prod^(p^top))=ν (θ^C) at norm
  rw [map_pow ν one mul,map_pow ν one mul] at norm
  have atPlace (v : Fin m) : ν (((List.range N).map fun h => (det (M v h))^(κ v h)).prod)=
      ((List.range N).map fun h => (ν (det (M v h)))^(κ v h)).prod := by
    rw [map_product ν one mul,List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun h _ => map_pow ν one mul _ _))
  simp only [map_product ν one mul,List.map_map] at norm
  change ((List.finRange m).map (fun v => ν (((List.range N).map fun h => (det (M v h))^(κ v h)).prod))).prod^(p^top)=(ν θ)^C at norm
  rw [List.map_congr_left (fun v _ => atPlace v)] at norm
  rw [norm];exact pow_budget _ integral.1 integral.2 _ _ le

#print axioms valuation_null_coupling_frames

end RH.GRH.MixedFrames
