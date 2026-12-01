import grh.MixedFrames
import grh.FrameJets

/-! The all-prime Schur jet estimate along valuation-ring coordinates. Charged linear
substitutions put the common frame on the Frobenius null cone, where the ordinary
Taylor coefficients are bounded by the input integrality theorem. Determinant
covariance and factorial divisibility recover the original coupling and rank costs. -/
set_option autoImplicit false
namespace RH.GRH.NullExpansion
open Lean.Grind Kernel.Operators

variable {B U V I : Type} [CommRing B] {p : Nat} [IsCharP B p]

theorem pairing_expansion (hp : Near.IsPrime p) (e : Nat) (xs : List I) (rows : List U)
    (cols : List V) (ℓ : U → B) (r : V → B) (S : U → I → B) (T : V → I → B) :
    listSum (fun x => (listSum (fun u => ℓ u*S u x) rows)^(p^e) *
      listSum (fun v => r v*T v x) cols) xs =
    listSum (fun u => listSum (fun v => (ℓ u)^(p^e)*r v*
      listSum (fun x => (S u x)^(p^e)*T v x) xs) cols) rows := by
  have product_sums (a : U → B) (us : List U) (b : V → B) (vs : List V) :
      listSum a us * listSum b vs = listSum (fun u => listSum (fun v => a u * b v) vs) us := by
    induction us with
    | nil => change 0*_=0; exact Semiring.zero_mul _
    | cons u us ih => simp only [listSum,Semiring.right_distrib,ih,listSum_scale]
  let H := fun x u v => ((ℓ u)^(p^e)*r v)*((S u x)^(p^e)*T v x)
  have point (x : I) : (listSum (fun u => ℓ u*S u x) rows)^(p^e)*listSum (fun v => r v*T v x) cols =
      listSum (fun u => listSum (H x u) cols) rows := by
    rw [RamifiedFrames.frobenius_listSum hp,product_sums]
    apply listSum_congr_on
    intro u _
    apply listSum_congr_on
    intro v _
    dsimp [H]; rw [CommSemiring.mul_pow]; grind only
  rw [listSum_congr_on (fun x _ => point x),listSum_swap]
  apply listSum_congr_on
  intro u _
  rw [listSum_swap]
  apply listSum_congr_on
  intro v _
  exact listSum_scale _ _ _

/-- For every active pair at least one scalar coefficient or its raw
Frobenius pairing vanishes. This forces the substituted expression to vanish. -/
theorem pairing_zero (hp : Near.IsPrime p) (e : Nat) (xs : List I) (rows : List U)
    (cols : List V) (ℓ : U → B) (r : V → B) (S : U → I → B) (T : V → I → B)
    (kill : ∀ u∈rows, ∀ v∈cols, ℓ u=0 ∨ r v=0 ∨ listSum (fun x => (S u x)^(p^e)*T v x) xs=0) :
    listSum (fun x => (listSum (fun u => ℓ u*S u x) rows)^(p^e) *
      listSum (fun v => r v*T v x) cols) xs = 0 := by
  rw [pairing_expansion hp]
  have powZero : (0:B)^(p^e)=0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by have := hp.1; omega) : 0<p^e))
    rw [hk,Semiring.pow_succ,Semiring.mul_zero]
  apply Eq.trans _ (listSum_zero rows)
  apply listSum_congr_on
  intro u hu
  apply Eq.trans _ (listSum_zero cols)
  apply listSum_congr_on
  intro v hv
  rcases kill u hu v hv with h|h|h <;> rw [h] <;> simp only [powZero,Semiring.zero_mul,Semiring.mul_zero]

end RH.GRH.NullExpansion


namespace RH.GRH.NullCoordinates
open Lean.Grind Kernel.Operators

private theorem delta {I K : Type} [DecidableEq I] [CommRing K] (l : List I)
    (nd : l.Nodup) (i : I) (w : K) :
    listSum (fun a => if a=i then w else 0) l = if i∈l then w else 0 := by
  induction l with
  | nil => simp [listSum]
  | cons j l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases h : j=i
    · subst i; simp [listSum,ih tail,fresh,Semiring.add_zero]
    · simp [listSum,ih tail,h,Ne.symm h] <;> grind only

theorem incidence_collapse {S B R X K : Type} [CommRing K] [DecidableEq S] [DecidableEq B] [DecidableEq R]
    (ss : List S) (bs : List B) (rs : List R) (xs : List X) (ns : ss.Nodup) (nb : bs.Nodup) (nr : rs.Nodup)
    (code : S → B → R → Nat)
    (unique : ∀ s b r t c q, code s b r=code t c q → s=t ∧ b=c ∧ r=q)
    (f : S → B → R → X → K) (z : S → B → X → K)
    (s : S) (hs : s∈ss) (b : B) (hb : b∈bs) (r : R) (hr : r∈rs) :
    listSum (fun t => listSum (fun c => listSum (fun x =>
        listSum (fun q => if code t c q=code s b r then f t c q x else 0) rs * z t c x) xs) bs) ss =
      listSum (fun x => f s b r x*z s b x) xs := by
  let v := listSum (fun x => f s b r x*z s b x) xs
  have coord (t : S) (c : B) (x : X) : listSum (fun q => if code t c q=code s b r then f t c q x else 0) rs =
      if t=s ∧ c=b then f s b r x else 0 := by
    by_cases tc : t=s ∧ c=b
    · rcases tc with ⟨rfl,rfl⟩
      have atQ (q : R) : (if code t c q=code t c r then f t c q x else 0) =
          if q=r then f t c r x else 0 := by
        by_cases E : q=r
        · subst q; simp
        · have F : code t c q≠code t c r := fun eq => E ((unique t c q t c r eq).2.2)
          rw [ite_eq_right F,ite_eq_right E]
      rw [listSum_congr_on (fun q _ => atQ q),delta _ nr,ite_eq_left hr]
      simp
    · have atQ (q : R) : (if code t c q=code s b r then f t c q x else 0)=0 :=
        ite_eq_right (fun e => tc ⟨(unique t c q s b r e).1,(unique t c q s b r e).2.1⟩)
      simp only [atQ,listSum_zero,ite_eq_right tc]
  have site (t : S) (c : B) : listSum (fun x => listSum
      (fun q => if code t c q=code s b r then f t c q x else 0) rs*z t c x) xs =
      if t=s then (if c=b then v else 0) else 0 := by
    by_cases T : t=s <;> by_cases C : c=b <;>
      simp [coord,T,C,v,Semiring.zero_mul,listSum_zero]
  have place (t : S) : listSum (fun c => if t=s then (if c=b then v else 0) else 0) bs = if t=s then v else 0 := by
    by_cases h : t=s <;> simp [h,delta _ nb, hb,listSum_zero]
  simp only [site,place,delta _ ns,ite_eq_left hs,v]

end RH.GRH.NullCoordinates

namespace RH.GRH.NullConeJets
open Lean.Grind Std Kernel.Operators MixedFrames RamifiedFrames
attribute [local instance] Semiring.natCast

/-- One output variable and the column coordinate it selects. -/
structure Slot where
  height : Nat
  row : Fin height
  symbol : Nat

/-- A homogeneous linear form in commuting coordinates. Repeated variables
add their coefficients, and the empty list is the zero form. -/
abbrev LinearForm (A : Type) := List (Nat × A)

def evaluate {A B : Type} [CommRing A] [CommRing B] (g : RingMap A B) (t : Nat → B) (L : LinearForm A) : B :=
  listSum (fun z => t z.1*g.toFun z.2) L

theorem evaluate_origin {A B : Type} [CommRing A] [CommRing B] (g : RingMap A B) (L : LinearForm A) :
    evaluate g (fun _ => 0) L=0 := by
  unfold evaluate;simp only [Semiring.zero_mul,listSum_zero]

variable {A I β : Type} [CommRing A] {m top : Nat}

def chargedForms (p : Nat) (M : (v : Fin m) → (h : Nat) → OpOver A h)
    (Y : (v : Fin m) → (h : Nat) → Fin h → I → A) (charge : Fin m → Nat → β → Nat)
    (slots : Fin m → β → List Slot) (v : Fin m) (b : β) (x : I) : LinearForm A :=
  (slots v b).map fun k => (k.symbol,(p:A)^(charge v k.height b)*
    rowAction (M v k.height) (Y v k.height) k.row x)

private theorem natural_map {B : Type} [CommRing B] (g : RingMap A B) (n : Nat) : g.toFun (n:A)=(n:B) := by
  induction n with
  | zero => rw [Semiring.natCast_zero,Semiring.natCast_zero,g.zero]
  | succ n ih => rw [Semiring.natCast_succ,Semiring.natCast_succ,g.add,g.one,ih]

private theorem charge_zero {B : Type} [CommRing B] {p : Nat} [IsCharP B p] (g : RingMap A B) {k : Nat} (hk : k≠0) :
    g.toFun ((p:A)^k)=0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have z : (p:B)=0 := (IsCharP.natCast_eq_zero_iff (α:=B) p p).mpr (Nat.mod_self _)
  rw [Semiring.pow_succ,g.mul,natural_map,z,Semiring.mul_zero]

/-- Universal null-cone test for the linear substitutions used in the jet
proof. Testing independent variable readings in every characteristic-p
ring includes every image of the formal polynomial identity. -/
def IsNull (Z : Fin m → β → I → LinearForm A) (p : Nat) (θ : A) (pr : Nat → Fin m → Fin m)
    (powers : List (Fin (top+1))) (xs : List I) : Prop :=
  ∀ (B : Type) [CommRing B] [IsCharP B p] (g : RingMap A B), g.toFun θ=0 →
    ∀ t : Nat → B, ∀ e∈powers, ∀ v b, listSum (fun x =>
      (evaluate g t (Z v b x))^(p^e.val)*evaluate g t (Z (pr e.val v) b x)) xs=0

/-- The charge on at least one endpoint kills each precisely exempted pairing
in characteristic p. All other rows are killed by the common frame. -/
theorem charged_null (p : Nat) (hp : Near.IsPrime p) (θ : A) (pr : Nat → Fin m → Fin m)
    (powers : List (Fin (top+1))) (xs : List I) (ex : Fin m → Bool)
    (M : (v : Fin m) → (h : Nat) → OpOver A h) (Y : (v : Fin m) → (h : Nat) → Fin h → I → A)
    (charge : Fin m → Nat → β → Nat) (slots : Fin m → β → List Slot)
    (exempted : ∀ e∈powers, ∀ v h b, ex v=true ∨ h=1 ∧ ex (pr e.val v)=true →
      charge v 1 b≠0 ∨ charge (pr e.val v) h b≠0)
    (ordinary : ∀ (B : Type) [CommRing B] [IsCharP B p] (g : RingMap A B),g.toFun θ=0 →
      ∀ e∈powers, ∀ v h h' i j, ¬(h=1 ∧ (ex v=true ∨ h'=1 ∧ ex (pr e.val v)=true)) →
      g.toFun (pairing xs (p^e.val) (rowAction (M v h) (Y v h) i)
        (rowAction (M (pr e.val v) h') (Y (pr e.val v) h') j))=0) :
    IsNull (chargedForms p M Y charge slots) p θ pr powers xs := by
  intro B _ _ g kill t e he v b
  let coeff := fun w (o : Slot) => t o.symbol*g.toFun ((p:A)^(charge w o.height b))
  let raw := fun w (o : Slot) x => g.toFun (rowAction (M w o.height) (Y w o.height) o.row x)
  have ev w x : evaluate g t (chargedForms p M Y charge slots w b x)=
      listSum (fun o => coeff w o*raw w o x) (slots w b) := by
    simp only [evaluate,chargedForms,listSum_map,g.mul,coeff,raw,Semiring.mul_assoc]
  simp only [ev]
  apply NullExpansion.pairing_zero hp
  intro u _ z _
  let w := pr e.val v
  by_cases bad : u.height=1 ∧ (ex v=true ∨ z.height=1 ∧ ex w=true)
  · rcases exempted e he v z.height b bad.2 with c|c
    · exact .inl (by dsimp [coeff];rw [bad.1,charge_zero g c,Semiring.mul_zero])
    · exact .inr (.inl (by dsimp [coeff];rw [charge_zero g c,Semiring.mul_zero]))
  · apply Or.inr;apply Or.inr
    have h := ordinary B g kill e he v u.height z.height u.row z.row bad
    unfold pairing at h
    rw [←listSum_hom g.toFun g.zero g.add] at h
    apply Eq.trans _ h
    apply listSum_congr_on;intro x _
    have gp (a : A) (n : Nat) : g.toFun (a^n)=(g.toFun a)^n := by
      induction n with
      | zero => simp only [Semiring.pow_zero,g.one]
      | succ n ih => rw [Semiring.pow_succ,g.mul,ih,Semiring.pow_succ]
    simp only [raw,g.mul,gp]


open FrameJets FrameJets.DifferentialPolynomial JetDivisibility Kernel.Ledger

/-- The transpose of a finite homogeneous linear substitution. Coordinate j
differentiates in the direction given by the coefficients of that variable. -/
def directions {K : Type} [Field K] (emb : RingMap A K) (u : K) (bs : List β) (xs : List I)
    (name : Fin m → β → I → Nat) (Z : Fin m → β → I → LinearForm A) (j : Nat) : DifferentialPolynomial K :=
  listSum (fun s => listSum (fun b => listSum (fun x =>
    listSum (fun q : Nat × A => if q.1=j then constant (u*emb.toFun q.2) else 0) (Z s b x) *
      variableSymbol (name s b x)) xs) bs) (List.finRange m)

/-- Universal integrality through degree B on homogeneous linear substitutions.
The residue condition sums over all source variables, as in the formal-series
null-cone predicate. The period u enters the Taylor substitution. -/
def IntegralOnLinearNullCone {K F : Type} [Field K] [Kernel.Scalar F] (v : UltrametricNorm K F)
    (emb : RingMap A K) (u : K) (p : Nat) (θ : A) (B : Nat) (pr : Nat → Fin m → Fin m)
    (powers : List (Fin (top+1))) (bs : List β) (xs : List I) (name : Fin m → β → I → Nat)
    (series : MultiIndex → K) : Prop :=
  ∀ Z : Fin m → β → I → LinearForm A,
    (∀ (Q : Type) [CommRing Q] [IsCharP Q p] (g : RingMap A Q),g.toFun θ=0 →
      ∀ t : Nat → Q, ∀ e∈powers, listSum (fun s => listSum (fun b => listSum (fun x =>
        (evaluate g t (Z s b x))^(p^e.val)*evaluate g t (Z (pr e.val s) b x)) xs) bs) (List.finRange m)=0) →
    BoundedThrough v B 1 (pullback (directions emb u bs xs name Z) series)

/-- Universal null-cone integrality gives coefficient bounds on the actual
substitution built from the mixed frames, at their original determinant cost. -/
theorem exists_integral_substitution {K F : Type} [Field K] [Kernel.Scalar F]
    (v : UltrametricNorm K F) (emb : RingMap A K) (u : K) (p N B : Nat) (hp : Near.IsPrime p)
    (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (pr : Nat → Fin m → Fin m) (powers : List (Fin (top+1)))
    (Y : (s : Fin m) → (h : Nat) → Fin h → I → A) (bs : List β) (xs : List I) (name : Fin m → β → I → Nat)
    (slots : Fin m → β → List Slot) (charge : Fin m → Nat → β → Nat) (series : MultiIndex → K) (θ : A)
    (total : ∀ a b : A,(∃ u,a=u*b) ∨ (∃ u,b=u*a)) (closed : ∀ x : A,∃ z,z^(p^top)=x)
    (integral : v.norm (emb.toFun θ)≤1)
    (exempted : ∀ e∈powers, ∀ s h b, ex s=true ∨ h=1 ∧ ex (pr e.val s)=true →
      charge s 1 b≠0 ∨ charge (pr e.val s) h b≠0)
    (cone : IntegralOnLinearNullCone v emb u p θ B pr powers bs xs name series) :
    let cols := MixedCost.cols N κ ex
    ∃ (M : (s : Fin m) → (h : Nat) → OpOver A h) (E : Nat),
      (E:Rat)=(p:Rat)^top*listSum (fun e => listSum (fun s =>
        couplingCount p e.val (cols s) (cols (pr e.val s))) (List.finRange m)) powers ∧
      (v.norm (emb.toFun θ))^E ≤ ((List.finRange m).map fun s => ((List.range N).map fun h =>
        (v.norm (emb.toFun (RamifiedFrames.det (M s h))))^(κ s h)).prod).prod^(p^top) ∧
      BoundedThrough v B 1 (pullback (directions emb u bs xs name (chargedForms p M Y charge slots)) series) := by
  intro cols
  obtain ⟨M,E,cost,paid,ordinary⟩ := valuation_null_coupling_frames p N hp κ ex pr powers Y xs θ total closed
    (fun a => v.norm (emb.toFun a)) (emb.one ▸ v.norm_one)
    (fun a b => by rw [emb.mul,v.norm_mul]) ⟨v.norm_nonneg _,integral⟩
  refine ⟨M,E,cost,paid,cone _ ?_⟩
  have localZero := charged_null p hp θ pr powers xs ex M Y charge slots exempted ordinary
  intro Q _ _ g hz t e he
  exact (listSum_congr_on (fun s _ => (listSum_congr_on (fun b _ => localZero Q g hz t e he s b)).trans
    (listSum_zero bs))).trans (listSum_zero (List.finRange m))


/-- Each symbol labels one place, copy of the coordinate space, and frame row. -/
abbrev RowTag := (h : Nat) × Fin h

def slotsFor (code : Fin m → β → RowTag → Nat) (rows : List RowTag) (s : Fin m) (b : β) : List Slot :=
  rows.map fun r => ⟨r.1,r.2,code s b r⟩

def rawForms (code : Fin m → β → RowTag → Nat) (rows : List RowTag)
    (Z : Fin m → β → RowTag → I → A) (s : Fin m) (b : β) (x : I) : LinearForm A :=
  rows.map fun r => (code s b r,Z s b r x)

private theorem directions_at {K : Type} [Field K] [DecidableEq β] (emb : RingMap A K) (u : K)
    (bs : List β) (xs : List I) (name : Fin m → β → I → Nat) (rows : List RowTag)
    (nb : bs.Nodup) (nr : rows.Nodup) (code : Fin m → β → RowTag → Nat)
    (unique : ∀ s b r t c q, code s b r=code t c q → s=t ∧ b=c ∧ r=q)
    (Z : Fin m → β → RowTag → I → A) (s : Fin m) (b : β) (hb : b∈bs) (r : RowTag) (hr : r∈rows) :
    directions emb u bs xs name (rawForms code rows Z) (code s b r)=
      listSum (fun x => constant (u*emb.toFun (Z s b r x))*variableSymbol (name s b x)) xs := by
  unfold directions; simp only [rawForms,listSum_map]
  exact NullCoordinates.incidence_collapse _ bs rows xs (List.nodup_finRange _) nb nr code unique
    (fun t c q x => constant (u*emb.toFun (Z t c q x))) (fun t c x => variableSymbol (name t c x))
    s (List.mem_finRange _) b hb r hr

/-- The untransformed directions are the original Y rows acting on the
ambient variables. Every transformed row still differentiates the same series. -/
def baseDirections {K : Type} [Field K] (emb : RingMap A K) (bs : List β) (xs : List I)
    (name : Fin m → β → I → Nat) (rows : List RowTag) (code : Fin m → β → RowTag → Nat)
    (Y : (v : Fin m) → (h : Nat) → Fin h → I → A) :=
  directions emb 1 bs xs name (rawForms code rows (fun v _ r x => Y v r.1 r.2 x))

private theorem row_direction {K : Type} [Field K] (emb : RingMap A K) (u a : K) (xs : List I)
    {h : Nat} (M : OpOver A h) (Y : Fin h → I → A) (i : Fin h) (name : I → Nat) :
    listSum (fun x => constant (u*(a*emb.toFun (rowAction M Y i x)))*variableSymbol (name x)) xs =
    constant (u*a)*finSum (fun k => constant (emb.toFun (M i k))*
      listSum (fun x => constant (emb.toFun (Y k x))*variableSymbol (name x)) xs) := by
  let f := fun k x => constant (emb.toFun (M i k))*(constant (emb.toFun (Y k x))*variableSymbol (name x))
  have C : ∀ x, constant (emb.toFun (rowAction M Y i x))=
      listSum (fun k => constant (emb.toFun (M i k))*constant (emb.toFun (Y k x))) (List.finRange h) := by
    intro x;unfold rowAction
    rw [←listSum_hom emb.toFun emb.zero emb.add,←listSum_hom constant (by rfl) constant_add]
    exact listSum_congr_on fun k _ => by rw [emb.mul,constant_mul]
  have term (x : I) : constant (u*(a*emb.toFun (rowAction M Y i x)))*variableSymbol (name x)=
      constant (u*a)*listSum (fun k => f k x) (List.finRange h) := by
    rw [←Semiring.mul_assoc,constant_mul,C]
    have same k : f k x=variableSymbol (name x)*(constant (emb.toFun (M i k))*constant (emb.toFun (Y k x))) := by
      unfold f;grind only
    rw [listSum_congr_on (fun k _ => same k),listSum_scale];grind only
  rw [listSum_congr_on (fun x _ => term x),listSum_scale,listSum_swap,←MixedDet.sum_coordinates]
  apply congrArg (constant (u*a)*·);apply listSum_congr_on;intro k _
  exact listSum_scale _ _ _

/-- At every explicitly labelled coordinate the transpose of the actual
charged substitution is the common frame applied to the original
directions, times the period and that column's charge. -/
theorem coordinate_compatibility {K : Type} [Field K] [DecidableEq β] (emb : RingMap A K) (u : K)
    (p : Nat) (bs : List β) (xs : List I) (name : Fin m → β → I → Nat) (rows : List RowTag)
    (nb : bs.Nodup) (nr : rows.Nodup) (code : Fin m → β → RowTag → Nat)
    (unique : ∀ s b r t c q, code s b r=code t c q → s=t ∧ b=c ∧ r=q)
    (M : (v : Fin m) → (h : Nat) → OpOver A h) (Y : (v : Fin m) → (h : Nat) → Fin h → I → A)
    (charge : Fin m → Nat → β → Nat) (s : Fin m) (b : β) (hb : b∈bs) (h : Nat)
    (listed : ∀ k : Fin h,(⟨h,k⟩ : RowTag)∈rows) (i : Fin h) :
    directions emb u bs xs name (chargedForms p M Y charge (slotsFor code rows)) (code s b ⟨h,i⟩)=
      constant (u*emb.toFun ((p:A)^charge s h b))*finSum (fun k =>
        constant (emb.toFun (M s h i k))*baseDirections emb bs xs name rows code Y (code s b ⟨h,k⟩)) := by
  let fc := fun t c (r : RowTag) x => (p:A)^(charge t r.1 c)*rowAction (M t r.1) (Y t r.1) r.2 x
  have eq : chargedForms p M Y charge (slotsFor code rows)=rawForms code rows fc := by
    funext v b x;simp only [chargedForms,slotsFor,rawForms,List.map_map,Function.comp_def,fc]
  rw [eq,directions_at emb u bs xs name rows nb nr code unique fc s b hb ⟨h,i⟩ (listed i)]
  have base (k : Fin h) : baseDirections emb bs xs name rows code Y (code s b ⟨h,k⟩)=
      listSum (fun x => constant (emb.toFun (Y s h k x))*variableSymbol (name s b x)) xs := by
    unfold baseDirections;rw [directions_at emb 1 bs xs name rows nb nr code unique _ s b hb _ (listed k)]
    simp only [Semiring.one_mul]
  simp only [fc,emb.mul,base]
  exact row_direction emb u _ xs _ _ _ _


/-- A determinant block with the copy label carried by each column. -/
structure IndexedBlock (β : Type) (h : Nat) where
  row : Fin h → Nat
  col : Fin h → Nat
  copy : Fin h → β

def realizeBlock {K : Type} [Field K] (emb : RingMap A K) (M : (s : Fin m) → (h : Nat) → OpOver A h)
    (s : Fin m) {h : Nat} (q : IndexedBlock β h) : RowBlock K :=
  ⟨h,q.row,q.col,fun i j => emb.toFun (M s h i j)⟩

theorem block_compatible {K : Type} [Field K] [DecidableEq β] (emb : RingMap A K) (u : K)
    (p : Nat) (bs : List β) (xs : List I) (name : Fin m → β → I → Nat) (rows : List RowTag)
    (nb : bs.Nodup) (nr : rows.Nodup) (code : Fin m → β → RowTag → Nat)
    (unique : ∀ s b r t c q, code s b r=code t c q → s=t ∧ b=c ∧ r=q)
    (M : (v : Fin m) → (h : Nat) → OpOver A h) (Y : (v : Fin m) → (h : Nat) → Fin h → I → A)
    (charge : Fin m → Nat → β → Nat) (entry : Nat → Nat → Nat) (s : Fin m) {h : Nat} (q : IndexedBlock β h)
    (labels : ∀ i j,entry (q.row i) (q.col j)=code s (q.copy j) ⟨h,i⟩)
    (copies : ∀ j,q.copy j∈bs) (listed : ∀ k : Fin h,(⟨h,k⟩ : RowTag)∈rows) :
    ChargedCompatible entry (directions emb u bs xs name (chargedForms p M Y charge (slotsFor code rows)))
      (baseDirections emb bs xs name rows code Y) (realizeBlock emb M s q)
      (fun j => u*emb.toFun ((p:A)^charge s h (q.copy j))) := by
  intro i j
  change directions _ _ _ _ _ _ (entry (q.row i) (q.col j))=constant _*finSum
    (fun k => constant (emb.toFun (M s h i k))*baseDirections _ _ _ _ _ _ _ (entry (q.row k) (q.col j)))
  have expansion : (fun k : Fin h => constant (emb.toFun (M s h i k))*baseDirections emb bs xs name rows code Y (entry (q.row k) (q.col j))) =
      fun k => constant (emb.toFun (M s h i k))*baseDirections emb bs xs name rows code Y (code s (q.copy j) ⟨h,k⟩) :=
    funext fun k => congrArg (fun n => constant (emb.toFun (M s h i k))*baseDirections emb bs xs name rows code Y n) (labels k j)
  rw [labels i j,expansion]
  exact coordinate_compatibility emb u p bs xs name rows nb nr code unique M Y charge s _ (copies j) h listed i


theorem uncleared_budget (p top E : Nat) (hp : Near.IsPrime p) (ω : Real) (coupling : Rat) (detCost : Real)
    (nonneg : 0≤detCost) (ex : (E:Rat)=(p:Rat)^top*coupling)
    (cleared : ((p:Real)^ω)^E ≤ detCost^(p^top)) : (p:Real)^(ω*Real.ofRat coupling) ≤ detCost := by
  have pn : 0<p := by have := hp.1; omega
  have pp : 0<(p:Real) := (Real.ofRat_lt_ofRat 0 (p:Rat)).mpr (Rat.natCast_pos.mpr pn)
  rw [←Rat.natCast_pow] at ex
  have er := congrArg Real.ofRat ex
  rw [Real.ofRat_mul] at er
  change (E:Real)=(p^top:Nat)*Real.ofRat coupling at er
  let a := (p:Real)^(ω*Real.ofRat coupling)
  have positive : 0<a := Real.rpow_pos pp _
  have power : a^(p^top)=((p:Real)^ω)^E := by
    dsimp [a]
    rw [←Real.rpow_natCast (Real.rpow_pos pp _),←Real.rpow_mul pp,
      ←Real.rpow_natCast (Real.rpow_pos pp _),←Real.rpow_mul pp,er]
    congr 1; grind only
  change a≤detCost
  apply Classical.byContradiction
  intro neg
  have h : detCost<a := by grind only
  have strict (n : Nat) : detCost^(n+1)<a^(n+1) := by
    induction n with
    | zero => change detCost^(1:Nat)<a^(1:Nat); simpa only [Semiring.pow_one] using h
    | succ n ih =>
      rw [Semiring.pow_succ (a:=detCost),Semiring.pow_succ (a:=a)]
      have left := OrderedRing.mul_le_mul_of_nonneg_right (le_of_lt ih) nonneg
      have right := OrderedRing.mul_lt_mul_of_pos_left h (Real.pow_pos_of_pos positive (n+1))
      exact lt_of_le_of_lt left right
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.pow_pos pn : 0<p^top))
  rw [←power,hk] at cleared
  exact (not_lt_of_ge cleared) (strict k)

universe u

/-- Total column charge, counting every occurrence of a column in its block. -/
def columnCharge {R : Type u} (bs : List (RowBlock R)) (g : (b : RowBlock R) → Fin b.h → Nat) : Nat :=
  (bs.map fun b => ((List.finRange b.h).map (g b)).sum).sum

private theorem charged_product {R I : Type _} [CommRing R] (u t : R) (g : I → Nat) (cols : List I) :
    (cols.map fun j => u*t^(g j)).prod = u^cols.length*t^(cols.map g).sum := by
  induction cols with
  | nil => simp [Semiring.pow_zero,Semiring.one_mul]
  | cons j cols ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,Semiring.pow_succ,Semiring.pow_add,ih]
    grind only

/-- The frame determinants, common scale, and individual column charges
factor before taking norms. This includes blocks with no columns. -/
theorem charged_determinant_product {R : Type u} [CommRing R] (u t : R)
    (bs : List (RowBlock R)) (g : (b : RowBlock R) → Fin b.h → Nat) :
    (bs.map fun b => chargedDet b (fun j => u*t^(g b j))).prod =
      (bs.map fun b => opDet b.frame).prod * u^(boxCount (bs.map RowBlock.indices)) * t^(columnCharge bs g) := by
  induction bs with
  | nil => simp [columnCharge,boxCount,Semiring.pow_zero,Semiring.one_mul]
  | cons b bs ih =>
    change (opDet b.frame*((List.finRange b.h).map fun j => u*t^(g b j)).prod)*
      (bs.map fun s => chargedDet s (fun j => u*t^(g s j))).prod =
      (opDet b.frame*(bs.map fun s => opDet s.frame).prod)*u^((b.indices.1).length+boxCount (bs.map RowBlock.indices))*
      t^(((List.finRange b.h).map (g b)).sum+columnCharge bs g)
    rw [charged_product,ih,Semiring.pow_add,Semiring.pow_add]
    simp only [RowBlock.indices,List.length_map,List.length_finRange]; grind only

/-- The determinant lower bound for the uncharged frame implies precisely the
paid lower bound used in the real Schur-jet estimate. -/
theorem charged_determinant_paid {K : Type u} [Field K] (v : UltrametricNorm K Real)
    (p : Nat) (hp : Near.IsPrime p) (normP : v.norm (p:K)=(p:Real)⁻¹)
    (u : K) (ρ ω coupling : Real) (uniformizer : v.norm u=(p:Real)^(-ρ))
    (bs : List (RowBlock K)) (g : (b : RowBlock K) → Fin b.h → Nat)
    (determinants : (p:Real)^(ω*coupling)≤v.norm ((bs.map fun b => opDet b.frame).prod)) :
    (p:Real)^(ω*coupling-ρ*(boxCount (bs.map RowBlock.indices):Real)-(columnCharge bs g:Real))≤
      v.norm ((bs.map fun b => chargedDet b (fun j => u*(p:K)^(g b j))).prod) := by
  let B := boxCount (bs.map RowBlock.indices)
  let G := columnCharge bs g
  have pp : 0<(p:Real) := (Real.ofRat_lt_ofRat 0 (p:Rat)).mpr (Rat.natCast_pos.mpr (by have := hp.1; omega))
  have inv : (p:Real)⁻¹=(p:Real)^(-1:Real) := by
    rw [Real.rpow_of_pos pp,show (-1:Real)*Real.log p= -Real.log p by grind only,Real.exp_neg,Real.exp_log pp]
  rw [charged_determinant_product,v.norm_mul,v.norm_mul,v.norm_pow,v.norm_pow,uniformizer,normP,inv]
  change (p:Real)^(ω*coupling-ρ*(B:Real)-(G:Real))≤_ * ((p:Real)^(-ρ))^B * ((p:Real)^(-1:Real))^G
  rw [←Real.rpow_natCast (Real.rpow_pos pp (-ρ)),←Real.rpow_natCast (Real.rpow_pos pp (-1:Real)),
    ←Real.rpow_mul pp,←Real.rpow_mul pp]
  rw [show ω*coupling-ρ*(B:Real)-(G:Real)=ω*coupling+(-ρ)*(B:Real)+(-1)*(G:Real) by grind only,
    Real.rpow_add pp,Real.rpow_add pp]
  exact OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.mul_le_mul_of_nonneg_right determinants (le_of_lt (Real.rpow_pos pp _))) (le_of_lt (Real.rpow_pos pp _))

/-- Enumerate individual columns with their multiplicities, in place-height order. -/
def columnList {T : Type} (N : Nat) (κ : Fin m → Nat → Nat) (f : (v : Fin m) → (h : Nat) → Fin (κ v h) → T) : List T :=
  (List.finRange m).flatMap fun v => (List.range N).flatMap fun h => (List.finRange (κ v h)).map (f v h)

private theorem product_flatMap {T X : Type} [CommRing T] (f : X → List T) (xs : List X) :
    (xs.flatMap f).prod=(xs.map fun x => (f x).prod).prod := by
  have product_append {T : Type} [CommRing T] (x y : List T) :
      (x++y).prod=x.prod*y.prod := by
    induction x with
    | nil => exact (Semiring.one_mul _).symm
    | cons a l ih => simp only [List.cons_append,List.prod_cons,ih,Semiring.mul_assoc]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,product_append,List.map_cons,List.prod_cons,ih]

private theorem product_by_columns {C T : Type} [CommRing T] (N : Nat) (κ : Fin m → Nat → Nat)
    (blocks : (v : Fin m) → (h : Nat) → Fin (κ v h) → C) (g : C → T) (f : Fin m → Nat → T)
    (each : ∀ v h j, g (blocks v h j)=f v h) :
    ((columnList N κ blocks).map g).prod =
      ((List.finRange m).map fun v => ((List.range N).map fun h => (f v h)^(κ v h)).prod).prod := by
  have constant_product {T X : Type} [CommRing T] (t : T) (xs : List X) :
      (xs.map fun _ => t).prod=t^xs.length := by
    induction xs with
    | nil => exact (Semiring.pow_zero _).symm
    | cons x l ih => simp only [List.map_cons,List.prod_cons,ih,List.length_cons,Semiring.pow_succ]; exact CommSemiring.mul_comm ..
  simp only [columnList,List.map_flatMap,List.map_map,product_flatMap]
  apply congrArg List.prod
  apply List.map_congr_left; intro v _
  apply congrArg List.prod
  apply List.map_congr_left; intro h _
  change ((List.finRange (κ v h)).map fun j => g (blocks v h j)).prod=_
  rw [funext (each v h),constant_product,List.length_finRange]

private law norm_product {K : Type} [Field K] (v : UltrametricNorm K Real) (xs : List K) :
    v.norm xs.prod=(xs.map v.norm).prod

private theorem ringMap_det {K : Type} [CommRing K] (emb : RingMap A K) {h : Nat} (M : OpOver A h) :
    opDet (fun i j => emb.toFun (M i j))=emb.toFun (opDet M) := by
  have sub (a b : A) : emb.toFun (a-b)=emb.toFun a-emb.toFun b := by
    have q := emb.add (a-b) b
    rw [show a-b+b=a by grind only] at q
    grind only
  have cof {I : Type} (v : I → A) (f : List I → A) (xs : List I) :
      cofactor (fun i => emb.toFun (v i)) (fun ys => emb.toFun (f ys)) xs=emb.toFun (cofactor v f xs) := by
    induction xs generalizing f with
    | nil => exact emb.zero.symm
    | cons x xs ih => simp only [cofactor,ih (fun t => f (x::t)),sub,emb.mul]
  have minr (cs rs : List (Fin h)) :
      Kernel.Operators.minor (fun i j => emb.toFun (M i j)) cs rs=emb.toFun (Kernel.Operators.minor M cs rs) := by
    induction cs generalizing rs with
    | nil => cases rs with | nil => exact emb.one.symm | cons i rs => exact emb.zero.symm
    | cons j js ih => simp only [Kernel.Operators.minor,funext ih,cof]
  exact minr ..

private theorem canon_det_product {K : Type} [Field K] (v : UltrametricNorm K Real) (emb : RingMap A K)
    (N : Nat) (κ : Fin m → Nat → Nat) (M : (s : Fin m) → (h : Nat) → OpOver A h)
    (r c : (s : Fin m) → (h : Nat) → Fin (κ s h) → Fin h → Nat) :
    let block := fun s h j => (⟨h,r s h j,c s h j,fun i k => emb.toFun (M s h i k)⟩ : RowBlock K)
    v.norm (((columnList N κ block).map fun b => opDet b.frame).prod)=
      ((List.finRange m).map fun s => ((List.range N).map fun h =>
        (v.norm (emb.toFun (RamifiedFrames.det (M s h))))^(κ s h)).prod).prod := by
  intro block
  rw [norm_product,List.map_map]
  exact product_by_columns N κ block _ _ (fun s h _ => congrArg v.norm (ringMap_det emb (M s h)))
private theorem flat_congr {C T : Type} (L : List C) (f g : C → List T) (eq : ∀ x∈L,f x=g x) : L.flatMap f=L.flatMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.flatMap_cons,eq x (by simp),ih (fun a h => eq a (by simp [h]))]

private theorem map_columns {C T : Type} (N : Nat) (κ : Fin m → Nat → Nat)
    (q : (s : Fin m) → (h : Nat) → Fin (κ s h) → C) (f : C → T)
    (g : (s : Fin m) → (h : Nat) → Fin (κ s h) → T)
    (eq : ∀ s h, h<N → ∀ j, f (q s h j)=g s h j) :
    (columnList N κ q).map f=columnList N κ g := by
  simp only [columnList,List.map_flatMap,List.map_map]
  apply flat_congr; intro s _
  apply flat_congr; intro h hh
  apply List.map_congr_left; intro j _
  exact eq s h (List.mem_range.mp hh) j

private theorem column_member {T : Type} (N : Nat) (κ : Fin m → Nat → Nat)
    (q : (s : Fin m) → (h : Nat) → Fin (κ s h) → T) {a : T} (mem : a∈columnList N κ q) :
    ∃ s h, h<N ∧ ∃ j, q s h j=a := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp mem
  obtain ⟨h,hh,atH⟩ := List.mem_flatMap.mp hs
  obtain ⟨j,_,eq⟩ := List.mem_map.mp atH
  exact ⟨s,h,List.mem_range.mp hh,j,eq⟩

/-- The prescribed minor shapes are independent of the valuation-ring frames. -/
def indexedMinors (N : Nat) (κ : Fin m → Nat → Nat)
    (q : (s : Fin m) → (h : Nat) → Fin (κ s h) → IndexedBlock β h) : List (List Nat × List Nat) :=
  columnList N κ fun v h j => ((List.finRange h).map (q v h j).row,(List.finRange h).map (q v h j).col)

def totalBoxCharge (N : Nat) (κ : Fin m → Nat → Nat)
    (q : (s : Fin m) → (h : Nat) → Fin (κ s h) → IndexedBlock β h) (charge : Fin m → Nat → β → Nat) : Nat :=
  (columnList N κ fun v h j => ((List.finRange h).map fun z => charge v h ((q v h j).copy z)).sum).sum

/-- Read the site and the copy from the encoded diagonal coordinate of a
column. Colliding block descriptors therefore still carry the same charge. -/
private noncomputable def decodedCharge {K : Type} (code : Fin m → β → RowTag → Nat)
    (entry : Nat → Nat → Nat) (charge : Fin m → Nat → β → Nat) (b : RowBlock K) (j : Fin b.h) : Nat := by
  classical
  exact if h : ∃ t : Fin m × β, code t.1 t.2 ⟨b.h,j⟩=entry (b.row j) (b.col j) then
    charge h.choose.1 b.h h.choose.2 else 0

private theorem decode_at {K : Type} [Field K] (emb : RingMap A K) (M : (s : Fin m) → (h : Nat) → OpOver A h)
    (code : Fin m → β → RowTag → Nat) (unique : ∀ s b r t c z, code s b r=code t c z → s=t ∧ b=c ∧ r=z)
    (entry : Nat → Nat → Nat) (charge : Fin m → Nat → β → Nat) (s : Fin m) {h : Nat} (q : IndexedBlock β h)
    (labels : ∀ i j, entry (q.row i) (q.col j)=code s (q.copy j) ⟨h,i⟩) (j : Fin h) :
    decodedCharge code entry charge (realizeBlock emb M s q) j=charge s h (q.copy j) := by
  classical
  have hit : ∃ t : Fin m × β,code t.1 t.2 ⟨h,j⟩=entry (q.row j) (q.col j) := ⟨⟨s,q.copy j⟩,(labels j j).symm⟩
  change (if r : ∃ t : Fin m × β, code t.1 t.2 ⟨h,j⟩=entry (q.row j) (q.col j) then charge r.choose.1 h r.choose.2 else 0)=_
  rw [dite_eq_left hit]
  obtain ⟨site,copy,_⟩ := unique _ _ _ _ _ _ (hit.choose_spec.trans (labels j j))
  rw [site,copy]

/-- The non-diagonal Schur jet along any family of integral frame coordinates.
For each site, height and occurrence, the indicated coordinates select a square
minor and the copy attached to each column. The exponent counts precisely
those occurrences, the rational coupling cost, and the ambient coordinate rank. -/
theorem norm_schurJet_le {K : Type} [Field K] [IsCharP K 0] [DecidableEq β]
    (v : UltrametricNorm K Real) (emb : RingMap A K) (p N V : Nat) (hp : Near.IsPrime p)
    (normP : v.norm (p:K)=(p:Real)⁻¹) (u : K) (θ : A) (ρ ω : Real)
    (uniformizer : v.norm u=(p:Real)^(-ρ)) (theta : v.norm (emb.toFun θ)=(p:Real)^ω)
    (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (pr : Nat → Fin m → Fin m) (powers : List (Fin (top+1)))
    (Y : (s : Fin m) → (h : Nat) → Fin h → I → A) (bs : List β) (xs : List I) (name : Fin m → β → I → Nat)
    (rows : List RowTag) (nb : bs.Nodup) (nr : rows.Nodup) (code : Fin m → β → RowTag → Nat)
    (unique : ∀ s b r t c z, code s b r=code t c z → s=t ∧ b=c ∧ r=z)
    (rank : ∀ s b h, h<N → ∀ i : Fin h, code s b ⟨h,i⟩<V)
    (entry : Nat → Nat → Nat) (q : (s : Fin m) → (h : Nat) → Fin (κ s h) → IndexedBlock β h)
    (labels : ∀ s h, h<N → ∀ o i j, entry ((q s h o).row i) ((q s h o).col j)=code s ((q s h o).copy j) ⟨h,i⟩)
    (copies : ∀ s h, h<N → ∀ o j,(q s h o).copy j∈bs) (listed : ∀ h, h<N → ∀ i : Fin h,(⟨h,i⟩ : RowTag)∈rows)
    (charge : Fin m → Nat → β → Nat) (series : MultiIndex → K)
    (total : ∀ a b : A,(∃ t,a=t*b) ∨ (∃ t,b=t*a)) (closed : ∀ x : A,∃ z,z^(p^top)=x)
    (integral : v.norm (emb.toFun θ)≤1)
    (exempted : ∀ e∈powers, ∀ s h b, ex s=true ∨ h=1 ∧ ex (pr e.val s)=true →
      charge s 1 b≠0 ∨ charge (pr e.val s) h b≠0)
    (cone : IntegralOnLinearNullCone v emb u p θ (boxCount (indexedMinors N κ q)) pr powers bs xs name series) :
    let ms := indexedMinors N κ q
    let B := boxCount ms
    let cols := MixedCost.cols N κ ex
    let coupling := listSum (fun e => listSum (fun s => couplingCount p e.val (cols s) (cols (pr e.val s))) (List.finRange m)) powers
    v.norm (valuedJet (schurOperator entry ms) (pullback (baseDirections emb bs xs name rows code Y) series)) ≤
      (p:Real)^((totalBoxCharge N κ q charge:Real)-((1/((p:Real)-1)-ρ)*(B:Real)+ω*Real.ofRat coupling-
        (V:Real)*((floorLogPrime p hp.1 B+1:Nat):Real))) := by
  have map_prime_power {K : Type} [Field K] (g : RingMap A K) (p n : Nat) :
      g.toFun ((p:A)^n)=(p:K)^n := by
    induction n with
    | zero => rw [Semiring.pow_zero,Semiring.pow_zero,g.one]
    | succ n ih => rw [Semiring.pow_succ,Semiring.pow_succ,g.mul,ih,natural_map]
  intro ms B cols coupling
  obtain ⟨M,E,cost,cleared,bound⟩ := exists_integral_substitution v emb u p N B hp κ ex pr powers Y bs xs name
    (slotsFor code rows) charge series θ total closed integral exempted cone
  let block := fun s h (j : Fin (κ s h)) => realizeBlock emb M s (q s h j)
  let blocks := columnList N κ block
  let g := decodedCharge (K:=K) code entry charge
  have G s h (hh : h<N) (o : Fin (κ s h)) (j : Fin h) : g (block s h o) j=charge s h ((q s h o).copy j) :=
    decode_at emb M code unique entry charge s (q s h o) (labels s h hh o) j
  have shape : blocks.map RowBlock.indices = ms := map_columns N κ block _ _ (fun _ _ _ _ => rfl)
  have budget : columnCharge blocks g=totalBoxCharge N κ q charge :=
    congrArg List.sum (map_columns N κ block _ _ (fun s h hh o => congrArg List.sum
      (List.map_congr_left (fun j _ => G s h hh o j))))
  have dims : ∀ l∈ms, ∀ i∈l.1, ∀ j∈l.2, entry i j<V := by
    intro l hl i hi j hj
    obtain ⟨s,h,hh,o,rfl⟩ := column_member N κ _ hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
    rw [labels s h hh o i j]
    exact rank s _ h hh i
  let D := directions emb u bs xs name (chargedForms p M Y charge (slotsFor code rows))
  let base := baseDirections emb bs xs name rows code Y
  have act : ∀ b∈blocks, ChargedCompatible entry D base b (fun j => u*(p:K)^(g b j)) := by
    intro b hb
    obtain ⟨s,h,hh,o,rfl⟩ := column_member N κ block hb
    have weights : (fun j : Fin h => u*(p:K)^(g (block s h o) j))=
        fun j => u*emb.toFun ((p:A)^charge s h ((q s h o).copy j)) := by
      funext j;rw [G s h hh o j,map_prime_power]
    apply Eq.mpr (congrArg (ChargedCompatible entry D base (block s h o)) weights)
    exact block_compatible emb u p bs xs name rows nb nr code unique M Y charge entry s (q s h o)
      (labels s h hh o) (copies s h hh o) (listed h hh)
  have dets := canon_det_product v emb N κ M (fun s h o => (q s h o).row) (fun s h o => (q s h o).col)
  change v.norm ((blocks.map fun b => opDet b.frame).prod)=_ at dets
  rw [theta,←dets] at cleared
  have bare := uncleared_budget p top E hp ω coupling _ (v.norm_nonneg _) cost cleared
  have paid := charged_determinant_paid v p hp normP u ρ ω (Real.ofRat coupling) uniformizer blocks g bare
  have result := real_frame_bound v p V hp normP entry D base blocks (fun b j => u*(p:K)^g b j) series act
    1 ρ ω (Real.ofRat coupling) (columnCharge blocks g:Real) (le_of_lt OrderedRing.zero_lt_one) paid
    (shape.symm ▸ dims) (shape.symm ▸ bound)
  rw [shape,budget,Semiring.mul_one] at result
  exact result
private def tagNumber (r : RowTag) : Nat := r.1*r.1+r.2.val

private theorem tag_below {N : Nat} (r : RowTag) (h : r.1<N) : tagNumber r<N*N := by
  have bound := Nat.mul_le_mul (show r.1+1≤N from h) (show r.1+1≤N from h)
  have i := r.2.isLt
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at bound
  dsimp [tagNumber]; omega

private theorem tag_injective (r t : RowTag) (eq : tagNumber r=tagNumber t) : r=t := by
  have less (x y : RowTag) (h : x.1<y.1) : tagNumber x<tagNumber y :=
    Nat.lt_of_lt_of_le (tag_below x h) (Nat.le_add_right ..)
  have same : r.1=t.1 := by
    have h1 : ¬r.1<t.1 := fun e => (Nat.ne_of_lt (less r t e)) eq
    have h2 : ¬t.1<r.1 := fun e => (Nat.ne_of_lt (less t r e)) eq.symm
    omega
  obtain ⟨h,i⟩ := r
  obtain ⟨k,j⟩ := t
  change h=k at same
  subst k
  change h*h+i.val=h*h+j.val at eq
  exact congrArg (Sigma.mk h) (Fin.ext (Nat.add_left_cancel eq))

/-- The low digit is a place and the next digit a copy. A row of height h
uses the consecutive slots h² through h²+h−1. This also labels arbitrarily
large heights without identifying them with any smaller height. -/
def rankCode (m N : Nat) (s : Fin m) (b : Fin N) (r : RowTag) : Nat :=
  s.val + m*(b.val+N*tagNumber r)

private theorem radix_inj {n : Nat} (a b : Fin n) {x y : Nat} (eq : a.val+n*x=b.val+n*y) : a=b ∧ x=y := by
  have modEq := congrArg (fun z => z%n) eq
  have divEq := congrArg (fun z => z/n) eq
  have pos : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at modEq
  simp only [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt a.isLt,Nat.div_eq_of_lt b.isLt,Nat.zero_add] at divEq
  exact ⟨Fin.ext modEq,divEq⟩

theorem rankCode_injective {m N : Nat} {s t : Fin m} {a b : Fin N} {r u : RowTag}
    (eq : rankCode m N s a r=rankCode m N t b u) : s=t ∧ a=b ∧ r=u := by
  obtain ⟨st,rest⟩ := radix_inj s t eq
  obtain ⟨ab,last⟩ := radix_inj a b rest
  exact ⟨st,ab,tag_injective r u last⟩

private theorem radix_lt {n M x : Nat} (a : Fin n) (lt : x<M) : a.val+n*x<n*M := by
  calc
    a.val+n*x < n+n*x := Nat.add_lt_add_right a.isLt _
    _ = n*(x+1) := by rw [Nat.mul_succ,Nat.add_comm]
    _ ≤ n*M := Nat.mul_le_mul_left n lt

/-- All rows below rank N use coordinates in the original m N³ cutoff. -/
theorem rankCode_lt {m N : Nat} (s : Fin m) (b : Fin N) (r : RowTag) (small : r.1<N) :
    rankCode m N s b r < m*N^3 := by
  have bound := radix_lt s (radix_lt b (tag_below r small))
  simpa only [rankCode,show N*(N*N)=N^3 by grind only] using bound

/-- Every occupied row in every height strictly below the rank cutoff. -/
def canonicalRows (N : Nat) : List RowTag :=
  (List.range N).flatMap fun h => (List.finRange h).map fun i => (⟨h,i⟩ : RowTag)

theorem mem_canonicalRows {N : Nat} (r : RowTag) : r∈canonicalRows N ↔ r.1<N := by
  obtain ⟨h,i⟩ := r
  constructor
  · intro m; obtain ⟨k,hk,m⟩ := List.mem_flatMap.mp m
    obtain ⟨j,_,e⟩ := List.mem_map.mp m
    change (⟨k,j⟩ : RowTag)=⟨h,i⟩ at e
    have eq := congrArg Sigma.fst e
    exact eq ▸ List.mem_range.mp hk
  · intro lt
    exact List.mem_flatMap.mpr ⟨h,List.mem_range.mpr lt,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

theorem canonicalRows_nodup (N : Nat) : (canonicalRows N).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro h _
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange h).imp (fun {i j} ne e => ne (by cases e; rfl))
  · apply (List.nodup_range (n:=N)).imp
    rintro k h ne x mx y my eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp my
    exact ne (congrArg Sigma.fst eq)

/-- Combined place and copy labels for the row-frame jet variables. -/
def canonicalEntry (m N i j : Nat) := j%m + m*(j/m+N*i)

def canonicalBlock (m N : Nat) (s : Fin m) (h : Nat) (copies : Fin h → Fin N) : IndexedBlock (Fin N) h :=
  ⟨fun i => tagNumber ⟨h,i⟩,fun j => s.val+m*(copies j).val,copies⟩

theorem canonicalEntry_block (m N : Nat) (s : Fin m) (h : Nat) (copies : Fin h → Fin N) (i j : Fin h) :
    canonicalEntry m N ((canonicalBlock m N s h copies).row i) ((canonicalBlock m N s h copies).col j) =
      rankCode m N s (copies j) ⟨h,i⟩ := by
  have pos : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  change (s.val+m*(copies j).val)%m+m*((s.val+m*(copies j).val)/m+N*tagNumber ⟨h,i⟩)=_
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s.isLt,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt s.isLt,Nat.zero_add]; rfl


/-- The original rank cutoff is obtained from a concrete coordinate numbering.
All row, column, and copy incidences are generated from the indicated finite
tableau, so the jet bound requires no additional indexing certificates. -/
theorem norm_schurJet_rank {K : Type} [Field K] [IsCharP K 0]
    (v : UltrametricNorm K Real) (emb : RingMap A K) (p N : Nat) (hp : Near.IsPrime p)
    (normP : v.norm (p:K)=(p:Real)⁻¹) (u : K) (θ : A) (ρ ω : Real)
    (uniformizer : v.norm u=(p:Real)^(-ρ)) (theta : v.norm (emb.toFun θ)=(p:Real)^ω)
    (κ : Fin m → Nat → Nat) (ex : Fin m → Bool) (pr : Nat → Fin m → Fin m) (powers : List (Fin (top+1)))
    (Y : (s : Fin m) → (h : Nat) → Fin h → I → A) (xs : List I) (name : Fin m → Fin N → I → Nat)
    (tableau : (s : Fin m) → (h : Nat) → Fin (κ s h) → Fin h → Fin N)
    (charge : Fin m → Nat → Fin N → Nat) (series : MultiIndex → K)
    (total : ∀ a b : A,(∃ t,a=t*b) ∨ (∃ t,b=t*a)) (closed : ∀ x : A,∃ z,z^(p^top)=x)
    (integral : v.norm (emb.toFun θ)≤1)
    (exempted : ∀ e∈powers, ∀ s h b, ex s=true ∨ h=1 ∧ ex (pr e.val s)=true →
      charge s 1 b≠0 ∨ charge (pr e.val s) h b≠0) :
    let q := fun s h j => canonicalBlock m N s h (tableau s h j)
    let ms := indexedMinors N κ q
    let B := boxCount ms
    let cols := MixedCost.cols N κ ex
    let coupling := listSum (fun e => listSum (fun s => couplingCount p e.val (cols s) (cols (pr e.val s))) (List.finRange m)) powers
    IntegralOnLinearNullCone v emb u p θ B pr powers (List.finRange N) xs name series →
    v.norm (valuedJet (schurOperator (canonicalEntry m N) ms)
      (pullback (baseDirections emb (List.finRange N) xs name (canonicalRows N) (rankCode m N) Y) series)) ≤
      (p:Real)^((totalBoxCharge N κ q charge:Real)-((1/((p:Real)-1)-ρ)*(B:Real)+ω*Real.ofRat coupling-
        (m*N^3:Nat)*((floorLogPrime p hp.1 B+1:Nat):Real))) := by
  intro q ms B cols coupling cone
  exact norm_schurJet_le v emb p N (m*N^3) hp normP u θ ρ ω uniformizer theta κ ex pr powers Y (List.finRange N) xs name
    (canonicalRows N) (List.nodup_finRange N) (canonicalRows_nodup N) (rankCode m N)
    (fun _ _ _ _ _ _ eq => rankCode_injective eq) (fun s b h hh i => rankCode_lt s b ⟨h,i⟩ hh)
    (canonicalEntry m N) q (fun s h _ o i j => canonicalEntry_block m N s h (tableau s h o) i j)
    (fun _ _ _ _ _ => List.mem_finRange _) (fun h hh i => (mem_canonicalRows ⟨h,i⟩).mpr hh)
    charge series total closed integral exempted cone

#print axioms norm_schurJet_le
#print axioms norm_schurJet_rank
end RH.GRH.NullConeJets
