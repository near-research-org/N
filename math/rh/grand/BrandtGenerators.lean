import grand.SplitBrandt

/-! Norm-p generators of the integral Hurwitz left ideals above the split residue lines. -/
set_option autoImplicit false
namespace RH.Grand.Brandt

open Lean.Grind Kernel.Ledger
attribute [local instance] Semiring.natCast Ring.intCast

/-- Coordinates on the basis 1,i,j,(1+i+j+k)/2 of the Hurwitz order. -/
@[ext] structure HurwitzCoordinates where
  a : Int
  b : Int
  c : Int
  d : Int

namespace HurwitzCoordinates
open Kernel.Algebra

def scalar (n : Int) : HurwitzCoordinates := ⟨n,0,0,0⟩

def sub (x y : HurwitzCoordinates) : HurwitzCoordinates := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩

/-- The Hamilton product written in the integral lattice basis. -/
def mul (x y : HurwitzCoordinates) : HurwitzCoordinates :=
  ⟨x.a*y.a - x.b*(y.b+y.c+y.d) + x.c*(y.b-y.c) - x.d*(y.c+y.d),
   x.a*y.b + x.b*(y.a-y.c) + x.c*(y.b+y.d) + x.d*(y.b-y.c),
   x.a*y.c - x.b*(y.c+y.d) + x.c*(y.a+y.b+y.d) + x.d*y.b,
   x.a*y.d + x.b*(2*y.c+y.d) - x.c*(2*y.b+y.d) + x.d*(y.a-y.b+y.c+y.d)⟩

def norm (x : HurwitzCoordinates) : Int :=
  x.a*x.a+x.b*x.b+x.c*x.c+x.d*(x.d+x.a+x.b+x.c)

def doubled (x : HurwitzCoordinates) : QuatZ := ⟨2*x.a+x.d,2*x.b+x.d,2*x.c+x.d,x.d⟩

def spin (x : HurwitzCoordinates) : QuatQ :=
  ⟨(x.a:Rat)+x.d/2,(x.b:Rat)+x.d/2,(x.c:Rat)+x.d/2,x.d/2⟩

theorem doubled_hurwitz (x : HurwitzCoordinates) : IsHurwitz x.doubled := by
  simp only [IsHurwitz,doubled]; omega

theorem doubled_norm (x : HurwitzCoordinates) : Near.qNorm2 x.doubled=4*x.norm := by
  dsimp [Near.qNorm2,Near.qDot,doubled,norm]; grind only

theorem spin_mul (x y : HurwitzCoordinates) : (x.mul y).spin=qMul x.spin y.spin := by
  ext <;> simp only [spin,mul,qMul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat] <;> grind only

theorem spin_sub (x y : HurwitzCoordinates) : (x.sub y).spin=qSub x.spin y.spin := by
  ext <;> dsimp [spin,sub,qSub] <;> push_cast <;> grind only

theorem spin_norm (x : HurwitzCoordinates) : qNorm2 x.spin=(x.norm:Rat) := by
  simp only [spin,norm,qNorm2,qDot,Rat.intCast_add,Rat.intCast_mul]; grind only

theorem norm_mul (x y : HurwitzCoordinates) : (x.mul y).norm=x.norm*y.norm := by
  apply Rat.intCast_inj.mp
  rw [←spin_norm,spin_mul,qNorm2_mul,spin_norm,spin_norm,Rat.intCast_mul]

theorem norm_nonneg (x : HurwitzCoordinates) : 0≤x.norm :=
  Rat.intCast_nonneg.mp (spin_norm x ▸ qNorm2_nonneg x.spin)

theorem spin_inj {x y : HurwitzCoordinates} (same : x.spin=y.spin) : x=y := by
  have w := congrArg QuatQ.w same
  have i := congrArg QuatQ.x same
  have j := congrArg QuatQ.y same
  have k := congrArg QuatQ.z same
  dsimp [spin] at w i j k
  ext <;> apply Rat.intCast_inj.mp <;> grind only

theorem from_doubled (h : QuatZ) (hh : IsHurwitz h) : ∃ q : HurwitzCoordinates, q.spin=hurwitzSpin h := by
  let q : HurwitzCoordinates := ⟨(h.w-h.z)/2,(h.x-h.z)/2,(h.y-h.z)/2,h.z⟩
  have discr (a b : Int) (eq : a%2=b%2) : (((a-b)/2:Int):Rat)*2=(a:Rat)-b := by
    have even : ((a-b)/2)*2=a-b := by omega
    exact_mod_cast even
  obtain ⟨w,i,j⟩ := hh
  have wa := discr _ _ (w.trans (i.trans j))
  have ia := discr _ _ (i.trans j)
  have ja := discr _ _ j
  refine ⟨q,?_⟩
  ext <;> dsimp [q,spin,hurwitzSpin,integralSpin,qScale] <;> grind only

/-- Division with a strictly smaller integral norm for a positive-norm divisor. -/
theorem division (a b : HurwitzCoordinates) (pos : 0<b.norm) :
    ∃ q : HurwitzCoordinates, (a.sub (q.mul b)).norm<b.norm := by
  have bz : b.spin≠qZero := by
    intro e
    have n := spin_norm b
    rw [e] at n
    have : (b.norm:Rat)=0 := n.symm.trans (by dsimp [qNorm2,qDot,qZero]; grind only)
    exact (by omega : b.norm≠0) (Rat.intCast_inj.mp this)
  obtain ⟨h,hh,sm⟩ := hurwitz_euclidean_step_rat a.spin b.spin bz
  obtain ⟨q,eq⟩ := from_doubled h hh
  refine ⟨q,Rat.intCast_lt_intCast.mp ?_⟩
  rw [←eq,←spin_mul,←spin_sub,spin_norm,spin_norm] at sm
  have p := Rat.intCast_pos.mpr pos
  grind only

variable {p : Nat} [NeZero p]

def reduction (S : SplitData (Fin p)) (x : HurwitzCoordinates) : Near.Quat (Fin p) :=
  ⟨x.a+S.half*x.d,x.b+S.half*x.d,x.c+S.half*x.d,S.half*x.d⟩

theorem reduction_mul (S : SplitData (Fin p)) (x y : HurwitzCoordinates) :
    reduction S (x.mul y)=Near.qMul (reduction S x) (reduction S y) := by
  have hh := S.twice
  simp only [Near.Quat.mk.injEq,reduction,mul,Near.qMul,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul ]
  exact ⟨by grind only,by grind only,by grind only,by grind only⟩

theorem reduction_sub (S : SplitData (Fin p)) (x y : HurwitzCoordinates) :
    reduction S (x.sub y)=Near.qSub (reduction S x) (reduction S y) := by
  simp only [Near.Quat.mk.injEq,reduction,sub,Near.qSub,Ring.intCast_sub]
  exact ⟨by grind only,by grind only,by grind only,by grind only⟩

theorem reduction_norm (S : SplitData (Fin p)) (x : HurwitzCoordinates) :
    Near.qNorm2 (reduction S x)=(x.norm:Fin p) := by
  have hh := S.twice
  simp only [reduction,norm,Near.qNorm2,Near.qDot,Ring.intCast_add,Ring.intCast_mul]
  grind only

theorem reduction_doubled (S : SplitData (Fin p)) (x : HurwitzCoordinates) :
    residueSpin x.doubled=Near.qScale 2 (reduction S x) := by
  have hh := S.twice
  simp only [Near.Quat.mk.injEq,residueSpin,doubled,Near.qScale,reduction,Ring.intCast_add,Ring.intCast_mul ]
  exact ⟨by grind only,by grind only,by grind only,by grind only⟩


theorem norm_zero {x : HurwitzCoordinates} (h : x.norm=0) : x=scalar 0 := by
  apply spin_inj
  have rel := spin_norm x
  rw [h,Rat.intCast_zero] at rel
  rw [(qNorm2_eq_zero_iff _).mp rel]
  ext <;> dsimp [qZero,spin,scalar] <;> grind only

theorem reduction_onto (S : SplitData (Fin p)) (v : Near.Quat (Fin p)) :
    ∃ x : HurwitzCoordinates, reduction S x=v := by
  let x : HurwitzCoordinates := ⟨(v.w.val:Int)-v.z.val,(v.x.val:Int)-v.z.val,
    (v.y.val:Int)-v.z.val,2*(v.z.val:Int)⟩
  refine ⟨x,?_⟩
  cases v with
  | mk w i j k =>
    have h := S.twice
    have cast (t : Fin p) : ((t.val : Nat) : Fin p)=t := Fin.ofNat_val_eq_self _
    simp only [reduction,x,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_natCast,cast,Near.Quat.mk.injEq]
    exact ⟨by grind only,by grind only,by grind only,by grind only⟩

private theorem scalar_p_reduction (S : SplitData (Fin p)) :
    reduction S (scalar p)=Near.qZero := by
  have z : (p:Fin p)=0 := Fin.ext (Nat.mod_self p)
  simp only [reduction,scalar,Near.qZero,Ring.intCast_natCast,z,Ring.intCast_zero,Semiring.mul_zero,
    Semiring.add_zero]

private theorem in_zero (S : SplitData (Fin p)) (l : SplitLine p) : lineIdeal S l Near.qZero := by
  cases l <;> simp [lineIdeal,Near.qZero,Mat2.onGenerator,SplitData.matrix] <;> grind only

/-- The full inverse image of each residue line is principal as a left
ideal. Its generator has smallest positive norm among all lifts. -/
theorem principal_line (hp : Near.IsPrime p) (S : SplitData (Fin p)) (l : SplitLine p) :
    ∃ g : HurwitzCoordinates, 0<g.norm ∧ lineIdeal S l (reduction S g) ∧
      ∀ x : HurwitzCoordinates, lineIdeal S l (reduction S x) ↔ ∃ q : HurwitzCoordinates, x=q.mul g := by
  have line_sub (S : SplitData (Fin p)) (l : SplitLine p) (q r : Near.Quat (Fin p))
      (hq : lineIdeal S l q) (hr : lineIdeal S l r) : lineIdeal S l (Near.qSub q r) := by
    cases l <;> simp only [lineIdeal,Mat2.onGenerator,SplitData.matrix,Near.qSub,Prod.mk.injEq] at * <;>
      constructor <;> grind only
  let I := fun x => lineIdeal S l (reduction S x)
  let P := fun n : Nat => ∃ x : HurwitzCoordinates, I x ∧ 0<x.norm ∧ x.norm.toNat=n
  have member : I (scalar p) := by dsimp [I]; rw [scalar_p_reduction]; exact in_zero ..
  have nScalar : (scalar (p:Int)).norm=(p:Int)*p := by dsimp [scalar,norm]; grind only
  have pos : 0<(p:Int) := by have := hp.1; omega
  have start : ∃ n : Nat, P n := ⟨_,scalar p,member,nScalar ▸ Int.mul_pos pos pos,rfl⟩
  obtain ⟨n,⟨g,inside,gp,size⟩,minimal⟩ := RH.GRH.Real.least_nat start
  refine ⟨g,gp,inside,fun x => ⟨fun hx => ?_,?_⟩⟩
  · obtain ⟨q,small⟩ := division x g gp
    let r := x.sub (q.mul g)
    have mem : I r := by
      unfold I
      rw [show r=x.sub (q.mul g) from rfl,reduction_sub,reduction_mul]
      exact line_sub _ _ _ _ hx (lineIdeal_left _ _ _ _ inside)
    have rz : r.norm=0 := by
      have nn := norm_nonneg r
      by_cases rp : 0<r.norm
      · have lb := minimal r.norm.toNat ⟨r,mem,rp,rfl⟩
        change r.norm<g.norm at small
        omega
      · omega
    have z := norm_zero rz
    have a := congrArg HurwitzCoordinates.a z
    have b := congrArg HurwitzCoordinates.b z
    have c := congrArg HurwitzCoordinates.c z
    have d := congrArg HurwitzCoordinates.d z
    refine ⟨q,?_⟩
    ext <;> dsimp [r,sub,scalar] at a b c d <;> omega
  · rintro ⟨q,rfl⟩
    rw [reduction_mul]
    exact lineIdeal_left _ _ _ _ inside

private theorem lifted_nonzero (hp : Near.IsPrime p) (S : SplitData (Fin p)) (l : SplitLine p) :
    ∃ x : HurwitzCoordinates, lineIdeal S l (reduction S x) ∧ reduction S x≠Near.qZero := by
  let v := S.spin (Mat2.fromColumns l (0,0) (1,0))
  obtain ⟨x,h⟩ := reduction_onto S v
  refine ⟨x,h ▸ ((line_fibre_coordinates S l).2 ((0,0),(1,0)) |> congrArg Prod.fst),?_⟩
  intro z
  have e := congrArg (fun r => (S.matrix r).freeColumn l) (h.symm.trans z)
  have coord := congrArg Prod.snd ((line_fibre_coordinates S l).2 ((0,0),(1,0)))
  change (S.matrix v).freeColumn l=(1,0) at coord
  rw [coord] at e
  have nz : (1:Fin p)≠0 := fun h => by
    have v := congrArg Fin.val h
    change 1%p=0 at v; rw [Nat.mod_eq_of_lt hp.1] at v; contradiction
  cases l <;> apply nz <;> have q := congrArg Prod.fst e <;>
    simpa [Mat2.freeColumn,SplitData.matrix,Near.qZero,Semiring.mul_zero,Semiring.add_zero,
      AddCommGroup.sub_self] using q

private theorem unit_cancel {a b : Near.Quat (Fin p)} (h : Near.qNorm2 a=1)
    (z : Near.qMul a b=Near.qZero) : b=Near.qZero := by
  have e : Near.qMul (Near.qConj a) a = Near.qOne := by
    simp only [Near.qMul,Near.qConj,Near.qOne,Near.Quat.mk.injEq]
    dsimp [Near.qNorm2,Near.qDot] at h
    exact ⟨by grind only,by grind only,by grind only,by grind only⟩
  have q := congrArg (Near.qMul (Near.qConj a)) z
  change Near.qMul (Near.qConj a) (Near.qMul a b)=Near.qMul (Near.qConj a) Near.qZero at q
  rw [←Near.qMul_assoc,e] at q
  cases b with
  | mk w i j k =>
    simp only [Near.qMul,Near.qOne,Near.qZero,Near.Quat.mk.injEq] at q ⊢
    exact ⟨by grind only,by grind only,by grind only,by grind only⟩


/-- Every split residue line has a norm-p generator in the global Hurwitz
order. All elements in its preimage are exactly the left multiples of this generator. -/
theorem prime_norm_generator (hp : Near.IsPrime p) (S : SplitData (Fin p)) (l : SplitLine p) :
    ∃ g : HurwitzCoordinates, g.norm=(p:Int) ∧ lineIdeal S l (reduction S g) ∧
      ∀ x : HurwitzCoordinates, lineIdeal S l (reduction S x) ↔ ∃ q : HurwitzCoordinates, x=q.mul g := by
  have multiply_zero (a : Near.Quat (Fin p)) : Near.qMul a Near.qZero=Near.qZero := by
    simp only [Near.qMul,Near.qZero,Near.Quat.mk.injEq,Semiring.mul_zero]
    exact ⟨by grind only,by grind only,by grind only,by grind only⟩
  obtain ⟨g,gp,inside,gen⟩ := principal_line hp S l
  have pp : 0<(p:Int) := by have := hp.1; omega
  have rc := lineIdeal_norm_zero _ _ _ inside
  rw [reduction_norm] at rc
  obtain ⟨m,normG⟩ := Int.dvd_of_emod_eq_zero ((IsCharP.intCast_eq_zero_iff (α:=Fin p) p g.norm).mp rc)
  have member : lineIdeal S l (reduction S (scalar p)) := by rw [scalar_p_reduction]; exact in_zero ..
  obtain ⟨q,divides⟩ := (gen (scalar p)).mp member
  have eq := congrArg norm divides
  rw [norm_mul,normG,show (scalar (p:Int)).norm=(p:Int)*p by dsimp [scalar,norm]; grind only] at eq
  have product : (p:Int)=q.norm*m := Int.eq_of_mul_eq_mul_left (by omega : (p:Int)≠0) (by grind only)
  have qdiv : q.norm.natAbs ∣ p := ⟨m.natAbs,by
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using congrArg Int.natAbs product⟩
  have nonneg := norm_nonneg q
  rcases hp.2 _ qdiv with one | full
  · have unit : q.norm=1 := by omega
    have residueUnit := reduction_norm S q
    rw [unit,Ring.intCast_one] at residueUnit
    have van := congrArg (reduction S) divides
    rw [scalar_p_reduction,reduction_mul] at van
    have gzero := unit_cancel residueUnit van.symm
    obtain ⟨b,hb,bnon⟩ := lifted_nonzero hp S l
    obtain ⟨a,ba⟩ := (gen b).mp hb
    exact False.elim (bnon (by rw [ba,reduction_mul,gzero,multiply_zero]))
  · have qnorm : q.norm=(p:Int) := by omega
    rw [qnorm] at product
    have one : m=1 := Int.eq_of_mul_eq_mul_left (by omega : (p:Int)≠0) (by grind only)
    exact ⟨g,by rw [normG,one,Int.mul_one],inside,gen⟩

/-- The norm-p multipliers over each line form one orbit under left
multiplication by units of norm one. -/
theorem prime_line_unit_orbit (hp : Near.IsPrime p) (S : SplitData (Fin p)) (l : SplitLine p) :
    ∃ g : HurwitzCoordinates, g.norm=(p:Int) ∧ lineIdeal S l (reduction S g) ∧
      ∀ x : HurwitzCoordinates, x.norm=(p:Int) ∧ lineIdeal S l (reduction S x) ↔
        ∃ u : HurwitzCoordinates, u.norm=1 ∧ x=u.mul g := by
  obtain ⟨g,normG,inside,gen⟩ := prime_norm_generator hp S l
  refine ⟨g,normG,inside,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨nx,hx⟩
    obtain ⟨q,rfl⟩ := (gen x).mp hx
    rw [norm_mul,normG] at nx
    refine ⟨q,Int.eq_of_mul_eq_mul_left (by have := hp.1; omega : (p:Int)≠0) (by grind only),rfl⟩
  · rintro ⟨u,n,rfl⟩
    exact ⟨by rw [norm_mul,n,normG,Int.one_mul],(gen _).mpr ⟨u,rfl⟩⟩

/-- Each projective line has a multiplier in the kernel's doubled Hurwitz
coordinates, with squared doubled norm 4p and that line as its unique kernel. -/
theorem multiplier_for_every_line (hp : Near.IsPrime p) (odd : p%2=1)
    (S : SplitData (Fin p)) (l : SplitLine p) :
    ∃ q : QuatZ, IsHurwitz q ∧ Near.qNorm2 q=4*(p:Int) ∧ lineIdeal S l (residueSpin q) ∧
      ∀ k, lineIdeal S k (residueSpin q) → k=l := by
  obtain ⟨g,normG,inside,_⟩ := prime_norm_generator hp S l
  have normD := (doubled_norm g).trans (congrArg (4*·) normG)
  have lin : lineIdeal S l (residueSpin g.doubled) := by
    rw [reduction_doubled]
    have eq : Near.qScale 2 (reduction S g)=Near.qAdd (reduction S g) (reduction S g) := by
      simp only [Near.qScale,Near.qAdd,Near.Quat.mk.injEq]
      exact ⟨by grind only,by grind only,by grind only,by grind only⟩
    rw [eq]
    exact lineIdeal_add _ _ _ _ inside inside
  obtain ⟨k,_,only⟩ := prime_multiplier_line hp odd S g.doubled (.inr normD)
  exact ⟨g.doubled,doubled_hurwitz g,normD,lin,fun j hj => (only j hj).trans (only l lin).symm⟩

end HurwitzCoordinates

/-- The p+1 lines have pairwise distinct representatives in the finite
norm-p Hurwitz shell. Each representative kills exactly its indexing line. -/
theorem shell_neighbor_representatives {p : Nat} [NeZero p] (hp : Near.IsPrime p) (odd : p%2=1)
    (S : SplitData (Fin p)) :
    ∃ select : SplitLine p → ShellPoint (2*p) p,
      (∀ l k, let q := select l
        lineIdeal S k (residueSpin (boxPoint q.w q.x q.y q.z)) ↔ k=l) ∧
      ((lines p).map select).Nodup ∧ ((lines p).map select).length=p+1 := by
  classical
  have choose (l : SplitLine p) : ∃ q : ShellPoint (2*p) p,
      ∀ k, lineIdeal S k (residueSpin (boxPoint q.w q.x q.y q.z)) ↔ k=l := by
    obtain ⟨q,parity,size,hit,only⟩ := HurwitzCoordinates.multiplier_for_every_line hp odd S l
    change q.w*q.w+q.x*q.x+q.y*q.y+q.z*q.z=4*(p:Int) at size
    have nn (t : Int) : 0≤t*t := by have := OrderedRing.sq_nonneg (a:=t); grind only
    have pp := hp.1
    have lim (t : Int) (h : t*t≤4*(p:Int)) : -(2*(p:Int))≤t ∧ t≤2*(p:Int) := by
      constructor
      · apply Classical.byContradiction; intro bad
        have m := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : t≤0) (by omega : t+2≤0)
        grind only
      · apply Classical.byContradiction; intro bad
        have m := Int.mul_nonneg (by omega : 0≤t) (by omega : 0≤t-2)
        grind only
    let index (t : Int) (h : t*t≤4*(p:Int)) : Fin (2*(2*p)+1) := ⟨(t+2*p).toNat,by have := lim t h; omega⟩
    have restore (t : Int) (h : t*t≤4*(p:Int)) : (((index t h).val:Nat):Int)-(2*p:Nat)=t := by
      dsimp [index]; have := lim t h; omega
    have hw := nn q.w
    have hi := nn q.x
    have hj := nn q.y
    have hk := nn q.z
    let w := index q.w (by omega)
    let i := index q.x (by omega)
    let j := index q.y (by omega)
    let k := index q.z (by omega)
    have same : boxPoint w i j k=q := by
      cases q; simp only [boxPoint,w,i,j,k,restore]
    let sh : ShellPoint (2*p) p := ⟨w,i,j,k,same ▸ parity,same ▸ size⟩
    refine ⟨sh,fun m => ?_⟩
    change lineIdeal S m (residueSpin (boxPoint w i j k)) ↔ _
    rw [same]
    exact ⟨only m,fun eq => eq ▸ hit⟩
  let select := fun l => (choose l).choose
  have kernel (l k : SplitLine p) := (choose l).choose_spec k
  have inj {l k : SplitLine p} (eq : select l=select k) : l=k := by
    apply (kernel k l).1
    change lineIdeal S l (residueSpin (boxPoint (select k).w (select k).x (select k).y (select k).z))
    rw [←eq]
    exact (kernel l l).2 rfl
  exact ⟨select,kernel,List.pairwise_map.mpr ((distinct_lines p).imp (fun ne eq => ne (inj eq))),
    (List.length_map ..).trans (lines_degree p)⟩

end RH.Grand.Brandt
