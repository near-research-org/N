import grand.BrandtLedger

/-! Odd-prime local neighbors of the Hamilton order. A splitting matrix
identifies the reduction with the full two-by-two matrix algebra. Killing a
residue line defines a left ideal whose quotient has p² elements. -/
set_option autoImplicit false
namespace RH.Grand.Brandt
open Lean.Grind Kernel.Ledger
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

@[ext] structure Mat2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

def Mat2.mul (A B : Mat2 R) : Mat2 R :=
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d,
   A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d⟩

def Mat2.det (A : Mat2 R) := A.a*A.d-A.b*A.c

/-- A solution u²+v²=−1 and a half suffice to split Hamilton quaternions. -/
structure SplitData (R : Type) [CommRing R] where
  u : R
  v : R
  half : R
  isotropic : u*u+v*v = -1
  twice : 2*half = 1

namespace SplitData
variable (S : SplitData R)

def matrix (q : Near.Quat R) : Mat2 R :=
  ⟨q.w+S.u*q.y+S.v*q.z, q.x+S.v*q.y-S.u*q.z,
   -q.x+S.v*q.y-S.u*q.z, q.w-S.u*q.y-S.v*q.z⟩

def spin (A : Mat2 R) : Near.Quat R :=
  ⟨S.half*(A.a+A.d), S.half*(A.b-A.c),
   -S.half*(S.u*(A.a-A.d)+S.v*(A.b+A.c)),
   -S.half*(S.v*(A.a-A.d)-S.u*(A.b+A.c))⟩

@[ton_fold] theorem matrix_mul (q r : Near.Quat R) :
    S.matrix (Near.qMul q r) = (S.matrix q).mul (S.matrix r) := by
  have h := S.isotropic
  ext <;> simp only [matrix, Mat2.mul, Near.qMul] <;> grind only

@[ton_fold] theorem matrix_det (q : Near.Quat R) :
    (S.matrix q).det = Near.qNorm2 q := by
  have h := S.isotropic
  simp only [matrix, Mat2.det, Near.qNorm2, Near.qDot]
  grind only

@[ton_fold] theorem matrix_spin (A : Mat2 R) : S.matrix (S.spin A) = A := by
  have h := S.isotropic
  have two := S.twice
  ext <;> simp only [matrix,spin] <;> grind only

@[ton_fold] theorem spin_matrix (q : Near.Quat R) : S.spin (S.matrix q) = q := by
  have h := S.isotropic
  have two := S.twice
  ext <;> simp only [matrix,spin] <;> grind only

end SplitData

/-- The isotropic vector from Hurwitz descent supplies the split algebra at
every odd prime. The half has residue (p+1)/2. -/
theorem split_at_odd_prime (p : Nat) [NeZero p] (hp : Near.IsPrime p) (odd : p%2=1) :
    Nonempty (SplitData (Fin p)) := by
  obtain ⟨x,y,_,_,h⟩ := quat_collapse_every_odd_prime p hp odd
  refine ⟨⟨x,y,((p+1)/2 : Nat),?_,?_⟩⟩
  · have zero : ((1+x*x+y*y : Nat) : Fin p)=0 := Fin.ext h
    rw [Semiring.natCast_add,Semiring.natCast_add,Semiring.natCast_one,
      Semiring.natCast_mul,Semiring.natCast_mul] at zero
    grind only
  · have half : 2*((p+1)/2) = p+1 := by omega
    have e := congrArg (fun n : Nat => (n : Fin p)) half
    have pp : (p : Fin p) = 0 := Fin.ext (Nat.mod_self _)
    simpa only [Semiring.natCast_mul, Semiring.natCast_add, Semiring.natCast_one,
      show ((2:Nat):Fin p) = 2 from rfl, pp, AddCommMonoid.zero_add] using e

variable {p : Nat} [NeZero p]

/-- Evaluation on the fixed generator (1,t) or (0,1) of a split residue line. -/
def Mat2.onGenerator (A : Mat2 (Fin p)) : SplitLine p → Fin p × Fin p
  | none => (A.b,A.d)
  | some t => (A.a+A.b*t, A.c+A.d*t)

/-- The complementary column freely parametrizes each fibre of evaluation. -/
def Mat2.freeColumn (A : Mat2 (Fin p)) : SplitLine p → Fin p × Fin p
  | none => (A.a,A.c)
  | some _ => (A.b,A.d)

def Mat2.fromColumns (l : SplitLine p) (value free : Fin p × Fin p) : Mat2 (Fin p) :=
  match l with
  | none => ⟨free.1,value.1,free.2,value.2⟩
  | some t => ⟨value.1-free.1*t,free.1,value.2-free.2*t,free.2⟩

/-- Every one of the p² quotient values has exactly one preimage for each
of the p² free columns; the zero fibre is the corresponding quaternion ideal. -/
theorem line_fibre_coordinates (S : SplitData (Fin p)) (l : SplitLine p) :
    let pack := fun q => ((S.matrix q).onGenerator l,(S.matrix q).freeColumn l)
    let unpack := fun v : (Fin p × Fin p) × (Fin p × Fin p) => S.spin (Mat2.fromColumns l v.1 v.2)
    (∀ q, unpack (pack q) = q) ∧ ∀ v, pack (unpack v) = v := by
  constructor
  · intro q
    apply Eq.trans _ (S.spin_matrix q)
    apply congrArg S.spin
    cases l <;> apply Mat2.ext <;> simp only [Mat2.fromColumns,Mat2.freeColumn,Mat2.onGenerator] <;> grind only
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    dsimp only
    rw [S.matrix_spin]
    cases l <;> simp only [Mat2.fromColumns,Mat2.freeColumn,Mat2.onGenerator,Prod.mk.injEq] <;> grind only

def lineIdeal (S : SplitData (Fin p)) (l : SplitLine p) (q : Near.Quat (Fin p)) : Prop :=
  (S.matrix q).onGenerator l = (0,0)

theorem lineIdeal_left (S : SplitData (Fin p)) (l : SplitLine p) (q r : Near.Quat (Fin p))
    (hr : lineIdeal S l r) : lineIdeal S l (Near.qMul q r) := by
  unfold lineIdeal at *
  rw [S.matrix_mul]
  cases l <;> simp only [Mat2.onGenerator,Mat2.mul,Prod.mk.injEq] at * <;> constructor <;> grind only

theorem lineIdeal_add (S : SplitData (Fin p)) (l : SplitLine p) (q r : Near.Quat (Fin p))
    (hq : lineIdeal S l q) (hr : lineIdeal S l r) : lineIdeal S l (Near.qAdd q r) := by
  cases l <;> simp only [lineIdeal,Mat2.onGenerator,SplitData.matrix,Near.qAdd,Prod.mk.injEq] at * <;>
    constructor <;> grind only

theorem lineIdeal_norm_zero (S : SplitData (Fin p)) (l : SplitLine p) (q : Near.Quat (Fin p))
    (hq : lineIdeal S l q) : Near.qNorm2 q = 0 := by
  rw [← S.matrix_det]
  cases l <;> simp only [lineIdeal,Mat2.onGenerator,Prod.mk.injEq,Mat2.det] at * <;> grind only

/-- Each slope has its own annihilator, witnessed by one rank-one matrix. -/
theorem lineIdeal_distinct (S : SplitData (Fin p)) (hp : Near.IsPrime p) {l k : SplitLine p}
    (e : ∀ q, lineIdeal S l q ↔ lineIdeal S k q) : l = k := by
  have nz : (1 : Fin p) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    change 1 % p = 0 at v
    rw [Nat.mod_eq_of_lt hp.1] at v
    contradiction
  let witness (line : SplitLine p) : Mat2 (Fin p) :=
    match line with
    | none => ⟨1,0,0,0⟩
    | some t => ⟨-t,1,0,0⟩
  have hl : lineIdeal S l (S.spin (witness l)) := by
    unfold lineIdeal
    rw [S.matrix_spin]
    cases l <;> simp only [witness,Mat2.onGenerator,Prod.mk.injEq] <;> grind only
  have hk := (e _).mp hl
  unfold lineIdeal at hk
  rw [S.matrix_spin] at hk
  cases l <;> cases k <;> simp only [witness,Mat2.onGenerator,Prod.mk.injEq,
    Semiring.zero_mul, Semiring.one_mul, Semiring.add_zero] at hk <;> first | rfl | exact (nz hk.1).elim | congr 1; grind only

private theorem inverse_residue (hp : Near.IsPrime p) {x : Fin p} (xn : x≠0) :
    ∃ s : Fin p, x*s=1 := by
  have nz : x.val ≠ 0 := fun h => xn (Fin.ext h)
  have cop : x.val.Coprime p := by
    rcases hp.2 (x.val.gcd p) (Nat.gcd_dvd_right ..) with one | g
    · exact one
    · have d := Nat.gcd_dvd_left x.val p
      rw [g] at d
      have := Nat.le_of_dvd (by omega) d
      have := x.isLt
      omega
  obtain ⟨s,inv⟩ := RH.GRH.exists_modular_inverse cop
  refine ⟨(s:Fin p), Fin.ext ?_⟩
  change (x.val*(s%p))%p=1%p
  rw [Nat.mul_mod_mod,inv]

def Mat2.zero : Mat2 R := ⟨0,0,0,0⟩

/-- A rank-one residue matrix kills exactly one split line. -/
theorem singular_unique_line (hp : Near.IsPrime p) (A : Mat2 (Fin p))
    (nz : A≠Mat2.zero) (sing : A.det=0) :
    ∃ l : SplitLine p, A.onGenerator l=(0,0) ∧
      ∀ k, A.onGenerator k=(0,0) → k=l := by
  change A.a*A.d-A.b*A.c=0 at sing
  by_cases b : A.b=0
  · by_cases d : A.d=0
    · refine ⟨none,by simp [Mat2.onGenerator,b,d],?_⟩
      intro k hk
      cases k with
      | none => rfl
      | some t =>
        simp only [Mat2.onGenerator,b,d,Semiring.zero_mul,Semiring.add_zero,Prod.mk.injEq] at hk
        exact False.elim (nz (Mat2.ext hk.1 b hk.2 d))
    · obtain ⟨u,inv⟩ := inverse_residue hp d
      let t := -A.c*u
      refine ⟨some t,?_,?_⟩
      · simp only [Mat2.onGenerator,Prod.mk.injEq,t]; constructor <;> grind only
      · intro k hk
        cases k with
        | none => exact False.elim (d (congrArg Prod.snd hk))
        | some v =>
          have h := congrArg Prod.snd hk
          change A.c+A.d*v=0 at h
          apply congrArg some
          dsimp [t]
          grind only
  · obtain ⟨u,inv⟩ := inverse_residue hp b
    let t := -A.a*u
    refine ⟨some t,?_,?_⟩
    · simp only [Mat2.onGenerator,Prod.mk.injEq,t]; constructor <;> grind only
    · intro k hk
      cases k with
      | none => exact False.elim (b (congrArg Prod.fst hk))
      | some v =>
        have h := congrArg Prod.fst hk
        change A.a+A.b*v=0 at h
        apply congrArg some
        dsimp [t]
        grind only

theorem unique_line_of_nonzero_norm_zero (hp : Near.IsPrime p) (S : SplitData (Fin p))
    (q : Near.Quat (Fin p)) (nz : q≠⟨0,0,0,0⟩) (sing : Near.qNorm2 q=0) :
    ∃ l : SplitLine p, lineIdeal S l q ∧ ∀ k, lineIdeal S k q → k=l := by
  apply singular_unique_line hp (S.matrix q) _ ((S.matrix_det q).trans sing)
  intro e
  have h := S.spin_matrix q
  rw [e] at h
  apply nz
  rw [← h]
  simp only [SplitData.spin,Mat2.zero,Near.Quat.mk.injEq]; grind only

def Mat2.add (A B : Mat2 R) : Mat2 R := ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d⟩

/-- The entire annihilator of the line killed by a nonzero matrix consists
of left multiples of that single matrix. -/
theorem generate_kernel_ideal (hp : Near.IsPrime p) (l : SplitLine p) (A B : Mat2 (Fin p))
    (nz : A ≠ Mat2.zero) (ha : A.onGenerator l=(0,0)) (hb : B.onGenerator l=(0,0)) :
    ∃ C : Mat2 (Fin p), C.mul A=B := by
  have free : (A.freeColumn l).1 ≠ 0 ∨ (A.freeColumn l).2 ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have z1 : (A.freeColumn l).1=0 := Classical.byContradiction fun ne => hn (.inl ne)
    have z2 : (A.freeColumn l).2=0 := Classical.byContradiction fun ne => hn (.inr ne)
    apply nz
    cases l <;> simp only [Mat2.onGenerator,Mat2.freeColumn,Prod.mk.injEq] at * <;>
      ext <;> simp only [Mat2.zero] <;> grind only
  let v := A.freeColumn l
  let w := B.freeColumn l
  obtain ⟨C,first,second⟩ : ∃ C : Mat2 (Fin p), C.a*v.1+C.b*v.2=w.1 ∧ C.c*v.1+C.d*v.2=w.2 := by
    rcases free with h | h
    · obtain ⟨inv,u⟩ := inverse_residue hp h
      change v.1*inv=1 at u
      exact ⟨⟨w.1*inv,0,w.2*inv,0⟩,by grind only,by grind only⟩
    · obtain ⟨inv,u⟩ := inverse_residue hp h
      change v.2*inv=1 at u
      exact ⟨⟨0,w.1*inv,0,w.2*inv⟩,by grind only,by grind only⟩
  refine ⟨C,?_⟩
  cases l <;> simp only [v,w,Mat2.freeColumn,Mat2.onGenerator,Prod.mk.injEq] at * <;>
    apply Mat2.ext <;> dsimp only [Mat2.mul] <;> grind only

/-- Every nonzero proper left ideal of M₂(F_p) is precisely one of the p+1
line annihilators. Closure is stated on predicates to avoid a global ideal library. -/
theorem classify_matrix_left_ideal (hp : Near.IsPrime p) (I : Mat2 (Fin p) → Prop)
    (left : ∀ C A : Mat2 (Fin p), I A → I (C.mul A))
    (add : ∀ A B : Mat2 (Fin p), I A → I B → I (A.add B))
    (nonzero : ∃ A, I A ∧ A≠Mat2.zero) (proper : ¬ ∀ A, I A) :
    ∃ l : SplitLine p, ∀ A, I A ↔ A.onGenerator l=(0,0) := by
  have singular (A : Mat2 (Fin p)) (mem : I A) : A.det=0 := by
    apply Classical.byContradiction
    intro nz
    obtain ⟨u,inv⟩ := inverse_residue hp nz
    change (A.a*A.d-A.b*A.c)*u=1 at inv
    let adj : Mat2 (Fin p) := ⟨u*A.d,-u*A.b,-u*A.c,u*A.a⟩
    have id := left adj A mem
    apply proper
    intro B
    have h := left B _ id
    have eq : B.mul (adj.mul A)=B := by
      apply Mat2.ext <;> dsimp only [adj,Mat2.mul] <;> grind only
    exact eq ▸ h
  obtain ⟨A,hA,nz⟩ := nonzero
  obtain ⟨l,hl,_⟩ := singular_unique_line hp A nz (singular A hA)
  have kernel_in (B : Mat2 (Fin p)) (hb : B.onGenerator l=(0,0)) : I B := by
    obtain ⟨C,eq⟩ := generate_kernel_ideal hp l A B nz hl hb
    exact eq ▸ left C A hA
  refine ⟨l, fun B => ⟨fun hB => ?_,kernel_in B⟩⟩
  have self := singular B hB
  let row : Fin p × Fin p := match l with
    | none => (1,0)
    | some t => (-t,1)
  let E : Mat2 (Fin p) := ⟨row.1,row.2,0,0⟩
  let F : Mat2 (Fin p) := ⟨0,0,row.1,row.2⟩
  have memE : I E := kernel_in E (by cases l <;> simp only [E,row,Mat2.onGenerator,Prod.mk.injEq] <;> grind only)
  have memF : I F := kernel_in F (by cases l <;> simp only [F,row,Mat2.onGenerator,Prod.mk.injEq] <;> grind only)
  have e := singular _ (add B E hB memE)
  have f := singular _ (add B F hB memF)
  cases l <;> simp only [E,F,row,Mat2.det,Mat2.add,Mat2.onGenerator,Prod.mk.injEq] at * <;>
    constructor <;> grind only

/-- Classification transported through the explicit split Hamilton algebra.
The resulting line is unique, including for arbitrary predicate presentations. -/
theorem classify_quaternion_left_ideal (hp : Near.IsPrime p) (S : SplitData (Fin p))
    (I : Near.Quat (Fin p) → Prop) (left : ∀ q r, I r → I (Near.qMul q r))
    (add : ∀ q r, I q → I r → I (Near.qAdd q r))
    (nonzero : ∃ q, I q ∧ q≠⟨0,0,0,0⟩) (proper : ¬ ∀ q, I q) :
    ∃ l : SplitLine p, (∀ q, I q ↔ lineIdeal S l q) ∧
      ∀ k, (∀ q, I q ↔ lineIdeal S k q) → k=l := by
  let J := fun A => I (S.spin A)
  have leftJ (C A : Mat2 (Fin p)) (a : J A) : J (C.mul A) := by
    have eq := S.matrix_mul (S.spin C) (S.spin A)
    rw [S.matrix_spin,S.matrix_spin] at eq
    change I (S.spin (C.mul A))
    rw [← eq,S.spin_matrix]
    exact left _ _ a
  have addJ (A B : Mat2 (Fin p)) (a : J A) (b : J B) : J (A.add B) := by
    have eq : S.spin (A.add B) = Near.qAdd (S.spin A) (S.spin B) := by
      simp only [SplitData.spin,Mat2.add,Near.qAdd,Near.Quat.mk.injEq]; grind only
    change I (S.spin (A.add B))
    rw [eq]
    exact add _ _ a b
  obtain ⟨q,hq,nz⟩ := nonzero
  have nmat : S.matrix q≠Mat2.zero := by
    intro eq
    apply nz
    rw [← S.spin_matrix q,eq]
    simp only [Mat2.zero,SplitData.spin,Near.Quat.mk.injEq]; grind only
  have e := classify_matrix_left_ideal hp J leftJ addJ
    ⟨S.matrix q,by simpa only [J,S.spin_matrix] using hq,nmat⟩
    (fun all => proper (fun r => by simpa only [J,S.spin_matrix] using all (S.matrix r)))
  obtain ⟨l,h⟩ := e
  have iff (r : Near.Quat (Fin p)) : I r ↔ lineIdeal S l r := by
    simpa only [J,S.spin_matrix,lineIdeal] using h (S.matrix r)
  exact ⟨l,iff,fun k ek => lineIdeal_distinct S hp (fun r => (ek r).symm.trans (iff r))⟩

/-- Coordinate reduction of an integral quaternion (also used for a Hurwitz
point in doubled coordinates; two is a unit at every odd prime). -/
def residueSpin {p : Nat} [NeZero p] (q : QuatZ) : Near.Quat (Fin p) := ⟨q.w,q.x,q.y,q.z⟩

theorem residueSpin_norm {p : Nat} [NeZero p] (q : QuatZ) :
    Near.qNorm2 (residueSpin (p:=p) q) = ((Near.qNorm2 q : Int) : Fin p) := by
  simp only [Near.qNorm2, Near.qDot, residueSpin, Ring.intCast_add, Ring.intCast_mul]

/-- At a prime occurring exactly once in the norm, reduction is a nonzero
singular quaternion. This covers norm p as well as the doubled Hurwitz norm
4p for any odd p. -/
theorem residueSpin_simple_prime {p : Nat} [NeZero p] (hp : Near.IsPrime p) (q : QuatZ)
    (m : Int) (unit : ¬ (p:Int) ∣ m) (norm : Near.qNorm2 q = (p:Int)*m) :
    residueSpin (p:=p) q ≠ Near.qZero ∧ Near.qNorm2 (residueSpin (p:=p) q) = 0 := by
  have asDvd (a : Int) (e : (a : Fin p) = 0) : (p : Int) ∣ a :=
    Int.dvd_of_emod_eq_zero ((IsCharP.intCast_eq_zero_iff (α := Fin p) p a).mp e)
  constructor
  · intro zero
    obtain ⟨w,hw⟩ := asDvd q.w (congrArg Near.Quat.w zero)
    obtain ⟨x,hx⟩ := asDvd q.x (congrArg Near.Quat.x zero)
    obtain ⟨y,hy⟩ := asDvd q.y (congrArg Near.Quat.y zero)
    obtain ⟨z,hz⟩ := asDvd q.z (congrArg Near.Quat.z zero)
    let c := w*w+x*x+y*y+z*z
    have eq : (p:Int)*(p*c) = p*m := by
      rw [← norm]
      unfold Near.qNorm2 Near.qDot
      rw [hw,hx,hy,hz]
      dsimp [c]
      grind only
    have pos : 0 < (p:Int) := by have := hp.1; omega
    exact unit ⟨c,Int.le_antisymm (Int.le_of_mul_le_mul_left (Int.le_of_eq eq.symm) pos)
      (Int.le_of_mul_le_mul_left (Int.le_of_eq eq) pos)⟩
  · rw [residueSpin_norm, norm, Ring.intCast_mul, Ring.intCast_natCast,
      show (p : Fin p) = 0 from Fin.ext (Nat.mod_self _), Semiring.zero_mul]


/-- Both an integral quaternion of norm p and a Hurwitz quaternion of norm
p written in doubled coordinates give a unique residue neighbor at odd p.
Doubled coordinates multiply the reduced norm by four, a unit at p. -/
theorem prime_multiplier_line (hp : Near.IsPrime p) (odd : p%2=1) (S : SplitData (Fin p))
    (q : QuatZ) (norm : Near.qNorm2 q=(p:Int) ∨ Near.qNorm2 q=4*(p:Int)) :
    ∃ l : SplitLine p, lineIdeal S l (residueSpin q) ∧
      ∀ k, lineIdeal S k (residueSpin q) → k=l := by
  have noOne : ¬ (p:Int) ∣ 1 := fun hd => by
    have := Int.le_of_dvd (by decide : (0:Int)<1) hd
    have := hp.1; omega
  have noFour : ¬ (p:Int) ∣ 4 := fun hd => by
    have := Int.le_of_dvd (by decide : (0:Int)<4) hd
    have := hp.1
    have eq : p=3 := by omega
    subst p
    exact (by decide : ¬ (3:Int) ∣ 4) hd
  have simple : residueSpin (p:=p) q ≠ Near.qZero ∧ Near.qNorm2 (residueSpin (p:=p) q)=0 := by
    rcases norm with h | h
    · exact residueSpin_simple_prime hp q 1 noOne (by rw [h,Int.mul_one])
    · exact residueSpin_simple_prime hp q 4 noFour (h.trans (Int.mul_comm ..))
  exact unique_line_of_nonzero_norm_zero hp S _ simple.1 simple.2

end RH.Grand.Brandt
