import grh.Arithmetic
import erh.NonCMFrontier

/-! Rotation and reflection Euler factors for the action of a dihedral group
on the vertices of a regular polygon. -/

set_option autoImplicit false

namespace RH.ERH.Dihedral

open RH.GRH RH.GRH.Complex Kernel.Operators Lean.Grind Std

local instance : LawfulLeftIdentity (α := Complex) (·*·) 1 where
  toLeftIdentity := {}
  left_id := Semiring.one_mul
local instance : LawfulRightIdentity (α := Complex) (·*·) 1 where
  toRightIdentity := {}
  right_id := Semiring.mul_one
local instance : Associative (α := Complex) (·*·) := ⟨Semiring.mul_assoc⟩
local instance : Commutative (α := Complex) (·*·) := ⟨CommSemiring.mul_comm⟩

private theorem prod_constant {I : Type} (xs : List I) (A : Complex) :
    (xs.map (fun _ => A)).prod=A^xs.length := by
  induction xs with
  | nil => change 1=A^0; rw [Semiring.pow_zero]
  | cons i xs ih => rw [List.map_cons,List.prod_cons,ih,List.length_cons,Semiring.pow_succ]; grind only

private theorem prod_perm {I : Type} {L K : List I} (p : L.Perm K) (f : I → Complex) :
    (L.map f).prod=(K.map f).prod := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.prod_cons,ih]
  | swap => simp only [List.map_cons,List.prod_cons]; grind only
  | trans _ _ ih ij => exact ih.trans ij

private noncomputable def monic : List Complex → Complex → Complex
  | [], _ => 1
  | c :: cs, x => c+x*monic cs x

private noncomputable def quotient : List Complex → Complex → List Complex
  | [], _ | [_], _ => []
  | _::d::ds, a => monic (d::ds) a :: quotient (d::ds) a

private theorem divide (c : Complex) (cs : List Complex) (a x : Complex) :
    monic (c::cs) x-monic (c::cs) a=(x-a)*monic (quotient (c::cs) a) x := by
  induction cs generalizing c with
  | nil => simp [monic,quotient]; grind only
  | cons d ds ih =>
    have h := ih d
    change c+x*monic (d::ds) x-(c+a*monic (d::ds) a) =
      (x-a)*(monic (d::ds) a+x*monic (quotient (d::ds) a) x)
    grind only

private theorem quotient_length (c : Complex) (cs : List Complex) (a : Complex) :
    (quotient (c::cs) a).length=cs.length := by
  induction cs generalizing c with
  | nil => rfl
  | cons d ds ih => simp only [quotient,List.length_cons,ih]

private theorem split_monic (cs roots : List Complex) (h : cs.length=roots.length)
    (nd : roots.Nodup) (hz : ∀ r ∈ roots, monic cs r=0) (Y : Complex) :
    (roots.map (Y-·)).prod=monic cs Y := by
  induction roots generalizing cs with
  | nil => cases cs <;> simp_all [monic]
  | cons a roots ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      have zero := hz a (by simp)
      have factor (x : Complex) : monic (c::cs) x=(x-a)*monic (quotient (c::cs) a) x := by
        have := divide c cs a x
        rw [zero] at this; grind only
      have rest (r : Complex) (hr : r ∈ roots) : monic (quotient (c::cs) a) r=0 := by
        have e := hz r (List.mem_cons_of_mem _ hr)
        rw [factor] at e
        apply (Field.of_mul_eq_zero e).resolve_left
        intro eq
        exact (List.nodup_cons.mp nd).1 ((show r=a by grind only) ▸ hr)
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [List.map_cons,List.prod_cons,ih _ ((quotient_length c cs a).trans h) (List.nodup_cons.mp nd).2 rest,
        ← factor]

private theorem zero_character {n : Nat} (hn : 0<n) : additiveCharacter n 0=1 :=
  (additiveCharacter_eq_one_iff hn _).mpr (by simp)

private theorem character_injective {n i j : Nat} (hn : 0<n) (hi : i<n) (hj : j<n)
    (same : additiveCharacter n i=additiveCharacter n j) : i=j := by
  have h := congrArg (· * additiveCharacter n (-(j:Int))) same
  rw [← additiveCharacter_add,← additiveCharacter_add,show (j:Int)+ -j=0 by omega,
    zero_character hn] at h
  have dv := Int.dvd_of_emod_eq_zero ((additiveCharacter_eq_one_iff hn _).mp h)
  have modEq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (show ((i:Int)-j)%n=0 from Int.emod_eq_zero_of_dvd dv)
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at modEq
  omega

/-- The determinant polynomial of one cyclic orbit splits over its Fourier
characters, at every complex input, including zero. -/
theorem cyclic_eigenproduct {n : Nat} (hn : 0<n) (X Y : Complex) :
    ((List.range n).map (fun j : Nat => Y-X*additiveCharacter n j)).prod=Y^n-X^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have mono (k : Nat) (y : Complex) : monic (List.replicate k 0) y=y^k := by
    induction k with
    | zero => rw [Semiring.pow_zero]; rfl
    | succ k ih => rw [List.replicate_succ,monic,ih,Semiring.pow_succ]; grind only
  by_cases xx : X=0
  · subst X
    simp only [Semiring.zero_mul,show Y-0=Y by grind only,prod_constant,List.length_range]
    rw [Semiring.pow_succ 0,Semiring.mul_zero]; grind only
  let N := m+1
  let roots := (List.range N).map (fun j : Nat => X*additiveCharacter N j)
  have nd : roots.Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_range (n:=N)).imp_of_mem
    intro i j hi hj ne eq
    apply ne
    have p : X*(additiveCharacter N i-additiveCharacter N j)=0 := by grind only
    have e := (Field.of_mul_eq_zero p).resolve_left xx
    exact character_injective hn (List.mem_range.mp hi) (List.mem_range.mp hj) (by grind only)
  let cs := (-X^N)::List.replicate m 0
  have eval (s : Complex) : monic cs s = s^N-X^N := by
    simp only [cs,monic,mono,N,Semiring.pow_succ]; grind only
  have result := split_monic cs roots (by simp [roots,cs,N]) nd (by
    rintro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    rw [eval,CommSemiring.mul_pow,← additiveCharacter_nat_mul,
      (additiveCharacter_eq_one_iff (q:=N) hn _).mpr (by simp),Semiring.mul_one,AddCommGroup.sub_self]) Y
  simpa only [roots,List.map_map,Function.comp_def,eval] using result


private theorem repeat_period (f : Nat → Complex) (m d : Nat)
    (period : ∀ j, f (m+j)=f j) :
    ((List.range (m*d)).map f).prod=((List.range m).map f).prod^d := by
  have shift (k j : Nat) : f (m*k+j)=f j := by
    induction k with
    | zero => simp
    | succ k ih => rw [show m*(k+1)+j=m+(m*k+j) by grind only,period,ih]
  induction d with
  | zero => simp [Semiring.pow_zero]
  | succ d ih =>
    rw [Nat.mul_succ,List.range_add,List.map_append,List.prod_append,ih,Semiring.pow_succ]
    congr 1
    simp only [List.map_map, Function.comp_def, shift]

private theorem cancel_modulus {m d : Nat} (dm : 0<d) (hm : 0<m) (b j : Nat) :
    additiveCharacter (m*d) (((b*d*j : Nat) : Int))=additiveCharacter m ((b*j : Nat) : Int) := by
  rw [additiveCharacter,additiveCharacter,Ring.intCast_natCast,Ring.intCast_natCast]
  simp only [Semiring.natCast_mul]
  have dp : 0<(d : Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr dm)
  have mp : 0<(m : Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hm)
  congr 1
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv,Field.inv_mul]
  have := Field.mul_inv_cancel (show (d:Real) ≠ 0 by grind only)
  grind only

/-- A rotation by a steps has gcd(a,n) cycles, each of length n/gcd(a,n).
The product over *all* its Fourier eigenvalues recovers the cycle polynomial. -/
theorem rotation_eigenproduct {n : Nat} (hn : 0<n) (a : Nat) (X : Complex) :
    ((List.range n).map (fun j : Nat => 1-X*additiveCharacter n ((a*j:Nat):Int))).prod =
      (1-X^(n/(a.gcd n)))^(a.gcd n) := by
  let d := a.gcd n
  let m := n/d
  let b := a/d
  have hd : 0<d := Nat.gcd_pos_of_pos_right _ hn
  have splitA : a=b*d := (Nat.div_mul_cancel (Nat.gcd_dvd_left a n)).symm
  have splitN : n=m*d := (Nat.div_mul_cancel (Nat.gcd_dvd_right a n)).symm
  have hm : 0<m := by by_cases z : m=0 <;> simp_all <;> omega
  have cop : b.Coprime m := Nat.coprime_div_gcd_div_gcd hd
  let f := fun j : Nat => 1-X*additiveCharacter m ((b*j:Nat):Int)
  have term (j : Nat) : 1-X*additiveCharacter n ((a*j:Nat):Int)=f j := by
    change _ = 1-X*additiveCharacter m _
    rw [show additiveCharacter n ((a*j:Nat):Int) = additiveCharacter (m*d) (((b*d*j:Nat):Int)) from
      by rw [splitN,splitA], cancel_modulus hd hm]
  have reduce (j : Nat) : additiveCharacter m ((j%m:Nat):Int) = additiveCharacter m j := by
    rw [Int.natCast_emod,additiveCharacter_emod hm]
  have period (j : Nat) : f (m+j)=f j := by
    change 1-X*additiveCharacter m ((b*(m+j):Nat):Int)=1-X*additiveCharacter m ((b*j:Nat):Int)
    rw [← reduce (b*(m+j)), ← reduce (b*j),Nat.mul_add,Nat.mul_add_mod_self_right]
  rw [funext term,show ((List.range n).map f).prod=((List.range (m*d)).map f).prod from
    congrArg (fun v => ((List.range v).map f).prod) splitN, repeat_period f m d period]
  change _ = (1-X^m)^d
  congr 1
  have perm := prod_perm (mul_perm_residues cop hm) (fun j => 1-X*additiveCharacter m j)
  simp only [List.map_map,Function.comp_def,reduce] at perm
  exact perm.trans (by simpa only [Semiring.one_pow] using cyclic_eigenproduct hm X 1)


private theorem prod_pair {I : Type} (f g : I → Complex) (xs : List I) :
    (xs.map (fun i => f i*g i)).prod = (xs.map f).prod*(xs.map g).prod := by
  induction xs with
  | nil => simp [Semiring.mul_one]
  | cons i xs ih => simp only [List.map_cons,List.prod_cons,ih]; grind only

/-- k conjugate pairs, one constant character, and one additional real
character exactly in even degree. -/
def degree (k : Nat) (even : Bool) : Nat := 1+k+even.toNat+k

private theorem pair_modes (k : Nat) (e : Bool) (f : Nat → Complex) :
    ((List.range (degree k e)).map f).prod = f 0*(if e then f (k+1) else 1)*
      ((List.range k).map fun j => f (1+j)*f (degree k e-1-j)).prod := by
  let n := degree k e
  let b := e.toNat
  have intervals : List.range n = List.range' 0 1 ++ List.range' 1 k ++
      List.range' (1+k) b ++ List.range' (1+k+b) k := by
    have glue (s t : Nat) : List.range' 0 s ++ List.range' s t = List.range' 0 (s+t) := by
      simpa only [Nat.zero_add] using List.range'_append_1 (s:=0) (m:=s) (n:=t)
    rw [glue,glue,glue,List.range_eq_range']
    rfl
  have last : ((List.range' (1+k+b) k).map f).prod =
      ((List.range k).map (fun j => f (n-1-j))).prod := by
    rw [← List.prod_reverse,← List.map_reverse,List.reverse_range',List.map_map]
    rfl
  have mid : ((List.range' (1+k) b).map f).prod=(if e then f (k+1) else 1) := by
    cases e <;> simp [b,Nat.add_comm,Semiring.mul_one]
  change ((List.range n).map f).prod = _
  rw [intervals,List.map_append,List.map_append,List.map_append,List.prod_append,List.prod_append,
    List.prod_append,mid,last,List.range'_eq_map_range (s:=1),List.map_map,prod_pair]
  change (f 0*1*_*_)*_ = _
  simp only [Function.comp_def,Semiring.mul_one]
  ac_rfl

inductive Symmetry where
  | rotation (a : Nat)
  | reflection (a : Nat)

inductive Piece where
  | alternating
  | pair (mode : Nat)

/-- These are the constituents *other* than the constant representation.
The alternating line is fixed by the chosen vertex reflection. -/
def pieces (k : Nat) (e : Bool) : List Piece :=
  (if e then [.alternating] else []) ++ (List.range k).map fun j => .pair (1+j)

noncomputable def wave (n a j : Nat) : Complex := additiveCharacter n ((a*j:Nat):Int)

noncomputable def block (n : Nat) : Piece → Symmetry → Complex → Complex
  | .alternating, .rotation a, X | .alternating, .reflection a, X => 1-X*(-1)^a
  | .pair j, .rotation a, X => (1-X*wave n a j)*(1-X*wave n a (n-j))
  | .pair _, .reflection _, X => 1-X^2

private theorem wave_mod {n : Nat} (hn : 0<n) {a b : Int} (h : (n:Int) ∣ a-b) :
    additiveCharacter n a=additiveCharacter n b := by
  have m := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  rw [← additiveCharacter_emod hn a,← additiveCharacter_emod hn b,m]

/-- Rotation is diagonal on Fourier modes. Reflection exchanges j with
n−j, and its two off-diagonal entries are inverses. -/
theorem fourier_action {n j : Nat} (hn : 0<n) (hj : j≤n) (a x : Nat) :
    additiveCharacter n ((j:Int)*((x:Int)+a)) = wave n a j * wave n x j ∧
    additiveCharacter n ((j:Int)*((a:Int)-x)) = wave n a j * wave n x (n-j) ∧
    wave n a j * wave n a (n-j)=1 := by
  have rev : ((n-j : Nat):Int)=(n:Int)-j := Int.ofNat_sub hj
  simp only [wave,← additiveCharacter_add,Int.natCast_mul,rev]
  refine ⟨congrArg _ (by grind only),wave_mod hn ⟨-(x:Int),by grind only⟩,?_⟩
  rw [← zero_character hn]
  exact wave_mod hn ⟨(a:Int),by grind only⟩

theorem reflection_pair_determinant {n j : Nat} (hn : 0<n) (hj : j≤n) (a : Nat) (X : Complex) :
    (1-X*0)*(1-X*0)-(X*wave n a j)*(X*wave n a (n-j))=block n (.pair j) (.reflection a) X := by
  have h := (fourier_action hn hj a 0).2.2
  change _ = 1-X^2
  grind only

private theorem middle_wave (k a : Nat) :
    wave (degree k true) a (k+1) = (-1)^a := by
  have N : degree k true = 2*(k+1) := by simp [degree]; omega
  have e : additiveCharacter (2*(k+1)) (((k+1 : Nat):Int)) = -1 := by
    have base := cancel_modulus (b:=1) (j:=1) (m:=2) (d:=k+1) (by omega) (by decide)
    simp only [Nat.one_mul,Nat.mul_one] at base
    rw [base,additiveCharacter]
    exact fourierWave_half
  rw [wave,N,show ((a*(k+1):Nat):Int)=((k+1:Nat):Int)*(a:Int) by
    rw [Int.natCast_mul,Int.mul_comm], additiveCharacter_nat_mul, e]

/-- Cycle polynomial for the n vertices. A reflection fixes one vertex
in odd degree and either zero or two in even degree. -/
noncomputable def permutationPoly (k : Nat) (e : Bool) : Symmetry → Complex → Complex
  | .rotation a, X => let n := degree k e
                      (1-X^(n/a.gcd n))^(a.gcd n)
  | .reflection a, X => if e then
      if a%2=0 then (1-X)^2*(1-X^2)^k else (1-X^2)^(k+1)
    else (1-X)*(1-X^2)^k

private theorem sign_pow (a : Nat) : (-1 : Complex)^a=(if a%2=0 then 1 else -1) := by
  induction a with
  | zero => simp [Semiring.pow_zero]
  | succ a ih =>
    rw [Semiring.pow_succ,ih]
    by_cases h : a%2=0 <;> simp [h,show (a+1)%2=0 ↔ ¬ a%2=0 by omega] <;> grind only

/-- The unramified local Artin identity, including the alternating
one-dimensional constituent for an even polygon. -/
theorem dihedral_local_induction (k : Nat) (e : Bool) (g : Symmetry) (X : Complex) :
    permutationPoly k e g X = (1-X)*((pieces k e).map fun c => block (degree k e) c g X).prod := by
  let n := degree k e
  have hn : 0<n := by dsimp [n,degree]; omega
  cases g with
  | rotation a =>
    let f := fun j => 1-X*wave n a j
    have lhs : permutationPoly k e (.rotation a) X=((List.range n).map f).prod :=
      (rotation_eigenproduct hn a X).symm
    have z : f 0=1-X := by simp only [f,wave,Nat.mul_zero,Int.natCast_zero,zero_character hn,
      Semiring.mul_one]
    rw [lhs,pair_modes,z]
    have pairs (j : Nat) : f (1+j)*f (degree k e-1-j)=block n (.pair (1+j)) (.rotation a) X := by
      change _ * f (n-1-j)=_ * f (n-(1+j))
      rw [Nat.sub_sub]
    simp only [pairs, pieces,List.map_append,List.prod_append,List.map_map,Function.comp_def]
    cases e with
    | false => simp [n,Semiring.mul_one, Semiring.one_mul]
    | true =>
      have middle : f (k+1)=1-X*(-1)^a := by change 1-X*wave (degree k true) a (k+1)=_; rw [middle_wave]
      simp only [middle, ite_true,List.map_cons,List.map_nil,List.prod_singleton,block]
      grind only
  | reflection a =>
    simp only [permutationPoly,pieces,List.map_append,List.prod_append,List.map_map,Function.comp_def,
      block,prod_constant,List.length_range]
    cases e with
    | false => simp [Semiring.one_mul]
    | true =>
      simp only [ite_true,List.map_cons,List.map_nil,List.prod_singleton,sign_pow]
      by_cases z : a%2=0 <;> simp only [z,ite_true,ite_false,Semiring.pow_succ,Semiring.pow_zero] <;> grind only


/-- Every positive vertex count occurs in the odd/even parametrization. -/
theorem every_degree (n : Nat) (hn : 0<n) : ∃ k e, degree k e=n := by
  by_cases even : n%2=0
  · exact ⟨n/2-1,true,by simp only [degree]; change 1+_+1+_=n; omega⟩
  · exact ⟨n/2,false,by simp only [degree]; change 1+_+0+_=n; omega⟩

/-- The first positive return time of the rotation x ↦ x+a on Z/nZ is
n/gcd(a,n). The same return condition holds at every vertex. -/
theorem rotation_period {n : Nat} (hn : 0<n) (a t : Nat) :
    n ∣ a*t ↔ n/(a.gcd n) ∣ t := by
  let d := a.gcd n
  let m := n/d
  let b := a/d
  have dp : 0<d := Nat.gcd_pos_of_pos_right _ hn
  have nsplit : d*m=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right a n)
  have asplit : d*b=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a n)
  have co : m.Coprime b := (Nat.coprime_div_gcd_div_gcd dp).symm
  change n ∣ a*t ↔ m ∣ t
  rw [← nsplit,← asplit,Nat.mul_assoc]
  constructor
  · rintro ⟨u,hu⟩
    rw [Nat.mul_assoc] at hu
    exact co.dvd_of_dvd_mul_left ⟨u,Nat.eq_of_mul_eq_mul_left dp hu⟩
  · rintro ⟨u,rfl⟩
    exact ⟨b*u,by ac_rfl⟩

/-- Solutions of the fixed-vertex equation 2i ≡ a (mod n), given by its
two possible representatives between zero and 2n. -/
def fixedCandidates (n a : Nat) : List Nat :=
  let b := a%n
  (if b%2=0 then [b/2] else []) ++
  (if (b+n)%2=0 then [(b+n)/2] else [])

theorem reflection_fixed_vertices {n : Nat} (hn : 0<n) (a : Nat) :
    ((List.range n).filter (fun i => (2*i)%n == a%n)).Perm (fixedCandidates n a) := by
  let b := a%n
  have bn : b<n := Nat.mod_lt a hn
  have nd : (fixedCandidates n a).Nodup := by
    unfold fixedCandidates
    change ((if b%2=0 then [b/2] else []) ++ (if (b+n)%2=0 then [(b+n)/2] else [])).Nodup
    split <;> split <;> simp_all <;> omega
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) nd).mpr
  intro i
  simp only [List.mem_filter,List.mem_range,beq_iff_eq]
  change (i<n ∧ (2*i)%n=b) ↔ i ∈ ((if b%2=0 then [b/2] else []) ++
    (if (b+n)%2=0 then [(b+n)/2] else []))
  have cond : i<n ∧ (2*i)%n=b ↔ 2*i=b ∨ 2*i=b+n := by
    constructor
    · rintro ⟨small,eq⟩
      by_cases lo : 2*i<n
      · left; rwa [Nat.mod_eq_of_lt lo] at eq
      · right
        have de : 2*i=(2*i-n)+n := by omega
        rw [de,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at eq
        omega
    · rintro (h|h)
      · exact ⟨by omega,by rw [h,Nat.mod_eq_of_lt bn]⟩
      · exact ⟨by omega,by rw [h,Nat.add_mod_right,Nat.mod_eq_of_lt bn]⟩
  rw [cond]
  split <;> split <;> simp <;> omega

theorem reflection_fixed_count (k : Nat) (e : Bool) (a : Nat) :
    ((List.range (degree k e)).filter (fun i => (2*i)%(degree k e) == a%(degree k e))).length =
      if e then (if a%2=0 then 2 else 0) else 1 := by
  let n := degree k e
  have hn : 0<n := by dsimp [n,degree]; omega
  rw [(reflection_fixed_vertices (n:=n) hn a).length_eq]
  change (fixedCandidates n a).length=_
  unfold fixedCandidates
  cases e with
  | false =>
    have odd : n%2=1 := by change (1+k+0+k)%2=1; omega
    by_cases z : (a%n)%2=0 <;> by_cases w : (a%n+n)%2=0 <;> simp [z,w] <;> omega
  | true =>
    have nn : 2 ∣ n := ⟨k+1,by change 1+k+1+k=2*(k+1); omega⟩
    have eq : (a%n)%2=a%2 := Nat.mod_mod_of_dvd _ nn
    have modn : n%2=0 := Nat.mod_eq_zero_of_dvd nn
    by_cases z : (a%n)%2=0 <;> by_cases w : (a%n+n)%2=0 <;> simp [z,w] <;> omega

/-- At an exceptional prime use the inertia-invariant factors from the
actual representation. The only required matching is local to those primes. -/
structure LocalData (k : Nat) (e : Bool) where
  frobenius : Nat → Option Symmetry
  exceptional : List Nat
  badFinite : ∀ p, frobenius p = none → p ∈ exceptional
  badPolynomial : Nat → Complex → Complex
  badBlock : Nat → Piece → Complex → Complex
  inertia (p) (_ : frobenius p=none) (X) :
    badPolynomial p X=(1-X)*((pieces k e).map (fun c => badBlock p c X)).prod

noncomputable def LocalData.fieldPoly {k : Nat} {e : Bool} (D : LocalData k e) (p : Nat) (X : Complex) :=
  match D.frobenius p with
  | none => D.badPolynomial p X
  | some g => permutationPoly k e g X

noncomputable def LocalData.piecePoly {k : Nat} {e : Bool} (D : LocalData k e) (p : Nat) (c : Piece) (X : Complex) :=
  match D.frobenius p with
  | none => D.badBlock p c X
  | some g => block (degree k e) c g X

theorem LocalData.atPlace {k : Nat} {e : Bool} (D : LocalData k e) (p : Nat) (X : Complex) :
    D.fieldPoly p X=(1-X)*((pieces k e).map fun c => D.piecePoly p c X).prod := by
  cases h : D.frobenius p with
  | none => simpa only [fieldPoly,piecePoly,h] using D.inertia p h X
  | some g => simpa only [fieldPoly,piecePoly,h] using dihedral_local_induction k e g X

open RH.ERH.NonCM (eulerPart)

theorem finite_euler_induction {k : Nat} {e : Bool} (D : LocalData k e)
    (X : Nat → Complex) (ps : List Nat) :
    eulerPart (fun p => D.fieldPoly p (X p)) ps =
      eulerPart (fun p => 1-X p) ps *
      ((pieces k e).map fun c => eulerPart (fun p => D.piecePoly p c (X p)) ps).prod := by
  have inv_product {I : Type} (xs : List I) (f : I → Complex) :
      ((xs.map f).prod)⁻¹=(xs.map fun i => (f i)⁻¹).prod := by
    induction xs with
    | nil => simp [Field.inv_one]
    | cons i xs ih => simp only [List.map_cons,List.prod_cons,Field.inv_mul,ih]
  induction ps with
  | nil =>
    simp only [eulerPart,List.map_nil,List.prod_nil,prod_constant,Semiring.one_pow,Semiring.one_mul]
  | cons p ps ih =>
    simp only [eulerPart,List.map_cons,List.prod_cons] at ih ⊢
    rw [D.atPlace,Field.inv_mul,inv_product,ih,prod_pair]
    grind only

/-- Arithmetic and analytic realizations are separate for the permutation
zeta function, rational zeta, and *each* Hecke or quadratic constituent. -/
structure EulerRealization {k : Nat} {e : Bool} (D : LocalData k e)
    (K Q : Complex → Complex) (L : Piece → Complex → Complex) where
  places : Nat → List Nat
  atVariable : Complex → Nat → Complex
  fieldEuler (s : Complex) (_ : 1<s.re) : SeqLimit (fun n => (s-1)*
    eulerPart (fun p => D.fieldPoly p (atVariable s p)) (places n)) (K s)
  rationalEuler (s : Complex) (_ : 1<s.re) : SeqLimit (fun n => (s-1)*
    eulerPart (fun p => 1-atVariable s p) (places n)) (Q s)
  pieceEuler (c) (_ : c ∈ pieces k e) (s : Complex) (_ : 1<s.re) : SeqLimit (fun n =>
    eulerPart (fun p => D.piecePoly p c (atVariable s p)) (places n)) (L c s)
  fieldHol : AnalyticOn K (fun s => 1/2<s.re)
  rationalHol : AnalyticOn Q (fun s => 1/2<s.re)
  pieceHol (c) (_ : c ∈ pieces k e) : AnalyticOn (L c) (fun s => 1/2<s.re)

private theorem limit_product {I : Type} (xs : List I) (f : I → Nat → Complex) (z : I → Complex)
    (h : ∀ i ∈ xs, SeqLimit (f i) (z i)) :
    SeqLimit (fun n => (xs.map (fun i => f i n)).prod) (xs.map z).prod := by
  induction xs with
  | nil => intro ε hε; exact ⟨0, fun n hn => by
             change cNorm ((1:Complex)-1)<ε
             rw [AddCommGroup.sub_self,cNorm_zero]; exact hε⟩
  | cons i xs ih => exact (h i (by simp)).mul (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem hol_product {I : Type} (xs : List I) (f : I → Complex → Complex) (s : Complex)
    (h : ∀ i ∈ xs, AnalyticAt (f i) s) : AnalyticAt (fun z => (xs.map (fun i => f i z)).prod) s := by
  induction xs with
  | nil => exact analyticAt_const 1 s
  | cons i xs ih => exact (h i (by simp)).mul (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem dihedral_factorization {k : Nat} {e : Bool} {D : LocalData k e}
    {K Q : Complex → Complex} {L : Piece → Complex → Complex}
    (H : EulerRealization D K Q L) (s : Complex) (hs : 1/2<s.re) :
    K s=Q s*((pieces k e).map (fun c => L c s)).prod := by
  let R := fun z => Q z*((pieces k e).map (fun c => L c z)).prod
  have right (z : Complex) (hz : 1<z.re) : K z=R z := by
    have h := H.fieldEuler z hz
    simp only [finite_euler_induction,← Semiring.mul_assoc] at h
    exact h.unique ((H.rationalEuler z hz).mul (limit_product _ _ _ (fun c hc => H.pieceEuler c hc z hz)))
  let diff := fun z => K z+(-1)*R z
  have hol : AnalyticOn diff (fun z => 1/2<z.re) := by
    intro z hz
    have rhs := (H.rationalHol z hz).mul (hol_product _ _ z (fun c hc => H.pieceHol c hc z hz))
    exact (H.fieldHol z hz).add (rhs.mul_left (-1))
  have start : LocallyZeroAt diff (ofReal 2) := by
    refine ⟨1, by grind only, fun w near => ?_⟩
    have co := (coordinates_le_cNorm (w-ofReal 2)).1.1
    rw [sub_re,ofReal_re] at co
    dsimp only [diff]; rw [right w (by grind only)]; grind only
  have eq := identity_on_halfPlane hol (z:=ofReal 2) (by rw [ofReal_re]; grind only) start s hs
  change K s = R s
  dsimp only [diff] at eq
  grind only

/-- The one-dimensional factors are covered by base/quadratic
nonvanishing; every induced ray-class factor must also be nonzero. -/
theorem dihedral_nonvanishing {k : Nat} {e : Bool} {D : LocalData k e}
    {K Q : Complex → Complex} {L : Piece → Complex → Complex} (H : EulerRealization D K Q L)
    (s : Complex) (hs : 1/2<s.re) (q : Q s ≠ 0)
    (line : e = true → L .alternating s ≠ 0)
    (ray : ∀ j, j<k → L (.pair (1+j)) s ≠ 0) : K s ≠ 0 := by
  have nonzero (c : Piece) (hc : c ∈ pieces k e) : L c s ≠ 0 := by
    rcases List.mem_append.mp hc with h | h
    · cases e <;> simp_all [pieces]
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact ray j (List.mem_range.mp hj)
  have prod (xs : List Piece) (h : ∀ c ∈ xs, L c s ≠ 0) : (xs.map (fun c => L c s)).prod ≠ 0 := by
    induction xs with
    | nil => exact Ne.symm Field.zero_ne_one
    | cons c xs ih =>
      exact fun z => (Field.of_mul_eq_zero z).elim (h c (by simp))
        (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))
  rw [dihedral_factorization H s hs]
  exact fun z => (Field.of_mul_eq_zero z).elim q (prod _ nonzero)

end RH.ERH.Dihedral
