import erh.CubicPrimes
import erh.JacobiResidues

/-! For p ≡ 1 modulo 3, Euler's cubic character on F_p^× has kernel the cubes.
Its value is encoded in Fin 3 by choosing one of the two primitive cubic roots.
The extension at zero and the Eisenstein-valued Jacobi sum follow JacobiResidues. -/
set_option autoImplicit false
namespace RH.ERH.CubicCharacters
open RH.GRH Lean.Grind Std

variable {p : Nat} [NeZero p]

private theorem one_ne (hp : Near.IsPrime p) : (1:Fin p) ≠ 0 := by
  intro e; have h := congrArg Fin.val e; change 1%p=0 at h
  rw [Nat.mod_eq_of_lt hp.1] at h; contradiction

private theorem zero_factor (hp : Near.IsPrime p) {x y : Fin p} (h : x*y=0) : x=0 ∨ y=0 := by
  have z := congrArg Fin.val h
  change x.val*y.val%p=0 at z
  rcases Near.prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero z) with d|d
  · exact .inl (Fin.ext (by have e := Nat.mod_eq_zero_of_dvd d; rwa [Nat.mod_eq_of_lt x.isLt] at e))
  · exact .inr (Fin.ext (by have e := Nat.mod_eq_zero_of_dvd d; rwa [Nat.mod_eq_of_lt y.isLt] at e))

private theorem pow_power (x : Fin p) (a b : Nat) : (x^a)^b = x^(a*b) := by
  induction b with
  | zero => simp only [Nat.mul_zero,Semiring.pow_zero]
  | succ b ih => rw [Semiring.pow_succ (x^a),Nat.mul_succ,Semiring.pow_add,ih]

/-- Coefficients in increasing order of powers, with the leading coefficient one implicit. -/
private def monic : List (Fin p) → Fin p → Fin p
  | [], _ => 1
  | c::cs, x => c+x*monic cs x

private def quotient (r : Fin p) : List (Fin p) → List (Fin p)
  | [] | [_] => []
  | _::d::ds => monic (d::ds) r :: quotient r (d::ds)

private theorem divide (r x c : Fin p) (cs : List (Fin p)) :
    monic (c::cs) x - monic (c::cs) r = (x-r)*monic (quotient r (c::cs)) x := by
  induction cs generalizing c with
  | nil => simp only [monic,quotient]; grind only
  | cons d ds ih =>
    have h := ih d
    change c+x*monic (d::ds) x-(c+r*monic (d::ds) r)=
      (x-r)*(monic (d::ds) r+x*monic (quotient r (d::ds)) x)
    grind only

private theorem root_count (hp : Near.IsPrime p) (cs roots : List (Fin p)) (nd : roots.Nodup)
    (vanish : ∀ x∈roots, monic cs x=0) : roots.length ≤ cs.length := by
  have deg_quotient (r c : Fin p) (cs : List (Fin p)) :
      (quotient r (c::cs)).length=cs.length := by
    induction cs generalizing c with
    | nil => rfl
    | cons d ds ih => simp only [quotient,List.length_cons,ih]
  induction roots generalizing cs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have hr := vanish r (by simp)
    cases cs with
    | nil => exact False.elim (one_ne hp hr)
    | cons c cs =>
      have tail := List.nodup_cons.mp nd
      have bound := ih (quotient r (c::cs)) tail.2 (fun x hx => by
        have ev := vanish x (by simp [hx])
        have fac := divide r x c cs
        rw [hr,ev,AddCommGroup.sub_self] at fac
        apply (zero_factor hp fac.symm).resolve_left
        intro eq
        have same : x=r := by grind only
        exact tail.1 (same ▸ hx))
      rw [deg_quotient] at bound; exact Nat.succ_le_succ bound

/-- A monic polynomial of degree less than p−1 cannot vanish on F_p^×. -/
private theorem unit_not_root (hp : Near.IsPrime p) (cs : List (Fin p)) (degree : cs.length<p-1) :
    ∃ x : Fin p, x ≠ 0 ∧ monic cs x ≠ 0 := by
  let fromIdx (i : Fin (p-1)) : Fin p := ⟨i.val+1,by have := i.isLt; omega⟩
  let units := (List.finRange (p-1)).map fromIdx
  have distinct : units.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp
    (fun {a b} ne eq => ne (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))))
  apply Classical.byContradiction; intro none
  have bound := root_count hp cs units distinct (fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have nx : fromIdx i≠0 := fun h => Nat.succ_ne_zero _ (congrArg Fin.val h)
    exact Classical.byContradiction fun ne => none ⟨fromIdx i,nx,ne⟩)
  simp only [units,List.length_map,List.length_finRange] at bound; omega

private def sparseGeometric (a : Fin p) : Nat → List (Fin p)
  | 0 => []
  | s+1 => a^(s+1)::0::0::sparseGeometric a s

private theorem geometric_factor (x a : Fin p) (s : Nat) :
    (x^3-a)*monic (sparseGeometric a s) x=(x^3)^(s+1)-a^(s+1) := by
  induction s with
  | zero => simp only [sparseGeometric,monic,Semiring.pow_succ,Semiring.pow_zero]; grind only
  | succ s ih =>
    change (x^3-a)*(a^(s+1)+x*(0+x*(0+x*monic (sparseGeometric a s) x)))=_
    rw [Semiring.pow_succ (x^3) (s+1),Semiring.pow_succ a (s+1)]; grind only

/-- Cubic Euler criterion. If a^m=1 but no x³=a, the monic geometric quotient of
X^(3m)−1 by X³−a vanishes at p−1 different units while its degree is p−4. -/
theorem cubic_criterion (hp : Near.IsPrime p) (cls : p%3=1) {a : Fin p} (ha : a≠0) :
    a^((p-1)/3)=1 ↔ ∃ x : Fin p, x^3=a := by
  have geometric_degree (a : Fin p) (s : Nat) : (sparseGeometric a s).length=3*s := by
    induction s with
    | zero => rfl
    | succ s ih => simp only [sparseGeometric,List.length_cons,ih,Nat.mul_succ]
  have pp := hp.1
  let m := (p-1)/3
  have mm : m*3=p-1 := by dsimp [m]; omega
  have mp : 0<m := by dsimp [m]; omega
  change a^m=1 ↔ _
  constructor
  · intro e; apply Classical.byContradiction; intro no
    obtain ⟨x,hx,nroot⟩ := unit_not_root hp (sparseGeometric a (m-1)) (by rw [geometric_degree]; omega)
    have fac := geometric_factor x a (m-1)
    rw [show m-1+1=m by omega,pow_power,Nat.mul_comm 3 m,mm,CubicPrimes.fermat hp hx,e,AddCommGroup.sub_self] at fac
    have z := (zero_factor hp fac).resolve_right nroot
    exact no ⟨x,by grind only⟩
  · rintro ⟨x,rfl⟩
    have nz : x ≠ 0 := by intro z; subst x; apply ha; grind only
    rw [pow_power,Nat.mul_comm,mm,CubicPrimes.fermat hp nz]

private theorem monic_monomial (n : Nat) (x : Fin p) : monic (List.replicate n 0) x=x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; rfl
  | succ n ih => rw [List.replicate_succ,monic,ih,Semiring.pow_succ]; grind only

private theorem nontrivial (hp : Near.IsPrime p) (cls : p%3=1) :
    ∃ x : Fin p, x≠0 ∧ x^((p-1)/3) ≠ 1 := by
  let m := (p-1)/3
  have pp := hp.1
  have positive : 0<m := by dsimp [m]; omega
  let cs : List (Fin p) := (-1)::List.replicate (m-1) 0
  obtain ⟨x,hx,ev⟩ := unit_not_root hp cs (by simp only [cs,List.length_cons,List.length_replicate]; dsimp [m]; omega)
  refine ⟨x,hx,fun eq => ev ?_⟩
  change -1+x*monic (List.replicate (m-1) 0) x=0
  rw [monic_monomial]
  change x^m=1 at eq
  rw [←show m-1+1=m by omega,Semiring.pow_succ] at eq; grind only

#print axioms cubic_criterion
end RH.ERH.CubicCharacters

namespace RH.ERH.CubicCharacters
open RH.GRH Lean.Grind Std
variable {p : Nat} [NeZero p]

private law third_cases : ∀ t : Fin 3, t=0 ∨ t=1 ∨ t=2

private def rep (w : Fin p) (t : Fin 3) : Fin p := if t=0 then 1 else if t=1 then w else w^2

private theorem rep_injective (hp : Near.IsPrime p) {w : Fin p} (order : w^3=1) (ne : w≠1)
    {a b : Fin 3} (eq : rep w a = rep w b) : a=b := by
  have nz : w≠0 := by intro h; rw [h] at order; exact one_ne hp (by grind only)
  have sq1 : w^2≠1 := by intro h; apply ne; grind only
  have sep : w≠w^2 := by
    intro h; have z : w*(w-1)=0 := by grind only
    have := (zero_factor hp z).resolve_left nz
    exact ne (by grind only)
  rcases third_cases a with rfl|rfl|rfl <;> rcases third_cases b with rfl|rfl|rfl <;>
    simp +decide only [rep, ↓reduceIte] at eq ⊢ <;> grind only

private def exponent (w : Fin p) (x : Fin p) : Fin 3 :=
  if x=0 ∨ x^((p-1)/3)=1 then 0 else if x^((p-1)/3)=w then 1 else 2

private theorem decode (hp : Near.IsPrime p) (cls : p%3=1) {w : Fin p} (quad : w*w+w+1=0)
    {x : Fin p} (hx : x≠0) : rep w (exponent w x) = x^((p-1)/3) := by
  let m := (p-1)/3
  let t := x^m
  have tt : t^3=1 := by
    have pp := hp.1
    rw [show t=x^m from rfl,pow_power,show m*3=p-1 by dsimp [m]; omega,CubicPrimes.fermat hp hx]
  have f : (t-1)*(t-w)*(t-w^2)=0 := by grind only
  rcases zero_factor hp f with left|right
  · rcases zero_factor hp left with left|right
    · have eq : x^((p-1)/3)=1 := by change t=1; grind only
      simp +decide [exponent,eq,rep]
    · have eq : x^((p-1)/3)=w := by change t=w; grind only
      by_cases one : w=1 <;> simp +decide [exponent,eq,rep,hx,one]
  · have eq : x^((p-1)/3)=w^2 := by change t=w^2; grind only
    unfold exponent; rw [eq]
    by_cases one : w^2=1
    · rw [ite_eq_left (Or.inr one)]; exact one.symm
    · rw [ite_eq_right (fun h => h.elim hx one)]
      by_cases two : w^2=w
      · rw [ite_eq_left two]; exact two.symm
      · rw [ite_eq_right two]; rfl

private theorem surj {χ : CubicResidueCharacter p} (hp : Near.IsPrime p)
    {x : Fin p} (hx : x≠0) (ne : χ.exponent x ≠ 0) :
    ∀ t : Fin 3, ∃ y : Fin p, y≠0 ∧ χ.exponent y=t := by
  have data := χ.mapMul hx hx
  have nz : x*x ≠ 0 := fun e => (zero_factor hp e).elim hx hx
  intro t
  rcases third_cases t with rfl|rfl|rfl
  · exact ⟨1,one_ne hp,χ.atOne⟩
  · rcases third_cases (χ.exponent x) with z|a|a
    · exact (ne z).elim
    · exact ⟨x,hx,a⟩
    · exact ⟨x*x,nz,by rw [data,a]; decide⟩
  · rcases third_cases (χ.exponent x) with z|a|a
    · exact (ne z).elim
    · exact ⟨x*x,nz,by rw [data,a]; decide⟩
    · exact ⟨x,hx,a⟩

/-- A surjective F_p cubic exponent, constructed by Euler's exponent (p−1)/3.
Its kernel on the nonzero residues is exactly the set of cubes. Choosing the other
primitive cube root conjugates the character. -/
theorem exists_character (hp : Near.IsPrime p) (cls : p%3=1) :
    ∃ χ : CubicResidueCharacter p,
      (∀ t : Fin 3, ∃ x : Fin p, x≠0 ∧ χ.exponent x=t) ∧
      ∀ x : Fin p, x≠0 → (χ.exponent x=0 ↔ ∃ r : Fin p, r^3=x) := by
  have rep_add {w : Fin p} (order : w^3=1) (a b : Fin 3) :
      rep w (a+b)=rep w a*rep w b := by
    rcases third_cases a with rfl|rfl|rfl <;> rcases third_cases b with rfl|rfl|rfl <;>
      simp +decide only [rep, ↓reduceIte] <;> grind only
  obtain ⟨w,quad,ne,order⟩ := CubicPrimes.exists_cube_unity hp cls
  let χ : CubicResidueCharacter p := {
    exponent := exponent w
    atZero := by simp [exponent]
    atOne := by simp [exponent,Semiring.one_pow]
    mapMul := by
      intro a b ha hb
      have nz : a*b≠0 := fun e => (zero_factor hp e).elim ha hb
      apply rep_injective hp order ne
      rw [rep_add order,decode hp cls quad ha,decode hp cls quad hb,
        decode hp cls quad nz,CommSemiring.mul_pow] }
  have kernel {x : Fin p} (hx : x≠0) : χ.exponent x=0 ↔ x^((p-1)/3)=1 := by
    change exponent w x=0 ↔ _
    by_cases e : x^((p-1)/3)=1
    · simp [exponent,hx,e]
    · by_cases f : x^((p-1)/3)=w <;> simp +decide [exponent,hx,e,f]
  obtain ⟨x,hx,h⟩ := nontrivial hp cls
  exact ⟨χ,surj hp hx (fun e => h ((kernel hx).mp e)),
    fun a ha => (kernel ha).trans (cubic_criterion hp cls ha)⟩

/-- The ray test at 2 reads the split cubic directly from the Eisenstein Jacobi sum:
the residue (1,0) modulo 2 occurs exactly when X³−2 splits over F_p. -/
theorem exists_jacobi_splitting_character (hp : Near.IsPrime p) (cls : p%3=1) :
    ∃ χ : CubicResidueCharacter p, (∀ t : Fin 3, ∃ x : Fin p, x≠0 ∧ χ.exponent x=t) ∧
      (∀ x : Fin p, x≠0 → (χ.exponent x=0 ↔ ∃ r : Fin p, r^3=x)) ∧
      (χ.exponent 2=0 ↔ CubicPrimes.factorDegrees p=[1,1,1]) ∧
      (((eisensteinJacobi χ).a%2=1 ∧ (eisensteinJacobi χ).b%2=0) ↔
        CubicPrimes.factorDegrees p=[1,1,1]) := by
  obtain ⟨χ,onto,kernel⟩ := exists_character hp cls
  have pp := hp.1
  have big : 3<p := by omega
  have two : (2:Fin p)≠0 := by
    intro e; have h := congrArg Fin.val e; change 2%p=0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h; contradiction
  have split : (∃ r : Fin p, r^3=2) ↔ CubicPrimes.factorDegrees p=[1,1,1] := by
    rcases CubicPrimes.classify hp big with ⟨eq,_,_⟩|⟨eq,none⟩|⟨eq,r,u,v,_,_,_,_,roots⟩
    · simp [CubicPrimes.factorDegrees,show ¬(p=2 ∨ p=3) by omega,show p%3≠2 by omega] at eq
      split at eq <;> contradiction
    · exact ⟨fun ⟨r,h⟩ => (none r h).elim, fun h => by rw [eq] at h; contradiction⟩
    · exact ⟨fun _ => eq,fun _ => ⟨r,(roots r).mpr (.inl rfl)⟩⟩
  have odd : p%2=1 := by
    by_cases z : p%2=0
    · obtain eq|eq := hp.2 2 (Nat.dvd_of_mod_eq_zero z) <;> omega
    · omega
  obtain ⟨a,b⟩ := jacobi_mod_two hp odd χ
  have coords : ∀ t : Fin 3, ((rootOfExponent t).a%2=1 ∧ (rootOfExponent t).b%2=0) ↔ t=0 := by decide
  have eq := (kernel _ two).trans split
  refine ⟨χ,onto,kernel,eq,?_⟩
  rw [a,b,CubicResidueCharacter.value,ite_eq_right two,coords,eq]

#print axioms exists_character
#print axioms exists_jacobi_splitting_character
end RH.ERH.CubicCharacters
