import grh.Arithmetic
import Kernel.Ledger.Powers

/-! Factorization of X³−2 over the prime residue fields. This computes residue-polynomial
data for the presentation ℤ[∛2]. Identification of these factors with primes of a
maximal order requires the integral-basis or index criterion. -/
set_option autoImplicit false
namespace RH.ERH.CubicPrimes
open RH.GRH Lean.Grind Std
open Kernel.Ledger (pow_mul)
attribute [local instance] Semiring.natCast Ring.intCast

private theorem prime_nz {p : Nat} (hp : Near.IsPrime p) [NeZero p] :
    (1:Fin p)≠0 := by
  intro e; have eq := congrArg Fin.val e
  change 1%p=0 at eq
  have := hp.1; rw [Nat.mod_eq_of_lt (by omega)] at eq; contradiction

private theorem no_zero_divisors {p : Nat} (hp : Near.IsPrime p) [NeZero p] {a b : Fin p}
    (h : a*b=0) : a=0 ∨ b=0 := by
  have eq := congrArg Fin.val h
  change a.val*b.val%p=0 at eq
  rcases Near.prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero eq) with ha | hb
  · exact .inl (Fin.ext (by have t := Nat.mod_eq_zero_of_dvd ha; rwa [Nat.mod_eq_of_lt a.isLt] at t))
  · exact .inr (Fin.ext (by have t := Nat.mod_eq_zero_of_dvd hb; rwa [Nat.mod_eq_of_lt b.isLt] at t))

private theorem cast_mod {p : Nat} [NeZero p] (n : Nat) : ((n%p:Nat):Fin p)=(n:Fin p) :=
  Fin.ext (Nat.mod_mod ..)

private theorem cast_val {p : Nat} [NeZero p] (x : Fin p) : ((x.val:Nat):Fin p)=x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

private theorem unit_coprime {p : Nat} (hp : Near.IsPrime p) [NeZero p] {x : Fin p} (hx : x≠0) :
    x.val.Coprime p := (hp.2 _ (Nat.gcd_dvd_right ..)).resolve_right fun eq => by
  have dvd := eq ▸ Nat.gcd_dvd_left x.val p
  have zero := Nat.mod_eq_zero_of_dvd dvd
  rw [Nat.mod_eq_of_lt x.isLt] at zero; exact hx (Fin.ext zero)

/-- Fermat on F_p, by multiplying the permutation of nonzero residues by x. -/
theorem fermat {p : Nat} (hp : Near.IsPrime p) [NeZero p] {x : Fin p} (hx : x≠0) :
    x^(p-1)=1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  let L := (List.range n).map Nat.succ
  have hc := unit_coprime hp hx
  have perm := mul_perm_residues hc (Nat.zero_lt_succ n)
  rw [List.range_succ_eq_map, List.map_cons] at perm
  simp only [Nat.mul_zero,Nat.zero_mod] at perm
  have limited : (L.map (fun a => (x.val*a)%(n+1))).Perm L := perm.cons_inv
  have product_eq {U V : List (Fin (n+1))} (H : U.Perm V) : U.prod=V.prod := by
    induction H with
    | nil => rfl
    | cons a _ ih => simp [ih]
    | swap a b l => simp [List.prod_cons]; grind only
    | trans _ _ ih ij => exact ih.trans ij
  let cast := fun (a : Nat) => (a:Fin (n+1))
  have comm (l : List Nat) :
      (l.map fun a => x*cast a).prod = x^l.length * (l.map cast).prod := by
    induction l with
    | nil => simp only [List.map_nil,List.prod_nil,List.length_nil,Semiring.pow_zero,Semiring.mul_one]
    | cons a l ih => simp only [List.map_cons,List.prod_cons,List.length_cons,Semiring.pow_succ,ih]; grind only
  have converted := product_eq (limited.map cast)
  have changeMap (a : Nat) : cast ((x.val*a)%(n+1))=x*cast a := by
    change (((x.val*a)%(n+1):Nat):Fin (n+1))=_
    rw [cast_mod,Semiring.natCast_mul,cast_val]
  simp only [List.map_map,Function.comp_def,changeMap,comm] at converted
  have nonzero (l : List Nat) (pos : ∀ a ∈ l, 0<a ∧ a<n+1) : (l.map cast).prod≠0 := by
    induction l with
    | nil => exact prime_nz hp
    | cons a l ih =>
      intro hz
      rcases no_zero_divisors hp hz with e | e
      · have b := pos a (by simp)
        have ve := congrArg Fin.val e
        change a%(n+1)=0 at ve
        rw [Nat.mod_eq_of_lt b.2] at ve; omega
      · exact ih (fun t ht => pos t (by simp [ht])) e
  have nz := nonzero L (by intro a ha; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
                           have := List.mem_range.mp hi; omega)
  have vanish : (x^L.length-1)*(L.map cast).prod=0 := by grind only
  have eq := (no_zero_divisors hp vanish).resolve_right nz
  have len : L.length=n := by simp [L]
  rw [len] at eq; change x^n=1; grind only

/-- If p≡2 modulo 3, k=(2p−1)/3 inverts cubing on the entire field, including zero. -/
theorem cube_inverse {p : Nat} (hp : Near.IsPrime p) [NeZero p] (cls : p%3=2) (x : Fin p) :
    (x^3)^((2*p-1)/3) = x := by
  have lb := hp.1
  let k := (2*p-1)/3
  have ik : 3*k=(p-1)+(p-1)+1 := by dsimp [k]; omega
  by_cases z : x=0
  · subst x
    have positive : 0<k := by dsimp [k]; omega
    rw [←pow_mul,ik,Semiring.pow_succ,Semiring.mul_zero]
  · rw [←pow_mul,ik,Semiring.pow_succ,Semiring.pow_add,fermat hp z]
    simp only [Semiring.one_mul]

/-- The explicit unique root of X³−2. For p=2 it is the triple root zero. -/
theorem unique_root_of_two_mod_three {p : Nat} (hp : Near.IsPrime p) [NeZero p]
    (cls : p%3=2) (x : Fin p) : x^3=2 ↔ x=(2:Fin p)^((2*p-1)/3) := by
  constructor
  · intro eq; exact (cube_inverse hp cls x).symm.trans (congrArg (·^((2*p-1)/3)) eq)
  · rintro rfl; rw [←pow_mul,Nat.mul_comm,pow_mul]; exact cube_inverse hp cls 2

#print axioms unique_root_of_two_mod_three
end RH.ERH.CubicPrimes

namespace RH.ERH.CubicPrimes
open RH.GRH Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast

private law primeThree : Near.IsPrime 3

private theorem sqrt_neg_three {p : Nat} (hp : Near.IsPrime p) [NeZero p] (cls : p%3=1) :
    ∃ y : Fin p, y*y+3=0 := by
  have pp := hp.1
  have big : 3<p := by omega
  have sym := quadratic_reciprocity hp primeThree (by omega) (by decide) (by omega)
  have cls' : (p:Int)%3=1 := by
    change (p:Int)%(3:Nat)=1; rw [← Int.natCast_emod,cls]; rfl
  have back := legendreSym_congr (a:=(p:Int)) (b:=1) (p:=3) (by omega)
  rw [legendreSym_one primeThree] at back
  rw [back,Int.mul_one] at sym
  change legendreSym p 3 = (-1:Int)^((p/2)*1) at sym
  rw [Nat.mul_one] at sym
  have eps : legendreSym p (-3)=1 := by
    rw [show (-3:Int)=(-1)*3 by decide,legendreSym_mul hp,legendreSym_neg_one hp (by omega),sym,
      ← Int.mul_pow,show (-1:Int)*(-1)=1 by decide,Int.one_pow]
  unfold legendreSym at eps
  split at eps <;> try contradiction
  split at eps <;> try contradiction
  rename_i found
  obtain ⟨r,_,square⟩ := List.any_eq_true.mp found
  have congr : ((r:Int)*r)%p=(-3:Int)%p := beq_iff_eq.mp square
  have dv : (p:Int) ∣ ((r*r+3:Nat):Int) := by
    have d := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp congr)
    simpa only [Int.natCast_add,Int.natCast_mul,Int.sub_neg, show ((3:Nat):Int)=3 by decide] using d
  have zero := Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp dv)
  refine ⟨(r:Fin p),?_⟩
  change (r:Fin p)*(r:Fin p)+((3:Nat):Fin p)=0
  rw [←Semiring.natCast_mul,←Semiring.natCast_add,← cast_mod,zero]; rfl

private theorem small_nz {p : Nat} [NeZero p] {a : Nat} (a0 : 0<a) (ap : a<p) :
    (a:Fin p) ≠ 0 := by
  intro z; have e := congrArg Fin.val z
  change a%p=0 at e; rw [Nat.mod_eq_of_lt ap] at e; omega

private theorem invert {p : Nat} (hp : Near.IsPrime p) [NeZero p] {a : Fin p} (ha : a≠0) :
    ∃ u : Fin p, a*u=1 := by
  obtain ⟨b,e⟩ := exists_modular_inverse (unit_coprime hp ha)
  have eq := congrArg (fun n : Nat => (n:Fin p)) e
  refine ⟨(b:Fin p),?_⟩
  simpa only [cast_mod,Semiring.natCast_mul,Semiring.natCast_one,cast_val] using eq

/-- For p≡1 modulo 3 the quadratic character of −3 is positive by reciprocity.
The nontrivial cube roots of unity are ω and ω². -/
theorem exists_cube_unity {p : Nat} (hp : Near.IsPrime p) [NeZero p] (cls : p%3=1) :
    ∃ w : Fin p, w*w+w+1=0 ∧ w≠1 ∧ w^3=1 := by
  have pp := hp.1
  have big : 3<p := by omega
  have two : (2:Fin p) ≠ 0 := small_nz (p:=p) (a:=2) (by decide : 0<2) (by omega)
  have three : (3:Fin p) ≠ 0 := small_nz (p:=p) (a:=3) (by decide : 0<3) big
  obtain ⟨y,ysq⟩ := sqrt_neg_three hp cls
  obtain ⟨u,hu⟩ := invert hp two
  let w := (y-1)*u
  have doubleW : 2*w+1=y := by dsimp [w]; grind only
  have scaled : (2:Fin p)*(2*(w*w+w+1))=0 := by grind only
  have quad := (no_zero_divisors hp ((no_zero_divisors hp scaled).resolve_left two)).resolve_left two
  refine ⟨w,quad,?_,?_⟩
  · intro one; rw [one] at quad; exact three (by grind only)
  · grind only

/-- All three roots, with their distinctness and a monic factorization, whenever
a root r exists at p≡1 modulo 3. Thus the alternatives are zero roots or three. -/
theorem three_roots_of_one {p : Nat} (hp : Near.IsPrime p) [NeZero p] (cls : p%3=1)
    {r : Fin p} (root : r^3=2) :
    ∃ u v : Fin p, r≠u ∧ r≠v ∧ u≠v ∧
      (∀ x : Fin p, x^3-2=(x-r)*(x-u)*(x-v)) ∧
      ∀ x : Fin p, x^3=2 ↔ x=r ∨ x=u ∨ x=v := by
  have two : (2:Fin p)≠0 := small_nz (p:=p) (a:=2) (by decide : 0<2) (by have := hp.1; omega)
  obtain ⟨w,quad,ne,unity⟩ := exists_cube_unity hp cls
  have rw0 : r≠0 := by intro z; rw [z] at root; exact two (by grind only)
  have w0 : w≠0 := by intro z; rw [z] at unity; exact prime_nz hp (by grind only)
  have square_ne : w^2 ≠ 1 := by intro eq; apply ne; grind only
  have different : w≠w^2 := by
    intro eq
    have vanish : w*(w-1)=0 := by grind only
    have := (no_zero_divisors hp vanish).resolve_left w0
    exact ne (by grind only)
  have cancel {a b : Fin p} (e : r*a=r*b) : a=b := by
    have vanish : r*(a-b)=0 := by grind only
    have := (no_zero_divisors hp vanish).resolve_left rw0
    grind only
  have factor (x : Fin p) : x^3-2=(x-r)*(x-r*w)*(x-r*w^2) := by grind only
  refine ⟨r*w,r*w^2,?_,?_,fun e => different (cancel e),factor,fun x => ?_⟩
  · intro eq; exact ne (cancel (b:=1) (by grind only))
  · intro eq; exact square_ne (cancel (b:=1) (by grind only))
  · constructor
    · intro e
      have vanish := factor x
      rw [e,AddCommGroup.sub_self] at vanish
      rcases no_zero_divisors hp vanish.symm with h | h
      · rcases no_zero_divisors hp h with h | h
        · exact .inl (by grind only)
        · exact .inr (.inl (by grind only))
      · exact .inr (.inr (by grind only))
    · rintro (rfl|rfl|rfl) <;> grind only

/-- At the two ramified candidates, the reductions themselves are cubes of linear forms. -/
law exceptional_primes :
    (∀ x : Fin 2, x^3-2=x^3 ∧ (x^3=2 ↔ x=0)) ∧
    (∀ x : Fin 3, x^3-2=(x+1)^3 ∧ (x^3=2 ↔ x=2))

#print axioms three_roots_of_one
#print axioms exceptional_primes
end RH.ERH.CubicPrimes

namespace RH.ERH.CubicPrimes
open RH.GRH Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast

/-- At every unramified p≡2 (mod 3) the explicit linear factor is accompanied
by a monic quadratic with no F_p-root, hence of irreducible degree two. -/
theorem linear_quadratic {p : Nat} (hp : Near.IsPrime p) [NeZero p] (odd : 2<p)
    (cls : p%3=2) :
    let r := (2:Fin p)^((2*p-1)/3)
    (∀ x : Fin p, x^3-2=(x-r)*(x^2+r*x+r^2)) ∧ (∀ x : Fin p, x^2+r*x+r^2≠0) := by
  intro r
  have eq := (unique_root_of_two_mod_three hp cls r).2 rfl
  have factor (x : Fin p) : x^3-2=(x-r)*(x^2+r*x+r^2) := by grind only
  refine ⟨factor,fun x hx => ?_⟩
  have cubic := factor x
  rw [hx,Semiring.mul_zero] at cubic
  have e := (unique_root_of_two_mod_three hp cls x).1 (by grind only)
  change x=r at e
  subst x
  have two : (2:Fin p) ≠ 0 := small_nz (p:=p) (a:=2) (by decide) odd
  have three : (3:Fin p) ≠ 0 := small_nz (p:=p) (a:=3) (by decide) (by omega)
  have rn : r≠0 := by intro z; rw [z] at eq; exact two (by grind only)
  have vanish : (3:Fin p)*(r*r)=0 := by grind only
  exact ((no_zero_divisors hp ((no_zero_divisors hp vanish).resolve_left three)).elim rn rn)

/-- A residue-polynomial survey algorithm for unramified primes. The labels refer
to polynomial degrees. The two exceptional primes have a single repeated linear factor. -/
def factorDegrees (p : Nat) : List Nat :=
  if p=2 ∨ p=3 then [1] else if p%3=2 then [1,2]
  else if (List.range p).any (fun x => (x^3)%p == 2%p) then [1,1,1] else [3]

private theorem cubic_root_test {p : Nat} [NeZero p] :
    (List.range p).any (fun x => (x^3)%p == 2%p) ↔ ∃ x : Fin p, x^3=2 := by
  constructor
  · intro h; obtain ⟨a,_,raw⟩ := List.any_eq_true.mp h
    have ca := congrArg (fun z : Nat => (z:Fin p)) (beq_iff_eq.mp raw)
    exact ⟨(a:Fin p),by simpa only [cast_mod,Semiring.natCast_pow,show ((2:Nat):Fin p) = 2 from rfl] using ca⟩
  · rintro ⟨x,hx⟩
    apply List.any_eq_true.mpr
    refine ⟨x.val,List.mem_range.mpr x.isLt,beq_iff_eq.mpr ?_⟩
    have equal : ((x.val^3:Nat):Fin p)=2 := by rw [Semiring.natCast_pow,cast_val,hx]
    exact congrArg Fin.val equal

/-- All p>3 have one of the three unramified patterns. The [3] branch comes with
a no-root certificate; any nontrivial factorization of a cubic over a field would
have a linear factor. The [1,1,1] branch supplies its three distinct linear factors. -/
theorem classify {p : Nat} (hp : Near.IsPrime p) [NeZero p] (big : 3<p) :
    (factorDegrees p=[1,2] ∧ ∃ r : Fin p, (∀ x : Fin p, x^3-2=(x-r)*(x^2+r*x+r^2)) ∧
      ∀ x : Fin p, x^2+r*x+r^2≠0) ∨
    (factorDegrees p=[3] ∧ ∀ x : Fin p, x^3≠2) ∨
    (factorDegrees p=[1,1,1] ∧ ∃ r u v : Fin p, r≠u ∧ r≠v ∧ u≠v ∧
      (∀ x : Fin p, x^3-2=(x-r)*(x-u)*(x-v)) ∧ ∀ x : Fin p, x^3=2 ↔ x=r ∨ x=u ∨ x=v) := by
  have excl : ¬(p=2 ∨ p=3) := by omega
  by_cases c : p%3=2
  · exact .inl ⟨by simp [factorDegrees,excl,c],_,linear_quadratic hp (by omega) c⟩
  · have cls : p%3=1 := by
      by_cases z : p%3=0
      · obtain h|h := hp.2 3 (Nat.dvd_of_mod_eq_zero z) <;> omega
      · omega
    by_cases yes : ∃ r : Fin p, r^3=2
    · have flag := cubic_root_test.mpr yes
      obtain ⟨r,root⟩ := yes
      exact .inr (.inr ⟨by simp [factorDegrees,excl,c,flag],r,three_roots_of_one hp cls root⟩)
    · have flag := fun h => yes (cubic_root_test.mp h)
      exact .inr (.inl ⟨by unfold factorDegrees; rw [ite_eq_right excl,ite_eq_right c,ite_eq_right flag],fun x eq => yes ⟨x,eq⟩⟩)

/-- Small primes exhibiting all three unramified patterns and both repeated reductions. -/
law examples : [2,3,5,7,31].map factorDegrees = [[1],[1],[1,2],[3],[1,1,1]]

#print axioms classify
#print axioms examples
end RH.ERH.CubicPrimes
