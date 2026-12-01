import erh.JacobiResidues
import grh.Arithmetic

/-! The finite Jacobi–Gauss identity for a pair of characters modulo a prime.
Its cubic specialization computes the absolute square of the classical
Jacobi sum in the Phase 1 complex numbers. -/

set_option autoImplicit false
namespace RH.ERH
open RH.GRH RH.GRH.Complex Kernel.Operators Lean.Grind Std

noncomputable def jacobiSum {p : Nat} (χ ψ : DirichletChar p) : Complex :=
  listSum (fun x : Nat => χ x * ψ (1-(x:Int))) (List.range p)

private theorem shift_sum (p : Nat) (f : Nat → Complex) (period : ∀ t, f (t+p) = f t) (t : Nat) :
    listSum (fun x => f (t+x)) (List.range p) = listSum f (List.range p) := by
  induction t with
  | zero => simp only [Nat.zero_add]
  | succ t ih =>
    let F (n : Nat) := f (t+n)
    have eq : F 0 + listSum (fun i => F (i+1)) (List.range p) =
        listSum F (List.range p) + F p := by
      calc _ = listSum F (List.range (p+1)) := by rw [List.range_succ_eq_map,listSum,listSum_map]
           _ = _ := by rw [List.range_succ,listSum_append,listSum,listSum,Semiring.add_zero]
    have e : F p = F 0 := by simpa only [F,Nat.add_zero] using period t
    have step : listSum (fun i => F (i+1)) (List.range p) = listSum F (List.range p) := by
      rw [e] at eq; grind only
    rw [←ih,←step]
    apply listSum_congr_on
    intro x _
    change f (t+1+x) = f (t+(x+1))
    congr 1; omega

private theorem nonprincipal_primitive {p : Nat} (prime : Near.IsPrime p) (χ : DirichletChar p)
    (hn : χ ≠ 1) : χ.IsPrimitive := by
  intro d ⟨dvd,φ,eq⟩
  rcases prime.2 d dvd with one | full
  · subst d
    have ev (a : Int) : φ a = 1 := by
      have h := φ.periodic 1 (a-1)
      change φ (1+(a-1)*1) = φ 1 at h
      rwa [show 1+(a-1)*1=a by omega,φ.map_one] at h
    apply False.elim (hn ?_)
    rw [←eq]
    apply DirichletChar.ext
    intro a
    simp only [DirichletChar.changeLevel_apply,DirichletChar.one_apply,ev]
  · exact full

private theorem row_sum {p : Nat} (prime : Near.IsPrime p) (χ ψ : DirichletChar p)
    (prodNe : χ*ψ ≠ 1) {t : Nat} (ht : t<p) :
    listSum (fun x : Nat => χ x * ψ ((t:Int)-x)) (List.range p) =
      (χ*ψ) t * jacobiSum χ ψ := by
  have pp : 0<p := by have := prime.1; omega
  by_cases zero : t=0
  · subst t
    have transform (x : Nat) : χ x * ψ ((0:Nat)- (x:Int)) =
        ψ (-1) * (χ*ψ) x := by
      rw [show ((0:Nat)-(x:Int))=(-1)*(x:Int) by simp,ψ.map_mul,DirichletChar.mul_apply]
      grind only
    have z : (χ*ψ) (0:Nat) = 0 := (χ*ψ).zero_of_nonunit 0 (by
      have := prime.1; simp only [Int.natAbs_zero,Nat.coprime_zero_left]; omega)
    rw [funext transform,listSum_scale,DirichletChar.sum_eq_zero_of_ne_one pp _ prodNe,z,Semiring.zero_mul,Semiring.mul_zero]
  have cop : t.Coprime p := by
    rcases prime.2 _ (Nat.gcd_dvd_right t p) with one | all
    · exact one
    · have div := Nat.gcd_dvd_left t p
      rw [all] at div
      exact False.elim ((Nat.not_le_of_lt ht) (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) div))
  let f (x : Nat) := χ x * ψ ((t:Int)-x)
  have perm := listSum_perm f (mul_perm_residues cop pp)
  rw [listSum_map] at perm
  change listSum f (List.range p) = _
  rw [←perm,jacobiSum,←listSum_scale]
  apply listSum_congr_on
  intro x _
  have shift : (t:Int)-((t*x)%p:Nat) = (t:Int)*(1-(x:Int)) + ((t*x)/p : Nat)*(p:Int) := by
    have e := congrArg (fun z : Nat => (z:Int)) (Nat.mod_add_div (t*x) p)
    simp only [Int.natCast_add,Int.natCast_mul] at e ⊢
    grind only
  change χ ((t*x)%p:Nat)*ψ ((t:Int)-((t*x)%p:Nat)) = _
  rw [shift,ψ.periodic,Int.natCast_emod,χ.apply_emod,Int.natCast_mul,χ.map_mul,ψ.map_mul,DirichletChar.mul_apply]
  grind only

/-- Expand the product of Gauss sums, group by t=x+y, then put x=tu
in each nonzero fibre. At t=0 the χψ-period sum vanishes. -/
theorem jacobi_gauss {p : Nat} (prime : Near.IsPrime p) (χ ψ : DirichletChar p) (prodNe : χ*ψ ≠ 1) :
    gaussSum χ * gaussSum ψ = jacobiSum χ ψ * gaussSum (χ*ψ) := by
  have pp : 0<p := by have := prime.1; omega
  let R := List.range p
  let g (x t : Nat) := (χ x * ψ ((t:Int)-x)) * additiveCharacter p t
  have cols (x : Nat) : listSum (g x) R = (χ x * additiveCharacter p x) * gaussSum ψ := by
    have periodic (t : Nat) : g x (t+p) = g x t := by
      dsimp only [g]
      have psi := ψ.periodic ((t:Int)-x) 1
      have char := additiveCharacter_emod pp ((t:Int)+p)
      rw [Int.add_emod_right,additiveCharacter_emod pp] at char
      rw [Int.natCast_add,show (t:Int)+p-x = (t:Int)-x+1*p by grind only,psi,char]
    rw [←shift_sum p (g x) periodic x]
    unfold gaussSum
    rw [←listSum_scale]
    apply listSum_congr_on
    intro y _
    change χ x * ψ (((x+y:Nat):Int)-x) * additiveCharacter p ((x+y:Nat):Int) = _
    rw [Int.natCast_add,additiveCharacter_add,show (x:Int)+y-x=y by omega]
    grind only
  have rows (t : Nat) (ht : t ∈ R) : listSum (fun x => g x t) R =
      jacobiSum χ ψ * ((χ*ψ) t * additiveCharacter p t) := by
    have eq := row_sum prime χ ψ prodNe (List.mem_range.mp ht)
    calc _ = additiveCharacter p t * listSum (fun x : Nat => χ x * ψ ((t:Int)-x)) R := by
              rw [←listSum_scale]; apply listSum_congr_on; intro x _
              dsimp only [g]; grind only
         _ = _ := by change _ * listSum _ (List.range p) = _; rw [eq]; grind only
  calc gaussSum χ * gaussSum ψ = gaussSum ψ * gaussSum χ := CommSemiring.mul_comm ..
       _ = listSum (fun x => listSum (g x) R) R := by
         conv => lhs; rhs; unfold gaussSum
         rw [←listSum_scale]
         apply listSum_congr_on; intro x _; rw [cols]; grind only
       _ = _ := by
         rw [listSum_swap]
         change _ = jacobiSum χ ψ * listSum _ R
         rw [←listSum_scale]
         exact listSum_congr_on rows

/-- All three nonprincipal characters are primitive at prime level. Thus the
product identity and the certified √p Gauss norms force |J(χ,ψ)|²=p. -/
theorem norm_jacobi {p : Nat} (prime : Near.IsPrime p) (χ ψ : DirichletChar p)
    (nx : χ ≠ 1) (ny : ψ ≠ 1) (nprod : χ*ψ ≠ 1) :
    cNorm (jacobiSum χ ψ) * cNorm (jacobiSum χ ψ) = (p:Real) := by
  have pp : 0<p := by have := prime.1; omega
  have positive : 0 < (p:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr pp)
  have he := congrArg cNorm (jacobi_gauss prime χ ψ nprod)
  rw [cNorm_mul,cNorm_mul,norm_gaussSum_of_isPrimitive pp χ (nonprincipal_primitive prime χ nx),
    norm_gaussSum_of_isPrimitive pp ψ (nonprincipal_primitive prime ψ ny),
    norm_gaussSum_of_isPrimitive pp (χ*ψ) (nonprincipal_primitive prime (χ*ψ) nprod)] at he
  have sq := Real.sqrt_sq (Preorder.le_of_lt positive)
  have nz : Real.sqrt (p:Real) ≠ 0 := by intro z; rw [z,Semiring.zero_mul] at sq; grind only
  have inv := Field.mul_inv_cancel nz
  have cancel := congrArg (fun z : Real => z*(Real.sqrt (p:Real))⁻¹) he
  grind only

theorem norm_cubic_jacobi {p : Nat} (prime : Near.IsPrime p) (χ : DirichletChar p) (nt : χ ≠ 1)
    (cube : ∀ x : Int, χ x ^ 3 = (1 : DirichletChar p) x) :
    cNorm (jacobiSum χ χ) * cNorm (jacobiSum χ χ) = (p:Real) := by
  apply norm_jacobi prime χ χ nt nt
  intro sq
  apply nt
  apply DirichletChar.ext
  intro x
  by_cases unit : x.natAbs.Coprime p
  · have s := congrArg (fun c : DirichletChar p => c x) sq
    change χ x*χ x = (1 : DirichletChar p) x at s
    have c := cube x
    simp only [DirichletChar.one_apply,ite_eq_left unit] at s c ⊢
    have triple : χ x^3 = χ x*χ x*χ x := by grind only
    rw [triple,s,Semiring.one_mul] at c
    exact c
  · rw [χ.zero_of_nonunit x unit,DirichletChar.one_apply,ite_eq_right unit]

#print axioms jacobi_gauss
#print axioms norm_jacobi
#print axioms norm_cubic_jacobi
/-! The integral realization uses the chosen complex embedding
ω = (−1+i√3)/2 of the Eisenstein integers. -/
namespace Eisenstein

noncomputable def toComplex (x : Eisenstein) : Complex :=
  ⟨(x.a : Real) - (x.b : Real)/2, (x.b : Real)*Real.sqrt 3/2⟩

@[ton_fold] theorem toComplex_zero : toComplex zero = 0 := by
  apply Complex.ext <;> simp [toComplex,zero] <;> grind only

@[ton_fold] theorem toComplex_one : toComplex one = 1 := by
  apply Complex.ext <;> simp [toComplex,one] <;> grind only

@[ton_fold] theorem toComplex_add (x y : Eisenstein) : toComplex (add x y) = toComplex x + toComplex y := by
  apply Complex.ext <;> simp only [toComplex,add,Complex.add_re,Complex.add_im,Ring.intCast_add] <;> grind only

@[ton_fold] theorem toComplex_mul (x y : Eisenstein) : toComplex (mul x y) = toComplex x * toComplex y := by
  have sqrt := Real.sqrt_sq (show (0:Real) ≤ 3 by grind only)
  apply Complex.ext <;> simp only [toComplex,mul,Complex.mul_re,Complex.mul_im,Ring.intCast_add,
    Ring.intCast_sub,Ring.intCast_mul] <;> grind only

theorem toComplex_norm (x : Eisenstein) :
    cNorm (toComplex x) * cNorm (toComplex x) = (norm x : Real) := by
  have sqrt := Real.sqrt_sq (show (0:Real) ≤ 3 by grind only)
  rw [Complex.cNorm_sq]
  simp only [Complex.normSq,toComplex,norm,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_add]
  grind only

theorem toComplex_injective {x y : Eisenstein} (h : toComplex x = toComplex y) : x=y := by
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  change (x.a:Real)-(x.b:Real)/2 = (y.a:Real)-(y.b:Real)/2 at r
  change (x.b:Real)*Real.sqrt 3/2 = (y.b:Real)*Real.sqrt 3/2 at i
  have pos := Real.sqrt_sq (show (0:Real) ≤ 3 by grind only)
  have nz : Real.sqrt 3 ≠ 0 := by intro zero; rw [zero,Semiring.zero_mul] at pos; grind only
  have inv := Field.mul_inv_cancel nz
  have bi : (x.b:Real)=(y.b:Real) := by grind only
  have ai : (x.a:Real)=(y.a:Real) := by grind only
  apply Eisenstein.ext
  · exact_mod_cast (Real.ofRat_inj.mp ai : (x.a:Rat)=(y.a:Rat))
  · exact_mod_cast (Real.ofRat_inj.mp bi : (x.b:Rat)=(y.b:Rat))

end Eisenstein

namespace CubicResidueCharacter
attribute [local instance] Semiring.natCast Ring.intCast
variable {p : Nat} [NeZero p]

private theorem level_zero : (p:Fin p) = 0 := Fin.ext (Nat.mod_self _)

private theorem intCast_ne_zero_iff (prime : Near.IsPrime p) (a : Int) :
    (a : Fin p) ≠ 0 ↔ a.natAbs.Coprime p := by
  have ppos := prime.1
  have fromDiv (vd : (p:Int) ∣ a) : (a:Fin p) = 0 := by
    obtain ⟨r,hr⟩ := vd
    rw [hr,Ring.intCast_mul,Ring.intCast_natCast,level_zero,Semiring.zero_mul]
  constructor
  · intro hn
    rcases prime.2 _ (Nat.gcd_dvd_right a.natAbs p) with one|full
    · exact one
    · have vd := Nat.gcd_dvd_left a.natAbs p
      rw [full] at vd
      exact False.elim (hn (fromDiv (Int.ofNat_dvd_left.mpr vd)))
  · intro cop h
    obtain ⟨r,s,bez⟩ : ∃ r s : Int, r*a+s*p=1 := by
      have base := bezoutCoefficients_gcd a.natAbs p
      rw [show a.natAbs.gcd p = 1 from cop] at base
      rcases Int.natAbs_eq a with q|q
      · exact ⟨(bezoutCoefficients a.natAbs p).1,(bezoutCoefficients a.natAbs p).2,by grind only⟩
      · exact ⟨-(bezoutCoefficients a.natAbs p).1,(bezoutCoefficients a.natAbs p).2,by grind only⟩
    have e := congrArg (fun t : Int => (t:Fin p)) bez
    simp only [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast,Ring.intCast_one,h,
      level_zero,Semiring.mul_zero,AddCommMonoid.zero_add] at e
    have f := congrArg Fin.val e
    change 0 = 1%p at f
    rw [Nat.mod_eq_of_lt ppos] at f
    contradiction

private theorem fin_mul_ne_zero (prime : Near.IsPrime p) {a b : Fin p} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  have eq := congrArg Fin.val h
  change (a.val*b.val)%p = 0 at eq
  rcases Near.prime_dvd_mul prime (Nat.dvd_of_mod_eq_zero eq) with v|v
  · exact ha (Fin.ext (by have := a.isLt; by_cases z : a.val=0; exact z; have := Nat.le_of_dvd (Nat.pos_of_ne_zero z) v; omega))
  · exact hb (Fin.ext (by have := b.isLt; by_cases z : b.val=0; exact z; have := Nat.le_of_dvd (Nat.pos_of_ne_zero z) v; omega))

theorem value_mul (prime : Near.IsPrime p) (χ : CubicResidueCharacter p) (a b : Fin p) :
    χ.value (a*b) = Eisenstein.mul (χ.value a) (χ.value b) := by
  by_cases az : a=0
  · subst a; simp [value,Semiring.zero_mul,Eisenstein.zero,Eisenstein.mul]
  by_cases bz : b=0
  · subst b; simp [value,Semiring.mul_zero,Eisenstein.zero,Eisenstein.mul]
  simp only [value,ite_eq_right az,ite_eq_right bz,ite_eq_right (fin_mul_ne_zero prime az bz),
    χ.mapMul az bz,rootOfExponent_add]

noncomputable def toDirichlet (prime : Near.IsPrime p) (χ : CubicResidueCharacter p) : DirichletChar p where
  toFun a := Eisenstein.toComplex (χ.value (a:Fin p))
  map_one := by
    have ne := (intCast_ne_zero_iff prime 1).mpr (by simp)
    rw [Ring.intCast_one] at ne ⊢
    rw [value,ite_eq_right ne,χ.atOne]
    exact Eisenstein.toComplex_one
  map_mul a b := by rw [Ring.intCast_mul,value_mul prime χ,Eisenstein.toComplex_mul]
  periodic a k := by rw [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast,level_zero,Semiring.mul_zero,Semiring.add_zero]
  zero_of_nonunit a h := by
    have z : (a:Fin p)=0 := Classical.byContradiction fun hn => h ((intCast_ne_zero_iff prime a).mp hn)
    rw [value,ite_eq_left z,Eisenstein.toComplex_zero]

theorem char_cube (prime : Near.IsPrime p) (χ : CubicResidueCharacter p) (a : Int) :
    toDirichlet prime χ a ^ 3 = (1 : DirichletChar p) a := by
  rw [DirichletChar.one_apply]
  by_cases unit : a.natAbs.Coprime p
  · rw [ite_eq_left unit]
    have nz := (intCast_ne_zero_iff prime a).mpr unit
    change Eisenstein.toComplex (χ.value _) ^ 3 = 1
    rw [value,ite_eq_right nz]
    have roots : ∀ t : Fin 3, Eisenstein.mul (Eisenstein.mul (rootOfExponent t) (rootOfExponent t)) (rootOfExponent t) = Eisenstein.one := by decide
    have e := congrArg Eisenstein.toComplex (roots (χ.exponent (a:Fin p)))
    rw [Eisenstein.toComplex_mul,Eisenstein.toComplex_mul,Eisenstein.toComplex_one] at e
    grind only
  · rw [ite_eq_right unit,(toDirichlet prime χ).zero_of_nonunit a unit]; grind only

theorem char_nontrivial (prime : Near.IsPrime p) (χ : CubicResidueCharacter p)
    (nt : ∃ a, χ.exponent a ≠ 0) : toDirichlet prime χ ≠ 1 := by
  obtain ⟨a,ht⟩ := nt
  have na : a≠0 := fun h => ht (h ▸ χ.atZero)
  have ac : ((a.val:Int):Fin p) = a := by
    rw [Ring.intCast_natCast]; exact Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have unit := (intCast_ne_zero_iff prime (a.val:Int)).mp (fun h => na (ac.symm.trans h))
  intro eq
  have z := congrArg (fun g : DirichletChar p => g (a.val:Int)) eq
  change Eisenstein.toComplex (χ.value ((a.val:Int):Fin p)) = (1:DirichletChar p) (a.val:Int) at z
  rw [ac,value,ite_eq_right na,DirichletChar.one_apply,ite_eq_left unit,←Eisenstein.toComplex_one] at z
  have roots : ∀ t : Fin 3, rootOfExponent t = Eisenstein.one → t=0 := by decide
  exact ht (roots _ (Eisenstein.toComplex_injective z))

/-- The complex realization of the actual Eisenstein-coordinate sum is the
Dirichlet Jacobi sum, term by term under reduction of integer residues. -/
theorem jacobi_embedding (prime : Near.IsPrime p) (χ : CubicResidueCharacter p) :
    Eisenstein.toComplex (eisensteinJacobi χ) = jacobiSum (toDirichlet prime χ) (toDirichlet prime χ) := by
  have embedSum (L : List (Fin p)) : Eisenstein.toComplex ⟨listSum (fun i => (χ.term i).a) L,
      listSum (fun i => (χ.term i).b) L⟩ = listSum (fun i => Eisenstein.toComplex (χ.term i)) L := by
    induction L with
    | nil => exact Eisenstein.toComplex_zero
    | cons a L ih =>
      change Eisenstein.toComplex (Eisenstein.add (χ.term a) ⟨listSum (fun i => (χ.term i).a) L, listSum (fun i => (χ.term i).b) L⟩) = _
      rw [Eisenstein.toComplex_add,ih]; rfl
  change Eisenstein.toComplex ⟨_,_⟩ = _
  rw [embedSum,jacobiSum]
  have indices : (List.finRange p).map Fin.val = List.range p := by apply List.ext_getElem <;> simp
  rw [←indices,listSum_map]
  apply listSum_congr_on
  intro i _
  have val : (i.val:Fin p) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [term,Eisenstein.toComplex_mul,toDirichlet,Ring.intCast_sub,Ring.intCast_one,Ring.intCast_natCast,val]

/-- A nontrivial cubic residue character gives an actual integral factor of p
in ℤ[ω]. Norm here is the integer a²−ab+b² of its explicitly summed coordinates. -/
theorem eisensteinJacobi_norm (prime : Near.IsPrime p) (χ : CubicResidueCharacter p)
    (nt : ∃ a, χ.exponent a ≠ 0) : Eisenstein.norm (eisensteinJacobi χ) = (p : Int) := by
  have cubic := norm_cubic_jacobi prime (toDirichlet prime χ) (char_nontrivial prime χ nt) (char_cube prime χ)
  rw [←jacobi_embedding prime χ,Eisenstein.toComplex_norm] at cubic
  have rat := Real.ofRat_inj.mp cubic
  exact_mod_cast (rat : ((Eisenstein.norm (eisensteinJacobi χ)):Rat) = (p:Rat))

/-- The two conjugate Jacobi factors multiply to the rational prime itself
in the integral Eisenstein algebra. -/
theorem eisensteinJacobi_mul_conjugate (prime : Near.IsPrime p) (χ : CubicResidueCharacter p)
    (nt : ∃ a, χ.exponent a ≠ 0) :
    Eisenstein.mul (eisensteinJacobi χ) (Eisenstein.conj (eisensteinJacobi χ)) = ⟨p,0⟩ := by
  have n := eisensteinJacobi_norm prime χ nt
  unfold Eisenstein.norm at n
  apply Eisenstein.ext <;> simp only [Eisenstein.mul,Eisenstein.conj] <;> grind only

#print axioms eisensteinJacobi_mul_conjugate
#print axioms eisensteinJacobi_norm
end CubicResidueCharacter
end RH.ERH
