import grh.LFunctions

/-! The first generalized Bernoulli number in the Fourier continuation
of the Dirichlet L-function. Residue zero represents the endpoint M. -/

set_option autoImplicit false
namespace RH.GRH.Bernoulli
open Complex Lean.Grind Std Kernel.Operators

/-- The analytically continued unit-circle Lerch mode at zero. -/
theorem lerch_zero (z : Complex) (unit : cNorm z = 1) (ne : z ≠ 1) :
    additiveLerch z 0 = 1/(1-z) := by
  have row : modeRow z 2 0 = 0 := by
    have h (n : Nat) : modeTerm z 2 n 0 = 0 := by
      simp only [modeTerm,unitDifference,AddCommGroup.neg_zero,cpow,Semiring.zero_mul,
        exp_zero,AddCommGroup.sub_self,Semiring.mul_zero]
    rw [modeRow,funext h,hasSum_zero.tsum_eq]
  rw [additiveLerch_eq_patch unit ne 2 (by change (1:Real)<0+((2:Nat):Real); grind only),modePatch,row]
  simp only [modeUnwind,modeStep,unitDifference,AddCommGroup.neg_zero,cpow,Semiring.zero_mul,
    exp_zero,AddCommGroup.sub_self,Semiring.mul_zero,Semiring.add_zero,Field.div_eq_mul_inv]

private def posResidue (M j : Nat) := if j=0 then M else j

private noncomputable def fourierRow (M a : Nat) : Complex :=
  listSum (fun k : Nat => if k=0 then 0 else
    additiveCharacter M ((k:Int)*(1-(a:Int)))/(1-additiveCharacter M k)) (List.range M)

/-- Evaluation of the defining continued progression at the origin uses
only finite Fourier modes; the zero mode contributes minus one half. -/
private theorem origin_fourier {M : Nat} (mp : 0<M) (χ : DirichletChar M) :
    dirichletL χ 0 =
      listSum (fun j : Nat => χ j * (-1/2 + fourierRow M (posResidue M j))) (List.range M)/(M:Complex) := by
  classical
  change (if 1<(0:Complex).re then _ else if (0:Complex)=1 then _ else _) = _
  rw [ite_eq_right (show ¬1<(0:Complex).re by change ¬(1:Real)<0; grind only),
    ite_eq_right (Field.zero_ne_one (α := Complex))]
  let rest (a : Nat) := listSum (fun k : Nat => if k=0 then (0:Complex) else
    additiveCharacter M ((k:Int)*(1-(a:Int))) * additiveLerch (additiveCharacter M k) 0) (List.range M)
  have eq (a : Nat) : rest a = fourierRow M a := by
    apply listSum_congr_on
    intro k hk
    by_cases kz : k=0
    · simp only [ite_eq_left kz]
    · have kr := List.mem_range.mp hk
      have nz : additiveCharacter M k ≠ 1 := fun e => by
        have z := (additiveCharacter_eq_one_iff mp k).mp e
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at z
        omega
      have un : cNorm (additiveCharacter M k) = 1 := fourierWave_norm _
      rw [ite_eq_right kz,ite_eq_right kz,lerch_zero _ un nz]
      grind only [Field.div_eq_mul_inv]
  have hz : ¬0<(0:Complex).re := by change ¬(0:Real)<0; grind only
  have eta : etaDenominator 0 = -1 := by
    simp only [etaDenominator,cpow,AddCommGroup.neg_zero,Semiring.zero_mul,exp_zero,Semiring.mul_one]
    grind only
  change (listSum (fun j : Nat => χ j * (if 0<(0:Complex).re then _ else
    ((0-1)*(additiveLerch (-1) 0 + etaDenominator 0 * rest (posResidue M j)))/etaDenominator 0))
    (List.range M)/(M:Complex))/(0-1)=_
  simp only [ite_eq_right hz,eta,additiveLerch_neg_one_zero]
  have factor (a : Nat) : ((0-1)*((1:Complex)/2 + -1*rest a)) / -1 =
      (-1) * (-1/2 + fourierRow M a) := by
    rw [eq]; grind only [Field.div_eq_mul_inv,Field.inv_neg,Field.inv_one]
  simp only [factor]
  have shift := listSum_scale (-1 : Complex) (fun j : Nat => χ j * (-1/2+fourierRow M (posResidue M j))) (List.range M)
  have adjust (j : Nat) : χ j * (-1 * (-1/2+fourierRow M (posResidue M j))) =
      (-1) * (χ j * (-1/2+fourierRow M (posResidue M j))) := by grind only
  simp only [Field.div_eq_mul_inv,show (0:Complex)-1 = -1 by grind only,Field.inv_neg,Field.inv_one]
  grind only

private theorem single_sum (a : Nat) (v : Complex) (xs : List Nat) (hn : xs.Nodup) :
    listSum (fun x => if x=a then v else 0) xs = if a ∈ xs then v else 0 := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hn
    by_cases eq : x=a
    · subst x; simp [listSum,ih nd,fresh,Semiring.add_zero]
    · simp [listSum,ih nd,eq,Ne.symm eq,AddCommMonoid.zero_add]

private theorem count_first_moments (n : Nat) :
    2 * listSum (fun j : Nat => (j:Complex)+1) (List.range n) = (n:Complex)*((n:Complex)+1) := by
  induction n with
  | zero => simp only [List.range_zero,listSum,Semiring.natCast_zero,Semiring.mul_zero,Semiring.zero_mul]
  | succ n ih =>
    rw [List.range_succ,listSum_append,listSum,listSum,Semiring.add_zero,Semiring.natCast_succ]
    grind only

private theorem geometric_first_moment (z : Complex) (n : Nat) :
    (1-z)*listSum (fun j : Nat => ((j:Complex)+1)*z^j) (List.range n) =
      listSum (fun j => z^j) (List.range n) - (n:Complex)*z^n := by
  induction n with
  | zero => simp only [List.range_zero,listSum,Semiring.natCast_zero,Semiring.mul_zero,Semiring.zero_mul]; grind only
  | succ n ih =>
    simp only [List.range_succ,listSum_append,listSum,Semiring.add_zero,Semiring.natCast_succ,Semiring.pow_succ]
    grind only

private theorem natCast_ne {n : Nat} (hn : 0<n) : (n:Complex) ≠ 0 := by
  intro eq
  have h := congrArg Complex.re eq
  change (n:Real) = 0 at h
  have pos := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hn)
  change (0:Real)<(n:Real) at pos
  grind only

/-- Inversion of the nonconstant additive modes gives the sawtooth at
all positive residue representatives, including the endpoint a=M. -/
private theorem fourier_sawtooth {M a : Nat} (apos : 0<a) (amax : a≤M) :
    -1/2 + fourierRow M a = (M:Complex)/2 - (a:Complex) := by
  have mp : 0<M := by omega
  let R := List.range M
  let e := additiveCharacter M
  let t (k j : Nat) : Complex := ((j:Complex)+1)*e ((k:Int)*(j+1-(a:Int)))
  let r (k : Nat) := listSum (t k) R
  have zeroWave : e 0 = 1 := (additiveCharacter_eq_one_iff mp _).mpr (by simp)
  have col (j : Nat) (hj : j<M) :
      listSum (fun k => t k j) R = if j=a-1 then (a:Complex)*(M:Complex) else 0 := by
    have phase (k : Nat) : e ((k:Int)*(j+1-(a:Int))) = additiveCharacter M ((j+1-(a:Int))*k) := by
      rw [Int.mul_comm]
    simp only [t,phase,listSum_scale,R,sum_additiveCharacter mp]
    by_cases eq : j=a-1
    · have eqNat : j+1=a := by omega
      have eqInt : (j:Int)+1-(a:Int) = 0 := by omega
      rw [ite_eq_left eq,eqInt,Int.zero_emod,ite_eq_left rfl,← Semiring.natCast_succ,eqNat]
    · have d : ((j:Int)+1-(a:Int))%M ≠ 0 := by
        intro h
        have rep : (j:Int)+1-(a:Int) = (j:Int)-((a-1:Nat):Int) := by omega
        rw [rep] at h
        have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
        rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at same
        omega
      rw [ite_eq_right eq,ite_eq_right d,Semiring.mul_zero]
  have value : listSum r R = (a:Complex)*M := by
    rw [show listSum r R = listSum (fun j => listSum (fun k => t k j) R) R from listSum_swap t R R]
    rw [listSum_congr_on (fun j hj => col j (List.mem_range.mp hj)),single_sum _ _ _ List.nodup_range,
      ite_eq_left (List.mem_range.mpr (by omega : a-1<M))]
  let b (k : Nat) := if k=0 then 0 else e ((k:Int)*(1-a))/(1-e k)
  let moment := listSum (fun j : Nat => (j:Complex)+1) R
  have row (k : Nat) (hk : k<M) : r k =
      (if k=0 then moment else 0) + (-(M:Complex))*b k := by
    by_cases zero : k=0
    · subst k
      simp only [r,t,Int.natCast_zero,Int.zero_mul,zeroWave,Semiring.mul_one,b,ite_true,
        Semiring.mul_zero,Semiring.add_zero,moment]
    have nz : e (k:Int) ≠ 1 := fun eq => by
      have h := (additiveCharacter_eq_one_iff mp _).mp eq
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
      omega
    have ord : e (k:Int)^M = 1 := by
      rw [←additiveCharacter_nat_mul]
      apply (additiveCharacter_eq_one_iff mp _).mpr
      simp
    have geom := geometric_first_moment (e k) M
    have vanished : listSum (fun j => e k^j) R = 0 := by
      change listSum (fun j => additiveCharacter M k^j) (List.range M) = 0
      simp only [← additiveCharacter_nat_mul,sum_additiveCharacter mp]
      exact ite_eq_right (fun h => nz ((additiveCharacter_eq_one_iff mp _).mpr h))
    change (1-e k)*listSum (fun j : Nat => ((j:Complex)+1)*e k^j) R =
      listSum (fun j => e k^j) R - (M:Complex)*e k^M at geom
    rw [ord,Semiring.mul_one,vanished] at geom
    have split (j : Nat) : t k j = e ((k:Int)*(1-a))*(((j:Complex)+1)*e k^j) := by
      unfold t e
      rw [show (k:Int)*(j+1-(a:Int)) = k*(1-a)+k*j by grind only,additiveCharacter_add,additiveCharacter_nat_mul]
      grind only
    have inv := Field.mul_inv_cancel (show 1-e k ≠ 0 by grind only)
    have ex : r k = e ((k:Int)*(1-a)) * listSum (fun j : Nat => ((j:Complex)+1)*e k^j) R :=
      (listSum_congr_on (fun j _ => split j)).trans (listSum_scale ..)
    rw [ex]
    simp only [b,ite_eq_right zero,AddCommMonoid.zero_add,Field.div_eq_mul_inv]
    have solve (s y z m : Complex) (a : (1-z)*s=0-m) (b : (1-z)*(1-z)⁻¹=1) :
        y*s = -m*(y*(1-z)⁻¹) := by grind only
    exact solve _ _ _ _ geom inv
  have sumRow : listSum r R = moment + (-(M:Complex))*fourierRow M a := by
    rw [listSum_congr_on (fun k hk => row k (List.mem_range.mp hk)),listSum_add,listSum_scale,
      single_sum 0 moment R List.nodup_range,ite_eq_left (List.mem_range.mpr mp)]
    rfl
  have count := count_first_moments M
  change 2*moment = (M:Complex)*((M:Complex)+1) at count
  have inv := Field.mul_inv_cancel (natCast_ne mp)
  grind only [Field.div_eq_mul_inv]

/-- Generalized B₁ of a Dirichlet character. Residues range over 0,…,M−1
and the representative of zero in the Bernoulli weight is M. -/
noncomputable def firstBernoulli {M : Nat} (χ : DirichletChar M) : Complex :=
  listSum (fun j : Nat => χ j * (((if j=0 then M else j : Nat):Complex) - (M:Complex)/2))
    (List.range M)/(M:Complex)

/-- The special value of the Phase 1 analytic continuation, for every
positive modulus and every character (including the principal one). -/
theorem dirichletL_zero {M : Nat} (mp : 0<M) (χ : DirichletChar M) :
    dirichletL χ 0 = -firstBernoulli χ := by
  rw [origin_fourier mp χ]
  let t (j : Nat) := χ j * ((posResidue M j:Complex) - (M:Complex)/2)
  have row (j : Nat) (hj : j ∈ List.range M) :
      χ j * (-1/2 + fourierRow M (posResidue M j)) = (-1:Complex) * t j := by
    have jb := List.mem_range.mp hj
    have h : 0<posResidue M j ∧ posResidue M j≤M := by unfold posResidue; split <;> omega
    rw [fourier_sawtooth h.1 h.2]
    dsimp only [t]; grind only
  rw [listSum_congr_on row,listSum_scale]
  change (-1 * listSum t (List.range M))/(M:Complex) = -(listSum t (List.range M)/(M:Complex))
  grind only [Field.div_eq_mul_inv]

/-- At zero, changing the modulus removes precisely the Euler factors
1−χ(p) at its prime divisors. This is an identity of finite Bernoulli sums. -/
theorem firstBernoulli_changeLevel {N M : Nat} (np : 0<N) (mp : 0<M) (div : N ∣ M)
    (χ : DirichletChar N) :
    firstBernoulli (χ.changeLevel div) =
      (((primesBelow (M+1)).filter (fun p => decide (p∣M))).map (fun p : Nat => 1-χ (p:Int))).prod *
        firstBernoulli χ := by
  have eq := LFunction_changeLevel np mp div χ 0 (.inr Field.zero_ne_one)
  rw [dirichletL_zero np,dirichletL_zero mp] at eq
  have factor (p : Nat) : eulerFactor χ p 0 = 1-χ (p:Int) := by
    simp only [eulerFactor,AddCommGroup.neg_zero,cpow,Semiring.zero_mul,exp_zero,Semiring.mul_one]
  simp only [levelEulerProduct,funext factor] at eq
  grind only

private law prime_three : Near.IsPrime 3

/-- The primitive quadratic character of conductor three. -/
noncomputable abbrev quadraticModThree := legendreChar 3 prime_three

private theorem conductor_three_values (n : Nat) :
    quadraticModThree (n:Int) = if n%3=0 then 0 else if n%3=1 then 1 else -1 := by
  have rem := (Int.natCast_emod n 3).symm
  change (legendreSym 3 n : Complex) = _
  unfold legendreSym
  simp only [rem]
  have h := Nat.mod_lt n (by decide : 0<3)
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with z | z | z <;> rw [z] <;>
    first | exact Ring.intCast_zero | exact Ring.intCast_one | exact Ring.intCast_neg 1 |
      simp [Ring.intCast_zero,Ring.intCast_one,Ring.intCast_neg]

/-- An actual primitive odd L-function with its exact rational value at zero. -/
theorem primitive_three_origin :
    quadraticModThree.IsPrimitive ∧ dirichletL quadraticModThree 0 = 1/3 := by
  refine ⟨legendreChar_isPrimitive prime_three (by decide),?_⟩
  rw [dirichletL_zero (by decide : 0<3)]
  simp only [firstBernoulli,show List.range 3 = [0,1,2] by decide,listSum,conductor_three_values]
  change -((0 * (((3:Nat):Complex) - ((3:Nat):Complex)/2) +
    (1 * (((1:Nat):Complex) - ((3:Nat):Complex)/2) +
    (-1 * (((2:Nat):Complex) - ((3:Nat):Complex)/2) + 0)))/((3:Nat):Complex)) = 1/3
  grind only [Field.div_eq_mul_inv]

/-- Inflating the conductor-three character to any multiple M:
a split prime kills L(0); each inert prime contributes a factor two,
independently of its exponent in M. -/
theorem conductor_three_changeLevel {M : Nat} (mp : 0<M) (div : 3∣M) :
    let ps := (primesBelow (M+1)).filter (fun p => decide (p∣M))
    dirichletL (quadraticModThree.changeLevel div) 0 =
      if ps.any (fun p => p%3 == 1) then 0 else
        (2:Complex)^(ps.filter (fun p => p%3 == 2)).length/3 := by
  let C := quadraticModThree
  have eq := LFunction_changeLevel (by decide : 0<3) mp div C 0 (.inr Field.zero_ne_one)
  rw [primitive_three_origin.2] at eq
  have prod (ps : List Nat) : (ps.map (fun p => eulerFactor C p 0)).prod =
      if ps.any (fun p => p%3 == 1) then 0 else (2:Complex)^(ps.filter (fun p => p%3 == 2)).length := by
    induction ps with
    | nil => simp [Semiring.pow_zero]
    | cons p ps ih =>
      have rf := conductor_three_values p
      change C (p:Int) = _ at rf
      have rem := Nat.mod_lt p (by decide : 0<3)
      rw [List.map_cons,List.prod_cons,ih]
      simp only [List.any_cons,eulerFactor,AddCommGroup.neg_zero,
        cpow,Semiring.zero_mul,exp_zero,Semiring.mul_one,rf]
      rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with h|h|h <;>
        simp [h,Semiring.pow_succ] <;> first | grind only | split <;> grind only
  dsimp only
  rw [eq,levelEulerProduct,prod]
  split <;> grind only [Field.div_eq_mul_inv]

/-- At every rational prime ℓ > 3, the level-raised value is a rational
local unit whenever every prime divisor of the level avoids 1 mod 3. -/
theorem conductor_three_local_unit {M ℓ : Nat} (mp : 0<M) (div : 3 ∣ M)
    (prime : Near.IsPrime ℓ) (large : 3<ℓ)
    (noSplit : ∀ p, Near.IsPrime p → p ∣ M → p%3 ≠ 1) :
    ∃ q : Rat, dirichletL (quadraticModThree.changeLevel div) 0 = ofReal (Real.ofRat q) ∧
      Kernel.Ledger.primeNorm ℓ q = 1 := by
  let ps := (primesBelow (M+1)).filter (fun p => decide (p∣M))
  let k := (ps.filter (fun p => p%3 == 2)).length
  have no : ps.any (fun p => p%3 == 1) ≠ true := by
    intro h
    obtain ⟨p,hp,eq⟩ := List.any_eq_true.mp h
    obtain ⟨mem,divisor⟩ := List.mem_filter.mp hp
    exact noSplit p (mem_primesBelow.mp mem).2 (of_decide_eq_true divisor) (beq_iff_eq.mp eq)
  have val := conductor_three_changeLevel mp div
  change _ = (if ps.any (fun p => p%3 == 1) then 0 else (2:Complex)^k/3) at val
  rw [ite_eq_right no] at val
  let v := Kernel.Ledger.padicNorm ℓ prime
  have unit (n : Nat) (pos : 0<n) (lt : n<ℓ) : v.norm (n:Rat) = 1 := by
    change Kernel.Ledger.primeNorm ℓ ((n:Int):Rat) = 1
    rw [Kernel.Ledger.primeNorm_intCast (by omega),Kernel.Ledger.padicValInt,Int.natAbs_natCast,
      Kernel.Ledger.padicValNat_of_not_dvd (fun d => Nat.not_le_of_lt lt (Nat.le_of_dvd pos d))]
    simp [Field.inv_one]
  refine ⟨((2^k:Nat):Rat)/((3:Nat):Rat),val.trans ?_,?_⟩
  · rw [Real.ofRat_div,Field.div_eq_mul_inv,Field.div_eq_mul_inv,ofReal_mul,ofReal_inv]
    change (2:Complex)^k * 3⁻¹ = ((2^k:Nat):Complex) * (((3:Nat):Complex))⁻¹
    rw [Semiring.natCast_pow]
    rfl
  · change v.norm _ = 1
    rw [Rat.natCast_pow,v.norm_div,v.norm_pow,unit 2 (by decide) (by omega),
      unit 3 (by decide) large,Semiring.one_pow,Field.div_eq_mul_inv,Field.inv_one,Semiring.mul_one]


/-- At any level M > 1, even characters have a zero at the origin.
The first Bernoulli weights cancel in the pairs j, M−j. -/
theorem even_origin_zero {M : Nat} (hm : 1<M) (χ : DirichletChar M) (even : χ (-1) = 1) :
    dirichletL χ 0 = 0 := by
  let R := List.range M
  let f (j : Nat) := if j=0 then 0 else M-j
  have ok {j : Nat} (hj : j<M) : f j < M := by dsimp [f]; split <;> omega
  have inv (j : Nat) (hj : j<M) : f (f j) = j := by
    by_cases h : j=0
    · subst j; rfl
    · have h2 : M-j ≠ 0 := by omega
      simp [f,h,h2]; omega
  have perm : (R.map f).Perm R := by
    have nd : (R.map f).Nodup := List.pairwise_map.mpr ((List.nodup_range (n:=M)).imp_of_mem
      fun hi hj distinct eq => distinct <| (inv _ (List.mem_range.mp hi)).symm.trans
        ((congrArg f eq).trans (inv _ (List.mem_range.mp hj))))
    apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
    intro i
    constructor
    · intro h; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact List.mem_range.mpr (ok (List.mem_range.mp hx))
    · intro h
      have il := List.mem_range.mp h
      exact List.mem_map.mpr ⟨f i,List.mem_range.mpr (ok il),inv i il⟩
  let w (j : Nat) : Complex := χ j * (((if j=0 then M else j : Nat):Complex) - (M:Complex)/2)
  have paired (j : Nat) (hj : j∈R) : w (f j) = -1*w j := by
    have jb := List.mem_range.mp hj
    by_cases z : j=0
    · subst j
      have zero := χ.zero_of_nonunit 0 (by change ¬Nat.gcd 0 M = 1; simp; omega)
      simp [w,f,zero,Semiring.zero_mul,Semiring.mul_zero]
    · have nz : M-j ≠ 0 := by omega
      have ch : χ (Int.ofNat (M-j)) = χ (j:Int) := by
        have eq : Int.ofNat (M-j) = (-(j:Int))+1*M := by change ((M-j:Nat):Int)=_; rw [Int.natCast_sub (by omega)]; omega
        rw [eq,χ.periodic,show -(j:Int)=(-1)*(j:Int) by grind only,χ.map_mul,even,Semiring.one_mul]
      have cast : ((M-j:Nat):Complex) + (j:Complex) = (M:Complex) := by
        rw [← Semiring.natCast_add,Nat.sub_add_cancel (by omega)]
      simp only [w,f,ite_eq_right z,ite_eq_right nz]
      change χ (Int.ofNat (M-j)) * _ = _
      rw [ch]; grind only
  have sum := (listSum_map w f R).symm.trans (listSum_perm w perm)
  have lhs := (listSum_congr_on paired).trans (listSum_scale (-1:Complex) w R)
  have zero : listSum w R = 0 := by grind only
  rw [dirichletL_zero (by omega : 0<M)]
  change -(listSum w R/(M:Complex)) = 0
  rw [zero,Field.div_eq_mul_inv,Semiring.zero_mul,AddCommGroup.neg_zero]

/-- A genuine same-twist obstruction at s=0: at every nontrivial level
every squared character vanishes there, including squares of characters
whose first-power value is a local unit. -/
theorem squared_character_origin {M : Nat} (hm : 1<M) (θ : DirichletChar M) :
    dirichletL (θ*θ) 0 = 0 := by
  apply even_origin_zero hm
  rw [DirichletChar.mul_apply,← θ.map_mul,show (-1:Int)*(-1) = 1 by decide,θ.map_one]

end RH.GRH.Bernoulli
