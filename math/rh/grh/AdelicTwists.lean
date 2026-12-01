import grh.CongruenceAttack
import grh.Arithmetic

/-! One integer parameter per rational prime, with a finite denominator budget
for every member of a primewise primitive family of integral polynomials. -/

set_option autoImplicit false

namespace RH.GRH.AdelicTwists

open Kernel.Ledger Lean.Grind Std Kernel.Operators RH.GRH.Congruence

/-- An integer prime to p has p-adic absolute value one. -/
theorem unit_norm_of_not_dvd {p : Nat} (hp : Near.IsPrime p) {z : Int}
    (unit : ¬ (p:Int) ∣ z) : (Kernel.Ledger.padicNorm p hp).norm (z:Rat) = 1 := by
  have nz : z≠0 := fun h => unit (h ▸ Int.dvd_zero _)
  have nd : ¬ p ∣ z.natAbs := fun h => unit (Int.ofNat_dvd_left.mpr h)
  change primeNorm p _=_
  rw [primeNorm_intCast nz,padicValInt,padicValNat_of_not_dvd nd,Nat.pow_zero]
  exact Field.inv_one

/-- The ordered residue representatives 0,...,p−1 give a unit-separated
grid in the rational valuation ring. -/
def residueGrid (p : Nat) : List Rat := (List.range p).map (fun n : Nat => (n:Rat))

theorem residueGrid_integral {p : Nat} (hp : Near.IsPrime p) (x : Rat) (hx : x ∈ residueGrid p) :
    (Kernel.Ledger.padicNorm p hp).norm x ≤ 1 := by
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
  have np := List.mem_range.mp hn
  by_cases nz : n=0
  · subst n
    change (Kernel.Ledger.padicNorm p hp).norm 0 ≤ 1
    rw [(Kernel.Ledger.padicNorm p hp).norm_zero]
    grind only
  · have nd : ¬ (p:Int) ∣ (n:Int) := fun dv => by
      have h := Nat.le_of_dvd (by omega : 0<n) (Int.ofNat_dvd.mp dv)
      omega
    have unit := unit_norm_of_not_dvd hp nd
    rw [Rat.intCast_natCast] at unit
    rw [unit]
    exact Rat.le_refl

theorem residueGrid_separated {p : Nat} (hp : Near.IsPrime p) :
    (residueGrid p).Pairwise (fun a x => (Kernel.Ledger.padicNorm p hp).norm (x-a)=1) := by
  apply List.pairwise_map.mpr
  apply (List.pairwise_lt_range (n:=p)).imp_of_mem
  intro i j hi hj ij
  have jp := List.mem_range.mp hj
  have nd : ¬ (p:Int) ∣ ((j:Int)-(i:Int)) := fun dv => by
    have le := Int.le_of_dvd (by omega : 0<(j:Int)-i) dv
    omega
  simpa only [Rat.intCast_sub,Rat.intCast_natCast] using unit_norm_of_not_dvd hp nd

/-- Integer polynomial evaluated by Horner, so local choices retain a
single global integral representative at every place. -/
def intValue : List Int → Int → Int
  | [], _ => 0
  | c::cs, x => c + x * intValue cs x

/-- The loss at the finite exceptional primes will be measured on these
integer values. The exponent is indexed from zero, giving powers 1,2,… . -/
def poweredValue {I : Type} (cs : I → List Int) (power : I → Nat) (i : I) (n : Nat) : Int :=
  intValue (cs i) ((n:Int)^(power i+1))

/-- Sum of the univariate degree bounds after power substitution. -/
def degreeBudget {I : Type} (rows : List I) (cs : I → List Int) (power : I → Nat) : Nat :=
  listSum (fun i => (power i+1)*((cs i).length-1)) rows

/-- At one prime, coefficients surviving reduction in each row
give a single residue representative on which all powered evaluations are
units, provided the sum of their degrees is less than the residue size. -/
theorem exists_simultaneous_residue {I : Type} (rows : List I) (cs : I → List Int)
    (power : I → Nat) {p : Nat} (prime : Near.IsPrime p) (room : degreeBudget rows cs power < p)
    (primitive : ∀ i ∈ rows, ∃ c ∈ cs i, ¬(p:Int) ∣ c) :
    ∃ n < p, ∀ i ∈ rows, primeNorm p (poweredValue cs power i n : Rat) = 1 := by
  have intValue_cast (cs : List Int) (n : Int) :
      evalPoly (cs.map (fun c : Int => (c:Rat))) (n:Rat) = (intValue cs n : Rat) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons,evalPoly,intValue,Rat.intCast_add,Rat.intCast_mul,ih]
  let v := Kernel.Ledger.padicNorm p prime
  let co (i : I) := (cs i).map (fun c : Int => (c:Rat))
  let subst (i : I) := substitutePower (power i) (co i)
  have info (i : I) (hi : i∈rows) :
      (∀ x, evalPoly (subst i) x = evalPoly (co i) (x^(power i+1))) ∧
      (subst i).length-1 = (power i+1)*((cs i).length-1) ∧
      ∃ a ∈ subst i, (1:Rat) ≤ v.norm a := by
    obtain ⟨c,hc,unit⟩ := primitive i hi
    have hq : (c:Rat) ∈ co i := List.mem_map.mpr ⟨c,hc,rfl⟩
    have len : (co i).length = (cs i).length := List.length_map ..
    unfold subst
    cases h : co i with
    | nil => simp only [h,List.not_mem_nil] at hq
    | cons d ds =>
      rw [h] at hq len
      obtain ⟨eval,deg,mem⟩ := substitution_data (power i) d ds
      refine ⟨eval,?_,c,mem _ hq,?_⟩
      · rw [deg,←len]; simp
      · rw [unit_norm_of_not_dvd prime unit]; exact Rat.le_refl
  have size (js : List I) (sub : js ⊆ rows) :
      listSum (fun i => (subst i).length-1) js = degreeBudget js cs power := by
    exact listSum_congr_on fun i hi => (info i (sub hi)).2.1
  obtain ⟨x,hx,good⟩ := simultaneous_large_evaluations v rows subst (fun _ => (1:Rat)) (residueGrid p)
    (residueGrid_integral prime) (residueGrid_separated prime) (fun i hi => (info i hi).2.2)
    (by simpa only [size rows (fun _ h => h),residueGrid,List.length_map,List.length_range] using room)
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
  refine ⟨n,List.mem_range.mp hn,fun i hi => ?_⟩
  have lower := good i hi
  rw [(info i hi).1 n] at lower
  have ev : evalPoly (co i) ((n:Rat)^(power i+1)) = (poweredValue cs power i n : Rat) := by
    rw [← Rat.intCast_natCast n,← Rat.intCast_pow,intValue_cast]; rfl
  rw [ev] at lower
  exact Rat.le_antisymm (v.norm_int_le_one _) lower

/-- A unit integer has zero valuation and is nonzero. -/
private theorem valuation_of_unit {p : Nat} (prime : Near.IsPrime p) {z : Int}
    (h : primeNorm p (z:Rat) = 1) : z ≠ 0 ∧ padicValInt p z = 0 := by
  have nz : z ≠ 0 := fun e => by
    rw [e,Rat.intCast_zero,primeNorm_zero] at h; exact (by decide : (0:Rat)≠1) h
  rw [primeNorm_intCast nz] at h
  have eq := congrArg (fun x : Rat => x⁻¹) h
  change ((↑(p^padicValInt p z) : Rat)⁻¹)⁻¹ = (1:Rat)⁻¹ at eq
  rw [Field.inv_inv,Field.inv_one] at eq
  have pow : p^padicValInt p z = 1 := Rat.natCast_inj.mp eq
  refine ⟨nz,?_⟩
  cases e : padicValInt p z with
  | zero => rfl
  | succ n =>
    rw [e,Nat.pow_succ] at pow
    have pp := prime.1
    have low := Nat.one_le_pow n p (by omega)
    have bad := Nat.mul_le_mul_right p low
    omega


/-- A finite selection of distinct prime valuations of an integer costs
at most the logarithm of its archimedean size. -/
theorem log_budget_of_integer (z : Int) (nz : z≠0) (ps : List Nat) (hd : ps.Nodup)
    (prime : ∀ p ∈ ps, Near.IsPrime p) :
    listSum (fun p => (Kernel.Ledger.padicValInt p z : Real)*Real.log p) ps ≤
      Real.log (z.natAbs : Real) := by
  let M := z.natAbs+ps.sum+1
  have sub : ps ⊆ primesBelow M := by
    intro p hp
    have bounded (s : List Nat) (h : p ∈ s) : p ≤ s.sum := by
      induction s with
      | nil => simp at h
      | cons k s ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp h with eq | h
        · omega
        · have := ih h; omega
    have := bounded ps hp
    exact mem_primesBelow.mpr ⟨by dsimp [M]; omega,prime p hp⟩
  have nonneg (p : Nat) : 0 ≤ (Kernel.Ledger.padicValInt p z : Real)*Real.log p := by
    by_cases pos : 1<p
    · have pr : (1:Real) < (p:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_lt_natCast.mpr pos)
      have h := Real.log_strictMono (by grind only : (0:Real)<1) pr
      rw [Real.log_one] at h
      exact OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg ..) (Preorder.le_of_lt h)
    · have zero : Kernel.Ledger.padicValInt p z = 0 := by
        rw [Kernel.Ledger.padicValInt,Kernel.Ledger.padicValNat]; simp [pos]
      rw [zero,Semiring.natCast_zero,Semiring.zero_mul]
      exact le_refl _
  have h := sumRealOver_le_of_subset nonneg hd sub
  change _ ≤ primeLogSum (primesBelow M) z.natAbs at h
  rw [log_nat_prime_sum (by omega) (by dsimp [M]; omega)] at h
  exact h

/-- Every row contributes its absolute value at a common baseline choice. -/
def baselineProduct {I : Type} (rows : List I) (cs : I → List Int) (power : I → Nat)
    (base : Nat) : Nat := (rows.map fun i => (poweredValue cs power i base).natAbs).prod

private theorem baseline_factors {I : Type} (rows : List I) (cs : I → List Int) (power : I → Nat)
    (base : Nat) (nonsingular : ∀ i∈rows, poweredValue cs power i base ≠ 0) :
    0 < baselineProduct rows cs power base ∧
    ∀ p, Near.IsPrime p → ∀ i∈rows, padicValInt p (poweredValue cs power i base) ≤
      padicValNat p (baselineProduct rows cs power base) := by
  induction rows with
  | nil => exact ⟨Nat.zero_lt_one,fun _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons j rows ih =>
    obtain ⟨pos,tail⟩ := ih (fun i hi => nonsingular i (List.mem_cons_of_mem _ hi))
    have jpos := Int.natAbs_pos.mpr (nonsingular j (List.mem_cons_self ..))
    change 0 < (poweredValue cs power j base).natAbs * baselineProduct rows cs power base ∧ _
    refine ⟨Nat.mul_pos jpos pos,fun p hp i hi => ?_⟩
    change _ ≤ padicValNat p ((poweredValue cs power j base).natAbs * baselineProduct rows cs power base)
    rw [padicValNat_mul hp jpos pos]
    rcases List.mem_cons.mp hi with rfl|h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (tail p hp i h) (Nat.le_add_left _ _)

/-- A common valuation allowance for all rows. It vanishes at every prime
larger than the degree budget. At the remaining primes the fixed baseline
product pays the largest possible row loss. -/
def allowance (degree product p : Nat) : Nat :=
  if degree < p then 0 else padicValNat p product

/-- A fit family of *integer polynomial parameters*. The single choice at
each large prime works for every power and every row. At the small primes
the baseline produces nonzero values; one common valuation allowance has
logarithmic mass at most log of the baseline product on every finite
set of primes. -/
structure PolynomialBudget {I : Type} (rows : List I) (cs : I → List Int) (power : I → Nat)
    (base : Nat) (θ : Nat → Nat) : Prop where
  large : ∀ p, Near.IsPrime p → degreeBudget rows cs power < p → θ p < p ∧
    ∀ i∈rows, primeNorm p (poweredValue cs power i (θ p) : Rat) = 1
  small : ∀ p, p ≤ degreeBudget rows cs power → θ p = base
  nonzero : ∀ p, Near.IsPrime p → ∀ i∈rows, poweredValue cs power i (θ p) ≠ 0
  local_bound : ∀ p, Near.IsPrime p → ∀ i∈rows, padicValInt p (poweredValue cs power i (θ p)) ≤
    allowance (degreeBudget rows cs power) (baselineProduct rows cs power base) p
  total_bound : ∀ ps : List Nat, ps.Nodup → (∀ p∈ps, Near.IsPrime p) →
    listSum (fun p => (allowance (degreeBudget rows cs power) (baselineProduct rows cs power base) p : Real) *
      Real.log p) ps ≤ Real.log (baselineProduct rows cs power base : Real)

/-- Derives the total budget from the fixed nonzero baseline integers. -/
theorem exists_with_baseline {I : Type} (rows : List I) (cs : I → List Int)
    (power : I → Nat) (base : Nat) (nonsingular : ∀ i∈rows, poweredValue cs power i base ≠ 0)
    (primitive : ∀ p, Near.IsPrime p → degreeBudget rows cs power < p →
      ∀ i ∈ rows, ∃ c ∈ cs i, ¬(p:Int) ∣ c) :
    ∃ θ : Nat → Nat, PolynomialBudget rows cs power base θ := by
  classical
  let d := degreeBudget rows cs power
  let P := baselineProduct rows cs power base
  have good (p : Nat) (h : Near.IsPrime p ∧ d<p) :=
    exists_simultaneous_residue rows cs power h.1 h.2 (primitive p h.1 h.2)
  let θ (p : Nat) := if h : Near.IsPrime p ∧ d<p then (good p h).choose else base
  have large (p : Nat) (hp : Near.IsPrime p) (room : d<p) :
      θ p < p ∧ ∀ i∈rows, primeNorm p (poweredValue cs power i (θ p) : Rat) = 1 := by
    have h : Near.IsPrime p ∧ d<p := ⟨hp,room⟩
    simpa only [θ,dite_eq_left h] using (good p h).choose_spec
  have small (p : Nat) (lim : p≤d) : θ p = base := by
    unfold θ; exact dite_eq_right (fun h => (Nat.not_lt_of_ge lim) h.2)
  obtain ⟨prodPos,rowBound⟩ := baseline_factors rows cs power base nonsingular
  refine ⟨θ,⟨large,small,?_,?_,?_⟩⟩
  · intro p hp i hi
    by_cases room : d<p
    · exact (valuation_of_unit hp ((large p hp room).2 i hi)).1
    · rw [small p (by omega)]; exact nonsingular i hi
  · intro p hp i hi
    by_cases room : d<p
    · rw [(valuation_of_unit hp ((large p hp room).2 i hi)).2]; exact Nat.zero_le _
    · rw [small p (by omega),allowance,ite_eq_right room]; exact rowBound p hp i hi
  · intro ps nd prime
    have nn : (P:Int) ≠ 0 := by change 0<P at prodPos; omega
    have bound := log_budget_of_integer (P:Int) nn ps nd prime
    simp only [padicValInt,Int.natAbs_natCast] at bound
    refine le_trans (listSum_mono ps (fun p h => ?_)) bound
    change (allowance d P p : Real)*Real.log p ≤ (padicValNat p P : Real)*Real.log p
    unfold allowance
    split
    · rw [Semiring.natCast_zero,Semiring.zero_mul]
      have hp := (prime p h).1
      have hpr := (Real.ofRat_lt_ofRat 1 _).mpr (Rat.natCast_lt_natCast.mpr (show 1<p by omega))
      change (1:Real)<(p:Real) at hpr
      have logp := Real.log_strictMono (by grind only : (0:Real)<1) hpr
      rw [Real.log_one] at logp
      exact OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg ..) (le_of_lt logp)
    · exact le_refl _

/-- No baseline assumption is needed for existence. Euclid supplies a
prime beyond the aggregate degree, and its simultaneous residue choice
is already nonsingular over the integers. -/
theorem exists_polynomial_budget {I : Type} (rows : List I) (cs : I → List Int)
    (power : I → Nat) (primitive : ∀ p, Near.IsPrime p → degreeBudget rows cs power < p →
      ∀ i ∈ rows, ∃ c ∈ cs i, ¬(p:Int) ∣ c) :
    ∃ base : Nat, ∃ θ : Nat → Nat, PolynomialBudget rows cs power base θ := by
  obtain ⟨q,prime,room,_⟩ := Near.finite_axioms_incomplete (degreeBudget rows cs power)
    (fun _ => False) (fun _ h => h.elim)
  obtain ⟨n,_,unit⟩ := exists_simultaneous_residue rows cs power prime room (primitive q prime room)
  exact ⟨n,exists_with_baseline rows cs power n (fun i hi => (valuation_of_unit prime (unit i hi)).1) primitive⟩

/-- The exceptional-prime allowance can be attained. For the two rows
X and X−1, every integer parameter costs at least one factor of two in
their product. The nonsingular baseline 2 gives product exactly two. -/
theorem parity_cost_is_sharp :
    let cs (b : Bool) : List Int := if b then [0,1] else [-1,1]
    (∀ n : Nat, (2:Int) ∣ poweredValue cs (fun _ => 0) true n ∨
      (2:Int) ∣ poweredValue cs (fun _ => 0) false n) ∧
    baselineProduct [true,false] cs (fun _ => 0) 2 = 2 := by
  refine ⟨fun n => ?_,by decide +kernel⟩
  simp only [poweredValue,intValue,Nat.zero_add,Int.pow_one,Int.mul_zero,Int.add_zero,
    Int.mul_one,Int.zero_add,ite_true,Bool.false_eq_true,ite_false]
  omega

end RH.GRH.AdelicTwists
