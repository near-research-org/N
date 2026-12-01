import grh.BernoulliTwists
import grh.CongruenceAttack

/-! The second generalized Bernoulli number as a value of the Phase 1
Dirichlet continuation, computed using the finite Fourier expansion. -/
set_option autoImplicit false
namespace RH.GRH.Bernoulli
open Complex Lean.Grind Std Kernel.Operators

private theorem cpow_one_pos {x : Real} (pos : 0<x) : cpow x 1=ofReal x := by
  rw [cpow,Semiring.one_mul,exp_ofReal,Real.exp_log pos]

/-- The unit-circle Lerch series has value (1−z)⁻² at s=−1. -/
theorem lerch_neg_one (z : Complex) (unit : cNorm z=1) (ne : z≠1) :
    additiveLerch z (-1)=((1-z)⁻¹)^2 := by
  let f := fun x : Real => cpow x (-(-1:Complex))
  have lin (x : Real) (pos : 0<x) : unitDifference f 0 x=ofReal x := by
    change cpow x (-(-1:Complex))=ofReal x; rw [AddCommGroup.neg_neg,cpow_one_pos pos]
  have first (x : Real) (pos : 0<x) : unitDifference f 1 x=1 := by
    rw [unitDifference,lin (x+1) (by grind only),lin x pos,ofReal_add]; change _+1-_=1; grind only
  have second (x : Real) (pos : 0<x) : unitDifference f 2 x=0 := by
    rw [unitDifference,first (x+1) (by grind only),first x pos,AddCommGroup.sub_self]
  have zero (n : Nat) : modeTerm z 3 n (-1)=0 := by
    have base := OrderedRing.natCast_nonneg (R:=Real) (a:=n)
    change z^n * (unitDifference f 2 _-unitDifference f 2 _)=0
    rw [second _ (by grind only),second _ (by grind only)]; grind only
  have row : modeRow z 3 (-1)=0 := by rw [modeRow,funext zero,hasSum_zero.tsum_eq]
  rw [additiveLerch_eq_patch unit ne 3 (by change (1:Real)< -1+((3:Nat):Real); grind only),modePatch,row]
  change (unitDifference f 0 1 + z*((unitDifference f 1 1+z*((unitDifference f 2 1+z*0)/(1-z)))/(1-z)))/(1-z)=_
  have inv := Field.mul_inv_cancel (show 1-z≠0 by grind only)
  rw [lin _ (by grind only),first _ (by grind only),second _ (by grind only)]
  change (1+z*((1+z*((0+z*0)/(1-z)))/(1-z)))/(1-z)=_
  grind only [Field.div_eq_mul_inv]

private def rep (M j : Nat) := if j=0 then M else j
private def weight (m a : Complex) := -6*a^2+6*m*a-m^2

private theorem scalar_ne {n : Nat} (hn : 0<n) : (n:Complex)≠0 := by
  intro e; have h := congrArg Complex.re e
  change (n:Real)=0 at h
  have pos := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr hn)
  change (0:Real)<(n:Real) at pos
  grind only

private theorem range_telescope (q : Nat → Complex) (m : Nat) :
    listSum (fun j => q j-q (j+1)) (List.range m)=q 0-q m := by
  induction m with
  | zero => simp [listSum,AddCommGroup.sub_self]
  | succ m ih => rw [List.range_succ,listSum_append,listSum,listSum,Semiring.add_zero,ih]; grind only

private theorem weight_constant (M : Nat) :
    listSum (fun j : Nat => weight (M:Complex) ((j:Complex)+1)) (List.range M) = -(M:Complex) := by
  let m := (M:Complex)
  let q (n : Nat) := let x := (n:Complex); x*(x+1)*(2*x+1)-3*m*x*(x+1)+m^2*x
  have term (j : Nat) : weight m ((j:Complex)+1)=q j-q (j+1) := by
    dsimp [weight,q]; rw [Semiring.natCast_succ]; grind only
  change listSum (fun j : Nat => weight m ((j:Complex)+1)) _=_
  rw [funext term,range_telescope]; dsimp [q,m]; rw [Semiring.natCast_zero]; grind only

private theorem weight_wave (M : Nat) {z : Complex} (ne : z≠1) (ord : z^M=1) :
    listSum (fun j : Nat => weight (M:Complex) ((j:Complex)+1) *z^j) (List.range M) =
      12*(M:Complex)*((1-z)⁻¹)^2 := by
  let m := (M:Complex)
  let Q (a : Complex) := (1-z)^2*weight m a + z*(1-z)*(-12*a-6+6*m) - 12*z^2
  let q (j : Nat) := z^j * Q ((j:Complex)+1)
  have term (j : Nat) : (1-z)^3*(weight m ((j:Complex)+1)*z^j)=q j-q (j+1) := by
    dsimp [q,Q,weight]; rw [Semiring.natCast_succ,Semiring.pow_succ z]; grind only
  let S := listSum (fun j : Nat => weight m ((j:Complex)+1)*z^j) (List.range M)
  have boundary : (1-z)^3*S=q 0-q M :=
    (listSum_scale ..).symm.trans ((listSum_congr_on fun j _ => term j).trans (range_telescope ..))
  have diff : q 0-q M=12*m*(1-z) := by
    simp only [q,Semiring.pow_zero,ord,Semiring.one_mul,Semiring.natCast_zero,Q,weight,m]; grind only
  rw [diff] at boundary
  have inv := Field.mul_inv_cancel (show 1-z≠0 by grind only)
  have div (d s t : Complex) (e : d^3*s=12*t*d) (h : d*d⁻¹=1) : s=12*t*(d⁻¹)^2 := by grind only
  exact div _ S m boundary inv

private theorem only_term (a : Nat) (w : Complex) (xs : List Nat) (nd : xs.Nodup) :
    listSum (fun i => if i=a then w else 0) xs=if a∈xs then w else 0 := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases eq : x=a
    · subst x; simp [listSum,ih tail,fresh,Semiring.add_zero]
    · simp [listSum,ih tail,eq,Ne.symm eq,AddCommMonoid.zero_add]

private noncomputable def modeSum (M a : Nat) : Complex :=
  listSum (fun k : Nat => if k=0 then 0 else
    additiveCharacter M ((k:Int)*(1-(a:Int)))*((1-additiveCharacter M k)⁻¹)^2) (List.range M)

private theorem wave_ne {M k : Nat} (mp : 0<M) (kpos : k≠0) (kr : k<M) : additiveCharacter M (k:Int)≠1 := by
  intro eq
  have h := (additiveCharacter_eq_one_iff mp _).mp eq
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

private theorem weight_fourier {M a : Nat} (apos : 0<a) (amax : a≤M) :
    (-1/12:Complex)+modeSum M a = weight M a/12 := by
  have mp : 0<M := by omega
  let R := List.range M
  let e := additiveCharacter M
  let t (k j : Nat) := weight M ((j:Complex)+1)*e ((k:Int)*(j+1-(a:Int)))
  let r (k : Nat) := listSum (t k) R
  have zero : e 0=1 := (additiveCharacter_eq_one_iff mp _).mpr (by simp)
  have col (j : Nat) (hj : j<M) : listSum (fun k => t k j) R =
      if j=a-1 then weight M a*(M:Complex) else 0 := by
    have phase (k : Nat) : e ((k:Int)*(j+1-(a:Int)))=additiveCharacter M ((j+1-(a:Int))*k) := by rw [Int.mul_comm]
    simp only [t,phase,listSum_scale,R,sum_additiveCharacter mp]
    by_cases eq : j=a-1
    · have n : j+1=a := by omega
      rw [ite_eq_left eq,show (j:Int)+1-(a:Int)=0 by omega,Int.zero_emod,ite_eq_left rfl,←Semiring.natCast_succ,n]
    · have d : ((j:Int)+1-(a:Int))%M≠0 := by
        intro h
        rw [show (j:Int)+1-(a:Int)=(j:Int)-((a-1:Nat):Int) by omega] at h
        have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
        rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at same
        omega
      rw [ite_eq_right eq,ite_eq_right d,Semiring.mul_zero]
  have value : listSum r R=weight M a*(M:Complex) := by
    rw [show listSum r R = listSum (fun j => listSum (fun k => t k j) R) R from listSum_swap t R R]
    rw [listSum_congr_on (fun j hj => col j (List.mem_range.mp hj)),only_term _ _ _ List.nodup_range,
      ite_eq_left (List.mem_range.mpr (by omega : a-1<M))]
  let b (k : Nat) := if k=0 then 0 else e ((k:Int)*(1-a))*((1-e k)⁻¹)^2
  have row (k : Nat) (hk : k<M) : r k=(if k=0 then -(M:Complex) else 0) + (12*(M:Complex))*b k := by
    by_cases z : k=0
    · subst k
      simp only [r,t,Int.natCast_zero,Int.zero_mul,zero,Semiring.mul_one,b,ite_true,Semiring.mul_zero,Semiring.add_zero]
      exact weight_constant M
    have ord : e (k:Int)^M=1 := by
      rw [←additiveCharacter_nat_mul]; apply (additiveCharacter_eq_one_iff mp _).mpr; simp
    have split (j : Nat) : t k j=e ((k:Int)*(1-a))*(weight M ((j:Complex)+1)*e k^j) := by
      unfold t e
      rw [show (k:Int)*(j+1-(a:Int))=k*(1-a)+k*j by grind only,additiveCharacter_add,additiveCharacter_nat_mul]
      grind only
    have eq : r k=e ((k:Int)*(1-a)) * listSum (fun j : Nat => weight M ((j:Complex)+1)*e k^j) R :=
      (listSum_congr_on (fun j _ => split j)).trans (listSum_scale ..)
    rw [eq,weight_wave M (wave_ne mp z hk) ord]
    simp only [b,ite_eq_right z,AddCommMonoid.zero_add]; grind only
  have eq : listSum r R= -(M:Complex)+12*(M:Complex)*modeSum M a := by
    rw [listSum_congr_on (fun k hk => row k (List.mem_range.mp hk)),listSum_add,listSum_scale,
      only_term 0 _ R List.nodup_range,ite_eq_left (List.mem_range.mpr mp)]; rfl
  have nz := Field.mul_inv_cancel (scalar_ne mp)
  grind only [Field.div_eq_mul_inv]

private theorem critical_fourier {M : Nat} (mp : 0<M) (χ : DirichletChar M) :
    dirichletL χ (-1)=listSum (fun j : Nat => χ j * (weight M (rep M j)/12)) (List.range M)/(M:Complex) := by
  classical
  have ne : (-1:Complex)≠1 := by intro eq; have e := congrArg re eq; change (-1:Real)=1 at e; grind only
  change (if 1<(-1:Complex).re then _ else if (-1:Complex)=1 then _ else _)=_
  rw [ite_eq_right (show ¬1<(-1:Complex).re by change ¬(1:Real)< -1; grind only),ite_eq_right ne]
  let rest (a : Nat) := listSum (fun k : Nat => if k=0 then (0:Complex) else
    additiveCharacter M ((k:Int)*(1-(a:Int))) * additiveLerch (additiveCharacter M k) (-1)) (List.range M)
  have mode (a : Nat) : rest a=modeSum M a := by
    apply listSum_congr_on; intro k hk
    by_cases z : k=0
    · simp only [ite_eq_left z]
    · rw [ite_eq_right z,ite_eq_right z,lerch_neg_one (additiveCharacter M (k:Int)) (fourierWave_norm _) (wave_ne mp z (List.mem_range.mp hk))]
  have zeroMode := lerch_neg_one (-1) (by rw [cNorm_neg,cNorm_one]) ne
  have eta : etaDenominator (-1)= -3 := by
    rw [etaDenominator,AddCommGroup.neg_neg,cpow_one_pos (by grind only)]; change 1-2*2=(-3:Complex); grind only
  have left : ¬0<(-1:Complex).re := by change ¬(0:Real)< -1; grind only
  change (listSum (fun j : Nat => χ j * (if 0<(-1:Complex).re then _ else
    ((-1-1)*(additiveLerch (-1) (-1) + etaDenominator (-1) * rest (rep M j)))/etaDenominator (-1)))
    (List.range M)/(M:Complex))/(-1-1)=_
  simp only [ite_eq_right left,eta,zeroMode]
  let f (j : Nat) := χ j * (weight M (rep M j)/12)
  have row (j : Nat) (hj : j∈List.range M) :
      χ (j:Int) * (((-1-1)*(((1-(-1:Complex))⁻¹)^2 + -3*rest (rep M j)))/ -3)= -2*f j := by
    have jm := List.mem_range.mp hj
    have range : 0<rep M j ∧ rep M j≤M := by unfold rep; split <;> omega
    have bern := weight_fourier range.1 range.2
    rw [mode]; dsimp only [f]; grind only [Field.div_eq_mul_inv]
  rw [listSum_congr_on row,listSum_scale]
  change (-2*listSum f (List.range M)/(M:Complex))/(-1-1)=listSum f (List.range M)/(M:Complex)
  grind only [Field.div_eq_mul_inv]

/-- The second Bernoulli polynomial x²−x+1/6. -/
noncomputable def bernoulliTwo (x : Complex) := x^2-x+1/6

/-- M Σχ(a) B₂(a/M), with the zero residue represented by M. -/
noncomputable def secondBernoulli {M : Nat} (χ : DirichletChar M) : Complex :=
  (M:Complex)*listSum (fun j : Nat => χ j * bernoulliTwo ((rep M j:Complex)/(M:Complex))) (List.range M)

/-- The analytic Dirichlet L-value at −1 for every character of positive
modulus, including imprimitive and principal characters. -/
theorem dirichletL_neg_one {M : Nat} (mp : 0<M) (χ : DirichletChar M) :
    dirichletL χ (-1)= -secondBernoulli χ/2 := by
  rw [critical_fourier mp,secondBernoulli]
  let b (j : Nat) := χ (j:Int)*bernoulliTwo ((rep M j:Complex)/(M:Complex))
  have inv := Field.mul_inv_cancel (scalar_ne mp)
  have term (j : Nat) : χ (j:Int)*(weight M (rep M j)/12)= (-((M:Complex)^2)/2)*b j := by
    dsimp [weight,b,bernoulliTwo]; grind only [Field.div_eq_mul_inv]
  rw [listSum_congr_on (fun j _ => term j),listSum_scale]
  change (-((M:Complex)^2)/2 * listSum b _)/(M:Complex) = -((M:Complex)*listSum b _)/2
  grind only [Field.div_eq_mul_inv]

private law five_prime : Near.IsPrime 5
noncomputable abbrev quadraticModFive := legendreChar 5 five_prime

/-- Each of the four nonzero residues enters with its actual character value. -/
private theorem five_rows (χ : DirichletChar 5) :
    dirichletL χ (-1)= ((-1)*(χ (1:Int)+χ 4)+11*(χ 2+χ 3))/60 := by
  have atZero := χ.zero_of_nonunit 0 (by decide)
  rw [critical_fourier (by decide : 0<5)]
  simp only [show List.range 5=[0,1,2,3,4] by decide,listSum]
  change (χ 0*(weight 5 5/12)+(χ 1*(weight 5 1/12)+(χ 2*(weight 5 2/12)+
    (χ 3*(weight 5 3/12)+(χ 4*(weight 5 4/12)+0)))))/5=_
  rw [atZero]; dsimp [weight]; grind only [Field.div_eq_mul_inv]

/-- The principal and primitive quadratic characters modulo five realize
the two Fourier rows of the cleared B₂ example. -/
theorem conductor_five_critical :
    dirichletL (1 : DirichletChar 5) (-1)=1/3 ∧
    quadraticModFive.IsPrimitive ∧ dirichletL quadraticModFive (-1)= -2/5 := by
  refine ⟨?_,legendreChar_isPrimitive five_prime (by decide),?_⟩
  · rw [five_rows]
    simp only [DirichletChar.one_apply,ite_eq_left (by decide : (1:Int).natAbs.Coprime 5),
      ite_eq_left (by decide : (2:Int).natAbs.Coprime 5),ite_eq_left (by decide : (3:Int).natAbs.Coprime 5),
      ite_eq_left (by decide : (4:Int).natAbs.Coprime 5)]
    grind only [Field.div_eq_mul_inv]
  · rw [five_rows]
    change ((-1)*((legendreSym 5 1:Complex)+(legendreSym 5 4:Complex))+
      11*((legendreSym 5 2:Complex)+(legendreSym 5 3:Complex)))/60=_
    rw [show legendreSym 5 1=1 by decide,show legendreSym 5 4=1 by decide,
      show legendreSym 5 2= -1 by decide,show legendreSym 5 3= -1 by decide,Ring.intCast_one,
      Ring.intCast_neg,Ring.intCast_one]
    grind only [Field.div_eq_mul_inv]

/-- At every odd prime, at least one of the two actual L-values has a
rational representative whose cleared value −30 L(−1) is a local unit. -/
theorem conductor_five_cleared_unit {ℓ : Nat} (hp : Near.IsPrime ℓ) (odd : 2<ℓ) :
    ∃ χ : DirichletChar 5, (χ=1 ∨ χ=quadraticModFive) ∧
      ∃ a : Rat, dirichletL χ (-1)=ofReal (Real.ofRat a) ∧ Kernel.Ledger.primeNorm ℓ (-30*a)=1 := by
  have h := Congruence.bernoulli_mod_five_unit hp odd
  change Kernel.Ledger.primeNorm ℓ _=1 ∨ Kernel.Ledger.primeNorm ℓ _=1 at h
  rcases h with h|h
  · refine ⟨1,.inl rfl,1/3,conductor_five_critical.1.trans ?_,?_⟩
    · rw [Real.ofRat_div,Field.div_eq_mul_inv,Field.div_eq_mul_inv,ofReal_mul,ofReal_inv]; rfl
    · rw [show (-30:Rat)*(1/3)=150*((1/5)*(1/5)-1/5+1/6)+150*((2/5)*(2/5)-2/5+1/6) by decide +kernel]; exact h
  · refine ⟨quadraticModFive,.inr rfl,-2/5,conductor_five_critical.2.2.trans ?_,?_⟩
    · rw [Real.ofRat_div,Field.div_eq_mul_inv,Field.div_eq_mul_inv,ofReal_mul,ofReal_inv]; rfl
    · rw [show (-30:Rat)*(-2/5)=150*((1/5)*(1/5)-1/5+1/6)-150*((2/5)*(2/5)-2/5+1/6) by decide +kernel]; exact h

/-- Powers in the group of Dirichlet characters at the fixed level. -/
def characterPower {M : Nat} (χ : DirichletChar M) : Nat → DirichletChar M
  | 0 => 1
  | n+1 => characterPower χ n * χ

theorem quadratic_five_square : quadraticModFive*quadraticModFive=1 := by
  apply DirichletChar.ext; intro n
  have c (r : Real) : conj (ofReal r)=ofReal r := by
    apply Complex.ext <;> simp only [conj,ofReal_re,ofReal_im] <;> grind only
  have real : conj (quadraticModFive n)=quadraticModFive n := c _
  simpa only [DirichletChar.mul_apply,real] using DirichletChar.mul_conjugate_self (by decide : 0<5) quadraticModFive n

/-- The parity of the exponent determines the character at the fixed level,
including exponent zero, whose character is principal modulo five. -/
theorem quadratic_five_parity (n : Nat) :
    characterPower quadraticModFive n = if n%2=0 then 1 else quadraticModFive := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [characterPower,ih]
    by_cases e : n%2=0
    · rw [ite_eq_left e,ite_eq_right (by omega : ¬(n+1)%2=0)]
      apply DirichletChar.ext; intro a
      by_cases h : a.natAbs.Coprime 5
      · rw [DirichletChar.mul_apply,DirichletChar.one_apply,ite_eq_left h,Semiring.one_mul]
      · rw [DirichletChar.mul_apply,quadraticModFive.zero_of_nonunit a h,Semiring.mul_zero]
    · rw [ite_eq_right e,ite_eq_left (by omega : (n+1)%2=0),quadratic_five_square]

/-- One primitive twist supplies local units for all powers simultaneously at
this critical index and every prime ℓ>5. The argument uses its two exact
L-values at the fixed level five. -/
theorem conductor_five_all_powers {ℓ : Nat} (hp : Near.IsPrime ℓ) (large : 5<ℓ) (n : Nat) :
    ∃ a : Rat, dirichletL (characterPower quadraticModFive n) (-1)=ofReal (Real.ofRat a) ∧
      Kernel.Ledger.primeNorm ℓ a=1 := by
  have quadratic_five_powers (n : Nat) :
      characterPower quadraticModFive n=1 ∨ characterPower quadraticModFive n=quadraticModFive := by
    rw [quadratic_five_parity]; split <;> simp
  let v := Kernel.Ledger.padicNorm ℓ hp
  have unit (m : Nat) (pos : 0<m) (small : m<ℓ) : v.norm (m:Rat)=1 := by
    change Kernel.Ledger.primeNorm ℓ ((m:Int):Rat)=1
    rw [Kernel.Ledger.primeNorm_intCast (by omega),Kernel.Ledger.padicValInt,Int.natAbs_natCast,
      Kernel.Ledger.padicValNat_of_not_dvd (fun d => Nat.not_le_of_lt small (Nat.le_of_dvd pos d))]
    simp [Field.inv_one]
  rcases quadratic_five_powers n with e|e <;> rw [e]
  · refine ⟨1/3,conductor_five_critical.1.trans ?_,?_⟩
    · rw [Real.ofRat_div,Field.div_eq_mul_inv,Field.div_eq_mul_inv,ofReal_mul,ofReal_inv]; rfl
    · change v.norm ((1:Rat)/3)=1
      rw [v.norm_div,v.norm_one]; change 1/v.norm ((3:Nat):Rat)=1
      rw [unit 3 (by decide) (by omega)]; decide +kernel
  · refine ⟨-2/5,conductor_five_critical.2.2.trans ?_,?_⟩
    · rw [Real.ofRat_div,Field.div_eq_mul_inv,Field.div_eq_mul_inv,ofReal_mul,ofReal_inv]; rfl
    · change v.norm ((-2:Rat)/5)=1
      rw [v.norm_div,v.norm_neg]; change v.norm ((2:Nat):Rat)/v.norm ((5:Nat):Rat)=1
      rw [unit 2 (by decide) (by omega),unit 5 (by decide) large]; decide +kernel

/-- Rational representative of 1/L(−1,θⁿ) at the fixed level five. -/
def fiveReciprocal (n : Nat) : Rat := if n%2=0 then 3 else -5/2

theorem conductor_five_reciprocal (n : Nat) :
    (dirichletL (characterPower quadraticModFive n) (-1))⁻¹=ofReal (Real.ofRat (fiveReciprocal n)) := by
  rw [quadratic_five_parity,fiveReciprocal]
  by_cases e : n%2=0
  · rw [ite_eq_left e,ite_eq_left e,conductor_five_critical.1,Field.div_eq_mul_inv,Semiring.one_mul,Field.inv_inv]; rfl
  · rw [ite_eq_right e,ite_eq_right e,conductor_five_critical.2.2,Real.ofRat_div,
      Field.div_eq_mul_inv,Field.div_eq_mul_inv,ofReal_mul,ofReal_inv]
    change ((-2:Complex)*5⁻¹)⁻¹= -5*2⁻¹
    rw [Field.inv_mul,Field.inv_inv,Field.inv_neg]; grind only

private theorem distinct_prime_norm {p q : Nat} (hp : Near.IsPrime p) (hq : Near.IsPrime q) (diff : p≠q) :
    Kernel.Ledger.primeNorm p (q:Rat)=1 := by
  change Kernel.Ledger.primeNorm p ((q:Int):Rat)=1
  have pp := hp.1; have qp := hq.1
  rw [Kernel.Ledger.primeNorm_intCast (by omega),Kernel.Ledger.padicValInt,Int.natAbs_natCast,
    Kernel.Ledger.padicValNat_of_not_dvd (fun h => (hq.2 p h).elim (by omega) diff)]
  simp [Field.inv_one]

/-- Exact untruncated reciprocal norm, including the norm-decreasing factors
at three for even powers and at five for odd powers. -/
theorem five_reciprocal_norm {p : Nat} (hp : Near.IsPrime p) (n : Nat) :
    Kernel.Ledger.primeNorm p (fiveReciprocal n) =
      if n%2=0 then (if p=3 then 1/3 else 1)
      else if p=2 then 2 else if p=5 then 1/5 else 1 := by
  rw [fiveReciprocal]; split
  · by_cases eq : p=3
    · subst p; decide +kernel
    · rw [ite_eq_right eq]; exact distinct_prime_norm hp (q:=3) (by decide) eq
  · by_cases two : p=2
    · subst p; decide +kernel
    by_cases five : p=5
    · subst p; decide +kernel
    rw [ite_eq_right two,ite_eq_right five]
    let v := Kernel.Ledger.padicNorm p hp
    change v.norm ((-5:Rat)/2)=1
    rw [v.norm_div,v.norm_neg]
    change Kernel.Ledger.primeNorm p ((5:Nat):Rat)/Kernel.Ledger.primeNorm p ((2:Nat):Rat)=1
    rw [distinct_prime_norm hp five_prime five,distinct_prime_norm hp (by decide : Near.IsPrime 2) two]
    decide +kernel

/-- The least local multiplier ≥1 simultaneously bounding the reciprocal
norms for a finite family. Empty families have multiplier one. -/
def fiveFamilyMultiplier (p : Nat) : List Nat → Rat
  | [] => 1
  | n::ns => max (Kernel.Ledger.primeNorm p (fiveReciprocal n)) (fiveFamilyMultiplier p ns)

/-- The shared bound is exactly two at the dyadic prime when some exponent
is odd, and one at all other places. Repeated powers incur no further charge. -/
theorem five_family_multiplier {p : Nat} (hp : Near.IsPrime p) (ns : List Nat) :
    fiveFamilyMultiplier p ns = if p=2 ∧ ns.any (fun n => n%2 == 1) then 2 else 1 := by
  induction ns with
  | nil => simp [fiveFamilyMultiplier]
  | cons n ns ih =>
    rw [fiveFamilyMultiplier,ih,five_reciprocal_norm hp]
    simp only [List.any_cons,Bool.or_eq_true,beq_iff_eq]
    by_cases odd : n%2=1 <;> by_cases two : p=2 <;> by_cases tail : ns.any (fun i => i%2 == 1)=true <;>
      simp only [odd,two,tail,show (n%2=0) ↔ ¬(n%2=1) by omega,not_false_eq_true,
        true_or,false_or,or_true,true_and,false_and,and_true,ite_true,ite_false] <;>
      repeat' first | rfl | split
    all_goals decide +kernel

/-- The multiplier is an upper bound for every indicated power. -/
theorem five_family_dominates {p n : Nat} (ns : List Nat) (h : n∈ns) :
    Kernel.Ledger.primeNorm p (fiveReciprocal n)≤fiveFamilyMultiplier p ns := by
  induction ns with
  | nil => simp at h
  | cons a ns ih =>
    rw [fiveFamilyMultiplier,Rat.max_def]
    rcases List.mem_cons.mp h with rfl|h
    · split <;> grind only
    · have := ih h; split <;> grind only

/-- Minimality among nonnegative log budgets: a multiplier bounds the
family exactly when it bounds one and every individual reciprocal norm. -/
theorem five_family_le_iff (p : Nat) (ns : List Nat) (C : Rat) :
    fiveFamilyMultiplier p ns≤C ↔ 1≤C ∧ ∀ n∈ns, Kernel.Ledger.primeNorm p (fiveReciprocal n)≤C := by
  induction ns with
  | nil => simp [fiveFamilyMultiplier]
  | cons n ns ih =>
    rw [fiveFamilyMultiplier,Rat.max_def]
    have both : (if Kernel.Ledger.primeNorm p (fiveReciprocal n)≤fiveFamilyMultiplier p ns then
        fiveFamilyMultiplier p ns else Kernel.Ledger.primeNorm p (fiveReciprocal n))≤C ↔
        Kernel.Ledger.primeNorm p (fiveReciprocal n)≤C ∧ fiveFamilyMultiplier p ns≤C := by split <;> grind only
    rw [both,ih,List.forall_mem_cons]; grind only

/-- Summing the optimal common log loss over any list of distinct finite
prime places counts the dyadic place exactly once. Including 2 recovers the
entire finite-place loss, because every omitted prime has multiplier one. -/
theorem five_family_log_loss (powers ps : List Nat) (nd : ps.Nodup) (prime : ∀ p∈ps, Near.IsPrime p) :
    listSum (fun p => Real.log (Real.ofRat (fiveFamilyMultiplier p powers))) ps =
      if 2∈ps ∧ powers.any (fun n => n%2 == 1) then Real.log 2 else 0 := by
  induction ps with
  | nil => simp [listSum]
  | cons p ps ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [listSum,ih tail (fun q h => prime q (.tail _ h)),five_family_multiplier (prime p (.head _))]
    by_cases odd : powers.any (fun n => n%2 == 1)=true
    · by_cases eq : p=2
      · subst p; simp [odd,fresh,Semiring.add_zero]; rfl
      · simp [odd,eq,Ne.symm eq,Real.log_one,AddCommMonoid.zero_add]
    · simp [odd,Real.log_one,Semiring.add_zero]

/-- The same primitive character works throughout the family, with sharp
global finite budget log 2 as soon as an odd power occurs, and zero otherwise. -/
theorem conductor_five_global_budget (powers : List Nat) :
    quadraticModFive.IsPrimitive ∧
    (∀ n∈powers, (dirichletL (characterPower quadraticModFive n) (-1))⁻¹ =
      ofReal (Real.ofRat (fiveReciprocal n))) ∧
    (∀ p, Near.IsPrime p → ∀ n∈powers, Kernel.Ledger.primeNorm p (fiveReciprocal n)≤fiveFamilyMultiplier p powers) ∧
    (∀ ps : List Nat, ps.Nodup → (∀ p∈ps, Near.IsPrime p) → 2∈ps →
      listSum (fun p => Real.log (Real.ofRat (fiveFamilyMultiplier p powers))) ps =
      if powers.any (fun n => n%2 == 1) then Real.log 2 else 0) := by
  refine ⟨conductor_five_critical.2.1,fun n _ => conductor_five_reciprocal n,
    fun _ _ _ h => five_family_dominates powers h,?_⟩
  intro ps nd prime two
  rw [five_family_log_loss powers ps nd prime]; simp [two]

#print axioms conductor_five_global_budget

#print axioms conductor_five_all_powers

#print axioms dirichletL_neg_one
#print axioms conductor_five_cleared_unit
end RH.GRH.Bernoulli
