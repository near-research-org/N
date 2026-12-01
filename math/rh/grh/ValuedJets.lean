import grh.JetDegrees
import grh.RealComplex

/-! Signed determinant jets with coefficients in an arbitrary ultrametric
field. Diagonal substitutions act on genuine multi-index coefficients. -/
set_option autoImplicit false
namespace RH.GRH.JetDivisibility

open Lean.Grind Kernel.Ledger Kernel.Operators Std
attribute [local instance] Semiring.natCast Ring.intCast Max.leftLeaningOfLE
universe u v
variable {K : Type u} [Field K] {F : Type v} [Kernel.Scalar F]

abbrev MultiIndex := List (Nat × Nat)

def valuedJet (A : Operator) (series : MultiIndex → K) : K :=
  listSum (fun (c,w) => (c:K)*(multiFactorial (orders w):K)*series (orders w)) A

def wordFactor (x : Nat → K) (w : Word) : K := (w.map x).prod

def monomialFactor (x : Nat → K) (α : MultiIndex) : K :=
  (α.map fun j => (x j.1)^j.2).prod

/-- The coefficient of multidegree α in Θ(x₁X₁,x₂X₂,…). -/
def diagonalSeries (x : Nat → K) (series : MultiIndex → K) (α : MultiIndex) : K :=
  monomialFactor x α*series α

private theorem factor_append (x : Nat → K) (u w : Word) : wordFactor x (u++w)=wordFactor x u*wordFactor x w := by
  induction u with
  | nil => change _=1*_; rw [Semiring.one_mul]; rfl
  | cons i u ih =>
    change x i*wordFactor x (u++w)=(x i*wordFactor x u)*wordFactor x w
    rw [ih,Semiring.mul_assoc]

private def supportFactor (x : Nat → K) (w support : List Nat) : K :=
  (support.map fun i => (x i)^(w.count i)).prod

private theorem support_cons (x : Nat → K) (w : Word) (i : Nat) (L : List Nat) (nd : L.Nodup) :
    supportFactor x (i::w) L=(if i∈L then x i else 1)*supportFactor x w L := by
  induction L with
  | nil => change 1=(if i∈([]:List Nat) then x i else 1)*1; simp [Semiring.mul_one]
  | cons a L ih =>
    have pair := List.nodup_cons.mp nd
    change (x a)^((i::w).count a)*supportFactor x (i::w) L=
      (if i∈a::L then x i else 1)*((x a)^(w.count a)*supportFactor x w L)
    rw [ih pair.2]
    by_cases e : i=a
    · subst a; simp only [List.count_cons_self,Semiring.pow_succ,ite_eq_right pair.1,
        ite_eq_left (List.mem_cons_self ..),Semiring.one_mul]; grind only
    · rw [List.count_cons_of_ne e]
      simp only [List.mem_cons,e,false_or]; grind only

private theorem support_factor_eq (x : Nat → K) (w L : List Nat) (nd : L.Nodup) (cover : w⊆L) :
    supportFactor x w L=wordFactor x w := by
  induction w with
  | nil =>
    unfold supportFactor
    simp only [List.count_nil,Semiring.pow_zero]
    induction L with
    | nil => rfl
    | cons a L ih =>
      change 1*(List.map (fun _ : Nat => (1:K)) L).prod=1
      rw [Semiring.one_mul]; exact ih (List.nodup_cons.mp nd).2 (by simp)
  | cons i w ih =>
    rw [support_cons _ _ _ _ nd,ite_eq_left (cover (List.mem_cons_self ..)),ih (fun _ h => cover (List.mem_cons_of_mem _ h))]
    rfl

theorem monomialFactor_orders (x : Nat → K) (w : Word) : monomialFactor x (orders w)=wordFactor x w := by
  unfold monomialFactor orders
  simp only [List.map_map,Function.comp_def]
  exact support_factor_eq _ _ _ (support_nodup _) (fun i hi =>
    List.mem_eraseDups.mpr ((List.mergeSort_perm w _).mem_iff.mpr hi))

/-- Scalar weight shared by all signed terms of a product of minors when
each entry weight is a row factor times a column factor. -/
def schurFactor (r c : Nat → K) (minors : List (List Nat × List Nat)) : K :=
  (minors.map fun m => wordFactor r m.1*wordFactor c m.2).prod

private theorem erase_factor (c : Nat → K) (cols : List Nat) (k j : Nat) (hm : cols[k]?=some j) :
    c j*wordFactor c (cols.eraseIdx k)=wordFactor c cols := by
  induction cols generalizing k with
  | nil => simp at hm
  | cons h t ih =>
    cases k with
    | zero => simp at hm; subst j; rfl
    | succ k =>
      have end' := ih k (by simpa using hm)
      change c j*(c h*wordFactor c (t.eraseIdx k)) = c h*wordFactor c t
      grind only

private theorem minor_word_factor (entry : Nat → Nat → Nat) (weight r c : Nat → K)
    (separable : ∀ i j, weight (entry i j)=r i*c j) (rows cols : List Nat) :
    ∀ t ∈ minorTerms entry rows cols, wordFactor weight t.2=wordFactor r rows*wordFactor c cols := by
  induction rows generalizing cols with
  | nil =>
    cases cols with
    | nil => intro t h; simp [minorTerms] at h; subst t; change (1:K)=1*1; grind only
    | cons j js => simp [minorTerms]
  | cons i rs ih =>
    intro t ht
    obtain ⟨⟨j,k⟩,jk,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨⟨a,w⟩,hw,eq⟩ := List.mem_map.mp h
    subst t
    change weight (entry i j)*wordFactor weight w=(r i*wordFactor r rs)*wordFactor c cols
    have rest := ih (cols.eraseIdx k) (a,w) hw
    have head := erase_factor c cols k j (List.mk_mem_zipIdx_iff_getElem?.mp jk)
    rw [separable,rest]
    grind only

theorem schur_word_factor (entry : Nat → Nat → Nat) (weight r c : Nat → K)
    (separable : ∀ i j, weight (entry i j)=r i*c j) (minors : List (List Nat × List Nat)) :
    ∀ t ∈ schurOperator entry minors, wordFactor weight t.2=schurFactor r c minors := by
  induction minors with
  | nil =>
    intro t h; simp [schurOperator] at h; subst t; rfl
  | cons m ms ih =>
    intro t ht
    obtain ⟨⟨a,u⟩,hu,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨⟨b,w⟩,hw,e⟩ := List.mem_map.mp h
    subst t
    change wordFactor weight (u++w)=(wordFactor r m.1*wordFactor c m.2)*schurFactor r c ms
    rw [factor_append,minor_word_factor entry weight r c separable m.1 m.2 (a,u) hu,ih (b,w) hw]

theorem schur_diagonal_substitution (entry : Nat → Nat → Nat) (weight r c : Nat → K)
    (separable : ∀ i j, weight (entry i j)=r i*c j) (minors : List (List Nat × List Nat))
    (series : MultiIndex → K) :
    valuedJet (schurOperator entry minors) (diagonalSeries weight series)=
      schurFactor r c minors*valuedJet (schurOperator entry minors) series := by
  unfold valuedJet
  rw [←listSum_scale]
  apply listSum_congr_on
  rintro ⟨a,w⟩ hw
  change (a:K)*_*(monomialFactor weight (orders w)*series (orders w))=_
  rw [monomialFactor_orders,schur_word_factor entry weight r c separable minors (a,w) hw]
  grind only


/-- A common prime power dividing the integer multi-factorial bounds its
image even in positive characteristic, where the image can vanish. -/
theorem valued_multiFactorial_le (v : UltrametricNorm K F) (p s E : Nat) (hp : Near.IsPrime p)
    (α : MultiIndex) (hE : E≤factorialGain p s α) :
    v.norm (multiFactorial α : K)≤v.norm (p:K)^E := by
  obtain ⟨m,hm⟩ := Nat.dvd_trans (Nat.pow_dvd_pow p hE) (gain_dvd_multiFactorial p s hp α)
  rw [hm,Semiring.natCast_mul,Semiring.natCast_pow,v.norm_mul]
  have h := OrderedRing.mul_le_mul_of_nonneg_left (v.norm_nat_le_one m) (v.norm_nonneg ((p:K)^E))
  simpa only [Semiring.mul_one,v.norm_pow] using h

private theorem jet_estimate (v : UltrametricNorm K F) (A : Operator) (series : MultiIndex → K)
    (G H : F) (gn : 0≤G) (hn : 0≤H)
    (gain : ∀ t∈A, v.norm (multiFactorial (orders t.2):K)≤G)
    (bounded : ∀ t∈A, v.norm (series (orders t.2))≤H) : v.norm (valuedJet A series)≤G*H := by
  induction A with
  | nil => change v.norm 0≤_; rw [v.norm_zero]; exact OrderedRing.mul_nonneg gn hn
  | cons t ts ih =>
    obtain ⟨c,w⟩ := t
    apply le_trans (v.norm_add_le_max ..)
    apply max_le_iff.mpr
    refine ⟨?_,ih (fun t ht => gain t (List.mem_cons_of_mem _ ht)) (fun t ht => bounded t (List.mem_cons_of_mem _ ht))⟩
    have coeff := bounded (c,w) (List.mem_cons_self ..)
    have fac := gain (c,w) (List.mem_cons_self ..)
    change v.norm (series (orders w))≤H at coeff
    change v.norm (multiFactorial (orders w):K)≤G at fac
    change v.norm ((c:K)*(multiFactorial (orders w):K)*series (orders w))≤G*H
    rw [v.norm_mul,v.norm_mul]
    have a := OrderedRing.mul_le_mul_of_nonneg_right (v.norm_int_le_one c) (v.norm_nonneg (multiFactorial (orders w):K))
    rw [Semiring.one_mul] at a
    exact le_trans (OrderedRing.mul_le_mul_of_nonneg_right (le_trans a fac) (v.norm_nonneg _))
      (OrderedRing.mul_le_mul_of_nonneg_left coeff gn)

/-- The gain and the coefficient bound multiply. No integrality, nonzero
jet, or characteristic-zero assumption on the coefficient field is required. -/
theorem valuedJet_le (v : UltrametricNorm K F) (p s E : Nat) (hp : Near.IsPrime p) (A : Operator)
    (series : MultiIndex → K) (H : F) (hn : 0≤H)
    (gain : ∀ t ∈ A, E≤factorialGain p s (orders t.2))
    (bound : ∀ t ∈ A, v.norm (series (orders t.2))≤H) :
    v.norm (valuedJet A series)≤v.norm (p:K)^E*H :=
  jet_estimate v A series _ H (v.norm_pow (p:K) E ▸ v.norm_nonneg ((p:K)^E)) hn
    (fun t h => valued_multiFactorial_le v p s E hp _ (gain t h)) bound

/-- Division by the common determinant weight gives exactly the
denominator loss at a chosen diagonal substitution. -/
theorem norm_schurJet_diagonal (v : UltrametricNorm K F) (p s E : Nat) (hp : Near.IsPrime p)
    (entry : Nat → Nat → Nat) (weight r c : Nat → K) (separable : ∀ i j, weight (entry i j)=r i*c j)
    (minors : List (List Nat × List Nat)) (series : MultiIndex → K) (H T : F) (hn : 0≤H) (tp : 0<T)
    (paid : T≤v.norm (schurFactor r c minors))
    (gain : ∀ t∈schurOperator entry minors, E≤factorialGain p s (orders t.2))
    (coefficients : ∀ t∈schurOperator entry minors, v.norm (diagonalSeries weight series (orders t.2))≤H) :
    v.norm (valuedJet (schurOperator entry minors) series)≤(v.norm (p:K)^E*H)/T := by
  have upper := valuedJet_le v p s E hp _ _ H hn gain coefficients
  rw [schur_diagonal_substitution entry weight r c separable minors series,v.norm_mul] at upper
  have lower := OrderedRing.mul_le_mul_of_nonneg_right paid (v.norm_nonneg (valuedJet (schurOperator entry minors) series))
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right tp).mp
  rw [Field.div_mul_cancel (Preorder.ne_of_gt tp),CommSemiring.mul_comm]
  exact le_trans lower upper

private theorem inverse_normalization {p : Nat} (pp : 0<(p:Real)) (j : Nat) :
    (p:Real)⁻¹^j=(p:Real)^(-(j:Real)) := by
  rw [Real.rpow_of_pos pp,show -(j:Real)*Real.log p= -((j:Real)*Real.log p) by grind only,
    Real.exp_neg,←Real.rpow_of_pos pp,Real.rpow_natCast pp]
  induction j with
  | zero => simp only [Semiring.pow_zero,Field.inv_one]
  | succ j ih => rw [Semiring.pow_succ,Semiring.pow_succ,Field.inv_mul,ih]

private theorem real_factorial_bound (v : UltrametricNorm K Real) (p s B V : Nat) (hp : Near.IsPrime p)
    (normP : v.norm (p:K)=(p:Real)⁻¹) (α : MultiIndex) (degree : (α.map Prod.snd).sum=B)
    (rankBound : α.length≤V) (digits : ∀ j∈α, j.2<p^s) :
    v.norm (multiFactorial α:K)≤(p:Real)^((V:Real)*(s:Real)-(B:Real)/((p:Real)-1)) := by
  let g := factorialGain p s α
  have pp : (1:Real)<(p:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_lt_natCast.mpr hp.1)
  have pos : (0:Real)<(p:Real) := by grind only
  have D := order_bound hp.1 s α digits
  rw [degree] at D
  have ub : B≤(p-1)*(g+V*s) := Nat.le_trans D (Nat.mul_le_mul_left (p-1)
    (Nat.add_le_add_left (Nat.mul_le_mul_right s rankBound) g))
  have castD : (B:Real)≤((p:Real)-1)*((g:Real)+(V:Real)*(s:Real)) := by
    have e := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr ub)
    change (B:Real)≤(((p-1)*(g+V*s):Nat):Real) at e
    rw [Semiring.natCast_mul,Semiring.natCast_add,Semiring.natCast_mul] at e
    have diff : (((p-1:Nat):Real)+1)=(p:Real) := by
      rw [←Semiring.natCast_succ]; congr 1; have := hp.1; omega
    grind only
  have dpos : 0<(p:Real)-1 := by grind only
  have divD : (B:Real)/((p:Real)-1)≤(g:Real)+(V:Real)*(s:Real) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right dpos).mp
    rw [Field.div_mul_cancel (Preorder.ne_of_gt dpos),CommSemiring.mul_comm]
    exact castD
  have fact := valued_multiFactorial_le v p s g hp α (le_refl _)
  rw [normP,inverse_normalization pos] at fact
  exact le_trans fact (Real.rpow_mono_exponent (le_of_lt pp) (by grind only))

/-- The real-exponent estimate keeps the full B/(p−1) factorial gain.
The coefficient bound concerns the substituted series, while the lower
bound concerns only the common product of its row and column factors. -/
theorem real_schurJet_bound (v : UltrametricNorm K Real) (p s B V : Nat) (hp : Near.IsPrime p)
    (normP : v.norm (p:K)=(p:Real)⁻¹)
    (entry : Nat → Nat → Nat) (weight r c : Nat → K) (separable : ∀ i j, weight (entry i j)=r i*c j)
    (minors : List (List Nat × List Nat)) (series : MultiIndex → K)
    (H ρ ω coupling charge : Real) (hn : 0≤H)
    (paid : (p:Real)^(ω*coupling-ρ*(B:Real)-charge)≤v.norm (schurFactor r c minors))
    (shape : ∀ t∈schurOperator entry minors, ((orders t.2).map Prod.snd).sum=B ∧
      (orders t.2).length≤V ∧ ∀ j∈orders t.2, j.2<p^s)
    (bounded : ∀ t∈schurOperator entry minors, v.norm (diagonalSeries weight series (orders t.2))≤H) :
    v.norm (valuedJet (schurOperator entry minors) series) ≤
      (p:Real)^(charge-((1/((p:Real)-1)-ρ)*(B:Real)+ω*coupling-(V:Real)*(s:Real)))*H := by
  have pp : 0<(p:Real) := (Real.ofRat_lt_ofRat 0 (p:Rat)).mpr (Rat.natCast_pos.mpr (by have := hp.1; omega))
  have sz := jet_estimate v _ _ _ _ (le_of_lt (Real.rpow_pos pp _)) hn
    (fun t h => real_factorial_bound v p s B V hp normP _ (shape t h).1 (shape t h).2.1 (shape t h).2.2) bounded
  rw [schur_diagonal_substitution entry weight r c separable minors series,v.norm_mul] at sz
  have low := OrderedRing.mul_le_mul_of_nonneg_right paid (v.norm_nonneg (valuedJet (schurOperator entry minors) series))
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (Real.rpow_pos pp (ω*coupling-ρ*(B:Real)-charge))).mp
  rw [←Semiring.mul_assoc,←Real.rpow_add pp]
  have ex : ω*coupling-ρ*(B:Real)-charge+(charge-((1/((p:Real)-1)-ρ)*(B:Real)+ω*coupling-(V:Real)*(s:Real))) =
      (V:Real)*(s:Real)-(B:Real)/((p:Real)-1) := by simp only [Field.div_eq_mul_inv]; grind only
  rw [ex]
  exact le_trans low sz


/-- Total p-charge of the row and column occurrences in the given minors. -/
def boxCharge (a b : Nat → Nat) (ms : List (List Nat × List Nat)) :=
  (ms.map fun m => (m.1.map a).sum+(m.2.map b).sum).sum

private theorem weighted_word (u π : K) (a : Nat → Nat) (r : Nat → K) (w : Word) :
    wordFactor (fun i => u*π^(a i)*r i) w=u^w.length*π^(w.map a).sum*wordFactor r w := by
  induction w with
  | nil => simp [wordFactor,Semiring.pow_zero,Semiring.one_mul]
  | cons i w ih =>
    change (u*π^(a i)*r i)*wordFactor (fun j => u*π^(a j)*r j) w =
      u^(w.length+1)*π^(a i+(w.map a).sum)*(r i*wordFactor r w)
    rw [ih,Semiring.pow_succ,Semiring.pow_add]
    grind only

/-- The scalar, determinant weights, and variable-dependent row and column
charges of each signed term all factor before taking a norm. -/
theorem charged_schurFactor (u π : K) (a b : Nat → Nat) (r c : Nat → K) (ms : List (List Nat × List Nat)) :
    schurFactor (fun i => u*π^(a i)*r i) (fun j => π^(b j)*c j) ms =
      u^(boxCount ms)*π^(boxCharge a b ms)*schurFactor r c ms := by
  induction ms with
  | nil => simp [schurFactor,boxCount,boxCharge,Semiring.pow_zero,Semiring.one_mul]
  | cons m ms ih =>
    have col := weighted_word (1:K) π b c m.2
    simp only [Semiring.one_mul,Semiring.one_pow] at col
    change (wordFactor (fun i => u*π^(a i)*r i) m.1*wordFactor (fun j => π^(b j)*c j) m.2)*
      schurFactor _ _ ms=u^(m.1.length+boxCount ms)*
      π^(((m.1.map a).sum+(m.2.map b).sum)+boxCharge a b ms)*
      ((wordFactor r m.1*wordFactor c m.2)*schurFactor r c ms)
    rw [weighted_word,col,ih,Semiring.pow_add,Semiring.pow_add,Semiring.pow_add]
    grind only

/-- Floor logarithm to base p for p>1, with value zero at B=0. -/
def floorLogPrime (p : Nat) (hp : 1<p) (B : Nat) : Nat :=
  if _h : B<p then 0 else floorLogPrime p hp (B/p)+1
termination_by B
decreasing_by exact Nat.div_lt_self (by omega) hp

theorem box_lt_digit_cutoff (p B : Nat) (hp : 1<p) : B<p^(floorLogPrime p hp B+1) := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    rw [floorLogPrime]
    split
    · simpa only [Nat.zero_add,Nat.pow_one] using ‹B<p›
    · rw [Nat.pow_succ]
      apply (Nat.div_lt_iff_lt_mul (by omega)).mp
      exact ih _ (Nat.div_lt_self (by omega) hp)

/-- Uniform boundedness of substituted Taylor coefficients through degree B.
This input contains no differential operator, factorial or conclusion about a jet. -/
def BoundedThrough (v : UltrametricNorm K F) (B : Nat) (H : F) (series : MultiIndex → K) : Prop :=
  ∀ α, (α.map Prod.snd).sum≤B → v.norm (series α)≤H

/-- An actual common denominator in the coefficient field can be used
in place of a numerical coefficient bound. -/
theorem bounded_of_common_denominator (v : UltrametricNorm K F) (B : Nat) (d : K) (nz : d≠0)
    (series : MultiIndex → K) (integral : BoundedThrough v B 1 (fun α => d*series α)) :
    BoundedThrough v B (v.norm d⁻¹) series := by
  intro α h
  have H := integral α h
  change v.norm (d*series α)≤1 at H
  have m := OrderedRing.mul_le_mul_of_nonneg_left H (v.norm_nonneg d⁻¹)
  rw [←v.norm_mul,←Semiring.mul_assoc,Field.inv_mul_cancel nz,Semiring.one_mul,Semiring.mul_one] at m
  exact m

/-- The diagonal-frame estimate in the original real exponents. Uniform
integrality on a substituted null cone corresponds to H=1. The remaining
frame input is its determinant lower bound and the independent proof that
the indicated substituted coefficients satisfy the chosen bound. -/
theorem norm_charged_schurJet (v : UltrametricNorm K Real) (p V : Nat) (hp : Near.IsPrime p)
    (normP : v.norm (p:K)=(p:Real)⁻¹) (u : K) (ρ ω coupling : Real)
    (uniformizer : v.norm u=(p:Real)^(-ρ))
    (entry : Nat → Nat → Nat) (weight r c : Nat → K) (a b : Nat → Nat)
    (ms : List (List Nat × List Nat)) (series : MultiIndex → K) (H : Real) (hn : 0≤H)
    (separable : ∀ i j, weight (entry i j)=(u*(p:K)^(a i)*r i)*((p:K)^(b j)*c j))
    (indices : ∀ m∈ms, ∀ i∈m.1, ∀ j∈m.2, entry i j<V)
    (determinants : (p:Real)^(ω*coupling)≤v.norm (schurFactor r c ms))
    (coefficients : BoundedThrough v (boxCount ms) H (diagonalSeries weight series)) :
    v.norm (valuedJet (schurOperator entry ms) series)≤
      (p:Real)^((boxCharge a b ms:Real)-((1/((p:Real)-1)-ρ)*(boxCount ms:Real)+ω*coupling-
        (V:Real)*((floorLogPrime p hp.1 (boxCount ms)+1:Nat):Real)))*H := by
  let B := boxCount ms
  let m := boxCharge a b ms
  let s := floorLogPrime p hp.1 B+1
  have pp : 0<(p:Real) := (Real.ofRat_lt_ofRat 0 (p:Rat)).mpr (Rat.natCast_pos.mpr (by have := hp.1; omega))
  apply real_schurJet_bound v p s B V hp normP entry weight _ _ separable ms series H ρ ω coupling m hn
  · rw [charged_schurFactor,v.norm_mul,v.norm_mul,v.norm_pow,v.norm_pow,uniformizer,normP,inverse_normalization pp]
    change (p:Real)^(ω*coupling-ρ*(B:Real)-(m:Real))≤((p:Real)^(-ρ))^B*(p:Real)^(-(m:Real))*_
    rw [←Real.rpow_natCast (Real.rpow_pos pp _),←Real.rpow_mul pp,←Real.rpow_add pp]
    rw [show ω*coupling-ρ*(B:Real)-(m:Real) = (-ρ*(B:Real)+ -(m:Real))+ω*coupling by grind only,
      Real.rpow_add pp]
    exact OrderedRing.mul_le_mul_of_nonneg_left determinants (le_of_lt (Real.rpow_pos pp _))
  · intro t ht
    obtain ⟨d,h,x⟩ := schur_shape entry ms V indices t ht
    exact ⟨d,h,fun j hj => Nat.lt_of_le_of_lt (x j hj) (box_lt_digit_cutoff p B hp.1)⟩
  · intro t ht
    exact coefficients _ (Nat.le_of_eq (schur_shape entry ms V indices t ht).1)

end RH.GRH.JetDivisibility
