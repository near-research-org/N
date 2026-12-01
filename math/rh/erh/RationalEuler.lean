import erh.CubicPrimeIdeals
import erh.EulerConvergence
import grh.LFunctions

/-! The rational Euler product in the cubic induction is the Phase 1
pole-removed Riemann zeta function. -/
set_option autoImplicit false

namespace RH.ERH.CubicEuler

open RH.GRH RH.GRH.Complex Lean.Grind Std
open Kernel.Operators (listSum listSum_append)

private theorem oneChar (n : Nat) : (1:DirichletChar 1) (n:Int)=1 :=
  ite_eq_left (Nat.coprime_one_right _)

private noncomputable def sieveCoeff (N n : Nat) : Complex := open Classical in
  if ∀ p ∈ primesBelow N, ¬p ∣ n then (1:DirichletChar 1) (n:Int) else 0

private noncomputable def sieveTerm (s : Complex) (N : Nat) :=
  dirichletTerm (sieveCoeff N) s

private noncomputable def unsieved (s : Complex) (N : Nat) :=
  ((primesBelow N).map fun p => eulerFactor (1:DirichletChar 1) p s).prod*riemannZeta s

private theorem sieve_hasSum {s : Complex} (hs : 1<s.re) (N : Nat) :
    HasSum (sieveTerm s N) (unsieved s N) := by
  have all : LSeriesHasSum (fun n : Nat => (1:DirichletChar 1) (n:Int)) s (riemannZeta s) := by
    rw [riemannZeta,dirichletL_eq_dirichletSeries _ hs]
    exact LSeriesHasSum.of_abs (absolute_dirichletSeries (C:=1)
      (fun n _ => DirichletChar.norm_le_one (by decide : 0<1) _ (n:Int)) hs)
  exact all.sievePrimes _ _ (primesBelow_nodup N) (fun _ h => (mem_primesBelow.mp h).2)

private theorem sieve_zero_index (s : Complex) (N : Nat) : sieveTerm s N 0=1 := by
  have one : ∀ p∈primesBelow N, ¬p∣1 := by
    intro p hp dv
    have := (mem_primesBelow.mp hp).2.1
    have := Nat.le_of_dvd (by decide : 0<1) dv
    omega
  change sieveCoeff N 1*cpow 1 (-s)=1
  rw [sieveCoeff,ite_eq_left one,oneChar,cpow,Real.log_one,show ofReal 0=0 by rfl,Semiring.mul_zero,exp_zero,Semiring.mul_one]

private theorem sieve_killed (s : Complex) {N k : Nat} (small : k+1<N) (pos : 0<k) : sieveTerm s N k=0 := by
  obtain ⟨p,prime,dv⟩ := Near.exists_prime_dvd (by omega : 2≤k+1)
  have lo := Nat.le_of_dvd (by omega : 0<k+1) dv
  have miss : ¬∀ q∈primesBelow N, ¬q∣k+1 := fun h => h p (mem_primesBelow.mpr ⟨by omega,prime⟩) dv
  change sieveCoeff N (k+1)*_=0
  rw [sieveCoeff,ite_eq_right miss,Semiring.zero_mul]

private noncomputable def major (s : Complex) (k : Nat) : Real := cNorm (dirichletTerm (fun _ => 1) s k)

private theorem sieve_bound (s : Complex) (N k : Nat) : cNorm (sieveTerm s N k)≤major s k := by
  classical
  unfold sieveTerm dirichletTerm sieveCoeff major
  split
  · rw [oneChar]
    exact le_refl _
  · rw [Semiring.zero_mul,cNorm_zero]
    exact cNorm_nonneg _

private theorem initial_sum (s : Complex) (N m : Nat) (mp : 0<m) (small : m<N) :
    sumOver (sieveTerm s N) (List.range m)=1 := by
  cases m with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      change sieveTerm s N 0+0=1
      rw [sieve_zero_index,Semiring.add_zero]
    | succ m ih =>
      rw [List.range_succ]
      simp only [sumOver,listSum_append,listSum,Semiring.add_zero]
      rw [show listSum (sieveTerm s N) (List.range (m+1))=1 from ih (by omega) (by omega),
        sieve_killed s (by omega) (by omega),Semiring.add_zero]

private theorem tail_bound (s : Complex) {N m : Nat} (pos : 0<m) (cut : m<N) :
    ∀ t, m≤t → cNorm (sumOver (sieveTerm s N) (List.range t)-1)≤
      sumRealOver (major s) (List.range t)-sumRealOver (major s) (List.range m) := by
  intro t ht
  induction ht with
  | refl => rw [initial_sum s N m pos cut,show (1:Complex)-1=0 by grind only,cNorm_zero]; grind only
  | @step t _ ih =>
    rw [List.range_succ]
    simp only [sumOver,sumRealOver,listSum_append,listSum,Semiring.add_zero]
    have tri := cNorm_add_le (sumOver (sieveTerm s N) (List.range t)-1) (sieveTerm s N t)
    rw [show (sumOver (sieveTerm s N) (List.range t)-1)+sieveTerm s N t =
      sumOver (sieveTerm s N) (List.range t)+sieveTerm s N t-1 by grind only] at tri
    have b := sieve_bound s N t
    change _ ≤ listSum (major s) (List.range t)-listSum (major s) (List.range m) at ih
    change cNorm (listSum _ _+_-1)≤_ at tri
    grind only

private theorem unsieved_limit (s : Complex) (hs : 1<s.re) : SeqLimit (unsieved s) 1 := by
  obtain ⟨B,lim⟩ := absolute_dirichletSeries (s:=s) (a:=fun _ => (1:Complex)) (C:=1)
    (fun _ _ => by rw [cNorm_one]; exact le_refl _) hs
  intro ε he
  have e : 0<ε/4 := by grind only
  obtain ⟨A,hA⟩ := lim.seqLimit (ε/4) e
  let m := A+1
  have near (t : Nat) (ht : m≤t) :
      -ε/4 ≤ sumRealOver (major s) (List.range t)-B.re ∧ sumRealOver (major s) (List.range t)-B.re≤ε/4 := by
    have z := hA t (by dsimp [m] at ht; omega)
    change cNorm (sumOver (fun k => ofReal (major s k)) (List.range t)-B)<ε/4 at z
    have realSum (xs : List Nat) : sumOver (fun k => ofReal (major s k)) xs=ofReal (sumRealOver (major s) xs) := by
      induction xs with
      | nil => rfl
      | cons a xs ih => exact (congrArg (ofReal (major s a)+·) ih).trans (ofReal_add ..).symm
    rw [realSum] at z
    have r := (coordinates_le_cNorm (ofReal (sumRealOver (major s) (List.range t))-B)).1
    change _≤sumRealOver _ _ + -B.re ∧ sumRealOver _ _ + -B.re≤_ at r
    grind only
  refine ⟨m+1,fun N large => ?_⟩
  obtain ⟨Q,hQ⟩ := (sieve_hasSum hs N).seqLimit (ε/4) e
  let T := max Q m
  have q := hQ T (Nat.le_max_left ..)
  have b := tail_bound s (show 0<m by dsimp [m]; omega) (by omega : m<N) T (Nat.le_max_right ..)
  have l := near m (Nat.le_refl _)
  have u := near T (Nat.le_max_right ..)
  have tri := cNorm_add_le (sumOver (sieveTerm s N) (List.range T)-1)
    (-(sumOver (sieveTerm s N) (List.range T)-unsieved s N))
  rw [show sumOver (sieveTerm s N) (List.range T)-1 + -(sumOver (sieveTerm s N) (List.range T)-unsieved s N)=
      unsieved s N-1 by grind only,cNorm_neg] at tri
  grind only

private theorem constLimit (c : Complex) : SeqLimit (fun _ : Nat => c) c := by
  intro ε he
  exact ⟨0,fun _ _ => by simpa only [show c-c=0 by grind only,cNorm_zero] using he⟩

private theorem finite_cancel (s : Complex) (hs : 1<s.re) (N : Nat) :
    rationalPartial s N*unsieved s N=(s-1)*riemannZeta s := by
  let f := fun p : Nat => eulerFactor (1:DirichletChar 1) p s
  have value (p : Nat) : f p=1-primeVariable s p := by
    simp only [f,eulerFactor,oneChar,Semiring.one_mul,primeVariable]
  have pair (ps : List Nat) (h : ∀ p∈ps, Near.IsPrime p) :
      (ps.map (fun p => (1-primeVariable s p)⁻¹)).prod*(ps.map f).prod=1 := by
    induction ps with
    | nil => simp [Semiring.mul_one]
    | cons p ps ih =>
      have nz := eulerFactor_ne_zero (by decide : 0<1) (1:DirichletChar 1) (h p (by simp)).1 (by grind only : s.re≠0)
      have inv := Field.inv_mul_cancel nz
      change (f p)⁻¹*f p=1 at inv
      rw [value p] at inv
      have tail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.prod_cons,value]
      grind only
  have c := pair (primesBelow N) (fun _ h => (mem_primesBelow.mp h).2)
  change ((s-1)*((primesBelow N).map (fun p => (1-primeVariable s p)⁻¹)).prod)*
    (((primesBelow N).map f).prod*riemannZeta s)=_
  grind only

/-- The product limit agrees with the existing entire pole-removed zeta. -/
theorem rational_eulerValue (s : Complex) (hs : 1<s.re) :
    (eulerValues s hs).rational=entireL (1:DirichletChar 1) s := by
  have h := (eulerValues s hs).rational_limit.mul (unsieved_limit s hs)
  simp only [finite_cancel s hs,Semiring.mul_one] at h
  have eq := h.unique (constLimit ((s-1)*riemannZeta s))
  rw [entireL_principal_eq (by intro e; rw [e,one_re] at hs; exact Preorder.lt_irrefl _ hs)]
  exact eq

/-- Only the cubic and ray functions require an analytic identification.
The rational function is the existing pole-removed zeta on its full domain. -/
theorem cubic_ray_continuations {K L : Complex → Complex}
    (matchK : ∀ s hs, K s=(eulerValues s hs).cubic)
    (matchL : ∀ s hs, L s=(eulerValues s hs).ray)
    (hk : AnalyticOn K (fun s => 1/2<s.re)) (hl : AnalyticOn L (fun s => 1/2<s.re)) :
    EulerContinuations K (entireL (1:DirichletChar 1)) L :=
  EulerContinuations.of_continuations matchK (fun s hs => (rational_eulerValue s hs).symm) matchL hk
    (fun s _ => analyticAt_entireL (by decide : 0<1) _ s) hl


/-- The local Dedekind denominator ranges over actual distinct maximal
ideals of the integer ring above p, using their finite residue fields. -/
noncomputable def dedekindDenominator (p : Nat) (X : Complex) : Complex := open Classical in
  if hp : Near.IsPrime p then
    letI : NeZero p := ⟨by have := hp.1; omega⟩
    let D := Classical.choice (CubicPrimeIdeals.prime_ideal_classification hp)
    (D.places.map fun v => 1-X^v.degree.size).prod
  else 1

theorem dedekind_local_eq {p : Nat} (hp : Near.IsPrime p) (X : Complex) :
    dedekindDenominator p X=cubicDenominator p X := by
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  let D := Classical.choice (CubicPrimeIdeals.prime_ideal_classification hp)
  rw [dedekindDenominator,dite_eq_left hp,cubicDenominator,←D.degrees]
  simp only [List.map_map,Function.comp_def]
  rfl

noncomputable def dedekindPartial (s : Complex) (n : Nat) :=
  (s-1)*NonCM.eulerPart (fun p => dedekindDenominator p (primeVariable s p)) (primesBelow n)

theorem dedekind_partial_eq (s : Complex) (n : Nat) : dedekindPartial s n=cubicPartial s n := by
  unfold dedekindPartial cubicPartial NonCM.eulerPart
  apply congrArg ((s-1)*·)
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  exact congrArg (fun x : Complex => x⁻¹) (dedekind_local_eq (mem_primesBelow.mp hp).2 _)

theorem dedekind_product_limit (s : Complex) (hs : 1<s.re) :
    SeqLimit (dedekindPartial s) ((entireL (1:DirichletChar 1) s)*(eulerValues s hs).ray) := by
  have c := (eulerValues s hs).cubic_limit
  rw [(eulerValues s hs).factorization,rational_eulerValue] at c
  simpa only [show dedekindPartial s=cubicPartial s from funext (dedekind_partial_eq s)] using c

/-- Continuing the ray function suffices to construct the continuation of
the pole-cleared Dedekind product. -/
noncomputable def cubicFromRay (L : Complex → Complex) (s : Complex) :=
  entireL (1:DirichletChar 1) s * L s

theorem cubicFromRay_continuation {L : Complex → Complex}
    (matchL : ∀ s hs, L s=(eulerValues s hs).ray)
    (hl : AnalyticOn L (fun s => 1/2<s.re)) :
    EulerContinuations (cubicFromRay L) (entireL (1:DirichletChar 1)) L :=
  cubic_ray_continuations (fun s hs => by
    rw [(eulerValues s hs).factorization,cubicFromRay,matchL s hs,rational_eulerValue]) matchL
    (fun s hs => (analyticAt_entireL (by decide : 0<1) _ s).mul (hl s hs)) hl

theorem dedekind_nonvanishing_of_cm_ray {C : Type} {L : C → Complex → Complex} (χ : C)
    (matchL : ∀ s hs, L χ s=(eulerValues s hs).ray)
    (hl : AnalyticOn (L χ) (fun s => 1/2<s.re))
    (rh : ∀ s : Complex, 1/2<s.re → entireL (1:DirichletChar 1) s≠0)
    (cm : NonCM.CMRayClassNonvanishingRightOfHalf L) :
    ∀ s : Complex, 1/2<s.re → cubicFromRay (L χ) s≠0 :=
  NonCM.cubic_nonvanishing_of_cm_ray χ (cubicFromRay_continuation matchL hl).realization rh cm

end RH.ERH.CubicEuler
