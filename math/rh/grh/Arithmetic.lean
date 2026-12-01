import Kernel.Ledger
import grh.RealComplex

/-! Prime valuations and the logarithmic product formula over the rational numbers. -/

namespace RH.GRH

open Lean.Grind Kernel.Operators

export Kernel.Ledger (padicValNat padicValInt padicValRat padicValNat_zero padicValNat_one
  padicValNat_of_not_dvd padicValNat_mul_self padicValNat_prime_mul padicValNat_mul
  prime_pow_dvd_iff_le_padicValNat)

/-- The rational finite-place norm embedded in the real completion. -/
def padicNorm (p : Nat) (q : Rat) : Real := Real.ofRat (Kernel.Ledger.primeNorm p q)

/-- Each prime below the cutoff occurs exactly once. -/
noncomputable def primesBelow (M : Nat) : List Nat := by
  classical exact (List.range M).filter (fun p => decide (Near.IsPrime p))

@[simp] theorem mem_primesBelow {p M : Nat} : p ∈ primesBelow M ↔ p < M ∧ Near.IsPrime p := by
  classical simp [primesBelow]

theorem primesBelow_nodup (M : Nat) : (primesBelow M).Nodup := by
  classical exact List.Pairwise.filter _ List.nodup_range

/-- The part of `log n` contributed by the primes in `ps`. -/
noncomputable def primeLogSum (ps : List Nat) (n : Nat) : Real :=
  listSum (fun p => (padicValNat p n : Real)*Real.log p) ps

@[ton_fold] theorem primeLogSum_prime_mul {q n : Nat} (hq : Near.IsPrime q) (hn : 0 < n)
    (ps : List Nat) (hdup : ps.Nodup) (hps : ∀ p ∈ ps, Near.IsPrime p) :
    primeLogSum ps (q*n) = (if q ∈ ps then Real.log q else 0) + primeLogSum ps n := by
  induction ps with
  | nil => simp [primeLogSum, listSum, AddCommMonoid.zero_add]
  | cons p ps ih =>
    have hnod := List.nodup_cons.mp hdup
    have tail := ih hnod.2 (fun k hk => hps k (List.mem_cons_of_mem _ hk))
    change _ * _ + primeLogSum ps (q*n) = _ + (_ * _ + primeLogSum ps n)
    rw [tail, padicValNat_prime_mul (hps p (by simp)) hq hn, Semiring.natCast_add]
    by_cases h : p = q
    · subst q; simp [hnod.1, Semiring.natCast_one]; grind only
    · have h' := Ne.symm h
      simp only [ite_eq_right h, Semiring.natCast_zero, List.mem_cons, h', false_or, AddCommMonoid.zero_add]
      grind only

/-- Absolute value commutes with embedding the reduced rational numerator and denominator. -/
theorem abs_ofRat_eq_numAbs_div_den (q : Rat) :
    Real.abs (Real.ofRat q) = (q.num.natAbs : Real) / (q.den : Real) := by
  have hd : 0 < (q.den : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hr : q * (q.den : Rat) = (q.num : Rat) := by
    calc q*(q.den : Rat) = ((q.num : Rat)/(q.den : Rat)) * q.den := congrArg (· * (q.den : Rat)) (Kernel.Algebra.rat_eq_num_div_den q)
         _ = _ := Field.div_mul_cancel (by grind only)
  have H := congrArg Real.ofRat hr
  rw [Real.ofRat_mul] at H
  have hdR : 0 < (q.den : Real) := (Real.ofRat_lt_ofRat _ _).mpr hd
  cases h : q.num with
  | ofNat n =>
    have hq : (0 : Rat) ≤ q := by rw [Rat.le_iff]; simp [h]
    rw [Real.abs_of_nonneg ((Real.ofRat_le_ofRat _ _).mpr hq)]
    rw [h] at H
    change Real.ofRat q * (q.den : Real) = (n : Real) at H
    change Real.ofRat q = (n : Real) / (q.den : Real)
    ton_prove
  | negSucc n =>
    have hq : q < (0 : Rat) := by rw [Rat.lt_iff]; simp [h]
    rw [Real.abs_of_neg ((Real.ofRat_lt_ofRat _ _).mpr hq)]
    rw [h] at H
    change Real.ofRat q * (q.den : Real) = Real.ofRat (-((n+1 : Nat) : Rat)) at H
    rw [Real.ofRat_neg] at H
    change Real.ofRat q * (q.den : Real) = -((n+1 : Nat) : Real) at H
    change -(Real.ofRat q) = ((n+1 : Nat) : Real) / (q.den : Real)
    have hc := Field.div_mul_cancel (x := ((n+1 : Nat) : Real)) (show (q.den : Real) ≠ 0 by grind only)
    grind only

theorem Real.ofRat_div (a b : Rat) : ofRat (a / b) = ofRat a / ofRat b := by
  by_cases hb : b = 0
  · subst b; simp [Field.div_eq_mul_inv, Field.inv_zero, Semiring.mul_zero, ofRat_zero]
  · have hn : ofRat b ≠ 0 := fun e => hb (ofRat_inj.mp e)
    have h := congrArg ofRat (Field.div_mul_cancel (x := a) hb)
    rw [ofRat_mul] at h
    have := Field.div_mul_cancel (x := ofRat a) hn
    grind only

@[ton_fold] theorem log_padicNorm {p : Nat} {q : Rat} (hp : Near.IsPrime p) (hq : q ≠ 0) :
    Real.log (padicNorm p q) = (padicValNat p q.den : Real) * Real.log p -
      (padicValNat p q.num.natAbs : Real) * Real.log p := by
  have hpos : 0 < (p : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (by have := hp.1; omega))
  have h := Kernel.Ledger.primeNorm_prod hq [p] (by simpa using hp)
  simp only [List.map_cons, List.map_nil, List.prod_nil, List.prod_cons, Nat.mul_one, Rat.mul_one] at h
  rw [padicNorm, h, Real.ofRat_div]
  change Real.log (((p ^ padicValNat p q.den : Nat) : Real) / ((p ^ padicValNat p q.num.natAbs : Nat) : Real)) = _
  rw [Semiring.natCast_pow, Semiring.natCast_pow,
    Real.log_div (Real.pow_pos_of_pos hpos _) (Real.pow_pos_of_pos hpos _), Real.log_pow hpos, Real.log_pow hpos]

theorem sum_log_padicNorm {q : Rat} (hq : q ≠ 0) (ps : List Nat) (hps : ∀ p ∈ ps, Near.IsPrime p) :
    listSum (fun p => Real.log (padicNorm p q)) ps = primeLogSum ps q.den - primeLogSum ps q.num.natAbs := by
  induction ps with
  | nil => change 0 = (0 : Real)-0; ton_prove
  | cons p ps ih =>
    have tail := ih (fun k hk => hps k (List.mem_cons_of_mem _ hk))
    change Real.log (padicNorm p q) + _ = (_ + primeLogSum ps q.den) - (_ + primeLogSum ps q.num.natAbs)
    rw [log_padicNorm (hps p (by simp)) hq, tail]
    ton_prove

/-- Applying the real logarithm to the ledger balance on the exact prime support. -/
theorem log_product_formula_support {q : Rat} (hq : q ≠ 0) :
    Real.log (Real.abs (Real.ofRat q)) + listSum (fun p => Real.log (padicNorm p q))
      (Kernel.Ledger.rationalPrimeSupport q) = 0 := by
  open Kernel.Ledger in
  have posting (ps : List Nat) (hp : ∀ p ∈ ps, Near.IsPrime p) :
      0 < (ps.map fun p => primeNorm p q).prod ∧
      Real.log (Real.ofRat (ps.map fun p => primeNorm p q).prod) =
        listSum (fun p => Real.log (padicNorm p q)) ps := by
    induction ps with
    | nil => exact ⟨(by decide : (0 : Rat) < 1), Real.log_one⟩
    | cons p ps ih =>
      have normPos := primeNorm_pos (hp p (by simp)) hq
      obtain ⟨hpos, hlog⟩ := ih (fun r hr => hp r (List.mem_cons_of_mem _ hr))
      refine ⟨Rat.mul_pos normPos hpos, ?_⟩
      simp only [List.map_cons, List.prod_cons, Real.ofRat_mul]
      rw [Real.log_mul ((Real.ofRat_lt_ofRat _ _).mpr normPos) ((Real.ofRat_lt_ofRat _ _).mpr hpos), hlog]
      rfl
  obtain ⟨ipos, ilog⟩ := posting _ (fun p hp => ((Kernel.Ledger.mem_rationalPrimeSupport hq p).mp hp).1)
  have outside : Real.ofRat q.abs = Real.abs (Real.ofRat q) := by
    change Real.ofRat (if 0 ≤ q then q else -q) = _
    by_cases h : 0 ≤ q
    · rw [ite_eq_left h, Real.abs_of_nonneg ((Real.ofRat_le_ofRat _ _).mpr h)]
    · rw [ite_eq_right h, Real.abs_of_neg ((Real.ofRat_lt_ofRat _ _).mpr (by grind only)), Real.ofRat_neg]
  have opos : 0 < q.abs := by
    change 0 < if 0 ≤ q then q else -q
    split <;> grind only
  have balance := congrArg (fun r => Real.log (Real.ofRat r)) (Kernel.Ledger.outside_mul_inside_eq_one hq)
  change Real.log (Real.ofRat (q.abs * _)) = Real.log (Real.ofRat 1) at balance
  rw [Real.ofRat_mul, Real.log_mul ((Real.ofRat_lt_ofRat _ _).mpr opos)
    ((Real.ofRat_lt_ofRat _ _).mpr ipos), ilog, outside, Real.ofRat_one, Real.log_one] at balance
  exact balance

/-- Enlarging the ledger support by finite primes of norm one leaves its logarithmic sum unchanged. -/
theorem log_product_formula {M : Nat} {q : Rat} (hq : q ≠ 0) (hM : max q.num.natAbs q.den < M) :
    Real.log (Real.abs (Real.ofRat q)) + listSum (fun p => Real.log (padicNorm p q)) (primesBelow M) = 0 := by
  classical
  let S := Kernel.Ledger.rationalPrimeSupport q
  let P := primesBelow M
  have subset (p : Nat) (hp : p ∈ S) : p ∈ P := by
    have bound : p < max q.num.natAbs q.den + 1 := List.mem_range.mp (List.mem_filter.mp hp).1
    exact mem_primesBelow.mpr ⟨by omega, ((Kernel.Ledger.mem_rationalPrimeSupport hq p).mp hp).1⟩
  have perm : S.Perm (P.filter fun p => decide (p ∈ S)) :=
    (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) ((primesBelow_nodup M).filter _)).mpr
            (fun p => ⟨fun h => List.mem_filter.mpr ⟨subset p h, decide_eq_true h⟩,
        fun h => of_decide_eq_true (List.mem_filter.mp h).2⟩)
  have h := log_product_formula_support hq
  change _ + listSum _ S = 0 at h
  rw [listSum_perm _ perm, listSum_filter] at h
  rw [← h]
  congr 1
  apply listSum_congr_on
  intro p hp
  by_cases hs : p ∈ S
  · simp [hs]
  · have prime := (mem_primesBelow.mp hp).2
    have hd : ¬ p ∣ q.den := fun e => hs ((Kernel.Ledger.mem_rationalPrimeSupport hq p).mpr ⟨prime, .inr e⟩)
    have hn : ¬ p ∣ q.num.natAbs := fun e => hs ((Kernel.Ledger.mem_rationalPrimeSupport hq p).mpr ⟨prime, .inl e⟩)
    simp [hs, log_padicNorm prime hq, padicValNat_of_not_dvd hd, padicValNat_of_not_dvd hn,
      Semiring.natCast_zero, Semiring.zero_mul, AddCommGroup.sub_self]

theorem padicValRat_div_nat {p a b : Nat} (hp : Near.IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    padicValRat p ((a : Rat)/b) = (padicValNat p a : Int) - (padicValNat p b : Int) := by
  rw [Kernel.Ledger.padicValRat_div hp (Rat.ne_of_gt (Rat.natCast_pos.mpr ha))
    (Rat.ne_of_gt (Rat.natCast_pos.mpr hb))]
  simp [padicValRat, padicValInt]

/-- The natural product carrying a prescribed nonnegative exponent at each listed prime. -/
def primePowerProduct (ps : List Nat) (k : Nat → Nat) : Nat := (ps.map fun p => p ^ k p).prod

theorem primePowerProduct_pos (ps : List Nat) (hps : ∀ p ∈ ps, Near.IsPrime p) (k : Nat → Nat) :
    0 < primePowerProduct ps k := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    have hp := (hps p (by simp)).1
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (ih (fun _ h => hps _ (List.mem_cons_of_mem _ h)))

@[ton_fold] theorem padicValNat_prime_pow {p q : Nat} (hp : Near.IsPrime p) (hq : Near.IsPrime q) (n : Nat) :
    padicValNat p (q^n) = if p = q then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos := hq.1
    rw [Nat.pow_succ, Nat.mul_comm, padicValNat_prime_mul hp hq (Nat.pow_pos (by omega)), ih]
    split <;> omega

@[ton_fold] theorem padicValNat_primePowerProduct {p : Nat} (hp : Near.IsPrime p) (ps : List Nat)
    (hdup : ps.Nodup) (hps : ∀ q ∈ ps, Near.IsPrime q) (k : Nat → Nat) :
    padicValNat p (primePowerProduct ps k) = if p ∈ ps then k p else 0 := by
  induction ps with
  | nil => simp [primePowerProduct]
  | cons q ps ih =>
    have hq := hps q (by simp)
    have ht := fun l hl => hps l (List.mem_cons_of_mem q hl)
    have hnot := List.nodup_cons.mp hdup
    change padicValNat p (q^(k q)*primePowerProduct ps k) = _
    rw [padicValNat_mul hp (Nat.pow_pos (by have := hq.1; omega)) (primePowerProduct_pos ps ht k),
      padicValNat_prime_pow hp hq, ih hnot.2 ht]
    by_cases e : p = q
    · subst p; simp [hnot.1]
    · simp [e]

@[ton_fold] theorem log_primePowerProduct (ps : List Nat) (hps : ∀ p ∈ ps, Near.IsPrime p) (k : Nat → Nat) :
    Real.log (primePowerProduct ps k) = listSum (fun p => (k p : Real) * Real.log p) ps := by
  induction ps with
  | nil => exact Real.log_one
  | cons p ps ih =>
    have hp := (hps p (by simp)).1
    have ht := fun l hl => hps l (List.mem_cons_of_mem p hl)
    have hpr : 0 < (p : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (by omega))
    have htr : 0 < (primePowerProduct ps k : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (primePowerProduct_pos ps ht k))
    change Real.log ((p^(k p)*primePowerProduct ps k : Nat) : Real) = _ + _
    rw [Semiring.natCast_mul, Semiring.natCast_pow, Real.log_mul (Real.pow_pos_of_pos hpr _) htr, Real.log_pow hpr, ih ht]


/-- Taking logarithms in the ledger's prime-power reconstruction of a positive integer. -/
theorem log_nat_prime_sum {n M : Nat} (hn : 0 < n) (hM : n < M) :
    primeLogSum (primesBelow M) n = Real.log n := by
  let ps := primesBelow M
  have primes (p : Nat) (h : p∈ps) := (mem_primesBelow.mp h).2
  have factor := Kernel.Ledger.prime_power_product hn ps (primesBelow_nodup _) primes
    (fun p hp d => mem_primesBelow.mpr ⟨Nat.lt_of_le_of_lt (Nat.le_of_dvd hn d) hM,hp⟩)
  have log := log_primePowerProduct ps primes (fun p => padicValNat p n)
  change Real.log (((ps.map fun p => p^padicValNat p n).prod:Nat):Real) = _ at log
  rw [factor] at log
  exact log.symm

@[ton_fold] theorem log_padicNorm_val {p : Nat} {q : Rat} (hp : Near.IsPrime p) (hq : q ≠ 0) :
    Real.log (padicNorm p q) = -(padicValRat p q : Real)*Real.log p := by
  rw [log_padicNorm hp hq, padicValRat, padicValInt, Ring.intCast_sub]
  change _ = -((padicValNat p q.num.natAbs : Real)-(padicValNat p q.den : Real)) * Real.log p
  ton_prove

theorem padicNorm_pos {p : Nat} {q : Rat} (hp : Near.IsPrime p) (hq : q ≠ 0) : 0 < padicNorm p q := by
  exact (Real.ofRat_lt_ofRat _ _).mpr (Kernel.Ledger.primeNorm_pos hp hq)

theorem Real.zpow_pos_of_pos {x : Real} (hx : 0 < x) (z : Int) : 0 < x ^ z := by
  cases z with
  | ofNat n => exact pow_pos_of_pos hx n
  | negSucc n =>
    change 0 < x ^ (-((n+1 : Nat) : Int))
    rw [Field.zpow_neg, Field.zpow_natCast]
    exact Field.IsOrdered.inv_pos_iff.mpr (pow_pos_of_pos hx _)

@[ton_fold] theorem Real.log_zpow {x : Real} (hx : 0 < x) (z : Int) : log (x ^ z) = (z : Real)*log x := by
  cases z with
  | ofNat n => exact log_pow hx n
  | negSucc n =>
    change log (x ^ (-((n+1 : Nat) : Int))) = (-((n+1 : Nat) : Int) : Real)*log x
    rw [Field.zpow_neg, Field.zpow_natCast]
    have inv : (x ^ (n+1))⁻¹ = (1:Real)/x^(n+1) := by rw [Field.div_eq_mul_inv, Semiring.one_mul]
    rw [inv, log_div (by grind only) (pow_pos_of_pos hx _), log_one, log_pow hx]
    change _ = -((n+1 : Nat) : Real)*log x
    ton_prove


/-- Finite integral exponents at rational primes are realized by a positive
rational. Its archimedean logarithm is the weighted sum of the prime logarithms. -/
theorem exists_rat_log_eq_and_padic_norm_eq (T : List Nat) (g : Nat → Int) (hdup : T.Nodup)
    (hT : ∀ p ∈ T, Near.IsPrime p) (hsupport : ∀ p, p ∉ T → g p = 0) :
    ∃ q : Rat, 0 < q ∧ Real.log (Real.ofRat q) = listSum (fun p => (g p : Real)*Real.log p) T ∧
      ∀ p, Near.IsPrime p → padicNorm p q = padicNorm p (p : Rat) ^ (g p) := by
  let a := primePowerProduct T (fun p => (g p).toNat)
  let b := primePowerProduct T (fun p => (-g p).toNat)
  have ha := primePowerProduct_pos T hT (fun p => (g p).toNat)
  have hb := primePowerProduct_pos T hT (fun p => (-g p).toNat)
  let q := (a : Rat) / (b : Rat)
  have hq : 0 < q := Kernel.Algebra.rat_div_pos (Rat.natCast_pos.mpr ha) (Rat.natCast_pos.mpr hb)
  have hq0 : q ≠ 0 := by grind only
  refine ⟨q, hq, ?_, ?_⟩
  · have hbr : 0 < (b : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hb)
    have eq := congrArg Real.ofRat (Field.div_mul_cancel (x := (a : Rat)) (show (b : Rat) ≠ 0 by have := Rat.natCast_pos.mpr hb; grind only))
    rw [Real.ofRat_mul] at eq
    change Real.ofRat q * (b : Real) = (a : Real) at eq
    have ratio : Real.ofRat q = (a : Real)/(b : Real) := by ton_prove
    have har : 0 < (a : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr ha)
    rw [ratio, Real.log_div har hbr]
    dsimp only [a, b]
    rw [log_primePowerProduct T hT, log_primePowerProduct T hT]
    suffices h : ∀ ps : List Nat, listSum (fun p => ((g p).toNat : Real)*Real.log p) ps -
        listSum (fun p => ((-g p).toNat : Real)*Real.log p) ps = listSum (fun p => (g p : Real)*Real.log p) ps from h T
    intro ps
    induction ps with
    | nil => change 0 - (0:Real) = 0; ton_prove
    | cons p ps ih =>
      have hz : ((g p).toNat : Int) - ((-g p).toNat : Int) = g p := by omega
      have hr := congrArg (fun z : Int => (z : Real)) hz
      rw [Ring.intCast_sub] at hr
      change ((g p).toNat : Real) - ((-g p).toNat : Real) = (g p : Real) at hr
      simp only [listSum]; grind only
  · intro p hp
    have hp0 : 0 < (p : Rat) := Rat.natCast_pos.mpr (by have := hp.1; omega)
    have pnz : (p : Rat) ≠ 0 := by grind only
    have vp : padicValRat p q = g p := by
      rw [padicValRat_div_nat hp ha hb, padicValNat_primePowerProduct hp T hdup hT,
        padicValNat_primePowerProduct hp T hdup hT]
      by_cases h : p ∈ T
      · simp only [ite_eq_left h]; omega
      · simp [h, hsupport p h]
    have vself : padicValRat p (p : Rat) = 1 := by
      have h := padicValNat_prime_pow hp hp 1
      simp at h
      simp [padicValRat, padicValInt, h]
    have hl : Real.log (padicNorm p q) = Real.log (padicNorm p (p : Rat) ^ (g p)) := by
      rw [Real.log_zpow (padicNorm_pos hp pnz), log_padicNorm_val hp hq0, log_padicNorm_val hp pnz, vp, vself]
      grind only
    exact (Real.exp_log (padicNorm_pos hp hq0)).symm.trans ((congrArg Real.exp hl).trans
      (Real.exp_log (Real.zpow_pos_of_pos (padicNorm_pos hp pnz) _)))

/-- The extended Euclidean algorithm returns coefficients of the gcd. -/
def bezoutCoefficients (m n : Nat) : Int × Int :=
  if _h : m = 0 then (0, 1) else
    let cs := bezoutCoefficients (n % m) m
    (cs.2 - cs.1 * (n / m : Nat), cs.1)
termination_by m
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

theorem bezoutCoefficients_gcd (m n : Nat) :
    (bezoutCoefficients m n).1 * m + (bezoutCoefficients m n).2 * n = (m.gcd n : Int) := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m; rw [bezoutCoefficients]; simp
    · have h := ih (n%m) (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)) m
      have hd := congrArg (fun k : Nat => (k : Int)) (Nat.mod_add_div n m)
      simp only [Int.natCast_add, Int.natCast_mul] at hd
      rw [bezoutCoefficients, dite_eq_right hm, Nat.gcd_rec]
      grind only

/-- An integer simultaneous lift of two residues at coprime moduli. -/
def crtRepresentative (m n : Nat) (a b : Int) : Int :=
  a * (bezoutCoefficients m n).2 * n + b * (bezoutCoefficients m n).1 * m

theorem crtRepresentative_spec {m n : Nat} (hc : m.Coprime n) (a b : Int) :
    crtRepresentative m n a b % m = a % m ∧ crtRepresentative m n a b % n = b % n := by
  have bez := bezoutCoefficients_gcd m n
  rw [show m.gcd n = 1 from hc] at bez
  have left : crtRepresentative m n a b = a + (m : Int) * ((b-a)*(bezoutCoefficients m n).1) := by
    unfold crtRepresentative; grind only
  have right : crtRepresentative m n a b = b + (n : Int) * ((a-b)*(bezoutCoefficients m n).2) := by
    unfold crtRepresentative; grind only
  constructor
  · rw [left, Int.add_mul_emod_self_left]
  · rw [right, Int.add_mul_emod_self_left]

/-- The Chinese remainder theorem with natural representatives, including modulus zero. -/
theorem chineseRemainder {m n : Nat} (hc : m.Coprime n) (a b : Nat) :
    ∃ x : Nat, x % m = a % m ∧ x % n = b % n := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa [Nat.Coprime] using hc
    simp [hn]; omega
  by_cases hn : n = 0
  · subst n
    have hm : m = 1 := by simpa [Nat.Coprime] using hc
    simp [hm]; omega
  let r := crtRepresentative m n a b
  let k := r % ((m : Int)*n)
  have hpos : 0 < (m : Int)*n := Int.mul_pos (by omega) (by omega)
  have hnneg : 0 ≤ k := Int.emod_nonneg _ (by omega)
  have eq := crtRepresentative_spec hc (a : Int) (b : Int)
  refine ⟨k.toNat, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnneg, Int.natCast_emod]
    change (r % ((m : Int)*n)) % m = _
    rw [Int.emod_emod_of_dvd r (show (m : Int) ∣ (m : Int)*n from ⟨_, rfl⟩)]
    exact eq.1
  · apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnneg, Int.natCast_emod]
    change (r % ((m : Int)*n)) % n = _
    rw [Int.emod_emod_of_dvd r (show (n : Int) ∣ (m : Int)*n from ⟨_, Int.mul_comm _ _⟩)]
    exact eq.2

/-- A complex Dirichlet character is a multiplicative function on the integer
residue classes that vanishes on the nonunits. -/
structure DirichletChar (M : Nat) where
  toFun : Int → Complex
  map_one : toFun 1 = 1
  map_mul : ∀ a b, toFun (a*b) = toFun a * toFun b
  periodic : ∀ a k, toFun (a+k*M) = toFun a
  zero_of_nonunit : ∀ a, ¬ a.natAbs.Coprime M → toFun a = 0

instance {M : Nat} : CoeFun (DirichletChar M) (fun _ => Int → Complex) := ⟨DirichletChar.toFun⟩

namespace DirichletChar

@[ext] theorem ext {M : Nat} {χ ψ : DirichletChar M} (h : ∀ n, χ n = ψ n) : χ = ψ := by
  cases χ; cases ψ; cases funext h; rfl

/-- Coprimality with `M` depends only on the integer's residue modulo `M`. -/
theorem coprime_periodic (M : Nat) (a k : Int) : (a+k*M).natAbs.Coprime M ↔ a.natAbs.Coprime M := by
  change Int.gcd (a+k*M) M = 1 ↔ Int.gcd a M = 1
  rw [Int.gcd_add_mul_right_left]

def principal (M : Nat) : DirichletChar M where
  toFun a := if a.natAbs.Coprime M then 1 else 0
  map_one := by simp
  map_mul a b := by
    simp only [Int.natAbs_mul, Nat.coprime_mul_iff_left]
    split <;> split <;> split <;> simp_all [Semiring.zero_mul, Semiring.mul_zero, Semiring.one_mul]
  periodic a k := by simp only [coprime_periodic]
  zero_of_nonunit _ h := by simp [h]

instance {M : Nat} : OfNat (DirichletChar M) 1 := ⟨principal M⟩

@[simp] law one_apply {M : Nat} (a : Int) : (1 : DirichletChar M) a = if a.natAbs.Coprime M then 1 else 0

instance {M : Nat} : Mul (DirichletChar M) where
  mul χ ψ := {
    toFun := fun n => χ n * ψ n
    map_one := by rw [χ.map_one, ψ.map_one, Semiring.one_mul]
    map_mul := fun a b => by rw [χ.map_mul, ψ.map_mul]; grind only
    periodic := fun a k => by rw [χ.periodic, ψ.periodic]
    zero_of_nonunit := fun a h => by rw [χ.zero_of_nonunit a h, Semiring.zero_mul] }

@[simp] law mul_apply {M : Nat} (χ ψ : DirichletChar M) (a : Int) : (χ * ψ) a = χ a * ψ a

theorem apply_ne_zero_iff {M : Nat} (χ : DirichletChar M) (a : Int) : χ a ≠ 0 ↔ a.natAbs.Coprime M := by
  constructor
  · intro nz; exact Classical.byContradiction (fun h => nz (χ.zero_of_nonunit a h))
  · intro hc hz
    have bez := bezoutCoefficients_gcd a.natAbs M
    rw [show a.natAbs.gcd M = 1 from hc] at bez
    obtain ⟨s, t, h⟩ : ∃ s t : Int, s*a + t*M = 1 := by
      rcases Int.natAbs_eq a with pos | neg
      · exact ⟨(bezoutCoefficients a.natAbs M).1, (bezoutCoefficients a.natAbs M).2, by grind only⟩
      · refine ⟨-(bezoutCoefficients a.natAbs M).1, (bezoutCoefficients a.natAbs M).2, ?_⟩; grind only
    have hu : χ (s*a) = 1 := by rw [show s*a=1+(-t)*M by grind only, χ.periodic, χ.map_one]
    rw [χ.map_mul, hz, Semiring.mul_zero] at hu
    have := congrArg Complex.re hu
    change (0 : Real) = 1 at this
    grind only

end DirichletChar
namespace DirichletChar

/-- Inflate a character of `d` to the units modulo `M` and extend it by zero. -/
def changeLevel {d M : Nat} (hd : d ∣ M) (χ : DirichletChar d) : DirichletChar M where
  toFun a := if a.natAbs.Coprime M then χ a else 0
  map_one := by simp [χ.map_one]
  map_mul a b := by
    simp only [Int.natAbs_mul, Nat.coprime_mul_iff_left, χ.map_mul]
    split <;> split <;> split <;> simp_all [Semiring.zero_mul, Semiring.mul_zero]
  periodic a k := by
    simp only [coprime_periodic]
    rcases hd with ⟨c, rfl⟩
    rw [show a+k*(d*c : Nat) = a+(k*c)*d by simp only [Int.natCast_mul]; grind only, χ.periodic]
  zero_of_nonunit a h := by simp [h]

@[simp] law changeLevel_apply {d M : Nat} (hd : d ∣ M) (χ : DirichletChar d) (a : Int) :
    changeLevel hd χ a = if a.natAbs.Coprime M then χ a else 0

@[simp] theorem changeLevel_self {M : Nat} (χ : DirichletChar M) : changeLevel (Nat.dvd_refl M) χ = χ := by
  apply ext; intro a
  by_cases h : a.natAbs.Coprime M <;> simp [h, χ.zero_of_nonunit]

@[ton_fold] theorem changeLevel_trans {d m M : Nat} (h₁ : d ∣ m) (h₂ : m ∣ M) (χ : DirichletChar d) :
    changeLevel h₂ (changeLevel h₁ χ) = changeLevel (Nat.dvd_trans h₁ h₂) χ := by
  apply ext; intro a
  simp only [changeLevel_apply]
  by_cases h : a.natAbs.Coprime M
  · simp only [ite_eq_left h, ite_eq_left (Nat.Coprime.coprime_dvd_right h₂ h)]
  · simp only [ite_eq_right h]

/-- `d` is an inducing level of `χ` if inflation from the divisor `d` produces `χ`. -/
def AdmitsLevel {M : Nat} (χ : DirichletChar M) (d : Nat) : Prop :=
  ∃ hd : d ∣ M, ∃ ψ : DirichletChar d, changeLevel hd ψ = χ

def IsPrimitive {M : Nat} (χ : DirichletChar M) : Prop := ∀ d, χ.AdmitsLevel d → d = M

/-- The least positive inducing level, with the original level retained if there is none. -/
noncomputable def conductor {M : Nat} (χ : DirichletChar M) : Nat := by
  classical exact if h : ∃ d, 0 < d ∧ χ.AdmitsLevel d then (Real.least_nat h).choose else M

/-- A character is the inflation of a primitive character of its conductor. -/
theorem exists_isPrimitive_changeLevel_eq {M : Nat} (χ : DirichletChar M) :
    ∃ hd : χ.conductor ∣ M, ∃ ψ : DirichletChar χ.conductor, ψ.IsPrimitive ∧ changeLevel hd ψ = χ := by
  classical
  by_cases h : ∃ d, 0 < d ∧ χ.AdmitsLevel d
  · have ec : χ.conductor = (Real.least_nat h).choose := by unfold conductor; exact dite_eq_left h
    rw [ec]
    have least := (Real.least_nat h).choose_spec
    obtain ⟨hd, ψ, hψ⟩ := least.1.2
    refine ⟨hd, ψ, ?_, hψ⟩
    intro d ⟨he, φ, hφ⟩
    have hct := least.1.1
    have dpos : 0 < d := by
      by_cases dz : d = 0
      · subst d; have := Nat.eq_zero_of_zero_dvd he; omega
      · exact Nat.pos_of_ne_zero dz
    have minimum := least.2 d ⟨dpos, Nat.dvd_trans he hd, φ, (changeLevel_trans he hd φ).symm.trans ((congrArg (changeLevel hd) hφ).trans hψ)⟩
    exact Nat.le_antisymm (Nat.le_of_dvd hct he) minimum
  · have ec : χ.conductor = M := by unfold conductor; exact dite_eq_right h
    rw [ec]
    have self : χ.AdmitsLevel M := ⟨Nat.dvd_refl M, χ, changeLevel_self χ⟩
    have hz : M = 0 := by
      by_cases hz : M = 0
      · exact hz
      · exact False.elim (h ⟨M, Nat.pos_of_ne_zero hz, self⟩)
    refine ⟨Nat.dvd_refl M, χ, ?_, changeLevel_self χ⟩
    intro d had
    by_cases zero : d = 0
    · omega
    · exact False.elim (h ⟨d, Nat.pos_of_ne_zero zero, had⟩)
end DirichletChar

/-- Positive divisors of a natural, with no finite divisor list assigned to zero. -/
def positiveDivisors (n : Nat) : List Nat :=
  if n = 0 then [] else (List.range (n+1)).filter (fun d => decide (0 < d ∧ d ∣ n))

@[simp] theorem mem_positiveDivisors {d n : Nat} : d ∈ positiveDivisors n ↔ n ≠ 0 ∧ 0 < d ∧ d ∣ n := by
  by_cases hz : n = 0
  · simp [positiveDivisors, hz]
  · simp only [positiveDivisors, ite_eq_right hz, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · exact fun h => ⟨hz, h.2⟩
    · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h.2.2), h.2⟩

/-- The Möbius function, computed recursively as the Dirichlet inverse of the constant one. -/
def moebius (n : Nat) : Int :=
  if n = 0 then 0 else if n = 1 then 1 else
    -listSum (fun d : Fin n => if 0 < d.val ∧ d.val ∣ n then moebius d.val else 0) (List.finRange n)
termination_by n
decreasing_by exact d.isLt

@[simp] theorem moebius_zero : moebius 0 = 0 := by rw [moebius]; simp
@[simp] theorem moebius_one : moebius 1 = 1 := by rw [moebius]; simp

theorem moebius_divisor_sum (n : Nat) : listSum moebius (positiveDivisors n) = if n = 1 then 1 else 0 := by
  by_cases hz : n = 0
  · subst n; decide
  by_cases ho : n = 1
  · subst n; decide +kernel
  let term := fun d : Nat => if 0 < d ∧ d ∣ n then moebius d else 0
  have filter := listSum_filter moebius (fun d : Nat => decide (0 < d ∧ d ∣ n)) (List.range (n+1))
  simp only [decide_eq_true_eq] at filter

  change listSum moebius _ = listSum term _ at filter
  have endVal : term n = moebius n := by simp [term, Nat.pos_of_ne_zero hz]
  rw [positiveDivisors, ite_eq_right hz, filter, List.range_succ, listSum_append, listSum, listSum, endVal, ite_eq_right ho]
  have value : moebius n = -listSum term (List.range n) := by
    rw [moebius, ite_eq_right hz, ite_eq_right ho]
    have map := listSum_map term Fin.val (List.finRange n)
    have indices : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
    rw [indices] at map
    exact congrArg Neg.neg map.symm
  rw [value]; omega

/-- The prime powers with base `p` that divide `n`. -/
def primePowerDivisors (p n : Nat) : List Nat := (List.range (padicValNat p n)).map fun k => p^(k+1)

@[simp] theorem mem_primePowerDivisors {p n d : Nat} (hp : 1 < p) (hn : 0 < n) :
    d ∈ primePowerDivisors p n ↔ d ∣ n ∧ ∃ k : Nat, d = p^(k+1) := by
  simp only [primePowerDivisors, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(prime_pow_dvd_iff_le_padicValNat hp hn _).mpr (by omega), _, rfl⟩
  · rintro ⟨hd, k, rfl⟩
    exact ⟨k, (prime_pow_dvd_iff_le_padicValNat hp hn _).mp hd, rfl⟩

theorem primePowerDivisors_nodup {p : Nat} (hp : 1 < p) (n : Nat) : (primePowerDivisors p n).Nodup := by
  have inj : ∀ a b : Nat, p^(a+1) = p^(b+1) → a = b := by
    intro a b he; have h := (Nat.pow_right_inj hp).mp he; omega
  exact List.Pairwise.map _ (fun a b h eq => h (inj a b eq)) List.nodup_range

/-- A positive natural cannot be a positive power of two distinct primes. -/
theorem prime_power_base_unique {p q i j : Nat} (hp : Near.IsPrime p) (hq : Near.IsPrime q)
    (h : p^(i+1) = q^(j+1)) : p = q := by
  have v := congrArg (padicValNat p) h
  rw [padicValNat_prime_pow hp hp, padicValNat_prime_pow hp hq] at v
  by_cases he : p = q
  · exact he
  · simp [he] at v

/-- The logarithm of the prime base of a proper prime power, and zero elsewhere. -/
noncomputable def vonMangoldt (n : Nat) : Real :=
  listSum (fun p => if 1 < n ∧ p ^ (padicValNat p n) = n then Real.log p else 0) (primesBelow (n+1))


theorem positiveDivisors_nodup (n : Nat) : (positiveDivisors n).Nodup := by
  unfold positiveDivisors; split
  · exact List.Pairwise.nil
  · exact List.Pairwise.filter _ List.nodup_range

/-- Testing the maximal p-power of `d` recognizes precisely the positive powers of a prime. -/
theorem primePower_test_iff {p d : Nat} (hp : Near.IsPrime p) :
    1 < d ∧ p ^ (padicValNat p d) = d ↔ ∃ k : Nat, d = p^(k+1) := by
  constructor
  · rintro ⟨hd, hpow⟩
    cases h : padicValNat p d with
    | zero => rw [h, Nat.pow_zero] at hpow; omega
    | succ k => exact ⟨k, hpow.symm.trans (congrArg (p^·) h)⟩
  · rintro ⟨k, rfl⟩
    rw [padicValNat_prime_pow hp hp, ite_eq_left rfl]
    exact ⟨Nat.one_lt_pow (by omega) hp.1, rfl⟩

theorem vonMangoldt_prime_cutoff {d M : Nat} (hd : d < M) :
    vonMangoldt d = listSum (fun p => if 1 < d ∧ p^(padicValNat p d) = d then Real.log p else 0) (primesBelow M) := by
  let f := fun p : Nat => if 1 < d ∧ p^(padicValNat p d) = d then Real.log p else 0
  have perm : (primesBelow (d+1)).Perm ((primesBelow M).filter (fun p => decide (p ≤ d))) := by
    apply (List.perm_ext_iff_of_nodup (primesBelow_nodup _) (List.Pairwise.filter _ (primesBelow_nodup _))).mpr
    intro p; simp only [mem_primesBelow, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hlt, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
    · rintro ⟨⟨_, hp⟩, hle⟩; exact ⟨by omega, hp⟩
  change listSum f _ = listSum f _
  rw [listSum_perm f perm, listSum_filter]
  apply listSum_congr_on; intro p hp
  by_cases small : p ≤ d
  · simp [small]
  · have hzero : ¬ (1 < d ∧ p^(padicValNat p d) = d) := by
      rintro h
      obtain ⟨k, hk⟩ := (primePower_test_iff (mem_primesBelow.mp hp).2).mp h
      have pd : p ∣ d := by rw [hk, Nat.pow_succ, Nat.mul_comm]; exact ⟨_, rfl⟩
      exact small (Nat.le_of_dvd (by have := h.1; omega) pd)
    simp [small, f, hzero]

/-- The positive powers of a prime dividing `n` each contribute its logarithm once. -/
theorem primePower_divisor_log_sum {p n : Nat} (hp : Near.IsPrime p) (hn : 0 < n) :
    listSum (fun d => if 1 < d ∧ p^(padicValNat p d) = d then Real.log p else 0) (positiveDivisors n) =
      (padicValNat p n : Real)*Real.log p := by
  let hit := fun d : Nat => decide (1 < d ∧ p^(padicValNat p d) = d)
  have perm : ((positiveDivisors n).filter hit).Perm (primePowerDivisors p n) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (positiveDivisors_nodup _)) (primePowerDivisors_nodup hp.1 _)).mpr
    intro d
    simp only [List.mem_filter, hit, decide_eq_true_eq, mem_positiveDivisors, mem_primePowerDivisors hp.1 hn,
      primePower_test_iff hp]
    constructor
    · exact fun h => ⟨h.1.2.2, h.2⟩
    · rintro ⟨hd, k, hk⟩
      have dpos := Nat.pow_pos (by have := hp.1; omega : 0 < p) (n := k+1)
      exact ⟨⟨Nat.ne_of_gt hn, hk ▸ dpos, hd⟩, k, hk⟩
  have masked := listSum_filter (fun _ : Nat => Real.log p) hit (positiveDivisors n)
  simp only [hit, decide_eq_true_eq] at masked
  rw [← masked, listSum_perm _ perm, listSum_const]
  simp [primePowerDivisors]

/-- The divisor sum of the von Mangoldt function is the logarithm. -/
theorem vonMangoldt_divisor_sum {n : Nat} (hn : 0 < n) :
    listSum vonMangoldt (positiveDivisors n) = Real.log n := by
  let f := fun d p : Nat => if 1 < d ∧ p^(padicValNat p d) = d then Real.log p else 0
  calc
    _ = listSum (fun d => listSum (f d) (primesBelow (n+1))) (positiveDivisors n) := listSum_congr_on (fun d hd =>
      vonMangoldt_prime_cutoff (Nat.lt_succ_of_le (Nat.le_of_dvd hn (mem_positiveDivisors.mp hd).2.2)))
    _ = listSum (fun p => listSum (fun d => f d p) (positiveDivisors n)) (primesBelow (n+1)) := listSum_swap ..
    _ = primeLogSum (primesBelow (n+1)) n := listSum_congr_on (fun _ hp => primePower_divisor_log_sum (mem_primesBelow.mp hp).2 hn)
    _ = _ := log_nat_prime_sum hn (Nat.lt_succ_self n)

/-- The Legendre symbol by the quadratic residue test at a prime modulus. -/
def legendreSym (p : Nat) (a : Int) : Int :=
  if a % p = 0 then 0 else
    if (List.range p).any (fun x => (x*x : Int) % p == a % p) then 1 else -1

theorem legendreSym_range (p : Nat) (a : Int) : -1 ≤ legendreSym p a ∧ legendreSym p a ≤ 1 := by
  unfold legendreSym; split <;> first | omega | split <;> omega

/-- The product of Legendre symbols with prime multiplicity; the factor at two
is the principal character, as in the quadratic-twist sum. -/
noncomputable def jacobiSym (a : Int) (m : Nat) : Int :=
  ((primesBelow (m+1)).map (fun p => (legendreSym p a) ^ padicValNat p m)).prod

/-- The nonnegative distribution denoted λ(ν) in the prime-error formula. -/
noncomputable def lambdaClass (d M ν : Nat) : Real :=
  if ν % M = 1 % M then vonMangoldt ν * (1 - (legendreSym d ν : Real)) else 0

noncomputable def lambdaSum (d M r : Nat) (y : Real) : Real :=
  listSum (fun i : Nat => lambdaClass d M (i+1) / ((i+1 : Nat) : Real) * ((i+1 : Nat) : Real)^r)
    (List.range (Real.floor y)) / y^r

theorem vonMangoldt_nonneg (n : Nat) : 0 ≤ vonMangoldt n := by
  let f := fun p : Nat => if 1 < n ∧ p ^ (padicValNat p n) = n then Real.log p else 0
  have nonnegative := listSum_mono (f := fun _ => (0:Real)) (g := f) (primesBelow (n+1)) (by
    intro p hm
    have hp := (mem_primesBelow.mp hm).2.1
    have hpr : (1:Real) < p := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_lt_natCast.mpr hp)
    have hl := Real.log_strictMono (by grind only : (0:Real) < 1) hpr
    rw [Real.log_one] at hl
    unfold f; split <;> grind only)
  rwa [listSum_zero] at nonnegative

theorem vonMangoldt_le_log {n : Nat} (hn : 0 < n) : vonMangoldt n ≤ Real.log n := by
  rw [← vonMangoldt_divisor_sum hn]
  have hm : n ∈ positiveDivisors n := mem_positiveDivisors.mpr ⟨Nat.ne_of_gt hn, hn, Nat.dvd_refl n⟩
  have hs : [n] ⊆ positiveDivisors n := by
    intro i hi
    rw [show i = n by simpa using hi]; exact hm
  have h := sumRealOver_le_of_subset (f := vonMangoldt) vonMangoldt_nonneg (by simp : [n].Nodup) hs
  simpa only [sumRealOver, listSum, Semiring.add_zero] using h

theorem lambdaClass_nonneg_and_abs_le (d M ν : Nat) :
    0 ≤ lambdaClass d M ν ∧ Real.abs (lambdaClass d M ν) ≤ 2 * (ν : Real) := by
  have hn := vonMangoldt_nonneg ν
  have hv : vonMangoldt ν ≤ (ν : Real) := by
    by_cases hz : ν = 0
    · subst ν; change listSum _ (primesBelow 1) ≤ 0
      have empty : primesBelow 1 = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p h; have ⟨hlt, hp⟩ := mem_primesBelow.mp h; have := hp.1; omega
      rw [empty]; change (0:Real) ≤ 0; grind only
    · have hpos : 0 < (ν : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hz))
      have := vonMangoldt_le_log (Nat.pos_of_ne_zero hz)
      have := Real.log_le_self hpos
      grind only
  rw [lambdaClass]
  split
  · have ℓ : -1 ≤ (legendreSym d ν : Real) ∧ (legendreSym d ν : Real) ≤ 1 := by
      change -1 ≤ Real.ofRat ((legendreSym d ν : Int) : Rat) ∧ Real.ofRat ((legendreSym d ν : Int) : Rat) ≤ 1
      exact ⟨(Real.ofRat_le_ofRat _ _).mpr (Rat.intCast_le_intCast.mpr (legendreSym_range _ _).1),
             (Real.ofRat_le_ofRat _ _).mpr (Rat.intCast_le_intCast.mpr (legendreSym_range _ _).2)⟩
    have h := OrderedRing.mul_nonneg hn (show 0 ≤ 1-(legendreSym d ν : Real) by grind only)
    have upper := OrderedRing.mul_le_mul_of_nonneg_left (show 1-(legendreSym d ν : Real) ≤ 2 by grind only) hn
    rw [Real.abs_of_nonneg h]; exact ⟨h, by grind only⟩
  · rw [Real.abs_of_nonneg (by grind only : 0 ≤ (0:Real))]; grind only

/-- Uniform exponential-scale bound for the weighted residue-class sum. -/
theorem abs_lambdaSum_exp_le (d M r : Nat) (v : Real) :
    Real.abs (lambdaSum d M r (Real.exp v)) ≤ 2*Real.exp v := by
  let y := Real.exp v
  have hy : 0 < y := Real.exp_pos v
  have hyp := Real.pow_pos_of_pos hy r
  have floor : (Real.floor y : Real) ≤ y := (Real.floor_spec y (by grind only)).1
  let term := fun i : Nat => lambdaClass d M (i+1) / ((i+1 : Nat) : Real) * ((i+1 : Nat) : Real)^r
  let xs := List.range (Real.floor y)
  have bounds (i : Nat) (hi : i ∈ xs) : 0 ≤ term i ∧ term i ≤ 2*y^r := by
    have hn := Nat.succ_pos i
    have hk : 0 < ((i+1 : Nat) : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hn)
    have hle : i+1 ≤ Real.floor y := List.mem_range.mp hi
    have hr : ((i+1 : Nat) : Real) ≤ ((Real.floor y : Nat) : Real) := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr hle)
    have hpowle : ((i+1 : Nat) : Real)^r ≤ y^r := by
      have hrr : 0 ≤ (r : Real) := (Real.ofRat_le_ofRat _ _).mpr Rat.natCast_nonneg
      have h := Real.rpow_mono_base hk (show ((i+1 : Nat) : Real) ≤ y by grind only) hrr
      rwa [Real.rpow_natCast hk, Real.rpow_natCast hy] at h
    have hl := lambdaClass_nonneg_and_abs_le d M (i+1)
    rw [Real.abs_of_nonneg hl.1] at hl
    have inv := Field.IsOrdered.inv_pos_iff.mpr hk
    have prod := Field.mul_inv_cancel (show ((i+1 : Nat) : Real) ≠ 0 by grind only)
    have scaled := OrderedRing.mul_le_mul_of_nonneg_right hl.2 (show 0 ≤ (((i+1 : Nat) : Real))⁻¹ by grind only)
    have hq : lambdaClass d M (i+1) / ((i+1 : Nat) : Real) ≤ 2 := by rw [Field.div_eq_mul_inv]; grind only
    have hqn : 0 ≤ lambdaClass d M (i+1) / ((i+1 : Nat) : Real) := OrderedRing.mul_nonneg hl.1 (by grind only)
    have hpp := Real.pow_pos_of_pos hk r
    exact ⟨OrderedRing.mul_nonneg hqn (by grind only), by
      have := OrderedRing.mul_le_mul_of_nonneg_right hq (show 0 ≤ ((i+1 : Nat) : Real)^r by grind only)
      dsimp [term]; grind only⟩
  have h0 := listSum_mono (f := fun _ => (0 : Real)) (g := term) xs (fun i hi => (bounds i hi).1)
  have h2 := listSum_mono (f := term) (g := fun _ => 2*y^r) xs (fun i hi => (bounds i hi).2)
  rw [listSum_zero] at h0
  rw [listSum_const, show xs.length = Real.floor y by simp [xs]] at h2
  have hi := Field.IsOrdered.inv_pos_iff.mpr hyp
  have cancel := Field.mul_inv_cancel (show y^r ≠ 0 by grind only)
  change Real.abs (listSum term xs / y^r) ≤ 2*y
  rw [Field.div_eq_mul_inv, Real.abs_of_nonneg (OrderedRing.mul_nonneg h0 (by grind only))]
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right h2 (show 0 ≤ (y^r)⁻¹ by grind only)
  have coefficient : ((Real.floor y : Real)*(2*y^r))*(y^r)⁻¹ = 2*(Real.floor y : Real) := by
    calc _ = ((Real.floor y : Real)*2)*((y^r)*(y^r)⁻¹) := by simp only [Semiring.mul_assoc]
         _ = _ := by rw [cancel, Semiring.mul_one, CommSemiring.mul_comm]
  rw [coefficient] at scaled
  have last := OrderedRing.mul_le_mul_of_nonneg_left floor (show 0 ≤ (2:Real) by grind only)
  exact Std.IsPreorder.le_trans _ _ _ scaled last
section
open Lean.Grind Kernel.Operators

/-- A unit modulo `M` has a multiplicative inverse already represented by a natural. -/
theorem exists_modular_inverse {u M : Nat} (hc : u.Coprime M) : ∃ s, (u*s)%M = 1%M := by
  obtain ⟨x, hx, hy⟩ := chineseRemainder hc 0 1
  rw [Nat.zero_mod] at hx
  obtain ⟨s, rfl⟩ := Nat.dvd_of_mod_eq_zero hx
  exact ⟨s, hy⟩

/-- Multiplication by a reduced residue permutes every residue class modulo `M`. -/
theorem mul_perm_residues {u M : Nat} (hu : u.Coprime M) (hM : 0 < M) :
    ((List.range M).map (fun a => (u*a)%M)).Perm (List.range M) := by
  obtain ⟨s, inv⟩ := exists_modular_inverse hu
  have undo (x y : Nat) (h : (x*y)%M = 1%M) (a : Nat) : (x*((y*a)%M))%M = a%M := by
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod (x*y), h, Nat.mod_mul_mod, Nat.one_mul]
  have inj : ((List.range M).map fun a => (u*a)%M).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (R := fun a b : Nat => a ≠ b) _ List.nodup_range
    intro a b ha hb ne eq
    have c := congrArg (fun j => (s*j)%M) eq
    change (s*((u*a)%M))%M = (s*((u*b)%M))%M at c
    have inv' : (s*u)%M = 1%M := by rwa [Nat.mul_comm]
    rw [undo _ _ inv', undo _ _ inv', Nat.mod_eq_of_lt (List.mem_range.mp ha), Nat.mod_eq_of_lt (List.mem_range.mp hb)] at c
    exact ne c
  apply (List.perm_ext_iff_of_nodup inj List.nodup_range).mpr
  intro a
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨b, _, rfl⟩; exact Nat.mod_lt _ hM
  · intro ha; exact ⟨(s*a)%M, Nat.mod_lt _ hM, (undo _ _ inv a).trans (Nat.mod_eq_of_lt ha)⟩

namespace DirichletChar

@[simp] theorem apply_emod {M : Nat} (χ : DirichletChar M) (a : Int) : χ (a%M) = χ a := by
  have h := Int.emod_add_ediv_mul a M
  rw [show a % M = a+(-(a/M))*M by grind only, χ.periodic]

/-- The sum over a complete period vanishes for a nonprincipal character. -/
theorem sum_eq_zero_of_ne_one {M : Nat} (hM : 0 < M) (χ : DirichletChar M) (hne : χ ≠ 1) :
    listSum (fun n : Nat => χ n) (List.range M) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : Int, χ a ≠ (1 : DirichletChar M) a := by
    exact Classical.byContradiction fun h => hne (ext fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩)
  have hc : a.natAbs.Coprime M := by
    exact Classical.byContradiction fun h => ha (by rw [χ.zero_of_nonunit a h, one_apply, ite_eq_right h])
  rw [one_apply, ite_eq_left hc] at ha
  let u := (a%M).toNat
  have hm0 : 0 ≤ a % M := Int.emod_nonneg _ (by omega)
  have hu : (u : Int) = a % M := Int.toNat_of_nonneg hm0
  have hper : χ u = χ a := by rw [hu, apply_emod]
  have hcu : u.Coprime M := by
    have modId := Int.emod_add_ediv_mul a M
    have diff : a%M = a+(-(a/M))*M := by grind only
    have cast : (u : Int).natAbs = u := rfl
    rw [← cast, hu, diff, coprime_periodic]; exact hc
  let S := listSum (fun n : Nat => χ n) (List.range M)
  have result : ∀ i : Nat, χ ((u*i)%M : Nat) = χ u*χ i := by
    intro i
    rw [Int.natCast_emod, apply_emod, Int.natCast_mul, χ.map_mul]
  have eq : S = χ u*S := by
    calc
      _ = listSum (fun n : Nat => χ n) ((List.range M).map (fun a => (u*a)%M)) := (listSum_perm _ (mul_perm_residues hcu hM)).symm
      _ = listSum (fun i : Nat => χ u * χ i) (List.range M) := by rw [listSum_map]; exact listSum_congr_on (fun i _ => result i)
      _ = _ := listSum_scale ..
  change S = 0
  by_cases hz : S = 0
  · exact hz
  · have cancel := Field.mul_inv_cancel hz
    have same : χ u = 1 := by
      calc χ u = (χ u*S)*S⁻¹ := by rw [Semiring.mul_assoc, cancel, Semiring.mul_one]
           _ = 1 := by rw [← eq, cancel]
    exact False.elim (ha (hper.symm.trans same))
end DirichletChar
end

section
open Std Lean.Grind Kernel.Analysis Kernel.Operators Complex

/-- The positive-sign additive Fourier character of the real line modulo one. -/
noncomputable def fourierWave (x : Real) : Complex := exp (I*ofReal (2*Real.pi*x))

theorem fourierWave_add (x y : Real) : fourierWave (x+y)=fourierWave x*fourierWave y := by
  dsimp only [fourierWave]
  rw [show I*ofReal (2*Real.pi*(x+y))=I*ofReal (2*Real.pi*x)+I*ofReal (2*Real.pi*y) by ton_prove,exp_add]

theorem fourierWave_zero : fourierWave 0=1 := by
  dsimp [fourierWave]; rw [show I*ofReal (2*Real.pi*0)=0 by ton_prove,exp_zero]

theorem fourierWave_norm (x : Real) : cNorm (fourierWave x)=1 := by
  dsimp only [fourierWave]; rw [cNorm_exp,show (I*ofReal (2*Real.pi*x)).re=0 by simp only [I,mul_re,ofReal_re,ofReal_im]; grind only,Real.exp_zero]

theorem fourierWave_neg (x : Real) : fourierWave (-x)=conj (fourierWave x) := by
  dsimp only [fourierWave]
  have e : I*ofReal (2*Real.pi*(-x))=conj (I*ofReal (2*Real.pi*x)) := by
    apply Complex.ext <;> simp only [I,mul_re,mul_im,ofReal_re,ofReal_im,conj] <;> grind only
  rw [e]
  apply Complex.ext <;> simp only [exp,conj,Real.cos_neg,Real.sin_neg] <;> grind only

@[simp] theorem fourierWave_quarter : fourierWave (1/4) = I := by
  have ang : I*ofReal (2*Real.pi*(1/4))=⟨0,Real.pi/2⟩ := by
    apply Complex.ext <;> simp only [I,mul_re,mul_im,ofReal_re,ofReal_im] <;> grind only
  rw [fourierWave,ang]
  apply Complex.ext <;> simp only [exp,I,Real.exp_zero,Real.cos_pi_div_two,Real.sin_pi_div_two] <;> grind only

@[simp] theorem fourierWave_half : fourierWave (1/2) = -1 := by
  rw [show (1/2:Real) = 1/4+1/4 by ton_prove, fourierWave_add, fourierWave_quarter]
  ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, I] <;> grind only

@[simp] theorem fourierWave_one : fourierWave 1 = 1 := by
  rw [show (1:Real) = 1/2+1/2 by ton_prove, fourierWave_add, fourierWave_half]; grind only

@[ton_fold] theorem fourierWave_nat_mul (x : Real) (n : Nat) : fourierWave ((n : Real)*x) = fourierWave x ^ n := by
  induction n with
  | zero => simp only [Semiring.natCast_zero, Semiring.zero_mul, fourierWave_zero, Semiring.pow_zero]
  | succ n ih => rw [Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul, fourierWave_add, ih, Semiring.pow_succ]

theorem fourierWave_nat (n : Nat) : fourierWave (n : Real)=1 := by
  induction n with
  | zero => rw [Semiring.natCast_zero,fourierWave_zero]
  | succ n ih => rw [Semiring.natCast_succ,fourierWave_add,ih,fourierWave_one,Semiring.one_mul]

theorem fourierWave_int (n : Int) : fourierWave (n : Real)=1 := by
  cases n with
  | ofNat n =>
    change fourierWave ((n : Int) : Real)=1
    rw [Ring.intCast_natCast]; exact fourierWave_nat n
  | negSucc n =>
    change fourierWave ((-((n : Int)+1) : Int) : Real)=1
    rw [Ring.intCast_negSucc,fourierWave_neg]
    rw [show (n : Real)+1=((n+1 : Nat) : Real) by rw [Semiring.natCast_succ],fourierWave_nat]
    exact show conj 1=1 by ton_prove

theorem fourierWave_period (x : Real) (n : Int) : fourierWave (x+(n : Real))=fourierWave x := by
  rw [fourierWave_add,fourierWave_int,Semiring.mul_one]

/-- A positive proper fraction of a full turn does not return to one. -/
theorem fourierWave_ne_one {t : Real} (ht : 0 < t) (h1 : t < 1) : fourierWave t ≠ 1 := by
  have hp := Real.pi_gt_three
  have hP := Real.pi_lt_four
  have quarter (x : Real) (hx : 0 < x) (hxq : x ≤ 1/4) : 0 < (fourierWave x).im := by
    have pos := OrderedRing.mul_pos (show 0 < 2*Real.pi by grind only) hx
    have upper := OrderedRing.mul_le_mul_of_nonneg_left hxq (show 0 ≤ 2*Real.pi by grind only)
    have quarterAngle : 2*Real.pi*(1/4) = Real.pi/2 := by ton_prove
    rw [quarterAngle] at upper
    have im : (fourierWave x).im = Real.sin (2*Real.pi*x) := by
      have arg : I*ofReal (2*Real.pi*x) = ⟨0, 2*Real.pi*x⟩ := by
        apply Complex.ext <;> simp only [I, mul_re, mul_im, ofReal_re, ofReal_im] <;> grind only
      rw [fourierWave, arg]; change Real.exp 0 * Real.sin _ = _
      rw [Real.exp_zero, Semiring.one_mul]
    rw [im]; exact Real.sin_pos_of_pos_of_le_two pos (by grind only)
  have half (x : Real) (hx : 0 < x) (hx2 : x ≤ 1/2) (e : fourierWave x = 1) : False := by
    by_cases small : x ≤ 1/4
    · have pos := quarter x hx small; rw [e, Complex.one_im] at pos; grind only
    by_cases endpt : x = 1/2
    · rw [endpt, fourierWave_half] at e
      have hr := congrArg Complex.re e
      simp only [Complex.neg_re, Complex.one_re] at hr; grind only
    have pos := quarter (1/2-x) (by grind only) (by grind only)
    have relation := fourierWave_add (1/2-x) x
    rw [show 1/2-x+x = (1/2:Real) by grind only, fourierWave_half, e, Semiring.mul_one] at relation
    rw [← relation, Complex.neg_im, Complex.one_im] at pos; grind only
  intro e
  by_cases left : t ≤ 1/2
  · exact half t ht left e
  · have relation := fourierWave_add (1-t) t
    rw [show 1-t+t = (1:Real) by grind only, fourierWave_one, e, Semiring.mul_one] at relation
    exact half _ (by grind only) (by grind only) relation.symm

noncomputable def additiveCharacter (q : Nat) (k : Int) : Complex := fourierWave ((k : Real)/(q : Real))

end

section
open Lean.Grind Kernel.Operators Complex

@[ton_fold] theorem additiveCharacter_add (q : Nat) (a b : Int) :
    additiveCharacter q (a+b) = additiveCharacter q a * additiveCharacter q b := by
  simp only [additiveCharacter, Ring.intCast_add]
  rw [show ((a:Real)+(b:Real))/(q:Real) = (a:Real)/q+(b:Real)/q by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Semiring.right_distrib], fourierWave_add]

theorem additiveCharacter_emod {q : Nat} (hq : 0 < q) (k : Int) :
    additiveCharacter q (k%q) = additiveCharacter q k := by
  have hd : 0 < (q : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hq)
  have h := congrArg (fun n : Int => (n : Real)) (Int.emod_add_ediv_mul k q)
  rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast] at h
  have inv := Field.mul_inv_cancel (show (q:Real) ≠ 0 by grind only)
  have e : (k : Real)/(q:Real) = (((k%(q:Int)):Int):Real)/(q:Real)+(((k/(q:Int)):Int):Real) := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
  simp only [additiveCharacter]; rw [e, fourierWave_period]

theorem additiveCharacter_eq_one_iff {q : Nat} (hq : 0 < q) (k : Int) : additiveCharacter q k = 1 ↔ k%q = 0 := by
  rw [← additiveCharacter_emod hq k]
  by_cases hzero : k%q = 0
  · rw [hzero]; simp only [additiveCharacter, Ring.intCast_zero, Field.div_eq_mul_inv, Semiring.zero_mul, fourierWave_zero]
  · have rem := Int.emod_nonneg k (show (q:Int) ≠ 0 by omega)
    have rlt := Int.emod_lt_of_pos k (show (0:Int) < q by omega)
    have rpos : 0 < (((k%(q:Int)):Int):Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.intCast_lt_intCast.mpr (show (0:Int) < k % q by omega))
    have rltR : (((k%(q:Int)):Int):Real) < (q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.intCast_lt_intCast.mpr rlt)
    have qpos : 0 < (q : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hq)
    have ip := Field.IsOrdered.inv_pos_iff.mpr qpos
    have bound := OrderedRing.mul_lt_mul_of_pos_right rltR ip
    rw [Field.mul_inv_cancel (show (q:Real) ≠ 0 by grind only)] at bound
    exact ⟨fun e => False.elim ((fourierWave_ne_one (OrderedRing.mul_pos rpos ip) bound) e), fun hz => False.elim (hzero hz)⟩

@[ton_fold] theorem additiveCharacter_nat_mul (q : Nat) (k : Int) (j : Nat) :
    additiveCharacter q (k*j) = additiveCharacter q k ^ j := by
  simp only [additiveCharacter, Ring.intCast_mul, Ring.intCast_natCast]
  rw [show ((k:Real)*(j:Real))/(q:Real) = (j:Real)*((k:Real)/(q:Real)) by simp only [Field.div_eq_mul_inv]; grind only,
    fourierWave_nat_mul]

/-- The complete additive character sum detects the zero residue. -/
theorem sum_additiveCharacter {q : Nat} (hq : 0 < q) (k : Int) :
    listSum (fun j : Nat => additiveCharacter q (k*j)) (List.range q) = if k%q = 0 then (q:Complex) else 0 := by
  let z := additiveCharacter q k
  have e : listSum (fun j : Nat => additiveCharacter q (k*j)) (List.range q) = listSum (fun j => z^j) (List.range q) :=
    listSum_congr_on (fun j _ => additiveCharacter_nat_mul q k j)
  rw [e]
  by_cases h : k%q = 0
  · have hz : z = 1 := (additiveCharacter_eq_one_iff hq _).mpr h
    simp only [hz, Semiring.one_pow, listSum_const, List.length_range, Semiring.mul_one, ite_eq_left h]
  · have hz : z ≠ 1 := fun he => h ((additiveCharacter_eq_one_iff hq _).mp he)
    have order : z^q = 1 := by
      rw [← additiveCharacter_nat_mul]; apply (additiveCharacter_eq_one_iff hq _).mpr; simp
    have geom (n : Nat) : listSum (fun j => z^j) (List.range n) * (1-z) = 1-z^n := by
      induction n with
      | zero => simp only [List.range_zero, listSum, Semiring.zero_mul, Semiring.pow_zero]; grind only
      | succ i ih => rw [List.range_succ, listSum_append, listSum, listSum, Semiring.add_zero, Semiring.pow_succ]; grind only
    have product := geom q
    rw [order] at product
    have nonzero : 1-z ≠ 0 := by intro he; apply hz; grind only
    have inv := Field.mul_inv_cancel nonzero
    rw [ite_eq_right h]
    calc _ = (listSum (fun j => z^j) (List.range q) * (1-z)) * (1-z)⁻¹ := by rw [Semiring.mul_assoc, inv, Semiring.mul_one]
         _ = _ := by rw [product]; grind only

/-- The forward finite Fourier transform, with the negative exponential sign. -/
noncomputable def finiteFourierTransform (q : Nat) (f : Fin q → Complex) (k : Fin q) : Complex :=
  listSum (fun j : Fin q => f j * conj (additiveCharacter q ((k.val : Int)*j.val))) (List.finRange q)

/-- The classical Gauss sum uses the positive additive character. -/
noncomputable def gaussSum {q : Nat} (χ : DirichletChar q) : Complex :=
  listSum (fun a : Nat => χ a * additiveCharacter q a) (List.range q)
end

section
open Lean.Grind Kernel.Operators Complex
namespace DirichletChar

@[ton_fold] theorem map_pow {M : Nat} (χ : DirichletChar M) (a : Int) (n : Nat) : χ (a^n) = (χ a)^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero, χ.map_one]
  | succ n ih => rw [Int.pow_succ, χ.map_mul, ih, Semiring.pow_succ]

/-- Every complex value of a finite-level Dirichlet character has norm at most one. -/
theorem norm_le_one {M : Nat} (hM : 0 < M) (χ : DirichletChar M) (a : Int) : cNorm (χ a) ≤ 1 := by
  have rep : ∃ i j : Nat, i < j ∧ a^i % M = a^j % M := by
    apply Classical.byContradiction
    intro none
    let f := fun k : Nat => (a^k % M).toNat
    have inj : ∀ i j : Nat, i ≠ j → f i ≠ f j := by
      intro i j ne eq
      have hi := Int.emod_nonneg (a^i) (show (M:Int) ≠ 0 by omega)
      have hj := Int.emod_nonneg (a^j) (show (M:Int) ≠ 0 by omega)
      have equal := congrArg (fun k : Nat => (k:Int)) eq
      change (((a^i % M).toNat : Nat) : Int) = (((a^j % M).toNat : Nat) : Int) at equal
      rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj] at equal
      by_cases lt : i < j
      · exact none ⟨i, j, lt, equal⟩
      · exact none ⟨j, i, by omega, equal.symm⟩
    have dup : ((List.range (M+1)).map f).Nodup := List.Pairwise.map f inj List.nodup_range
    have sub : ((List.range (M+1)).map f) ⊆ List.range M := by
      intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      have hi := Int.emod_lt_of_pos (a^k) (show (0:Int)< M by omega)
      apply List.mem_range.mpr; dsimp [f]; omega
    have size := List.Nodup.length_le_of_subset dup sub
    simp only [List.length_map, List.length_range] at size; omega
  obtain ⟨i, j, hij, eq⟩ := rep
  have he := congrArg χ eq
  rw [χ.apply_emod, χ.apply_emod, χ.map_pow, χ.map_pow] at he
  have normpow (z : Complex) (k : Nat) : cNorm (z^k)=(cNorm z)^k := by
    induction k with
    | zero => simp only [Semiring.pow_zero, cNorm_one]
    | succ k ih => rw [Semiring.pow_succ, cNorm_mul, ih, Semiring.pow_succ]
  have hp := congrArg cNorm he
  rw [normpow, normpow] at hp
  by_cases hi : 1 < cNorm (χ a)
  · have hpos : 0 < cNorm (χ a) := by grind only
    have inc (k : Nat) : cNorm (χ a)^k < cNorm (χ a)^(k+1) := by
      have h := OrderedRing.mul_lt_mul_of_pos_left hi (Real.pow_pos_of_pos hpos k)
      rwa [Semiring.mul_one, ← Semiring.pow_succ] at h
    have mono (x y : Nat) (hy : x ≤ y) : cNorm (χ a)^x ≤ cNorm (χ a)^y := by
      induction y with
      | zero =>
        have e : x = 0 := by omega
        subst x; grind only
      | succ y ih =>
        by_cases eq : x = y+1
        · rw [eq]; grind only
        · have := ih (by omega); have := inc y; grind only
    have := mono (i+1) j hij
    have := inc i; grind only
  · grind only
end DirichletChar
end

section
open Lean.Grind Kernel.Operators

/-- Divisors of `p*n` split into divisors of `n` prime to `p`, and `p`
times all divisors of `n`. -/
theorem divisors_prime_mul {p n : Nat} (hp : Near.IsPrime p) (hn : 0 < n) :
    (positiveDivisors (p*n)).Perm (((positiveDivisors n).filter (fun d => decide (¬ p ∣ d))) ++
      (positiveDivisors n).map (fun d => p*d)) := by
  have ppos : 0 < p := by have := hp.1; omega
  have npos := Nat.mul_pos ppos hn
  have disjoint : (((positiveDivisors n).filter (fun d => decide (¬ p ∣ d))) ++
      (positiveDivisors n).map (fun d => p*d)).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.Pairwise.filter _ (positiveDivisors_nodup _), List.Pairwise.map _ ?_ (positiveDivisors_nodup _), ?_⟩
    · intro a b hab he; exact hab (Nat.eq_of_mul_eq_mul_left ppos he)
    · intro a ha b hb eq
      have hnot : ¬ p ∣ a := _root_.of_decide_eq_true (List.mem_filter.mp ha).2
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
      exact hnot ⟨d, eq⟩
  apply (List.perm_ext_iff_of_nodup (positiveDivisors_nodup _) disjoint).mpr
  intro d
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_map, mem_positiveDivisors]
  constructor
  · rintro ⟨_, dpos, hd⟩
    by_cases pd : p ∣ d
    · obtain ⟨k, rfl⟩ := pd
      have hk : 0 < k := Nat.pos_of_ne_zero fun h => by subst k; simp at dpos
      exact Or.inr ⟨k, ⟨Nat.ne_of_gt hn, hk, (Nat.mul_dvd_mul_iff_left ppos).mp hd⟩, rfl⟩
    · have cop : d.Coprime p := by
        rcases hp.2 (d.gcd p) (Nat.gcd_dvd_right d p) with hz | he
        · exact hz
        · exact False.elim (pd (he ▸ Nat.gcd_dvd_left d p))
      exact Or.inl ⟨⟨Nat.ne_of_gt hn, dpos, cop.dvd_of_dvd_mul_left hd⟩, pd⟩
  · rintro (⟨⟨_, dpos, hd⟩, _⟩ | ⟨k, ⟨_, kpos, hk⟩, rfl⟩)
    · exact ⟨Nat.ne_of_gt npos, dpos, Nat.dvd_trans hd (show n ∣ p*n from ⟨p, Nat.mul_comm _ _⟩)⟩
    · exact ⟨Nat.ne_of_gt npos, Nat.mul_pos ppos kpos, (Nat.mul_dvd_mul_iff_left ppos).mpr hk⟩

/-- Multiplying by a prime changes the Möbius sign on integers prime to it,
and gives zero on multiples of its square. -/
@[ton_fold] theorem moebius_prime_mul {p n : Nat} (hp : Near.IsPrime p) (hn : 0 < n) :
    moebius (p*n) = if p ∣ n then 0 else -moebius n := by
  let g := fun d : Nat => (if p ∣ d then 0 else moebius d) + moebius (p*d)
  have zeroSum (m : Nat) (hm : 0 < m) : listSum g (positiveDivisors m) = 0 := by
    have h := moebius_divisor_sum (p*m)
    have notone : p*m ≠ 1 := by have := hp.1; have := Nat.le_mul_of_pos_right p hm; omega
    rw [ite_eq_right notone, listSum_perm _ (divisors_prime_mul hp hm), listSum_append, listSum_filter, listSum_map] at h
    simp only [decide_eq_true_eq, ite_not] at h
    simpa only [g, listSum_add] using h
  have vanish (m : Nat) (hm : 0 < m) : g m = 0 := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      have h := zeroSum m hm
      rw [positiveDivisors, ite_eq_right (Nat.ne_of_gt hm), listSum_filter, List.range_succ, listSum_append] at h
      simp only [decide_eq_true_eq, listSum, ite_eq_left (show 0 < m ∧ m ∣ m from ⟨hm,Nat.dvd_refl m⟩), Int.add_zero] at h
      have small : listSum (fun d => if 0 < d ∧ d ∣ m then g d else 0) (List.range m) = 0 := by
        calc _ = listSum (fun _ => (0:Int)) (List.range m) := by
               apply listSum_congr_on
               intro d hd; split
               · rename_i good; exact ih d (List.mem_range.mp hd) good.1
               · rfl
             _ = 0 := listSum_zero _
      rw [small] at h; omega
  have value := vanish n hn
  dsimp only [g] at value
  by_cases div : p ∣ n
  · rw [ite_eq_left div] at value ⊢; omega
  · rw [ite_eq_right div] at value ⊢; omega

theorem moebius_range (n : Nat) : moebius n = -1 ∨ moebius n = 0 ∨ moebius n = 1 := by
  by_cases nz : n = 0
  · simp [nz]
  have hn := Nat.pos_of_ne_zero nz
  induction Near.primes_complete.mpr hn with
  | one => simp
  | @step p n hp hderive ih =>
    have hn := Near.primes_complete.mp hderive
    have h := ih (Nat.ne_of_gt hn) hn
    rw [moebius_prime_mul hp hn]
    split <;> omega

theorem moebius_abs_le_one (n : Nat) : Real.abs (moebius n : Real) ≤ 1 := by
  rcases moebius_range n with h | h | h
  · rw [h]; change Real.abs (-1) ≤ 1
    rw [Real.abs_of_neg (by grind only : (-1:Real)<0)]; grind only
  · rw [h]; change Real.abs 0 ≤ 1
    rw [Real.abs_of_nonneg (by grind only : (0:Real)≤0)]; grind only
  · rw [h]; change Real.abs 1 ≤ 1
    rw [Real.abs_of_nonneg (by grind only : (0:Real)≤1)]; grind only
end

end RH.GRH

namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

/-- Reduction of units is surjective between a positive modulus and any divisor. -/
theorem exists_unit_lift {d q : Nat} (hq : 0 < q) (a : Nat) (ha : a.Coprime d) :
    ∃ u : Nat, u.Coprime q ∧ u%d = a%d := by
  let primes := (primesBelow (q+1)).filter (fun p => decide (¬ p ∣ d))
  have all : ∀ p ∈ primes, d.Coprime p := by
    intro p h; have item := List.mem_filter.mp h
    have hp := (mem_primesBelow.mp item.1).2
    have nd : ¬ p ∣ d := _root_.of_decide_eq_true item.2
    rcases hp.2 (d.gcd p) (Nat.gcd_dvd_right d p) with h₁ | he
    · exact h₁
    · exact False.elim (nd (he ▸ Nat.gcd_dvd_left d p))
  have prodCoprime (L : List Nat) (h : ∀ p ∈ L, d.Coprime p) : d.Coprime L.prod := by
    induction L with
    | nil => simp
    | cons p L ih => exact (h p (by simp)).mul_right (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))
  obtain ⟨u, hleft, hright⟩ := chineseRemainder (prodCoprime primes all) a 1
  refine ⟨u, ?_, hleft⟩
  have gcdpos := Nat.gcd_pos_of_pos_right u hq
  by_cases good : u.gcd q = 1
  · exact good
  · obtain ⟨p, hp, pg⟩ := Near.exists_prime_dvd (show 2 ≤ u.gcd q by omega)
    have pu := Nat.dvd_trans pg (Nat.gcd_dvd_left u q)
    have pq := Nat.dvd_trans pg (Nat.gcd_dvd_right u q)
    have modU := Nat.mod_eq_zero_of_dvd pu
    by_cases pd : p ∣ d
    · have eq := congrArg (· % p) hleft
      rw [Nat.mod_mod_of_dvd _ pd, Nat.mod_mod_of_dvd _ pd, modU] at eq
      have pa := Nat.dvd_of_mod_eq_zero eq.symm
      have h1 : p ∣ 1 := ha ▸ Nat.dvd_gcd pa pd
      have := Nat.le_of_dvd Nat.zero_lt_one h1; have := hp.1; omega
    · have hm : p ∈ primes := List.mem_filter.mpr ⟨mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hq pq), hp⟩, decide_eq_true pd⟩
      have dvdProd (L : List Nat) (mem : p ∈ L) : p ∣ L.prod := by
        induction L with
        | nil => simp at mem
        | cons s L ih =>
          rcases List.mem_cons.mp mem with eq | tail
          · subst s; exact ⟨L.prod, rfl⟩
          · exact Nat.dvd_trans (ih tail) (show L.prod ∣ s*L.prod from ⟨s, Nat.mul_comm _ _⟩)
      have pp := dvdProd primes hm
      have eq := congrArg (· % p) hright
      rw [Nat.mod_mod_of_dvd _ pp, Nat.mod_mod_of_dvd _ pp, modU, Nat.mod_eq_of_lt hp.1] at eq
      omega

/-- Integer forms of the simultaneous lift, with the target residue unchanged. -/
theorem exists_int_unit_lift {d q : Nat} (hd : d ∣ q) (hq : 0 < q) (a : Int) (ha : a.natAbs.Coprime d) :
    ∃ x : Int, x.natAbs.Coprime q ∧ x%d = a%d := by
  have dpos : 0 < d := Nat.pos_of_ne_zero fun hz => by subst d; have := Nat.eq_zero_of_zero_dvd hd; omega
  let r := (a%d).toNat
  have er : (r:Int) = a%d := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have rem := Int.emod_add_ediv_mul a d
  have cop : r.Coprime d := by
    change (r:Int).natAbs.Coprime d
    rw [er, show a%d = a+(-(a/d))*d by grind only, DirichletChar.coprime_periodic]; exact ha
  obtain ⟨x, hx, he⟩ := exists_unit_lift hq r cop
  refine ⟨(x:Int), hx, ?_⟩
  have e := congrArg (fun z : Nat => (z:Int)) he
  rw [Int.natCast_emod, Int.natCast_emod, er, Int.emod_emod] at e; exact e
end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

/-- A character takes unit-modulus values on the units of its level. -/
theorem DirichletChar.norm_eq_one_of_coprime {M : Nat} (hM : 0 < M) (χ : DirichletChar M)
    (u : Nat) (cu : u.Coprime M) : cNorm (χ u) = 1 := by
  obtain ⟨s, inv⟩ := exists_modular_inverse cu
  have e : χ u * χ s = 1 := by
    have cv := congrArg (fun i : Nat => χ (i : Int)) inv
    simp only [Int.natCast_emod, χ.apply_emod, Int.natCast_mul, χ.map_mul, Int.natCast_one, χ.map_one] at cv
    exact cv
  have h := congrArg cNorm e
  rw [cNorm_mul, cNorm_one] at h
  have x := χ.norm_le_one hM u
  have y := χ.norm_le_one hM s
  have hi := OrderedRing.mul_le_mul_of_nonneg_left y (cNorm_nonneg (χ u))
  rw [h, Semiring.mul_one] at hi; grind only

/-- The Gauss sum at a natural frequency `k`. -/
noncomputable def gaussSumAt {q : Nat} (χ : DirichletChar q) (k : Int) : Complex :=
  listSum (fun a : Nat => χ a * additiveCharacter q (k*a)) (List.range q)

@[simp] theorem gaussSumAt_one {q : Nat} (χ : DirichletChar q) : gaussSumAt χ 1 = gaussSum χ := by
  simp only [gaussSumAt, gaussSum, Int.one_mul]

end RH.GRH

namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

/-- A character descends along reduction of units exactly when it is constant on the fibers. -/
theorem DirichletChar.admitsLevel_of_constant_on_fibers {d q : Nat} (hd : d ∣ q) (hq : 0 < q)
    (χ : DirichletChar q) (H : ∀ x y : Int, x.natAbs.Coprime q → y.natAbs.Coprime q →
      x % d = y % d → χ x = χ y) : χ.AdmitsLevel d := by
  classical
  let lift := fun (a : Int) (h : a.natAbs.Coprime d) => (exists_int_unit_lift hd hq a h).choose
  let f := fun a : Int => if h : a.natAbs.Coprime d then χ (lift a h) else 0
  have agrees (a x : Int) (ha : a.natAbs.Coprime d) (hx : x.natAbs.Coprime q) (he : x%d=a%d) : f a=χ x := by
    have hl := (exists_int_unit_lift hd hq a ha).choose_spec
    exact (dite_eq_left ha).trans (H _ x hl.1 hx (hl.2.trans he.symm))
  refine ⟨hd, ⟨f, ?_, ?_, ?_, fun a h => dite_eq_right h⟩, ?_⟩
  · exact (agrees 1 1 (by simp) (by simp) rfl).trans χ.map_one
  · intro a b
    by_cases ha : a.natAbs.Coprime d
    · by_cases hb : b.natAbs.Coprime d
      · have hab : (a*b).natAbs.Coprime d := by rw [Int.natAbs_mul]; exact ha.mul_left hb
        have la := (exists_int_unit_lift hd hq a ha).choose_spec
        have lb := (exists_int_unit_lift hd hq b hb).choose_spec
        have hr : (lift a ha * lift b hb) % d = (a*b) % d := by
          rw [Int.mul_emod, la.2, lb.2, ← Int.mul_emod]
        rw [agrees _ _ hab (by rw [Int.natAbs_mul]; exact la.1.mul_left lb.1) hr, χ.map_mul,
          agrees _ _ ha la.1 la.2, agrees _ _ hb lb.1 lb.2]
      · simp [f, Int.natAbs_mul, Nat.coprime_mul_iff_left, hb, Semiring.mul_zero]
    · simp [f, Int.natAbs_mul, Nat.coprime_mul_iff_left, ha, Semiring.zero_mul]
  · intro a k
    by_cases ha : a.natAbs.Coprime d
    · have la := (exists_int_unit_lift hd hq a ha).choose_spec
      rw [agrees _ _ ((DirichletChar.coprime_periodic d a k).mpr ha) la.1 (by simpa using la.2),
        agrees _ _ ha la.1 la.2]
    · simp [f, DirichletChar.coprime_periodic, ha]
  · apply DirichletChar.ext; intro a
    change (if a.natAbs.Coprime q then f a else 0) = χ a
    by_cases ha : a.natAbs.Coprime q
    · exact (ite_eq_left ha).trans (agrees a a (ha.coprime_dvd_right hd) ha rfl)
    · exact (ite_eq_right ha).trans (χ.zero_of_nonunit a ha).symm

theorem gaussSumAt_emod {q : Nat} (hq : 0 < q) (χ : DirichletChar q) (k : Int) :
    gaussSumAt χ (k%q) = gaussSumAt χ k := by
  apply listSum_congr_on
  intro a _
  rw [additiveCharacter_nat_mul, additiveCharacter_nat_mul, additiveCharacter_emod hq]

/-- Multiplying a frequency by a unit acts on the Fourier coefficient by its inverse character. -/
theorem gaussSumAt_mul_unit {q : Nat} (hq : 0 < q) (χ : DirichletChar q) (k u : Int)
    (hu : u.natAbs.Coprime q) : χ u * gaussSumAt χ (k*u) = gaussSumAt χ k := by
  let r := (u%q).toNat
  have er : (r:Int) = u%q := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have rem := Int.emod_add_ediv_mul u q
  have cr : r.Coprime q := by
    change (r:Int).natAbs.Coprime q
    rw [er, show u%q = u+(-(u/q))*q by grind only, DirichletChar.coprime_periodic]
    exact hu
  let term := fun b : Nat => χ b * additiveCharacter q (k*b)
  have eq (a : Nat) : χ u * (χ a * additiveCharacter q ((k*u)*a)) = term ((r*a)%q) := by
    dsimp [term]
    rw [χ.apply_emod, χ.map_mul, er, χ.apply_emod, ← Semiring.mul_assoc]
    congr 1
    rw [Int.mul_assoc, ← additiveCharacter_emod hq, ← additiveCharacter_emod hq (k*(((u%q)*a)%q)), Int.mul_emod k,
      Int.mul_emod k (((u%q)*a)%q), Int.emod_emod, Int.mul_emod u]
    have eqm := Int.mul_emod (u%q) (a:Int) (q:Int)
    rw [Int.emod_emod] at eqm
    rw [← eqm]
  change χ u * listSum _ (List.range q) = listSum term (List.range q)
  rw [← listSum_scale]
  exact (listSum_congr_on (fun a _ => eq a)).trans ((listSum_map ..).symm.trans
    (listSum_perm _ (mul_perm_residues cr hq)))

/-- At a nonunit frequency a primitive character has vanishing Fourier coefficient. -/
theorem gaussSumAt_nonunit {q k : Nat} (hq : 0 < q) (χ : DirichletChar q)
    (hχ : χ.IsPrimitive) (hk : ¬ k.Coprime q) : gaussSumAt χ k = 0 := by
  apply Classical.byContradiction; intro hn
  let g := k.gcd q
  let d := q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have qfac : g*d = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right k q)
  have kfac : g*(k/g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k q)
  have hdq : d ∣ q := ⟨g, by rw [← qfac, Nat.mul_comm]⟩
  have hlevel := χ.admitsLevel_of_constant_on_fibers hdq hq (by
    intro x y hx hy hxy
    have hxsum := gaussSumAt_mul_unit hq χ k x hx
    have hysum := gaussSumAt_mul_unit hq χ k y hy
    have dx := Int.emod_add_ediv_mul x d
    have dy := Int.emod_add_ediv_mul y d
    have diff : x=y+(x/d-y/d)*d := by grind only
    have qfac' := congrArg (fun n : Nat => (n:Int)) qfac
    have kfac' := congrArg (fun n : Nat => (n:Int)) kfac
    rw [Int.natCast_mul] at qfac' kfac'
    have product : (k:Int)*x = k*y+((k/g:Nat):Int)*(x/d-y/d)*q := by grind only
    have equal : gaussSumAt χ ((k:Int)*x) = gaussSumAt χ ((k:Int)*y) := by
      rw [← gaussSumAt_emod hq χ ((k:Int)*x), product, Int.add_mul_emod_self_right, gaussSumAt_emod hq]
    rw [equal] at hxsum
    have hz : gaussSumAt χ ((k:Int)*y) ≠ 0 := fun e => hn (by rw [← hysum,e,Semiring.mul_zero])
    have he := congrArg (· * (gaussSumAt χ ((k:Int)*y))⁻¹) (hxsum.trans hysum.symm)
    simpa only [Semiring.mul_assoc, Field.mul_inv_cancel hz, Semiring.mul_one] using he)
  have same := hχ _ hlevel
  rw [same] at qfac
  have gone : g = 1 := Nat.eq_of_mul_eq_mul_right hq (qfac.trans (Nat.one_mul q).symm)
  exact hk gone
theorem norm_gaussSumAt_unit {q : Nat} (hq : 0 < q) (χ : DirichletChar q) (u : Nat) (hu : u.Coprime q) :
    cNorm (gaussSumAt χ u) = cNorm (gaussSum χ) := by
  have h := congrArg cNorm (show χ u * gaussSumAt χ u = gaussSum χ by simpa only [Int.one_mul, gaussSumAt_one] using gaussSumAt_mul_unit hq χ 1 u hu)
  rwa [cNorm_mul, χ.norm_eq_one_of_coprime hq u hu, Semiring.one_mul] at h
end RH.GRH

namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

@[ton_fold] theorem additiveCharacter_neg (q : Nat) (k : Int) :
    additiveCharacter q (-k) = conj (additiveCharacter q k) := by
  simp only [additiveCharacter, Ring.intCast_neg, Field.div_eq_mul_inv, Ring.neg_mul, fourierWave_neg]

/-- Fourier inversion on a complete system of residues. -/
theorem gaussSumAt_inversion {q n : Nat} (hn : n < q) (χ : DirichletChar q) :
    listSum (fun k : Nat => conj (additiveCharacter q ((n:Int)*k)) * gaussSumAt χ k)
      (List.range q) = (q:Complex)*χ n := by
  let R := List.range q
  let t := fun (a k : Nat) => χ a * additiveCharacter q (((a:Int)-n)*k)
  have row (k : Nat) : conj (additiveCharacter q ((n:Int)*k)) * gaussSumAt χ k = listSum (fun a => t a k) R := by
    unfold gaussSumAt; rw [← listSum_scale]
    apply listSum_congr_on; intro a _
    dsimp only [t]
    rw [← additiveCharacter_neg, show ((a:Int)-n)*k = -((n:Int)*k)+(k:Int)*a by grind only, additiveCharacter_add]
    grind only
  have col (a : Nat) (ha : a ∈ R) : listSum (t a) R = if a=n then (q:Complex)*χ n else 0 := by
    dsimp only [R,t]; rw [listSum_scale,sum_additiveCharacter (by omega)]
    have eq : ((a:Int)-n) % q = 0 ↔ a=n := by
      have ha := List.mem_range.mp ha
      rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    by_cases e : a=n
    · subst a; simp only [Int.sub_self, Int.zero_emod, ite_true]; grind only
    · simp [e, show ¬ ((a:Int)-n)%q=0 from fun h => e (eq.mp h), Semiring.mul_zero]
  have delta (L : List Nat) (hL : L.Nodup) (z : Complex) :
      listSum (fun a => if a=n then z else 0) L = if n ∈ L then z else 0 := by
    induction L with
    | nil => simp [listSum]
    | cons a L ih =>
      have nd := List.nodup_cons.mp hL
      rw [listSum, ih nd.2]; by_cases e : a=n
      · subst a; simp [nd.1,Semiring.add_zero]
      · simp [e,Ne.symm e,AddCommMonoid.zero_add]
  calc
    _ = listSum (fun k => listSum (fun a => t a k) R) R := listSum_congr_on (fun k _ => row k)
    _ = listSum (fun a => listSum (t a) R) R := listSum_swap _ _ _
    _ = _ := (listSum_congr_on col).trans ((delta R List.nodup_range _).trans (ite_eq_left (List.mem_range.mpr hn)))

/-- Parseval's identity for finite Gauss sums in complex coordinates. -/
theorem gaussSumAt_parseval (q : Nat) (χ : DirichletChar q) :
    listSum (fun k : Nat => gaussSumAt χ k * conj (gaussSumAt χ k)) (List.range q) =
      (q:Complex)*listSum (fun a : Nat => χ a * conj (χ a)) (List.range q) := by
  let R := List.range q
  let t := fun (k a : Nat) => conj (χ a) * (conj (additiveCharacter q ((a:Int)*k)) * gaussSumAt χ k)
  have row (k : Nat) : gaussSumAt χ k * conj (gaussSumAt χ k) = listSum (t k) R := by
    conv => lhs; rhs; arg 1; unfold gaussSumAt
    rw [← listSum_hom conj (by ton_prove) conj_add, ← listSum_scale]
    apply listSum_congr_on; intro a _
    dsimp [t]; rw [conj_mul, Int.mul_comm (k:Int)]; grind only
  have col (a : Nat) (ha : a ∈ R) : listSum (fun k => t k a) R = (q:Complex)*(χ a * conj (χ a)) := by
    dsimp only [t,R]; rw [listSum_scale, gaussSumAt_inversion (List.mem_range.mp ha)]; grind only
  calc
    _ = listSum (fun k => listSum (t k) R) R := listSum_congr_on fun k _ => row k
    _ = listSum (fun a => listSum (fun k => t k a) R) R := listSum_swap _ _ _
    _ = _ := (listSum_congr_on col).trans (listSum_scale ..)

law mul_conj_eq_normSq (z : Complex) : z*conj z = ofReal (normSq z)

/-- The Gauss sum of a primitive character has norm exactly the square root of its level. -/
theorem norm_gaussSum_of_isPrimitive {q : Nat} (hq : 0 < q) (χ : DirichletChar q) (hp : χ.IsPrimitive) :
    cNorm (gaussSum χ) = Real.sqrt (q:Real) := by
  let units := (List.range q).filter (fun a => decide (a.Coprime q))
  have square (z : Complex) : z*conj z = ofReal (cNorm z * cNorm z) := (mul_conj_eq_normSq z).trans (congrArg ofReal (cNorm_sq z).symm)
  have counts (f : Nat → Complex) (c : Complex) (h : ∀ a ∈ List.range q, f a = if a.Coprime q then c else 0) :
      listSum f (List.range q) = (units.length:Complex)*c := by
    have e := listSum_filter (fun _ : Nat => c) (fun a => decide (a.Coprime q)) (List.range q)
    simp only [decide_eq_true_eq] at e
    exact (listSum_congr_on h).trans (e.symm.trans (listSum_const ..))
  have eq := gaussSumAt_parseval q χ
  rw [counts _ (ofReal (cNorm (gaussSum χ)*cNorm (gaussSum χ))) (by
    intro a _
    by_cases h : a.Coprime q
    · rw [square, norm_gaussSumAt_unit hq χ a h, ite_eq_left h]
    · rw [gaussSumAt_nonunit hq χ hp h,Semiring.zero_mul,ite_eq_right h]),
    counts _ 1 (by
      intro a _
      by_cases h : a.Coprime q
      · rw [square,χ.norm_eq_one_of_coprime hq a h,Semiring.one_mul,ite_eq_left h]; rfl
      · rw [χ.zero_of_nonunit a h,Semiring.zero_mul,ite_eq_right h]), Semiring.mul_one] at eq
  have unitmem : 1%q ∈ units := List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hq), by apply _root_.decide_eq_true; change (1%q).gcd q = 1; rw [← Nat.gcd_rec, Nat.gcd_one_right]⟩
  have up : 0 < units.length := List.length_pos_of_mem unitmem
  have realU : 0 < (units.length : Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr up)
  have re := congrArg Complex.re eq
  change (units.length:Real) * (cNorm (gaussSum χ)*cNorm (gaussSum χ)) - 0*0 = (q:Real)*units.length - 0*0 at re
  have cancel := Field.mul_inv_cancel (show (units.length:Real) ≠ 0 by grind only)
  unfold cNorm
  congr 1
  rw [← cNorm_sq]
  grind only
end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators

private def SquareResidue (p : Nat) (a : Int) : Prop :=
  ∃ x : Int, (x*x)%p = a%p

private theorem squareResidue_iff {p : Nat} (hp : Near.IsPrime p) (a : Int) :
    (List.range p).any (fun x => (x*x : Int)%p == a%p) ↔ SquareResidue p a := by
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, ?_⟩
  rintro ⟨x, hx⟩
  have ppos := hp.1
  have hx0 := Int.emod_nonneg x (show (p : Int) ≠ 0 by omega)
  have hxlt := Int.emod_lt_of_pos x (show (0 : Int) < p by omega)
  refine ⟨(x%p).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hx0, ← Int.mul_emod, hx]

private theorem mul_congr_mod {p : Nat} {a b c d : Int}
    (h : a%p = b%p) (h' : c%p = d%p) : (a*c)%p = (b*d)%p := by
  rw [Int.mul_emod a, Int.mul_emod b, h, h']

private theorem prime_dvd_int_mul {p : Nat} (hp : Near.IsPrime p) {a b : Int}
    (h : (p:Int) ∣ a*b) : (p:Int) ∣ a ∨ (p:Int) ∣ b := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  simpa only [Int.ofNat_dvd_left] using Near.prime_dvd_mul hp h

private theorem coprime_iff_prime_nonzero {p : Nat} (hp : Near.IsPrime p) (a : Int) :
    a.natAbs.Coprime p ↔ a%p ≠ 0 := by
  have d := Nat.gcd_dvd_right a.natAbs p
  have d' := Nat.gcd_dvd_left a.natAbs p
  have pp := hp.1
  constructor
  · intro hc h
    have dvd := Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero h)
    have := Nat.dvd_gcd dvd (Nat.dvd_refl p)
    rw [show a.natAbs.gcd p = 1 from hc] at this
    have := Nat.le_of_dvd Nat.zero_lt_one this
    omega
  · intro hn
    rcases hp.2 _ d with one | eq
    · exact one
    · rw [eq] at d'
      exact False.elim (hn (Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr d')))

private theorem inv_residue {p : Nat} (hp : Near.IsPrime p) {a : Int} (ha : a%p ≠ 0) :
    ∃ b : Int, (a*b)%p = 1%p := by
  have h := bezoutCoefficients_gcd a.natAbs p
  rw [show a.natAbs.gcd p = 1 from (coprime_iff_prime_nonzero hp _).mpr ha] at h
  rcases Int.natAbs_eq a with eq | eq
  · refine ⟨(bezoutCoefficients a.natAbs p).1, ?_⟩
    conv => lhs; rw [eq, Int.mul_comm]
    simp only [Int.natAbs_natCast]
    rw [← Int.add_mul_emod_self_right _ (bezoutCoefficients a.natAbs p).2, h]
    rfl
  · refine ⟨-(bezoutCoefficients a.natAbs p).1, ?_⟩
    conv => lhs; rw [eq, Int.neg_mul_neg, Int.mul_comm]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [← Int.add_mul_emod_self_right _ (bezoutCoefficients a.natAbs p).2, h]
    rfl

private theorem squareResidue_cancel {p : Nat} (hp : Near.IsPrime p) {a x : Int}
    (hx : x%p ≠ 0) (h : SquareResidue p (a*(x*x))) : SquareResidue p a := by
  obtain ⟨u,hu⟩ := inv_residue hp hx
  obtain ⟨y,hy⟩ := h
  refine ⟨y*u, ?_⟩
  have hc := mul_congr_mod (p:=p) hy (rfl : (u*u)%p = (u*u)%p)
  have one := mul_congr_mod (p:=p) (rfl : a%p=a%p) (mul_congr_mod hu hu)
  rw [show (1:Int)*1=1 by decide, Int.mul_one] at one
  calc _ = (y*y*(u*u))%p := by congr 1; ac_rfl
       _ = _ := hc
       _ = (a*(x*u*(x*u)))%p := by congr 1; ac_rfl
       _ = _ := one

private theorem sq_inj_half {p : Nat} (hp : Near.IsPrime p) {x y : Int}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 2*x ≤ p) (hy' : 2*y ≤ p)
    (eq : (x*x)%p = (y*y)%p) : x = y := by
  have dvd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  rw [show x*x-y*y=(x-y)*(x+y) by grind only] at dvd
  have pp := hp.1
  rcases prime_dvd_int_mul hp dvd with diff | sum
  · have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd diff)
    rw [Int.emod_eq_of_lt hx (by omega), Int.emod_eq_of_lt hy (by omega)] at h
    exact h
  · by_cases h : x+y=p
    · omega
    · have e := Int.emod_eq_zero_of_dvd sum
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
      omega

theorem fin_surjective_of_injective {n : Nat} (f : Fin n → Fin n)
    (hf : ∀ x y, f x = f y → x = y) (y : Fin n) : ∃ x, f x = y := by
  let g (i : Fin (n+1)) := if h : i.val < n then f ⟨i.val,h⟩ else y
  obtain ⟨i,j,ne,e⟩ := Kernel.Ledger.fin_pigeonhole g
  dsimp [g] at e
  split at e <;> split at e
  · exact False.elim (ne (Fin.ext (congrArg (fun x : Fin n => x.val) (hf _ _ e))))
  · exact ⟨_,e⟩
  · exact ⟨_,e.symm⟩
  · exact False.elim (ne (Fin.ext (by omega)))

private theorem square_or_nonsquare_coset {p : Nat} (hp : Near.IsPrime p) {a : Int}
    (ha : a%p ≠ 0) (hn : ¬ SquareResidue p a) (b : Int) :
    SquareResidue p b ∨ ∃ x : Int, (a*(x*x))%p = b%p := by
  have pp := hp.1
  let val (i : Fin p) : Int := if i.val ≤ p/2 then (i.val:Int)*i.val else
    let y := (i.val:Int)-(p/2:Nat)
    a*(y*y)
  let res (x : Int) : Fin p := ⟨(x%p).toNat, by
    have := Int.emod_lt_of_pos x (show (0:Int)<p by omega); omega⟩
  have cast (x : Int) : ((res x).val:Int)=x%p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have cross (x y : Int) (hy : y%p ≠ 0) (he : (x*x)%p=(a*(y*y))%p) : False :=
    hn (squareResidue_cancel hp hy ⟨x,he⟩)
  have inj (i j : Fin p) (e : res (val i) = res (val j)) : i=j := by
    have eq := congrArg (fun k : Fin p => (k.val:Int)) e
    change ((res (val i)).val:Int)=((res (val j)).val:Int) at eq
    rw [cast,cast] at eq
    have hi := i.isLt
    have hj := j.isLt
    dsimp only [val] at eq
    apply Fin.ext
    split at eq <;> split at eq
    · have := sq_inj_half hp (x:=i.val) (y:=j.val) (by omega) (by omega) (by omega) (by omega) eq
      omega
    · exact False.elim (cross _ _ (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega) eq)
    · exact False.elim (cross _ _ (by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega) eq.symm)
    · have dvd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
      rw [← Int.mul_sub] at dvd
      have sub := (prime_dvd_int_mul hp dvd).resolve_left (fun d => ha (Int.emod_eq_zero_of_dvd d))
      have := sq_inj_half hp (x:=(i.val:Int)-(p/2:Nat)) (y:=(j.val:Int)-(p/2:Nat))
        (by omega) (by omega) (by omega) (by omega)
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd sub))
      omega
  obtain ⟨i,hi⟩ := fin_surjective_of_injective (fun i => res (val i)) inj (res b)
  have e := congrArg (fun k : Fin p => (k.val:Int)) hi
  change ((res (val i)).val:Int)=((res b).val:Int) at e
  rw [cast,cast] at e
  dsimp only [val] at e
  split at e
  · exact Or.inl ⟨_,e⟩
  · exact Or.inr ⟨_,e⟩

private theorem squareResidue_of_mul {p : Nat} (hp : Near.IsPrime p) {a b : Int} (hb : b%p ≠ 0)
    (hs : SquareResidue p b) (h : SquareResidue p (a*b)) : SquareResidue p a := by
  obtain ⟨y,hy⟩ := hs
  have hy' : y%p ≠ 0 := fun e => hb (by rw [← hy, Int.mul_emod, e]; simp)
  obtain ⟨x,hx⟩ := h
  exact squareResidue_cancel hp hy' ⟨x,hx.trans (mul_congr_mod rfl hy.symm)⟩

theorem legendreSym_mul {p : Nat} (hp : Near.IsPrime p) (a b : Int) :
    legendreSym p (a*b) = legendreSym p a * legendreSym p b := by
  have squareResidue_mul {p : Nat} {a b : Int}
      (ha : SquareResidue p a) (hb : SquareResidue p b) : SquareResidue p (a*b) := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x*y, (congrArg (· % (p:Int)) (show x*y*(x*y)=(x*x)*(y*y) by ac_rfl)).trans (mul_congr_mod hx hy)⟩
  by_cases ha : a%p = 0
  · have h : (a*b)%p=0 := by rw [Int.mul_emod,ha]; simp
    simp [legendreSym, h, ha]
  by_cases hb : b%p = 0
  · have h : (a*b)%p=0 := by rw [Int.mul_emod,hb]; simp
    simp [legendreSym, h, hb]
  have hab : (a*b)%p ≠ 0 := fun h =>
    (prime_dvd_int_mul hp (Int.dvd_of_emod_eq_zero h)).elim
      (fun e => ha (Int.emod_eq_zero_of_dvd e)) (fun e => hb (Int.emod_eq_zero_of_dvd e))
  classical
  have test (x : Int) (hx : x%p ≠ 0) : legendreSym p x = if SquareResidue p x then 1 else -1 := by
    unfold legendreSym
    rw [ite_eq_right hx]
    by_cases h : SquareResidue p x
    · rw [ite_eq_left h, ite_eq_left ((squareResidue_iff hp x).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h ((squareResidue_iff hp x).mp e))]
  rw [test _ hab, test _ ha, test _ hb]
  by_cases qa : SquareResidue p a
  · by_cases qb : SquareResidue p b
    · simp [qa,qb,squareResidue_mul qa qb]
    · have no : ¬ SquareResidue p (a*b) := fun h => qb (squareResidue_of_mul hp ha qa (Int.mul_comm a b ▸ h))
      simp [qa,qb,no]
  · by_cases qb : SquareResidue p b
    · have no : ¬ SquareResidue p (a*b) := fun h => qa (squareResidue_of_mul hp hb qb h)
      simp [qa,qb,no]
    · obtain ⟨x,hx⟩ := (square_or_nonsquare_coset hp ha qa b).resolve_left qb
      have h : SquareResidue p (a*b) := ⟨a*x, (congrArg (· % (p:Int))
        (show a*x*(a*x)=a*(a*(x*x)) by ac_rfl)).trans (mul_congr_mod rfl hx)⟩
      simp [qa,qb,h]

/-- The quadratic character modulo a rational prime, evaluated by its residue test. -/
noncomputable def legendreChar (p : Nat) (hp : Near.IsPrime p) : DirichletChar p where
  toFun n := (legendreSym p n : Complex)
  map_one := by
    have hn : (1:Int)%p ≠ 0 := by rw [Int.emod_eq_of_lt (by decide) (by have := hp.1; omega)]; decide
    have hs : SquareResidue p 1 := ⟨1, rfl⟩
    simp [legendreSym, hn, (squareResidue_iff hp 1).mpr hs, Ring.intCast_one]
  map_mul a b := by rw [legendreSym_mul hp, Ring.intCast_mul]
  periodic a k := by simp [legendreSym]
  zero_of_nonunit a h := by
    have zero : a%p=0 := Classical.byContradiction (fun hn => h ((coprime_iff_prime_nonzero hp a).mpr hn))
    simp [legendreSym,zero,Ring.intCast_zero]

/-- The twist of a Dirichlet character by the Legendre symbol, at the product modulus. -/
noncomputable def quadTwist {M : Nat} (χ : DirichletChar M) (d : Nat) (hd : Near.IsPrime d) :
    DirichletChar (M*d) where
  toFun n := χ n * (legendreChar d hd) n
  map_one := by rw [χ.map_one, (legendreChar d hd).map_one, Semiring.mul_one]
  map_mul a b := by rw [χ.map_mul, (legendreChar d hd).map_mul]; grind only
  periodic a k := by
    have left := χ.periodic a (k*d)
    have right := (legendreChar d hd).periodic a (k*M)
    rw [Int.natCast_mul, show k*((M:Int)*d) = k*d*M by ac_rfl, left,
      show k*d*M = k*M*d by ac_rfl, right]
  zero_of_nonunit a h := by
    by_cases left : a.natAbs.Coprime M
    · have right := fun r => h (Nat.coprime_mul_iff_right.mpr ⟨left,r⟩)
      rw [(legendreChar d hd).zero_of_nonunit a right, Semiring.mul_zero]
    · rw [χ.zero_of_nonunit a left, Semiring.zero_mul]

@[simp] law quadTwist_apply {M : Nat} (χ : DirichletChar M) (d : Nat) (hd : Near.IsPrime d) (n : Int) :
    quadTwist χ d hd n = χ n * (legendreSym d n : Complex)

end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

/-- A chord on the first half-turn is at least four times the fraction of a full turn. -/
private theorem chord_half {x : Real} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    4*x ≤ cNorm (1-fourierWave x) := by
  let u := fourierWave (x/2)
  have eq : fourierWave x = u*u := by rw [← fourierWave_add,show x/2+x/2=x by grind only]
  have unit : u*conj u = 1 := by
    rw [mul_conj_eq_normSq, ← cNorm_sq, show cNorm u=1 from fourierWave_norm _, Semiring.one_mul]; rfl
  have diff : 1-u*u = (conj u-u)*u := by grind only
  have coord := (coordinates_le_cNorm (conj u-u)).2.1
  change -cNorm (conj u-u) ≤ -u.im-u.im at coord
  have im : u.im = Real.sin (Real.pi*x) := by
    have arg : I*ofReal (2*Real.pi*(x/2)) = ⟨0, Real.pi*x⟩ := by
      apply Complex.ext <;> simp only [I,mul_im,mul_re,ofReal_im,ofReal_re] <;> grind only
    unfold u fourierWave
    rw [arg]
    change Real.exp 0 * Real.sin _ = _
    rw [Real.exp_zero,Semiring.one_mul]
  rw [im] at coord
  have hp := Real.pi_gt_three
  have pos : 0 ≤ Real.pi*x := OrderedRing.mul_nonneg (by grind only) hx
  have bound := OrderedRing.mul_le_mul_of_nonneg_left hx' (show 0 ≤ Real.pi by grind only)
  have s := Real.le_sin_mul pos (show Real.pi*x ≤ Real.pi/2 by grind only)
  have factor : 2/Real.pi*(Real.pi*x)=2*x := by
    rw [Field.div_eq_mul_inv]
    have := Field.inv_mul_cancel (show Real.pi ≠ 0 by grind only)
    grind only
  rw [factor] at s
  rw [eq,diff,cNorm_mul,show cNorm u=1 from fourierWave_norm _,Semiring.mul_one]
  grind only

/-- A finite sum of nonconstant Fourier modes has the geometric-series chord bound. -/
private theorem geometric_chord (z : Complex) (hz : cNorm z=1) (X : Nat) :
    cNorm (listSum (fun i => z^(i+1)) (List.range X)) * cNorm (1-z) ≤ 2 := by
  have g (n : Nat) : listSum (fun i => z^(i+1)) (List.range n) * (1-z) = z-z^(n+1) := by
    induction n with
    | zero => simp only [List.range_zero,listSum,Semiring.zero_mul,Nat.zero_add,Semiring.pow_one,AddCommGroup.sub_self]
    | succ n ih =>
      rw [List.range_succ,listSum_append,listSum,listSum,Semiring.add_zero,Semiring.right_distrib,ih,
        show z^(n+1+1) = z^(n+1)*z from Semiring.pow_succ _ _]; grind only
  have bd := cNorm_add_le z (-(z^(X+1)))
  rw [← cNorm_mul,g,show z-z^(X+1)=z + -(z^(X+1)) by grind only]
  rw [cNorm_neg,cNorm_pow,hz,Semiring.one_pow] at bd
  grind only

private theorem incomplete_wave_bound {q k : Nat} (hk : 0 < k) (hk' : k < q) (X : Nat) :
    cNorm (listSum (fun i => (additiveCharacter q (k:Int))^(i+1)) (List.range X)) ≤
      ((q:Real)/2)*(((k:Real))⁻¹+(((q-k:Nat):Real))⁻¹) := by
  have chord_reflect (x : Real) : cNorm (1-fourierWave (1-x)) = cNorm (1-fourierWave x) := by
    have v := fourierWave_period (-x) 1
    have e : fourierWave (1-x) = conj (fourierWave x) := by
      rw [← fourierWave_neg,← v, Ring.intCast_one]; congr 1; grind only
    rw [e, show 1-conj (fourierWave x) = conj (1-fourierWave x) by rw [conj_sub]; rfl, cNorm_conj]
  let Q : Real := q
  let K : Real := k
  let u := additiveCharacter q (k:Int)
  let S := cNorm (listSum (fun i => u^(i+1)) (List.range X))
  have qpos : 0 < Q := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr (by omega))
  have kpos : 0 < K := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hk)
  have klq : K < Q := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_lt_natCast.mpr hk')
  have qinv := Field.IsOrdered.inv_pos_iff.mpr qpos
  have qcan := Field.mul_inv_cancel (show Q≠0 by grind only)
  have g := geometric_chord u (fourierWave_norm _) X
  change S*cNorm (1-u) ≤ 2 at g
  have spos : 0 ≤ S := cNorm_nonneg _
  have wave : u = fourierWave (K/Q) := rfl
  have x0 := OrderedRing.mul_pos kpos qinv
  have x1 := OrderedRing.mul_lt_mul_of_pos_right klq qinv
  rw [qcan] at x1
  have dif : ((q-k:Nat):Real) = Q-K := by
    have e := congrArg (fun n : Nat => (n:Real)) (Nat.sub_add_cancel (Nat.le_of_lt hk'))
    rw [Semiring.natCast_add] at e
    dsimp [Q,K]; grind only
  have term {d : Real} (hd : 0 < d) (ch : 4*(d/Q) ≤ cNorm (1-u)) :
      S ≤ (Q/2)*d⁻¹ := by
    have hi := OrderedRing.mul_le_mul_of_nonneg_left ch spos
    have scaled := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans hi g) (show 0 ≤ Q by grind only)
    have e : S*(4*(d/Q))*Q = 4*(S*d) := by rw [Field.div_eq_mul_inv]; grind only
    rw [e] at scaled
    have inv := Field.IsOrdered.inv_pos_iff.mpr hd
    have final := OrderedRing.mul_le_mul_of_nonneg_right scaled (show 0≤d⁻¹ by grind only)
    have can := Field.mul_inv_cancel (show d≠0 by grind only)
    have simpLeft : 4*(S*d)*d⁻¹=4*S := by rw [Semiring.mul_assoc, Semiring.mul_assoc, can, Semiring.mul_one]
    rw [simpLeft] at final
    have halfEq : 2*((Q/2)*d⁻¹)=Q*d⁻¹ := by ton_prove
    grind only
  rw [dif]
  change S ≤ (Q/2)*(K⁻¹+(Q-K)⁻¹)
  have b0 := Field.IsOrdered.inv_pos_iff.mpr kpos
  have c0 := Field.IsOrdered.inv_pos_iff.mpr (show 0<Q-K by grind only)
  by_cases small : K/Q ≤ 1/2
  · have ch := chord_half (x:=K/Q) (by exact Std.le_of_lt x0) small
    rw [← wave] at ch
    have main := term kpos ch
    have := OrderedRing.mul_nonneg (show 0≤Q/2 by grind only) (show 0≤(Q-K)⁻¹ by grind only)
    grind only
  · have de : (Q-K)/Q = 1-K/Q := by simp only [Field.div_eq_mul_inv]; grind only
    have ch := chord_half (x:=1-K/Q) (by change 0 ≤ 1-K*Q⁻¹; grind only) (by grind only)
    rw [chord_reflect,← wave,← de] at ch
    have main := term (show 0<Q-K by grind only) ch
    have := OrderedRing.mul_nonneg (show 0≤Q/2 by grind only) (show 0≤K⁻¹ by grind only)
    grind only


private theorem gauss_inversion_all {q : Nat} (hq : 0<q) (χ : DirichletChar q) (n : Nat) :
    listSum (fun k : Nat => conj (additiveCharacter q (k:Int)^n)*gaussSumAt χ k) (List.range q) =
      (q:Complex)*χ n := by
  have coeff (k : Nat) : (additiveCharacter q (k:Int))^n = additiveCharacter q (((n%q:Nat):Int)*k) := by
    rw [← additiveCharacter_nat_mul,Int.natCast_emod]
    conv => lhs; rw [← additiveCharacter_emod hq, Int.mul_comm]
    conv => rhs; rw [← additiveCharacter_emod hq, Int.emod_mul_emod]
  have result := gaussSumAt_inversion (Nat.mod_lt n hq) χ
  rw [Int.natCast_emod,χ.apply_emod] at result
  calc _ = listSum (fun k : Nat => conj (additiveCharacter q (((n%q:Nat):Int)*k))*gaussSumAt χ k) (List.range q) :=
           listSum_congr_on (fun (k : Nat) _ => congrArg (fun z => conj z*gaussSumAt χ k) (coeff k))
       _ = _ := result

private theorem norm_listSum_le {I : Type} (f : I → Complex) (g : I → Real) (L : List I)
    (bound : ∀ i ∈ L, cNorm (f i) ≤ g i) : cNorm (listSum f L) ≤ listSum g L := by
  induction L with
  | nil => exact Std.le_of_eq cNorm_zero
  | cons a L ih =>
    have rest := ih (fun i h => bound i (List.mem_cons_of_mem _ h))
    have head := bound a (by simp)
    have tri := cNorm_add_le (f a) (listSum f L)
    simp only [listSum]; grind only

private theorem harmonic_range (q : Nat) :
    listSum (fun k : Nat => ((k:Real))⁻¹) (List.range q) = Real.harmonic (q-1) := by
  cases q with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one_sub_one]
    induction n with
    | zero => simp [List.range_succ,listSum,Real.harmonic,Semiring.natCast_zero,Field.inv_zero,Semiring.add_zero]
    | succ n ih =>
      rw [List.range_succ,listSum_append,ih,listSum,listSum,Semiring.add_zero,Real.harmonic,Semiring.natCast_succ]
      simp only [Field.div_eq_mul_inv,Semiring.one_mul]

private theorem lower_frequencies (q : Nat) :
    listSum (fun k : Nat => if k=0 then 0 else (((q-k:Nat):Real))⁻¹) (List.range q) =
      Real.harmonic (q-1) := by
  cases q with
  | zero => rfl
  | succ n =>
    rw [List.range_succ_eq_map,listSum,ite_eq_left rfl,AddCommMonoid.zero_add,listSum_map]
    have conv : listSum (fun k : Nat => if k+1=0 then 0 else (((n+1-(k+1):Nat):Real))⁻¹) (List.range n) =
        listSum (fun k : Nat => ((k:Real))⁻¹) ((List.range' 1 n).reverse) := by
      rw [List.reverse_range',listSum_map]
      apply listSum_congr_on; intro i hi
      simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_add_right]
      congr 2; omega
    rw [conv,listSum_perm _ (List.reverse_perm _)]
    have shift := congrArg (listSum (fun k : Nat => ((k:Real))⁻¹)) (List.range_succ_eq_map (n:=n))
    rw [listSum,Semiring.natCast_zero,Field.inv_zero,AddCommMonoid.zero_add] at shift
    have eq : (List.range n).map (fun i => i+1) = List.range' 1 n := by
      rw [List.range_eq_range']; simpa only [Nat.add_comm] using (List.map_add_range' (a:=1) (s:=0) (n:=n) (step:=1))
    rw [eq] at shift
    exact shift.symm.trans (harmonic_range (n+1))

/-- Pólya–Vinogradov for an initial interval of a primitive nonprincipal character. -/
theorem polya_vinogradov_primitive {q : Nat} (hq : 0<q) (χ : DirichletChar q)
    (prim : χ.IsPrimitive) (hne : χ ≠ 1) (X : Nat) :
    cNorm (listSum (fun i : Nat => χ (i+1:Nat)) (List.range X)) ≤
      Real.sqrt (q:Real) * (1+Real.log (q:Real)) := by
  let G (k : Nat) := gaussSumAt χ (k:Int)
  let W (k : Nat) := listSum (fun i : Nat => additiveCharacter q (k:Int)^(i+1)) (List.range X)
  let S := listSum (fun i : Nat => χ (i+1:Nat)) (List.range X)
  let R := Real.sqrt (q:Real)
  have qpos : 0 < (q:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hq)
  have rpos : 0 ≤ R := Real.sqrt_nonneg _
  have transform : (q:Complex)*S = listSum (fun k : Nat => G k * conj (W k)) (List.range q) := by
    dsimp only [S]
    rw [← listSum_scale]
    calc
      _ = listSum (fun i : Nat => listSum (fun k : Nat =>
          G k*conj (additiveCharacter q (k:Int)^(i+1))) (List.range q)) (List.range X) := by
        apply listSum_congr_on; intro i _
        rw [← gauss_inversion_all hq χ]
        apply listSum_congr_on; intro k _; exact CommSemiring.mul_comm _ _
      _ = _ := by
        rw [listSum_swap]
        apply listSum_congr_on; intro k _
        rw [listSum_scale, ← listSum_hom conj (by ton_prove) conj_add]
  have zero : G 0 = 0 := by
    dsimp [G,gaussSumAt]
    have wave : additiveCharacter q 0=1 := (additiveCharacter_eq_one_iff hq _).mpr (by simp)
    simpa only [Int.natCast_zero,Int.zero_mul,wave,Semiring.mul_one] using χ.sum_eq_zero_of_ne_one hq hne
  let A (k : Nat) : Real := ((k:Real))⁻¹
  let B (k : Nat) : Real := if k=0 then 0 else (((q-k:Nat):Real))⁻¹
  have row (k : Nat) (hk : k ∈ List.range q) :
      cNorm (G k*conj (W k)) ≤ (R*((q:Real)/2))*(A k+B k) := by
    by_cases h : k=0
    · subst k; simp [zero,A,B,Semiring.natCast_zero,Field.inv_zero,Semiring.zero_mul,
        cNorm_zero,Semiring.add_zero,Semiring.mul_zero]
    have bound := incomplete_wave_bound (Nat.pos_of_ne_zero h) (List.mem_range.mp hk) X
    have freq : cNorm (G k) ≤ R := by
      by_cases unit : k.Coprime q
      · exact Std.le_of_eq ((norm_gaussSumAt_unit hq χ k unit).trans (norm_gaussSum_of_isPrimitive hq χ prim))
      · dsimp only [G]; rw [gaussSumAt_nonunit hq χ prim unit,cNorm_zero]; exact rpos
    have first := OrderedRing.mul_le_mul_of_nonneg_right freq (cNorm_nonneg (W k))
    have second := OrderedRing.mul_le_mul_of_nonneg_left bound rpos
    rw [cNorm_mul,cNorm_conj]
    dsimp only [A,B]; rw [ite_eq_right h,Semiring.mul_assoc]
    exact Std.le_trans first second
  have estimate := norm_listSum_le _ _ _ row
  rw [← transform,cNorm_mul,cNorm_natCast,listSum_scale,listSum_add,harmonic_range,lower_frequencies] at estimate
  have harmonic := Real.harmonic_le_one_add_log q hq
  have step : Real.harmonic (q-1) ≤ Real.harmonic q := by
    cases q with
    | zero => exact Std.le_refl _
    | succ n =>
      simp only [Nat.add_one_sub_one,Real.harmonic]
      have en : 0 < (n:Real)+1 := by have : 0≤(n:Real) := (Real.ofRat_le_ofRat _ _).mpr Rat.natCast_nonneg; grind only
      have := Field.IsOrdered.inv_pos_iff.mpr en; grind only
  have mul := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans step harmonic) rpos
  have qinv := Field.IsOrdered.inv_pos_iff.mpr qpos
  have fin := OrderedRing.mul_le_mul_of_nonneg_right estimate (show 0≤(q:Real)⁻¹ by grind only)
  have can := Field.mul_inv_cancel (show (q:Real)≠0 by grind only)
  have l : (q:Real)*cNorm S*(q:Real)⁻¹=cNorm S := by grind only
  have r : R*((q:Real)/2)*(Real.harmonic (q-1)+Real.harmonic (q-1))*(q:Real)⁻¹=
      R*Real.harmonic (q-1) := by rw [Field.div_eq_mul_inv]; grind only
  rw [l,r] at fin
  exact Std.le_trans fin mul

end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

private def interval (X : Nat) := (List.range X).map (fun i => i+1)

private theorem mem_interval {X n : Nat} : n ∈ interval X ↔ 0<n ∧ n≤X := by
  simp only [interval,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨a,ha,rfl⟩; omega
  · intro h; exact ⟨n-1,by omega,by omega⟩

private theorem interval_nodup (X : Nat) : (interval X).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp (fun h e => h (Nat.succ.inj e)))

private theorem count_divisors (r : Nat) (hr : 0<r) : (positiveDivisors r).length ≤ 2*r.sqrt := by
  let small := interval r.sqrt
  have subset : positiveDivisors r ⊆ small ++ (small.map fun i => r/i) := by
    intro d hd
    obtain ⟨_,hdpos,dvd⟩ := mem_positiveDivisors.mp hd
    rcases dvd with ⟨t,ht⟩
    have tpos : 0<t := by by_cases hz : t=0 <;> simp_all
    by_cases low : d≤r.sqrt
    · exact List.mem_append_left _ (mem_interval.mpr ⟨hdpos,low⟩)
    · have tlow : t≤r.sqrt := by
        apply Classical.byContradiction
        intro h
        have bound := Nat.mul_le_mul (show r.sqrt+1≤d by omega) (show r.sqrt+1≤t by omega)
        have : r < (r.sqrt+1)*(r.sqrt+1) := Nat.lt_succ_sqrt r
        omega
      exact List.mem_append_right _ (List.mem_map.mpr ⟨t,mem_interval.mpr ⟨tpos,tlow⟩,
        by rw [ht, Nat.mul_div_cancel _ tpos]⟩)
  have le := (positiveDivisors_nodup r).length_le_of_subset subset
  simpa only [List.length_append,List.length_map,small,interval,List.length_range,Nat.two_mul] using le

private theorem multiples_perm (d X : Nat) (hd : 0<d) :
    ((interval X).filter fun n => decide (d ∣ n)).Perm ((interval (X/d)).map (fun m => d*m)) := by
  apply (List.perm_ext_iff_of_nodup ((interval_nodup _).filter _)
    (List.pairwise_map.mpr ((interval_nodup _).imp (fun h e => h (Nat.eq_of_mul_eq_mul_left hd e))))).mpr
  intro n
  simp only [List.mem_filter,mem_interval,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨⟨npos,le⟩,⟨m,rfl⟩⟩
    exact ⟨m,⟨by by_cases hm : m=0 <;> simp_all, (Nat.le_div_iff_mul_le hd).mpr (Nat.mul_comm d m ▸ le)⟩,rfl⟩
  · rintro ⟨m,⟨mpos,le⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hd mpos,Nat.mul_comm m d ▸ (Nat.le_div_iff_mul_le hd).mp le⟩,⟨m,rfl⟩⟩

private theorem common_divisors {v r : Nat} (hr : 0<r) :
    ((positiveDivisors r).filter fun d => decide (d ∣ v)).Perm (positiveDivisors (v.gcd r)) := by
  have hg := Nat.gcd_pos_of_pos_right v hr
  apply (List.perm_ext_iff_of_nodup ((positiveDivisors_nodup _).filter _) (positiveDivisors_nodup _)).mpr
  intro d
  simp only [List.mem_filter,mem_positiveDivisors,decide_eq_true_eq,Nat.dvd_gcd_iff]
  grind only

theorem moebius_sieve {M r : Nat} (hr : 0<r) (ψ : DirichletChar M) (v : Nat) :
    listSum (fun d => if d ∣ v then ((moebius d : Int):Complex)*ψ v else 0) (positiveDivisors r) =
      (DirichletChar.changeLevel (Nat.dvd_mul_right M r) ψ) v := by
  let G := v.gcd r
  have s := moebius_divisor_sum G
  have cast := congrArg (fun z : Int => (z:Complex)) s
  rw [← listSum_hom (fun z : Int => (z:Complex)) Ring.intCast_zero (fun a b => Ring.intCast_add a b)
    moebius (positiveDivisors G)] at cast
  have mask := listSum_filter (fun d => ((moebius d:Int):Complex)*ψ v) (fun d => decide (d∣v)) (positiveDivisors r)
  simp only [decide_eq_true_eq] at mask
  rw [← mask]
  rw [listSum_perm _ (common_divisors hr)]
  have eq : listSum (fun d => ((moebius d : Int):Complex)*ψ v) (positiveDivisors G) =
      ψ v * listSum (fun d => ((moebius d : Int):Complex)) (positiveDivisors G) := by
    rw [← listSum_scale]; exact listSum_congr_on (fun _ _ => CommSemiring.mul_comm _ _)
  rw [eq,cast,DirichletChar.changeLevel_apply,Int.natAbs_natCast]
  simp only [Nat.coprime_mul_iff_right]
  by_cases h : v.Coprime r
  · have one : G = 1 := h
    rw [ite_eq_left one, Ring.intCast_one, Semiring.mul_one]
    by_cases hm : v.Coprime M
    · rw [ite_eq_left ⟨hm,h⟩]
    · rw [ite_eq_right (fun e => hm e.1),ψ.zero_of_nonunit v hm]
  · have ne : G≠1 := h
    rw [ite_eq_right ne,Ring.intCast_zero,Semiring.mul_zero,ite_eq_right (fun e => h e.2)]

private theorem moebius_interval {M r : Nat} (hr : 0<r) (ψ : DirichletChar M) (X : Nat) :
    listSum (fun i : Nat => (DirichletChar.changeLevel (Nat.dvd_mul_right M r) ψ) (i+1:Nat)) (List.range X) =
      listSum (fun d => ((moebius d : Int):Complex)*ψ d*
        listSum (fun i : Nat => ψ (i+1:Nat)) (List.range (X/d))) (positiveDivisors r) := by
  change listSum _ _ = _
  calc
    _ = listSum (fun v : Nat => (DirichletChar.changeLevel (Nat.dvd_mul_right M r) ψ) v) (interval X) :=
          (listSum_map ..).symm
    _ = listSum (fun v : Nat => listSum (fun d => if d∣v then ((moebius d:Int):Complex)*ψ v else 0)
          (positiveDivisors r)) (interval X) := listSum_congr_on (fun v _ => (moebius_sieve hr ψ v).symm)
    _ = _ := by
      rw [listSum_swap]; apply listSum_congr_on; intro d hd
      let f (v : Nat) := ((moebius d:Int):Complex)*ψ v
      have mask := listSum_filter f (fun n => decide (d∣n)) (interval X)
      simp only [decide_eq_true_eq] at mask
      rw [← mask, listSum_perm _ (multiples_perm d X (mem_positiveDivisors.mp hd).2.1),listSum_map]
      dsimp only [f,interval]; rw [listSum_map,← listSum_scale]
      apply listSum_congr_on; intro i _
      rw [Int.natCast_mul,ψ.map_mul,Semiring.mul_assoc]

/-- Pólya–Vinogradov for every nonprincipal Dirichlet character, including imprimitive levels. -/
theorem polya_vinogradov {q : Nat} (hq : 0<q) (χ : DirichletChar q) (hne : χ≠1) (X : Nat) :
    cNorm (listSum (fun i : Nat => χ (i+1:Nat)) (List.range X)) ≤
      2*Real.sqrt (q:Real)*(1+Real.log (q:Real)) := by
  obtain ⟨M,r,qr,ψ,prim,induced⟩ :
      ∃ M r, ∃ qr : q=M*r, ∃ ψ : DirichletChar M, ψ.IsPrimitive ∧ DirichletChar.changeLevel ⟨r,qr⟩ ψ=χ := by
    obtain ⟨⟨r,qr⟩,ψ,prim,induced⟩ := χ.exists_isPrimitive_changeLevel_eq
    exact ⟨_,r,qr,ψ,prim,induced⟩
  have pm : 0<M := by by_cases h : M=0 <;> simp_all <;> omega
  have pr : 0<r := by by_cases h : r=0 <;> simp_all <;> omega
  have nontriv : ψ≠1 := by
    intro h
    apply hne
    rw [← induced,h]
    apply DirichletChar.ext; intro v
    rw [DirichletChar.changeLevel_apply,DirichletChar.one_apply,DirichletChar.one_apply]
    by_cases hc : v.natAbs.Coprime q
    · have down : v.natAbs.Coprime M := hc.coprime_dvd_right ⟨r,qr⟩
      rw [ite_eq_left down,ite_eq_left hc]
    · rw [ite_eq_right hc,ite_eq_right hc]
  have mpos : 0<(M:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr pm)
  have rpos : 0≤(r:Real) := (Real.ofRat_le_ofRat _ _).mpr Rat.natCast_nonneg
  have mone : (1:Real)≤M := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr pm)
  have lognon : 0≤Real.log (M:Real) := by
    have := Real.log_mono_positive (by grind only : (0:Real)<1) mone
    rwa [Real.log_one] at this
  let U := Real.sqrt (M:Real)*(1+Real.log (M:Real))
  have unon : 0≤U := OrderedRing.mul_nonneg (Real.sqrt_nonneg _) (by grind only)
  have estimate (d : Nat) : cNorm (((moebius d:Int):Complex)*ψ d*
      listSum (fun i : Nat => ψ (i+1:Nat)) (List.range (X/d))) ≤ U := by
    have muh : cNorm ((moebius d:Int):Complex) ≤ 1 := by
      change cNorm (ofReal (moebius d:Real)) ≤ 1
      rw [cNorm_ofReal]; exact moebius_abs_le_one _
    have norm := ψ.norm_le_one pm d
    have t := OrderedRing.mul_le_mul_of_nonneg_right muh (cNorm_nonneg (ψ d))
    rw [Semiring.one_mul] at t
    let z := listSum (fun i : Nat => ψ (i+1:Nat)) (List.range (X/d))
    have v := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans t norm) (cNorm_nonneg z)
    rw [Semiring.one_mul] at v
    rw [cNorm_mul,cNorm_mul]
    exact Std.le_trans v (polya_vinogradov_primitive pm ψ prim nontriv _)
  have sieve : listSum (fun i : Nat => χ (i+1:Nat)) (List.range X) =
      listSum (fun d => ((moebius d : Int):Complex)*ψ d*
        listSum (fun i : Nat => ψ (i+1:Nat)) (List.range (X/d))) (positiveDivisors r) := by
    cases qr; rw [← induced]; exact moebius_interval pr ψ X
  rw [sieve]
  have init := norm_listSum_le _ (fun _ => U) _ (fun d (_ : d ∈ positiveDivisors r) => estimate d)
  rw [listSum_const] at init
  have count : ((positiveDivisors r).length:Real) ≤ (((2*r.sqrt:Nat)):Real) :=
    (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (count_divisors r pr))
  rw [Semiring.natCast_mul] at count
  have ns : (r.sqrt:Real)*(r.sqrt:Real)≤(r:Real) := by
    have c := (Real.ofRat_le_ofRat _ _).mpr (Rat.natCast_le_natCast.mpr (Nat.sqrt_le r))
    change (((r.sqrt*r.sqrt:Nat)):Real) ≤ (r:Real) at c
    rwa [Semiring.natCast_mul] at c
  have r0 : 0≤(r.sqrt:Real) := (Real.ofRat_le_ofRat _ _).mpr Rat.natCast_nonneg
  have ms := Real.sqrt_sq (Std.le_of_lt mpos)
  have qs := Real.sqrt_sq (show 0≤(q:Real) from (Real.ofRat_le_ofRat _ _).mpr Rat.natCast_nonneg)
  have mq : (M:Real)≤(q:Real) := (Real.ofRat_le_ofRat _ _).mpr
    (Rat.natCast_le_natCast.mpr (Nat.le_of_dvd hq ⟨r,qr⟩))
  have lg := Real.log_mono_positive mpos mq
  have cast := congrArg (fun n : Nat => (n:Real)) qr
  rw [Semiring.natCast_mul] at cast
  have prod := OrderedRing.mul_le_mul_of_nonneg_right ns (Std.le_of_lt mpos)
  have root : (r.sqrt:Real)*Real.sqrt (M:Real) ≤ Real.sqrt (q:Real) := by
    have := Real.sqrt_nonneg (q:Real)
    have := Real.sqrt_nonneg (M:Real)
    apply Classical.byContradiction; intro bad
    have hpos : 0<(r.sqrt:Real)*Real.sqrt (M:Real)-Real.sqrt (q:Real) := by grind only
    have hpos' : 0<(r.sqrt:Real)*Real.sqrt (M:Real)+Real.sqrt (q:Real) := by grind only
    have c := OrderedRing.mul_pos hpos hpos'
    have e (x y z : Real) : (x*y-z)*(x*y+z) = (x*x)*(y*y)-z*z := by grind only
    rw [e,ms,qs,cast,CommSemiring.mul_comm (M:Real) (r:Real)] at c
    exact (show ∀ x y : Real, x ≤ y → 0<x-y → False by intro x y; grind only) _ _ prod c
  have bounded := OrderedRing.mul_le_mul_of_nonneg_right count unon
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right root (show 0≤1+Real.log (M:Real) by grind only)
  have logScale := OrderedRing.mul_le_mul_of_nonneg_left lg (Real.sqrt_nonneg (q:Real))
  have final := Std.le_trans init bounded
  dsimp only [U] at final
  change _ ≤ 2*(r.sqrt:Real)*(Real.sqrt (M:Real)*(1+Real.log (M:Real))) at final
  have combine (s n u m v l : Real) (h₁ : s≤2*n*(u*(1+m))) (h₂ : n*u*(1+m)≤v*(1+m))
      (h₃ : v*m≤v*l) : s≤2*v*(1+l) := by grind only
  exact combine _ _ _ _ _ _ final scaled logScale
end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

theorem legendreSym_congr {p : Nat} {a b : Int} (h : a%p=b%p) : legendreSym p a=legendreSym p b := by
  simp only [legendreSym,h]

theorem legendreSym_one {p : Nat} (hp : Near.IsPrime p) : legendreSym p 1=1 := by
  have pp := hp.1
  have one : (1:Int)%p=1 := Int.emod_eq_of_lt (by decide) (by omega)
  have isSq : (List.range p).any (fun x => (x*x:Int)%p == 1%p) := by
    apply List.any_eq_true.mpr
    exact ⟨1,List.mem_range.mpr (by omega),by simp⟩
  rw [legendreSym,ite_eq_right (by omega),ite_eq_left isSq]

private theorem prod_all_one {I : Type} (f : I → Int) (xs : List I) (hf : ∀ i ∈ xs, f i=1) :
    (xs.map f).prod=1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,hf x (by simp),Int.one_mul]
    exact ih (fun i hi => hf i (List.mem_cons_of_mem x hi))

private theorem jacobi_apply_one (m : Nat) : jacobiSym 1 m=1 := by
  apply prod_all_one
  intro p hp
  rw [legendreSym_one (mem_primesBelow.mp hp).2,Int.one_pow]

theorem jacobiSym_mul (m : Nat) (a b : Int) :
    jacobiSym (a*b) m = jacobiSym a m * jacobiSym b m := by
  have int_prod_map_mul {I : Type} (f g : I → Int) (xs : List I) :
      (xs.map fun i => f i*g i).prod = (xs.map f).prod*(xs.map g).prod := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.prod_cons,ih]; ac_rfl
  unfold jacobiSym
  rw [← int_prod_map_mul]
  exact congrArg List.prod (List.map_congr_left (fun p hp => by
    rw [legendreSym_mul (mem_primesBelow.mp hp).2,Int.mul_pow]))

theorem jacobiSym_congr {m : Nat} {a b : Int} (h : a%m=b%m) : jacobiSym a m = jacobiSym b m := by
  unfold jacobiSym
  apply congrArg List.prod; apply List.map_congr_left
  intro p _
  by_cases pd : p∣m
  · have div : (p:Int) ∣ (m:Int) := Int.ofNat_dvd.mpr pd
    have eq := congrArg (· % (p:Int)) h
    rw [Int.emod_emod_of_dvd _ div,Int.emod_emod_of_dvd _ div] at eq
    rw [legendreSym_congr eq]
  · rw [padicValNat_of_not_dvd pd]; simp

private theorem jacobi_nonunit {m : Nat} (hm : 0<m) (a : Int) (ha : ¬a.natAbs.Coprime m) :
    jacobiSym a m=0 := by
  have pos := Nat.gcd_pos_of_pos_right a.natAbs hm
  obtain ⟨p,hp,dvd⟩ := Near.exists_prime_dvd (by change a.natAbs.gcd m ≠ 1 at ha; omega : 2≤a.natAbs.gcd m)
  have pd := Nat.dvd_trans dvd (Nat.gcd_dvd_right ..)
  have ad := Nat.dvd_trans dvd (Nat.gcd_dvd_left ..)
  have mod0 := Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr ad)
  have k : 1 ≤ padicValNat p m := (prime_pow_dvd_iff_le_padicValNat hp.1 hm 1).mp (by simpa using pd)
  have pin : p∈primesBelow (m+1) := mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm pd),hp⟩
  unfold jacobiSym
  have zero : legendreSym p a ^ padicValNat p m = 0 := by
    rw [legendreSym,ite_eq_left mod0,Int.zero_pow (by omega)]
  have pr : ∀ L : List Int, (0:Int) ∈ L → L.prod=0 := by
    intro L
    induction L with
    | nil => simp
    | cons i l ih =>
      intro h
      rcases List.mem_cons.mp h with e | t
      · simp [← e]
      · simp [ih t]
  exact pr _ (List.mem_map.mpr ⟨p,pin,zero⟩)

/-- The Jacobi symbol defines a Dirichlet character of its full positive modulus. -/
noncomputable def jacobiChar (m : Nat) (hm : 0<m) : DirichletChar m where
  toFun a := (jacobiSym a m:Complex)
  map_one := by rw [jacobi_apply_one,Ring.intCast_one]
  map_mul a b := by rw [jacobiSym_mul,Ring.intCast_mul]
  periodic a k := congrArg (fun z : Int => (z:Complex)) (jacobiSym_congr (by simp))
  zero_of_nonunit a h := by rw [jacobi_nonunit hm a h,Ring.intCast_zero]

private theorem exists_nonresidue {p : Nat} (odd : 2<p) :
    ∃ a : Nat, legendreSym p a = -1 := by
  apply Classical.byContradiction
  intro contra
  let H := p/2
  have subset : List.range p ⊆ (List.range (H+1)).map (fun x => (x*x)%p) := by
    intro a ha
    have ab := List.mem_range.mp ha
    by_cases az : a=0
    · subst a; exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),by simp⟩
    have nz : (a:Int)%p ≠ 0 := by rw [← Int.natCast_emod,Nat.mod_eq_of_lt ab]; omega
    have h : (List.range p).any (fun x => (x*x:Int)%p == (a:Int)%p) := by
      apply Classical.byContradiction
      intro hn
      exact contra ⟨a,by rw [legendreSym,ite_eq_right nz,ite_eq_right hn]⟩
    obtain ⟨x,xin,hx⟩ := List.any_eq_true.mp h
    have sq := beq_iff_eq.mp hx
    have xb := List.mem_range.mp xin
    have sn : x*x%p=a := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_emod,Int.natCast_mul,sq,Int.emod_eq_of_lt (by omega) (by omega)]
    by_cases low : x ≤ H
    · exact List.mem_map.mpr ⟨x,List.mem_range.mpr (by omega),sn⟩
    · refine List.mem_map.mpr ⟨p-x,List.mem_range.mpr (by unfold H at *; omega),?_⟩
      apply Int.ofNat_inj.mp
      rw [Int.natCast_emod,Int.natCast_mul,Int.natCast_sub (Nat.le_of_lt xb)]
      have fac : ((p:Int)-x)*((p:Int)-x) = ((x:Int)*x)+((p:Int)-2*x)*p := by grind only
      rw [fac, Int.add_mul_emod_self_right, sq,Int.emod_eq_of_lt (by omega) (by omega)]
  have le := List.nodup_range.length_le_of_subset subset
  simp only [List.length_range,List.length_map] at le
  dsimp only [H] at le; omega

private theorem exists_odd_posting {m : Nat} (hm : 0<m)
    (hmSq : ¬ ∃ n : Nat, m=n*n) (h2Sq : ¬ ∃ n : Nat, 2*m=n*n) :
    ∃ p ∈ primesBelow (m+1), 2<p ∧ padicValNat p m % 2 = 1 := by
  classical
  let ps := primesBelow (m+1)
  have factor := Kernel.Ledger.prime_power_product hm ps (primesBelow_nodup _)
    (fun _ h => (mem_primesBelow.mp h).2) (fun p hp pd => mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm pd),hp⟩)
  apply Classical.byContradiction; intro no
  let half (p : Nat) := p ^ (padicValNat p m / 2)
  let two (p : Nat) := 2 ^ (padicValNat p m % 2)
  have each (p : Nat) (hin : p∈ps) :
      p^padicValNat p m = (if p=2 then two p else 1)*(half p*half p) := by
    have pp := (mem_primesBelow.mp hin).2.1
    have e : padicValNat p m = padicValNat p m % 2 + (padicValNat p m / 2+padicValNat p m / 2) := by omega
    conv => lhs; rw [e,Nat.pow_add,Nat.pow_add]
    by_cases h : p=2
    · subst p; rfl
    · have rem : padicValNat p m % 2 = 0 := by
        have bad : padicValNat p m % 2 ≠ 1 := fun w => no ⟨p,hin,by omega,w⟩
        omega
      rw [rem,Nat.pow_zero,ite_eq_right h]
  have full (L : List Nat) (hl : L ⊆ ps) (hd : L.Nodup) :
      (L.map (fun p => p^padicValNat p m)).prod =
        (if 2∈L then two 2 else 1)*((L.map half).prod*(L.map half).prod) := by
    induction L with
    | nil => simp
    | cons p L ih =>
      have hN := List.nodup_cons.mp hd
      have he := each p (hl (by simp))
      have ht := ih (fun i hi => hl (List.mem_cons_of_mem p hi)) hN.2
      simp only [List.map_cons,List.prod_cons,he,ht,List.mem_cons]
      by_cases eq : p=2
      · subst p; simp [hN.1]; ac_rfl
      · simp only [ite_eq_right eq,Ne.symm eq,false_or,Nat.one_mul]; ac_rfl
  have F := full ps (fun _ h => h) (primesBelow_nodup _)
  rw [factor] at F
  let n := (ps.map half).prod
  change m=(if 2∈ps then two 2 else 1)*(n*n) at F
  by_cases win : 2∈ps
  · rw [ite_eq_left win] at F
    rcases (show padicValNat 2 m % 2 = 0 ∨ padicValNat 2 m % 2=1 by omega) with ev|od
    · exact hmSq ⟨n,by simpa [two,ev] using F⟩
    · have he : m=2*(n*n) := by simpa [two,od] using F
      exact h2Sq ⟨2*n,by rw [he]; ac_rfl⟩
  · exact hmSq ⟨n,by simpa [win] using F⟩

private theorem dvd_product_of_mem {p : Nat} {ps : List Nat} (h : p∈ps) : p∣ps.prod := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    rcases List.mem_cons.mp h with e | h
    · subst q; exact Nat.dvd_mul_right p _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

private theorem prod_perm_int {L K : List Int} (e : L.Perm K) : L.prod=K.prod := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [List.prod_cons,ih]
  | swap _ _ _ => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih ij => exact ih.trans ij

private theorem jacobiChar_nonprincipal {m : Nat} (hm : 0<m)
    (hmSq : ¬ ∃ n : Nat, m=n*n) (h2Sq : ¬ ∃ n : Nat, 2*m=n*n) : jacobiChar m hm ≠ 1 := by
  let ps := primesBelow (m+1)
  obtain ⟨p,hpIn,podd,kodd⟩ := exists_odd_posting hm hmSq h2Sq
  have hp := (mem_primesBelow.mp hpIn).2
  let tail := ps.erase p
  have pin : p∈ps := hpIn
  have out : p∉tail := (primesBelow_nodup _).not_mem_erase
  have ndiv (qs : List Nat) (hsub : qs ⊆ tail) : ¬p∣qs.prod := by
    induction qs with
    | nil =>
      intro e; have := Nat.le_of_dvd Nat.zero_lt_one e; change p≤1 at this; omega
    | cons q qs ih =>
      intro e
      have qt := hsub (by simp : q ∈ q::qs)
      have hq := (mem_primesBelow.mp (List.mem_of_mem_erase qt)).2
      rcases Near.prime_dvd_mul hp e with pq | rest
      · rcases hq.2 p pq with h | h
        · omega
        · exact out (h ▸ qt)
      · exact ih (fun r hr => hsub (List.mem_cons_of_mem q hr)) rest
  have cop : p.Coprime tail.prod := by
    rcases hp.2 _ (Nat.gcd_dvd_left p tail.prod) with e | e
    · exact e
    · exact False.elim (ndiv tail (fun _ h => h) (e ▸ Nat.gcd_dvd_right p tail.prod))
  obtain ⟨b,hb⟩ := exists_nonresidue podd
  obtain ⟨a,left,right⟩ := chineseRemainder cop b 1
  have home : legendreSym p a = -1 := by
    have l := congrArg Int.ofNat left
    change ((a%p:Nat):Int)=((b%p:Nat):Int) at l
    rw [Int.natCast_emod,Int.natCast_emod] at l
    exact (legendreSym_congr l).trans hb
  have others := prod_all_one (fun q => legendreSym q a ^ padicValNat q m) tail (by
    intro q hq
    have pdiv := dvd_product_of_mem hq
    have r := congrArg (· % q) right
    rw [Nat.mod_mod_of_dvd _ pdiv,Nat.mod_mod_of_dvd _ pdiv] at r
    have z := congrArg Int.ofNat r
    change ((a%q:Nat):Int)=((1%q:Nat):Int) at z
    rw [Int.natCast_emod,Int.natCast_emod] at z
    have hp' := (mem_primesBelow.mp (List.mem_of_mem_erase hq)).2
    rw [Int.natCast_one] at z
    rw [legendreSym_congr z,legendreSym_one hp',Int.one_pow])
  have perm := List.perm_cons_erase pin
  have jac : jacobiSym a m = -1 := by
    unfold jacobiSym
    rw [prod_perm_int (perm.map (fun q => legendreSym q a ^ padicValNat q m)),List.map_cons,List.prod_cons,
      home,others,Int.mul_one]
    have pow : ∀ n : Nat, (-1:Int)^(2*n)=1 := fun n => by rw [Int.pow_mul,show (-1:Int)^2=1 by decide,Int.one_pow]
    have e : padicValNat p m = 2*(padicValNat p m / 2)+1 := by omega
    rw [e,Int.pow_succ,pow]; decide
  intro trivial
  have e := congrArg (fun χ : DirichletChar m => χ a) trivial
  change (jacobiSym a m:Complex)=(1:DirichletChar m) a at e
  rw [jac,DirichletChar.one_apply] at e
  split at e <;> have bad := congrArg Complex.re e <;>
    change (-1:Real)=_ at bad <;> grind only

/-- For a denominator with a nontrivial odd squarefree part, the Jacobi-symbol
sum over the negated initial interval satisfies the same Pólya–Vinogradov bound. -/
theorem norm_sum_jacobiSym_le {m : Nat} (hm : 0<m)
    (hmSq : ¬ ∃ n : Nat, m=n*n) (h2Sq : ¬ ∃ n : Nat, 2*m=n*n) (X : Nat) :
    cNorm (listSum (fun i : Nat => (jacobiSym (-((i+1:Nat):Int)) m:Complex)) (List.range X)) ≤
      2*Real.sqrt (m:Real)*(1+Real.log (m:Real)) := by
  let χ := jacobiChar m hm
  have h := polya_vinogradov hm χ (jacobiChar_nonprincipal hm hmSq h2Sq) X
  have he (i : Nat) : (jacobiSym (-((i+1:Nat):Int)) m:Complex) = χ (-1)*χ (i+1:Nat) := by
    change χ (-((i+1:Nat):Int))=_
    rw [← χ.map_mul,Int.neg_one_mul]
  rw [listSum_congr_on (fun i _ => he i),listSum_scale,cNorm_mul]
  have factor := χ.norm_le_one hm (-1)
  have scale := OrderedRing.mul_le_mul_of_nonneg_right factor (cNorm_nonneg (listSum (fun i : Nat => χ (i+1:Nat)) (List.range X)))
  rw [Semiring.one_mul] at scale
  exact Std.le_trans scale h

end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators Complex
namespace DirichletChar

/-- Complex conjugation of each value preserves all character laws. -/
noncomputable def conjugate {M : Nat} (χ : DirichletChar M) : DirichletChar M where
  toFun n := conj (χ n)
  map_one := by rw [χ.map_one]; ton_prove
  map_mul _ _ := by rw [χ.map_mul,conj_mul]
  periodic _ _ := by rw [χ.periodic]
  zero_of_nonunit _ h := by rw [χ.zero_of_nonunit _ h]; ton_prove

private theorem norm_unit_int {M : Nat} (hm : 0<M) (χ : DirichletChar M) {a : Int} (ha : a.natAbs.Coprime M) :
    cNorm (χ a)=1 := by
  let n := (a%M).toNat
  have rv : (n:Int) = a%M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have fr : a%M=a+(-(a/M))*M := by have := Int.emod_add_ediv_mul a M; grind only
  have hn : n.Coprime M := by
    change (n:Int).natAbs.Coprime M
    rw [rv,fr,coprime_periodic]; exact ha
  have h := χ.norm_eq_one_of_coprime hm n hn
  rwa [rv,χ.apply_emod] at h

theorem mul_conjugate_self {M : Nat} (hm : 0<M) (χ : DirichletChar M) (a : Int) :
    χ a*conj (χ a)=(1 : DirichletChar M) a := by
  by_cases ha : a.natAbs.Coprime M
  · rw [one_apply,ite_eq_left ha,mul_conj_eq_normSq,← cNorm_sq,norm_unit_int hm χ ha,Semiring.one_mul]; rfl
  · rw [one_apply,ite_eq_right ha,χ.zero_of_nonunit a ha,Semiring.zero_mul]

open Classical in
/-- Distinct characters are orthogonal on a full period; the squared norm
of each character is the number of units in that period. -/
theorem orthogonality {M : Nat} (hm : 0<M) (χ ψ : DirichletChar M) :
    listSum (fun a : Nat => χ a*conj (ψ a)) (List.range M) =
      (if _ : χ=ψ then (totient M:Complex) else 0) := by
  classical
  by_cases eq : χ=ψ
  · subst ψ
    rw [dite_eq_left rfl]
    have e := listSum_filter (fun _ : Nat => (1:Complex)) (fun a => decide (a.Coprime M)) (List.range M)
    simpa only [funext (fun (a : Nat) => χ.mul_conjugate_self hm a), one_apply,
      Int.natAbs_natCast,decide_eq_true_eq,listSum_const,Semiring.mul_one,totient] using e.symm
  · rw [dite_eq_right eq]
    apply sum_eq_zero_of_ne_one hm (χ*ψ.conjugate)
    intro bad
    apply eq; apply ext; intro a
    have e := congrArg (fun μ : DirichletChar M => μ a) bad
    change χ a*conj (ψ a)=(1:DirichletChar M) a at e
    by_cases ha : a.natAbs.Coprime M
    · have d := ψ.mul_conjugate_self hm a
      rw [one_apply,ite_eq_left ha] at d e
      grind only
    · rw [χ.zero_of_nonunit a ha,ψ.zero_of_nonunit a ha]

end DirichletChar
end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

private theorem jacobi_at_cutoff {m M : Nat} (hm : 0<m) (upper : m<M) (v : Int) :
    jacobiSym v m = ((primesBelow M).map (fun p => legendreSym p v ^ padicValNat p m)).prod := by
  let f (p : Nat) := legendreSym p v ^ padicValNat p m
  have perm : (primesBelow (m+1)).Perm ((primesBelow M).filter (fun p => decide (p≤m))) :=
    (List.perm_ext_iff_of_nodup (primesBelow_nodup _) ((primesBelow_nodup _).filter _)).mpr (by
      intro p; simp only [List.mem_filter,decide_eq_true_eq,mem_primesBelow]; constructor <;> intro H <;> exact (by grind only))
  have padding (L : List Nat) :
      ((L.filter (fun p => decide (p≤m))).map f).prod=(L.map f).prod := by
    induction L with
    | nil => rfl
    | cons p L ih =>
      by_cases h : p≤m
      · simp [h,ih]
      · have one : f p = 1 := by
          dsimp only [f]; rw [padicValNat_of_not_dvd (fun d => h (Nat.le_of_dvd hm d)),Int.pow_zero]
        simp [h,ih,one]
  exact (prod_perm_int (perm.map f)).trans (padding _)

theorem jacobiSym_mul_right {m n : Nat} (hm : 0<m) (hn : 0<n) (v : Int) :
    jacobiSym v (m*n)=jacobiSym v m*jacobiSym v n := by
  let M := m*n+1
  have ml : m<M := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ hn)
  have nl : n<M := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hm)
  rw [jacobi_at_cutoff hm ml,jacobi_at_cutoff hn nl]
  have mul (ps : List Nat) (prime : ∀ p ∈ ps, Near.IsPrime p) :
      (ps.map fun p => legendreSym p v ^ padicValNat p (m*n)).prod =
        (ps.map fun p => legendreSym p v ^ padicValNat p m).prod*
        (ps.map fun p => legendreSym p v ^ padicValNat p n).prod := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons,List.prod_cons,padicValNat_mul (prime p (by simp)) hm hn,Int.pow_add,
        ih (fun q h => prime q (List.mem_cons_of_mem p h))]
      ac_rfl
  exact mul _ (fun p h => (mem_primesBelow.mp h).2)

theorem abs_jacobiSym_le_one (v : Int) (m : Nat) : Real.abs (jacobiSym v m : Real) ≤ 1 := by
  have tr {x : Int} (hx : -1≤x ∧ x≤1) : x= -1 ∨ x=0 ∨ x=1 := by omega
  have k (x : Int) (h : -1≤x ∧ x≤1) (n : Nat) : -1≤x^n ∧ x^n≤1 := by
    induction n with
    | zero => rw [Int.pow_zero]; decide
    | succ j ih =>
      rw [Int.pow_succ]; rcases tr h with rfl|rfl|rfl <;> simp_all <;> omega
  have bound (ps : List Nat) :
      -1≤(ps.map fun p => legendreSym p v ^ padicValNat p m).prod ∧
      (ps.map fun p => legendreSym p v ^ padicValNat p m).prod≤1 := by
    induction ps with
    | nil => exact (by decide : (-1:Int)≤1 ∧ (1:Int)≤1)
    | cons p ps ih =>
      simp only [List.map_cons,List.prod_cons]
      rcases tr (k (legendreSym p v) (legendreSym_range _ _) (padicValNat p m)) with h|h|h <;>
        rw [h] <;> simp_all <;> omega
  rcases tr (bound (primesBelow (m+1))) with h|h|h <;> change jacobiSym v m=_ at h <;> rw [h] <;>
    simp only [Ring.intCast_neg,Ring.intCast_one,Ring.intCast_zero,Real.abs] <;> split <;> grind only

end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators

-- Arithmetic in the residue field is performed on integer representatives.
private def Cong (p : Nat) (a b : Int) := a%p=b%p
private theorem cMul {p : Nat} {a b c d : Int} (e : Cong p a b) (f : Cong p c d) : Cong p (a*c) (b*d) := by
  exact mul_congr_mod e f

private theorem cCancel {p : Nat} (hp : Near.IsPrime p) {u a b : Int} (un : u%p≠0)
    (eq : Cong p (a*u) (b*u)) : Cong p a b := by
  have dvd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  rw [← Int.sub_mul] at dvd
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ((prime_dvd_int_mul hp dvd).resolve_right (fun d => un (Int.emod_eq_zero_of_dvd d))))

private theorem nodup_perm_of_subset_length {L K : List Nat} (hL : L.Nodup) (hK : K.Nodup)
    (sub : L ⊆ K) (size : L.length=K.length) : L.Perm K := by
  apply (List.perm_ext_iff_of_nodup hL hK).mpr
  intro a; refine ⟨fun h => sub h,fun h => ?_⟩
  apply Classical.byContradiction; intro hn
  have nd := List.nodup_cons.mpr ⟨hn,hL⟩
  have subset : a::L ⊆ K := by intro y hy; rcases List.mem_cons.mp hy with rfl|t; exact h; exact sub t
  have len := nd.length_le_of_subset subset
  simp only [List.length_cons] at len; omega

private def halfRes (p : Nat) (a : Int) (i : Nat) : Nat :=
  let r := a*i%p
  if 2*r≤p then r.toNat else ((p:Int)-r).toNat

private def flipRes (p : Nat) (a : Int) (i : Nat) : Nat :=
  if 2*(a*i%p)≤p then 0 else 1

private theorem halfRes_spec {p : Nat} (hp : Near.IsPrime p) {a : Int} (hn : a%p≠0) {i : Nat}
    (hi : i∈interval (p/2)) :
    halfRes p a i ∈ interval (p/2) ∧
    a*i%p = if flipRes p a i=0 then (halfRes p a i:Int) else (p:Int)-(halfRes p a i:Int) := by
  have pp := hp.1
  obtain ⟨ip,ile⟩ := mem_interval.mp hi
  have r0 := Int.emod_nonneg (a*i) (show (p:Int)≠0 by omega)
  have rb := Int.emod_lt_of_pos (a*i) (show (0:Int)<p by omega)
  have nz : (a*i)%p≠0 := by
    intro e
    rcases prime_dvd_int_mul hp (Int.dvd_of_emod_eq_zero e) with d|d
    · exact hn (Int.emod_eq_zero_of_dvd d)
    · have := Int.emod_eq_zero_of_dvd d
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at this; omega
  unfold flipRes halfRes
  split <;> rename_i h
  · simp only [h,ite_true,Int.toNat_of_nonneg r0]; exact ⟨mem_interval.mpr ⟨by omega,by omega⟩,trivial⟩
  · have nn : 0≤(p:Int)-a*i%p := by omega
    simp only [h,ite_false,Nat.one_ne_zero,Int.toNat_of_nonneg nn]
    exact ⟨mem_interval.mpr ⟨by omega,by omega⟩,by omega⟩

private theorem sign_halfRes {p : Nat} (hp : Near.IsPrime p) {a : Int} (hn : a%p≠0) {i : Nat}
    (hi : i∈interval (p/2)) :
    Cong p (a*i) ((-1:Int)^flipRes p a i*(halfRes p a i:Int)) := by
  have e := (halfRes_spec hp hn hi).2
  have cases : flipRes p a i=0 ∨ flipRes p a i=1 := by unfold flipRes; split <;> simp
  unfold Cong
  rcases cases with eq | eq
  · rw [eq,ite_eq_left rfl] at e
    rw [eq,Int.pow_zero,Int.one_mul,← e,Int.emod_emod]
  · rw [eq,ite_eq_right (by decide : (1:Nat)≠0)] at e
    rw [eq,Int.pow_one,Int.neg_one_mul]
    have modEq := congrArg (· % (p:Int)) e
    simpa only [Int.emod_emod, Int.sub_eq_add_neg,Int.add_emod_left] using modEq

private theorem perm_halfRes {p : Nat} (hp : Near.IsPrime p) {a : Int} (hn : a%p≠0) :
    ((interval (p/2)).map (halfRes p a)).Perm (interval (p/2)) := by
  let L := interval (p/2)
  have inj (x y : Nat) (hx : x∈L) (hy : y∈L) (eq : halfRes p a x=halfRes p a y) : x=y := by
    have e := sign_halfRes hp hn hx
    have f := sign_halfRes hp hn hy
    have sq (n : Nat) : ((-1:Int)^n)*((-1:Int)^n)=1 := by
      rw [← Int.mul_pow,show (-1:Int)*(-1)=1 by decide,Int.one_pow]
    have E := cMul e e
    have F := cMul f f
    have regroup (s t : Int) : s*t*(s*t)=s*s*(t*t) := by ac_rfl
    rw [regroup,regroup,sq,Int.one_mul,eq] at E
    rw [regroup,regroup,sq,Int.one_mul] at F
    have nz : (a*a)%p≠0 := fun h => (prime_dvd_int_mul hp (Int.dvd_of_emod_eq_zero h)).elim
      (fun w => hn (Int.emod_eq_zero_of_dvd w)) (fun w => hn (Int.emod_eq_zero_of_dvd w))
    have square := cCancel hp nz (a:=(x:Int)*x) (b:=(y:Int)*y)
      (by rw [Int.mul_comm _ (a*a),Int.mul_comm ((y:Int)*y)]; exact Eq.trans E (Eq.symm F))
    have ⟨_,xl⟩ := mem_interval.mp hx
    have ⟨_,yl⟩ := mem_interval.mp hy
    have result := sq_inj_half hp (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega) square
    omega
  apply nodup_perm_of_subset_length _ (interval_nodup _) _ (List.length_map ..)
  · apply List.pairwise_map.mpr
    exact (interval_nodup _).imp_of_mem (fun hx hy ne e => ne (inj _ _ hx hy e))
  · intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (halfRes_spec hp hn hi).1

private theorem gauss_power {p : Nat} (hp : Near.IsPrime p) {a : Int} (hn : a%p≠0) :
    Cong p (a^(p/2)) ((-1:Int)^(listSum (flipRes p a) (interval (p/2)))) := by
  have product_congr {I : Type} (p : Nat) {f g : I → Int} (L : List I)
      (h : ∀ x∈L, Cong p (f x) (g x)) : Cong p (L.map f).prod (L.map g).prod := by
    induction L with
    | nil => rfl
    | cons x L ih => exact cMul (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
  let L := interval (p/2)
  let P := (L.map (fun i : Nat => (i:Int))).prod
  have eq := product_congr p L (fun _ h => sign_halfRes hp hn h)
  have lhs (K : List Nat) : (K.map fun i : Nat => a*(i:Int)).prod=a^K.length*(K.map fun i : Nat => (i:Int)).prod := by
    induction K with
    | nil => simp
    | cons i K ih => simp only [List.map_cons,List.prod_cons,List.length_cons,Int.pow_succ,ih]; ac_rfl
  have rhs (K : List Nat) : (K.map fun i => (-1:Int)^flipRes p a i*(halfRes p a i:Int)).prod =
      (-1:Int)^(listSum (flipRes p a) K)*(K.map fun i => (halfRes p a i:Int)).prod := by
    induction K with
    | nil => rfl
    | cons i K ih => simp only [List.map_cons,List.prod_cons,listSum,Int.pow_add,ih]; ac_rfl
  have prod : (L.map fun i => (halfRes p a i:Int)).prod=P := by
    simpa only [List.map_map,Function.comp_def,L,P] using prod_perm_int ((perm_halfRes hp hn).map (fun n : Nat => (n:Int)))
  have hL : L.length=p/2 := by simp [L,interval]
  rw [lhs,rhs,hL,prod] at eq
  have nonzero (K : List Nat) (sub : K⊆L) : ¬p ∣ K.prod := by
    induction K with
    | nil => intro h; have := Nat.le_of_dvd Nat.zero_lt_one h; change p≤1 at this; have := hp.1; omega
    | cons t K ih =>
      intro h
      have ht := mem_interval.mp (sub (by simp : t∈t::K))
      rcases Near.prime_dvd_mul hp h with d|d
      · have := Nat.le_of_dvd ht.1 d; have := hp.1; omega
      · exact ih (fun j hj => sub (List.mem_cons_of_mem t hj)) d
  have cast (K : List Nat) : (K.map fun n : Nat => (n:Int)).prod=(K.prod:Int) := by
    induction K with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have p0 : P%p≠0 := by
    unfold P; rw [cast,← Int.natCast_emod]; intro hz
    exact nonzero L (fun _ h => h) (Nat.dvd_of_mod_eq_zero (Int.ofNat_inj.mp hz))
  exact cCancel hp p0 eq

/-- Horner coefficients below the leading coefficient of a monic polynomial. -/
private def monicEval : List Int → Int → Int
  | [], _ => 1
  | c::cs, x => c+x*monicEval cs x

private def synthetic : List Int → Int → List Int
  | [], _ => []
  | [_], _ => []
  | _::d::cs, a => monicEval (d::cs) a :: synthetic (d::cs) a

private theorem synthetic_factor (c : Int) (cs : List Int) (a x : Int) :
    monicEval (c::cs) x - monicEval (c::cs) a = (x-a)*monicEval (synthetic (c::cs) a) x := by
  induction cs generalizing c with
  | nil => simp [monicEval,synthetic]; omega
  | cons d ds ih =>
    have h := ih d
    change c+x*monicEval (d::ds) x - (c+a*monicEval (d::ds) a) =
      (x-a)*(monicEval (d::ds) a+x*monicEval (synthetic (d::ds) a) x)
    grind only

private theorem roots_bound {p : Nat} (hp : Near.IsPrime p) (L : List Nat) (cs : List Int)
    (hd : L.Nodup) (small : ∀ x∈L, x<p) (roots : ∀ x∈L, monicEval cs x %p=0) :
    L.length≤cs.length := by
  have synthetic_length (c : Int) (cs : List Int) (a : Int) :
      (synthetic (c::cs) a).length=cs.length := by
    induction cs generalizing c with
    | nil => rfl
    | cons d ds ih => simp only [synthetic,List.length_cons,ih]
  induction L generalizing cs with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    have pp := hp.1
    have r := roots a (by simp)
    cases cs with
    | nil =>
      change (1:Int)%p=0 at r
      rw [Int.emod_eq_of_lt (by decide) (by omega)] at r; contradiction
    | cons c cs =>
      have al := small a (by simp)
      have ndup := List.nodup_cons.mp hd
      have res := ih (synthetic (c::cs) a) ndup.2 (fun x hx => small x (List.mem_cons_of_mem _ hx)) (by
        intro x hx
        have xr := roots x (List.mem_cons_of_mem _ hx)
        have d := Int.dvd_sub (Int.dvd_of_emod_eq_zero xr) (Int.dvd_of_emod_eq_zero r)
        rw [synthetic_factor] at d
        apply Int.emod_eq_zero_of_dvd
        apply (prime_dvd_int_mul hp d).resolve_left
        intro eq
        have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd eq)
        have xl := small x (List.mem_cons_of_mem _ hx)
        rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at same
        exact ndup.1 ((show x=a by omega) ▸ hx))
      rw [synthetic_length] at res
      simp only [List.length_cons]; omega

private theorem square_fermat {p : Nat} (hp : Near.IsPrime p) {x : Int} (hx : x%p≠0) :
    Cong p ((x*x)^(p/2)) 1 := by
  have g := gauss_power hp hx
  have sq := cMul g g
  have sign (n : Nat) : (-1:Int)^n*(-1)^n=1 := by rw [← Int.mul_pow,show (-1:Int)*(-1)=1 by decide,Int.one_pow]
  rw [sign,← Int.mul_pow] at sq; exact sq

private theorem pow_congr {p : Nat} {a b : Int} (h : Cong p a b) (n : Nat) : Cong p (a^n) (b^n) := by
  induction n with
  | zero => simp [Int.pow_zero,Cong]
  | succ i ih => rw [Int.pow_succ,Int.pow_succ]; exact cMul ih h

private theorem square_of_halfpow {p : Nat} (hp : Near.IsPrime p) {a : Int}
    (h : Cong p (a^(p/2)) 1) : SquareResidue p a := by
  have monic_monomial (h : Nat) (x : Int) : monicEval (List.replicate h 0) x=x^h := by
    induction h with
    | zero => rw [Int.pow_zero]; rfl
    | succ h ih =>
      rw [List.replicate_succ,monicEval,ih,Int.zero_add,Int.pow_succ,Int.mul_comm]
  let H := p/2
  let L := interval H
  let z (x : Nat) := x*x %p
  let v := (a%p).toNat
  have pp := hp.1
  have vb := Int.emod_lt_of_pos a (show (0:Int)<p by omega)
  have v0 := Int.emod_nonneg a (show (p:Int)≠0 by omega)
  have va : (v:Int)=a%p := Int.toNat_of_nonneg v0
  have sq (x : Nat) : ((z x:Int))=(x:Int)*x%p := by dsimp only [z]; rw [Int.natCast_emod,Int.natCast_mul]
  have inj : (L.map z).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (R:=fun i j : Nat => i≠j) _ (interval_nodup H)
    intro i j hi hj ne same
    have e := congrArg Int.ofNat same
    change ((z i:Int))=((z j:Int)) at e
    rw [sq,sq] at e
    have ii := mem_interval.mp hi
    have jj := mem_interval.mp hj
    exact ne (Int.ofNat_inj.mp (sq_inj_half hp (x:=i) (y:=j) (by omega) (by omega)
      (by dsimp [H] at ii; omega) (by dsimp [H] at jj; omega) e))
  apply Classical.byContradiction; intro no
  have fresh : v ∉ L.map z := by
    intro mem; obtain ⟨x,_,e⟩ := List.mem_map.mp mem
    exact no ⟨x,by rw [← sq, e,va]⟩
  let cs := (-1:Int)::List.replicate (H-1) 0
  have he : ∀ (x : Int), monicEval cs x=x^H-1 := by
    intro x
    have hh : H-1+1=H := by dsimp [H]; omega
    have pow : x^H = x^(H-1)*x := (congrArg (fun k => x^k) hh.symm).trans (Int.pow_succ ..)
    dsimp only [cs,monicEval]; rw [monic_monomial,pow]; grind only
  have rb := roots_bound hp (v::L.map z) cs (List.nodup_cons.mpr ⟨fresh,inj⟩) (by
    intro n e
    rcases List.mem_cons.mp e with e|e
    · omega
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp e; exact Nat.mod_lt _ (by omega)) (by
    intro n e; rw [he]; apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rcases List.mem_cons.mp e with e|e
    · subst n; exact Eq.trans (pow_congr (p:=p) (a:=v) (b:=a) (by rw [Cong,va,Int.emod_emod]) H) h
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
      have xx := mem_interval.mp hx
      have zero : (x:Int)%p≠0 := by
        dsimp only [H] at xx
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      exact Eq.trans (pow_congr (p:=p) (a:=z x) (b:=(x:Int)*x) (by rw [Cong,sq,Int.emod_emod]) H)
        (square_fermat hp zero))
  simp only [cs,L,interval,List.length_cons,List.length_map,List.length_range,List.length_replicate] at rb
  dsimp only [H] at rb; omega

private theorem legendre_gauss {p : Nat} (hp : Near.IsPrime p) (odd : 2<p) (a : Int) (hn : a%p≠0) :
    legendreSym p a = (-1:Int)^(listSum (flipRes p a) (interval (p/2))) := by
  let n := listSum (flipRes p a) (interval (p/2))
  have g := gauss_power hp hn
  have sgn : (-1:Int)^n=1 ∨ (-1:Int)^n= -1 := by
    induction n with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [Int.pow_succ]; rcases ih with e|e <;> rw [e] <;> decide
  change Cong p (a^(p/2)) ((-1:Int)^n) at g
  change legendreSym p a=(-1:Int)^n
  rw [legendreSym,ite_eq_right hn]
  rcases sgn with pos|neg
  · rw [pos] at g ⊢
    exact ite_eq_left ((squareResidue_iff hp _).mpr (square_of_halfpow hp g))
  · rw [neg] at g ⊢
    apply ite_eq_right; intro yes
    obtain ⟨x,hx⟩ := (squareResidue_iff hp _).mp yes
    have xn : x%p≠0 := fun e => hn (by rw [← hx,Int.mul_emod,e]; simp)
    have v : Cong p (1:Int) (-1) := Eq.trans (Eq.symm (square_fermat hp xn))
      (Eq.trans (pow_congr (p:=p) (a:=x*x) (b:=a) hx (p/2)) g)
    have d := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp v)
    have dvd : p ∣ 2 := Int.ofNat_dvd.mp d
    have := Nat.le_of_dvd (by decide : 0<2) dvd; omega

private theorem prime_odd {p : Nat} (hp : Near.IsPrime p) (h : 2<p) : p%2=1 := by
  apply Classical.byContradiction; intro bad
  rcases hp.2 2 (Nat.dvd_of_mod_eq_zero (by omega)) with x|x <;> omega

private theorem legendre_floor {p a : Nat} (hp : Near.IsPrime p) (odd : 2<p) (ao : a%2=1) (hn : ¬p∣a) :
    legendreSym p a = (-1:Int)^(listSum (fun i : Nat => a*i/p) (interval (p/2))) := by
  let L := interval (p/2)
  let f := flipRes p a
  let u := halfRes p a
  have hp2 := prime_odd hp odd
  have nz : (a:Int)%p≠0 := by rw [← Int.natCast_emod]; intro e; exact hn (Nat.dvd_of_mod_eq_zero (Int.ofNat_inj.mp e))
  have par (i : Nat) (hi : i∈L) : (i+f i)%2=(a*i/p+u i)%2 := by
    have code := (halfRes_spec hp nz hi).2
    rw [← Int.natCast_mul,← Int.natCast_emod] at code
    change ((a*i%p:Nat):Int) = if f i=0 then (u i:Int) else (p:Int)-u i at code
    have fr : f i=0 ∨ f i=1 := by dsimp [f,flipRes]; split <;> simp
    have decomp := Nat.mod_add_div (a*i) p
    have prod (x k : Nat) (xo : x%2=1) : (x*k)%2=k%2 := by rw [Nat.mul_mod,xo,Nat.one_mul,Nat.mod_mod]
    have aeq := prod a i ao
    have peq := prod p (a*i/p) hp2
    rcases fr with flip|flip
    · rw [flip,ite_eq_left rfl] at code
      omega
    · rw [flip,ite_eq_right (by decide : (1:Nat)≠0)] at code
      omega
  have all (K : List Nat) (sub : K⊆L) :
      (listSum id K + listSum f K)%2=(listSum (fun i => a*i/p) K+listSum u K)%2 := by
    induction K with
    | nil => rfl
    | cons i K ih =>
      have a := par i (sub (by simp))
      have b := ih (fun j hj => sub (List.mem_cons_of_mem i hj))
      simp only [listSum,id]; omega
  have sums := all L (fun _ h => h)
  have perm := listSum_perm (fun x : Nat => x) (perm_halfRes hp nz)
  rw [listSum_map] at perm
  change listSum u L = listSum id L at perm
  rw [perm] at sums
  have same : listSum f L % 2=listSum (fun i => a*i/p) L %2 := by omega
  have sign (k : Nat) : (-1:Int)^k = (-1:Int)^(k%2) := by
    have ex : k=k%2+2*(k/2) := by omega
    conv => lhs; rw [ex,Int.pow_add,Int.pow_mul,show (-1:Int)^2=1 by decide,Int.one_pow,Int.mul_one]
  rw [legendre_gauss hp odd _ nz]
  exact (sign (listSum f L)).trans ((congrArg (fun n => (-1:Int)^n) same).trans (sign _).symm)

private theorem rectangle_floor_sum {p q : Nat} (hp : Near.IsPrime p) (hq : Near.IsPrime q) (ne : p≠q) :
    listSum (fun i : Nat => q*i/p) (interval (p/2)) +
      listSum (fun j : Nat => p*j/q) (interval (q/2)) = (p/2)*(q/2) := by
  let P := interval (p/2)
  let Q := interval (q/2)
  have pp := hp.1
  have qq := hq.1
  have count (a b i : Nat) (ap : 0<a) (hi : i∈interval (a/2)) :
      listSum (fun j : Nat => if j*a≤b*i then 1 else 0) (interval (b/2)) = b*i/a := by
    let d := b*i/a
    have h := Nat.div_mul_le_self (b*i) a
    have ib := (mem_interval.mp hi).2
    have le : d ≤ b/2 := by
      have v := Nat.mul_le_mul_left b (show 2*i≤a by omega)
      have w := Nat.mul_le_mul_left 2 h
      have s : (2*d)*a≤b*a := by
        calc (2*d)*a = 2*(d*a) := Nat.mul_assoc .. 
             _ ≤ 2*(b*i) := w
             _ = b*(2*i) := by ac_rfl
             _ ≤ b*a := v
      have := Nat.le_of_mul_le_mul_right s ap; omega
    have perm : ((interval (b/2)).filter fun j => decide (j*a≤b*i)).Perm (interval d) :=
      (List.perm_ext_iff_of_nodup ((interval_nodup _).filter _) (interval_nodup _)).mpr (by
        intro j; simp only [List.mem_filter,mem_interval,decide_eq_true_eq,← Nat.le_div_iff_mul_le ap]
        change ((0<j ∧ j≤b/2) ∧ j≤d) ↔ 0<j ∧ j≤d
        omega)
    have hsum := listSum_filter (fun _ : Nat => (1:Nat)) (fun j => decide (j*a≤b*i)) (interval (b/2))
    simp only [decide_eq_true_eq] at hsum
    rw [← hsum,listSum_perm _ perm,listSum_const]
    simp [interval,d]; rfl
  have row (i : Nat) (hi : i∈P) := count p q i (by omega) hi
  have col (j : Nat) (hj : j∈Q) := count q p j (by omega) hj
  have neq (i j : Nat) (hi : i∈P) (hj : j∈Q) : j*p≠q*i := by
    intro e
    have div : p∣q*i := e ▸ Nat.dvd_mul_left p j
    rcases Near.prime_dvd_mul hp div with d|d
    · rcases hq.2 p d with t|t <;> omega
    · have res := mem_interval.mp hi
      have := Nat.le_of_dvd res.1 d; omega
  let f (i j : Nat) : Nat := if j*p≤q*i then 1 else 0
  let g (i j : Nat) : Nat := if i*q≤p*j then 1 else 0
  have total (i : Nat) (hi : i∈P) :
      listSum (f i) Q+listSum (g i) Q=q/2 := by
    rw [← listSum_add]
    calc _ = listSum (fun _ : Nat => 1) Q := by
           apply listSum_congr_on; intro j hj
           have off := neq i j hi hj
           dsimp [f,g]; rw [Nat.mul_comm i q,Nat.mul_comm p j]; split <;> split <;> omega
         _ = _ := by rw [listSum_const]; simp [Q,interval]; rfl
  have first := listSum_congr_on (xs:=P) (fun i hi => (row i hi).symm)
  have second := listSum_congr_on (xs:=Q) (fun j hj => (col j hj).symm)
  change listSum (fun i => q*i/p) P = listSum (fun i => listSum (f i) Q) P at first
  change listSum (fun j => p*j/q) Q = listSum (fun j => listSum (fun i => g i j) P) Q at second
  rw [first,second,listSum_swap (fun j i => g i j) Q P,← listSum_add,listSum_congr_on total,listSum_const]
  simp [P,interval]; rfl

/-- Quadratic reciprocity for distinct odd primes, with the sign given by the
product of their half-periods. -/
theorem quadratic_reciprocity {p q : Nat} (hp : Near.IsPrime p) (hq : Near.IsPrime q)
    (op : 2<p) (oq : 2<q) (ne : p≠q) :
    legendreSym p q * legendreSym q p = (-1:Int)^((p/2)*(q/2)) := by
  have nd (a b : Nat) (hb : Near.IsPrime b) (ha : 2<a) (he : a≠b) : ¬a∣b := by
    intro d; rcases hb.2 a d with t|t <;> omega
  rw [legendre_floor hp op (prime_odd hq oq) (nd p q hq op ne),
    legendre_floor hq oq (prime_odd hp op) (nd q p hp oq ne.symm),
    ← Int.pow_add,rectangle_floor_sum hp hq ne]

end RH.GRH

namespace RH.GRH
open Lean.Grind Kernel.Operators

theorem legendreSym_neg_one {p : Nat} (hp : Near.IsPrime p) (odd : 2<p) :
    legendreSym p (-1) = (-1:Int)^(p/2) := by
  have form (i : Nat) (hi : i∈interval (p/2)) : flipRes p (-1) i=1 := by
    obtain ⟨lo,bd⟩ := mem_interval.mp hi
    have modEq : (-(i:Int))%p=(p:Int)-i := by
      have e : -(i:Int)=((p:Int)-i)+(-1)*p := by grind only
      rw [e,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
    have po := prime_odd hp odd
    simp only [flipRes,Int.neg_one_mul,modEq,ite_eq_right (by omega : ¬2*((p:Int)-i)≤p)]
  have nonzero : (-1:Int)%p≠0 := by
    intro h; have := Int.emod_eq_zero_of_dvd (Int.dvd_neg.mp (Int.dvd_of_emod_eq_zero h : (p:Int)∣-(1:Int)))
    rw [Int.emod_eq_of_lt (by decide) (by omega)] at this; contradiction
  rw [legendre_gauss hp odd _ nonzero,listSum_congr_on form,listSum_const]
  simp [interval]; rfl

private theorem legendreSym_two_count {p : Nat} (hp : Near.IsPrime p) (big : 2<p) :
    legendreSym p 2=(-1:Int)^(p/2-p/4) := by
  have nz : (2:Int)%p≠0 := by rw [Int.emod_eq_of_lt (by decide) (by omega)]; decide
  have odd := prime_odd hp big
  have form (i : Nat) (hi : i∈interval (p/2)) :
      flipRes p 2 i = if i≤p/4 then 0 else 1 := by
    have H := mem_interval.mp hi
    unfold flipRes
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> split <;> omega
  have lv : ((interval (p/2)).filter (fun i => decide (i≤p/4))).Perm (interval (p/4)) :=
    (List.perm_ext_iff_of_nodup ((interval_nodup _).filter _) (interval_nodup _)).mpr (by
      intro i; simp only [List.mem_filter,mem_interval,decide_eq_true_eq]; omega)
  have low := listSum_filter (fun _ : Nat => (1:Nat)) (fun i => decide (i≤p/4)) (interval (p/2))
  rw [listSum_perm _ lv,listSum_const] at low
  simp only [decide_eq_true_eq,interval,List.length_map,List.length_range,Nat.mul_one] at low
  let f (i : Nat) := if i≤p/4 then 1 else 0
  let g (i : Nat) := if i≤p/4 then 0 else 1
  have total (i : Nat) : f i+g i=1 := by dsimp [f,g]; split <;> decide
  have all : listSum f (interval (p/2))+listSum g (interval (p/2))=p/2 := by
    rw [← listSum_add,listSum_congr_on (fun i _ => total i),listSum_const]
    simp [interval]; rfl
  change p/4 = listSum f (interval (p/2)) at low
  let n := listSum g (interval (p/2))
  have count : n=p/2-p/4 := by change _+n=_ at all; omega
  rw [legendre_gauss hp big _ nz,listSum_congr_on form]
  exact congrArg (fun i : Nat => (-1:Int)^i) count

theorem legendreSym_two_of_seven {p : Nat} (hp : Near.IsPrime p) (seven : p%8=7) :
    legendreSym p 2=1 := by
  rw [legendreSym_two_count hp (by omega),show p/2-p/4=2*(p/8+1) by omega,
    Int.pow_mul,show (-1:Int)^2=1 by decide,Int.one_pow]

theorem jacobiSym_prime {p : Nat} (hp : Near.IsPrime p) (a : Int) :
    jacobiSym a p=legendreSym p a := by
  let ps := primesBelow (p+1)
  have pin : p∈ps := mem_primesBelow.mpr ⟨by omega,hp⟩
  have perm := List.perm_cons_erase pin
  have prod := prod_all_one (fun q => legendreSym q a^padicValNat q p) (ps.erase p) (by
    intro q hq
    have prime := (mem_primesBelow.mp (List.mem_of_mem_erase hq)).2
    have no : ¬q∣p := by
      intro d; rcases hp.2 q d with eq|eq
      · have := prime.1; omega
      · exact (primesBelow_nodup _).not_mem_erase (eq ▸ hq)
    rw [padicValNat_of_not_dvd no,Int.pow_zero])
  have exp := padicValNat_prime_pow hp hp 1
  simp only [Nat.pow_one,ite_true] at exp
  unfold jacobiSym
  rw [prod_perm_int (perm.map (fun q => legendreSym q a^padicValNat q p)),
    List.map_cons,List.prod_cons,prod,exp,Int.pow_one,Int.mul_one]

/-- Reciprocity in the form used by the quadratic twists of discriminant −d. -/
theorem legendreSym_jacobiSym_neg {d n : Nat} (hd : Near.IsPrime d) (seven : d%8=7) (hn : 0<n) :
    legendreSym d n = jacobiSym (-(d:Int)) n := by
  have dodd : 2<d := by omega
  have prime (p : Nat) (hp : Near.IsPrime p) : legendreSym d p=legendreSym p (-(d:Int)) := by
    by_cases same : p=d
    · subst p; simp [legendreSym]
    by_cases two : p=2
    · subst p
      have odd : (-(d:Int))%2=1 := by omega
      have eq := legendreSym_congr (a:=-(d:Int)) (b:=1) (p:=2) (by omega)
      change legendreSym d (2:Int)=_
      rw [legendreSym_two_of_seven hd seven,eq,legendreSym_one hp]
    have pbig : 2<p := by have := hp.1; omega
    have dn : (d:Int)%p≠0 := by
      rw [← Int.natCast_emod]; intro e
      rcases hd.2 p (Nat.dvd_of_mod_eq_zero (Int.ofNat_inj.mp e)) with e|e <;> omega
    have sq : legendreSym p d*legendreSym p d=1 := by
      unfold legendreSym; rw [ite_eq_right dn]; split <;> decide
    have recip := quadratic_reciprocity hd hp dodd pbig (Ne.symm same)
    have parity : d/2=2*(d/4)+1 := by omega
    have sign : (-1:Int)^((d/2)*(p/2))=(-1:Int)^(p/2) := by
      rw [Nat.mul_comm,Int.pow_mul,parity,Int.pow_succ,Int.pow_mul]
      rw [show ((-1:Int)^(p/2))^2=1 by rw [Int.pow_succ,Int.pow_one,← Int.mul_pow,show (-1:Int)*(-1)=1 by decide,Int.one_pow],
        Int.one_pow,Int.one_mul]
    rw [sign] at recip
    rw [show -(d:Int)=(-1:Int)*d by simp,legendreSym_mul hp,legendreSym_neg_one hp pbig,← recip,Int.mul_assoc,sq,Int.mul_one]
  induction Near.primes_complete.mpr hn with
  | one =>
    rw [Int.natCast_one,legendreSym_one hd]
    unfold jacobiSym
    symm; apply prod_all_one
    intro p _; rw [padicValNat_one,Int.pow_zero]
  | @step p n hp fac ih =>
    have pos := Near.primes_complete.mp fac
    rw [Int.natCast_mul,legendreSym_mul hd,jacobiSym_mul_right (by have := hp.1; omega) pos,
      jacobiSym_prime hp,prime p hp,ih pos]

end RH.GRH
namespace RH.GRH
open Lean.Grind Std Complex Kernel.Operators

private theorem residue_unit_period {M u : Nat} (hM : 0<M) (hu : u.Coprime M) :
    ∃ k : Nat, 0<k ∧ ((u : Int)^k) % M = 1 % (M : Int) := by
  let f (i : Fin (M+1)) : Fin M := ⟨u^i.val % M, Nat.mod_lt _ hM⟩
  obtain ⟨i,j,ne,eq⟩ := Kernel.Ledger.fin_pigeonhole f
  have rep : ∃ a b : Nat, a<b ∧ u^a % M = u^b % M := by
    have e : u^i.val % M = u^j.val % M := congrArg Fin.val eq
    by_cases lt : i.val<j.val
    · exact ⟨i,j,lt,e⟩
    · have n : i.val≠j.val := fun e => ne (Fin.ext e)
      exact ⟨j,i,by omega,e.symm⟩
  obtain ⟨a,b,lt,e⟩ := rep
  obtain ⟨v,hv⟩ := exists_modular_inverse (hu.pow_left a)
  have inv : v*u^a % M = 1 % M := by rwa [Nat.mul_comm] at hv
  have pop : u^(b-a)%M = 1%M := by
    have mult := congrArg (fun t => v*t % M) e
    change v*(u^a % M)%M = v*(u^b%M)%M at mult
    simp only [Nat.mul_mod_mod] at mult
    rw [inv,show u^b=u^a*u^(b-a) by rw [←Nat.pow_add]; congr 1; omega,
      ←Nat.mul_assoc,←Nat.mod_mul_mod (v*u^a),inv,Nat.mod_mul_mod,Nat.one_mul] at mult
    exact mult.symm
  exact ⟨b-a,by omega,by simpa only [Int.natCast_emod,Int.natCast_pow,Int.natCast_one] using congrArg (fun n : Nat => (n : Int)) pop⟩

private structure ResidueFunction (M : Nat) where
  val : Int → Complex
  periodic : ∀ a k, val (a+k*M) = val a
  zero : ∀ a, ¬a.natAbs.Coprime M → val a = 0

private def ResidueFunction.EigenAt {M : Nat} (f : ResidueFunction M) (u : Nat) : Prop :=
  ∃ c : Complex, ∀ a : Int, f.val ((u : Int)*a) = c * f.val a

private theorem ResidueFunction.mod_eq {M : Nat} (f : ResidueFunction M) (a b : Int)
    (h : a%M=b%M) : f.val a = f.val b := by
  have same (x : Int) : f.val x=f.val (x%M) := by
    have e := Int.emod_add_ediv_mul x M
    exact (congrArg f.val e.symm).trans (f.periodic (x%M) (x/M))
  rw [same a,same b,h]

private noncomputable def cyclicProjection {M : Nat} (f : ResidueFunction M) (u k j : Nat) :
    ResidueFunction M where
  val a := listSum (fun l : Nat => additiveCharacter k (j : Int)^l * f.val ((u : Int)^l*a)) (List.range k) / (k : Complex)
  periodic a t := by
    apply congrArg (fun z : Complex => z / (k : Complex))
    apply listSum_congr_on; intro l _
    rw [show (u : Int)^l*(a+t*M)=(u:Int)^l*a+((u:Int)^l*t)*M by grind only,f.periodic]
  zero a na := by
    have term (l : Nat) : f.val ((u : Int)^l*a)=0 :=
      f.zero _ (fun h => na (Nat.coprime_mul_iff_left.mp (Int.natAbs_mul .. ▸ h)).2)
    simp only [term,Semiring.mul_zero,listSum_zero,Field.div_eq_mul_inv,Semiring.zero_mul]

private theorem cyclicProjection_preserves {M u k j v : Nat} (f : ResidueFunction M)
    (h : f.EigenAt v) : (cyclicProjection f u k j).EigenAt v := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,fun a => ?_⟩
  let w := additiveCharacter k (j : Int)
  have point (l : Nat) : w^l * f.val ((u:Int)^l*((v:Int)*a)) = c*(w^l*f.val ((u:Int)^l*a)) := by
    rw [show (u:Int)^l*((v:Int)*a)=(v:Int)*((u:Int)^l*a) by grind only,h]; grind only
  change listSum _ _ / (k : Complex) = c*(listSum _ _ / (k : Complex))
  rw [funext point,listSum_scale]; grind only [Field.div_eq_mul_inv]

private theorem sum_range_rotate (k : Nat) (F : Nat → Complex) (period : F k=F 0) :
    listSum (fun l => F (l+1)) (List.range k) = listSum F (List.range k) := by
  have e : F 0 + listSum (fun l => F (l+1)) (List.range k) =
      listSum F (List.range k) + F k := by
    calc
      _ = listSum F (List.range (k+1)) := by rw [List.range_succ_eq_map,listSum,listSum_map]
      _ = _ := by rw [List.range_succ,listSum_append,listSum,listSum,Semiring.add_zero]
  rw [period] at e; grind only

private theorem cyclicProjection_eigen {M u k : Nat} (f : ResidueFunction M) (j : Nat) (hk : 0<k)
    (hu : ((u : Int)^k)%M=1%(M : Int)) : (cyclicProjection f u k j).EigenAt u := by
  let w := additiveCharacter k (j : Int)
  have wk : w^k=1 := by
    rw [show w^k=additiveCharacter k ((j:Int)*k) from (additiveCharacter_nat_mul ..).symm]
    exact (additiveCharacter_eq_one_iff hk _).mpr (by simp)
  have nz : w≠0 := by
    intro z
    have norm : cNorm w=1 := fourierWave_norm _
    rw [z,cNorm_zero] at norm
    exact Field.zero_ne_one norm
  refine ⟨w⁻¹,fun a => ?_⟩
  let F (l : Nat) := w^l*f.val ((u:Int)^l*a)
  have cycle : F k=F 0 := by
    have eq : f.val ((u:Int)^k*a) = f.val a := f.mod_eq _ _ (by
      rw [←Int.emod_mul_emod,hu,Int.emod_mul_emod,Int.one_mul])
    simp only [F,wk,eq,Semiring.one_mul,Semiring.pow_zero]
  have next (l : Nat) : w * (w^l*f.val ((u:Int)^l*((u:Int)*a)))=F (l+1) := by
    simp only [F,Semiring.pow_succ]; rw [Int.mul_assoc]; grind only
  have shift : w*listSum (fun l : Nat => w^l*f.val ((u:Int)^l*((u:Int)*a))) (List.range k) =
      listSum F (List.range k) := by
    rw [←listSum_scale,funext next,sum_range_rotate _ _ cycle]
  have cancel := Field.mul_inv_cancel nz
  have e := congrArg (fun t : Complex => w⁻¹*t) shift
  change listSum _ _ / (k : Complex) = w⁻¹*(listSum F _ / (k : Complex))
  grind only [Field.div_eq_mul_inv]

private theorem cyclicProjection_sum {M u k : Nat} (f : ResidueFunction M) (hk : 0<k) (a : Int) :
    listSum (fun j => (cyclicProjection f u k j).val a) (List.range k) = f.val a := by
  let T (j l : Nat) := additiveCharacter k (j:Int)^l * f.val ((u:Int)^l*a)
  have col (l : Nat) (hl : l < k) : listSum (fun j => T j l) (List.range k) =
      if l=0 then (k:Complex)*f.val a else 0 := by
    have e (j : Nat) : T j l = f.val ((u:Int)^l*a) * additiveCharacter k ((l:Int)*j) := by
      dsimp only [T]; rw [←additiveCharacter_nat_mul,Int.mul_comm]; exact CommSemiring.mul_comm _ _
    rw [funext e,listSum_scale,sum_additiveCharacter hk,Int.emod_eq_of_lt (by omega) (by omega)]
    by_cases z : l=0
    · subst l; simp [CommSemiring.mul_comm]
    · rw [ite_eq_right (by omega),ite_eq_right z,Semiring.mul_zero]
  have delta (n : Nat) (v : Complex) : listSum (fun l : Nat => if l=0 then v else 0) (List.range (n+1))=v := by
    rw [List.range_succ_eq_map,listSum,listSum_map]
    simp only [ite_true,Nat.add_one_ne_zero,ite_false,listSum_zero,Semiring.add_zero]
  change listSum (fun j => listSum (T j) (List.range k) / (k:Complex)) _ = _
  rw [listSum_hom (fun t : Complex => t / (k:Complex)) (by grind only) (by intros; grind only [Field.div_eq_mul_inv]),
    listSum_swap, listSum_congr_on (fun l hl => col l (List.mem_range.mp hl))]
  obtain ⟨r,kr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have kR : 0 < (k:Real) := (Real.ofRat_lt_ofRat _ _).mpr (Rat.natCast_pos.mpr hk)
  have nz : (k:Complex)≠0 := fun zero => Preorder.ne_of_gt kR (congrArg re zero)
  rw [show List.range k=List.range (r+1) by rw [kr],delta,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel nz
  grind only

private theorem simultaneous_decomposition {M : Nat} (hM : 0<M) (f : ResidueFunction M)
    (units : List Nat) (good : ∀ u ∈ units, u.Coprime M) :
    ∃ F : List (ResidueFunction M), (∀ g ∈ F, ∀ u ∈ units, g.EigenAt u) ∧
      ∀ a, listSum (fun g => g.val a) F = f.val a := by
  induction units with
  | nil =>
    refine ⟨[f],by simp,fun a => ?_⟩
    simp only [listSum,Semiring.add_zero]
  | cons u units ih =>
    obtain ⟨F,old,total⟩ := ih (fun v hv => good _ (List.mem_cons_of_mem _ hv))
    obtain ⟨k,hk,cycle⟩ := residue_unit_period hM (good u (by simp))
    let parts (g : ResidueFunction M) := (List.range k).map (cyclicProjection g u k)
    refine ⟨F.flatMap parts,?_,fun a => ?_⟩
    · intro g hg v hv
      obtain ⟨g₀,member,h⟩ := List.mem_flatMap.mp hg
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact cyclicProjection_eigen g₀ j hk cycle
      · exact cyclicProjection_preserves g₀ (old g₀ member _ hv)
    · rw [listSum_flatMap,←total a]
      exact listSum_congr_on fun g _ => (listSum_map ..).trans (cyclicProjection_sum g hk a)

private noncomputable def residueDelta (M : Nat) : ResidueFunction M where
  val a := if a%M = 1%(M:Int) then 1 else 0
  periodic a k := by rw [Int.add_mul_emod_self_right]
  zero a bad := by
    apply ite_eq_right
    intro h
    have eq : a=1+((a/M)-(1/(M:Int)))*M := by
      have aD := Int.emod_add_ediv_mul a M
      have oD := Int.emod_add_ediv_mul 1 (M:Int)
      rw [h] at aD; grind only
    apply bad
    rw [eq,DirichletChar.coprime_periodic]
    simp [Nat.Coprime]

private theorem as_character {M : Nat} (hM : 0<M) (f : ResidueFunction M)
    (eigen : ∀ u ∈ (List.range M).filter (fun n => decide (n.Coprime M)), f.EigenAt u) :
    ∃ χ : DirichletChar M, ∀ a, f.val a = f.val 1 * χ a := by
  have eval (a : Int) (unit : a.natAbs.Coprime M) : ∃ c, ∀ b : Int, f.val (a*b) = c*f.val b := by
    let r := (a%M).toNat
    have hpos := Int.emod_nonneg a (show (M:Int)≠0 by omega)
    have cast : (r : Int)=a%M := Int.toNat_of_nonneg hpos
    have inv : (r : Int)=a+(-(a/M))*M := by have := Int.emod_add_ediv_mul a M; rw [cast]; grind only
    have isUnit : r.Coprime M := by
      change (r:Int).natAbs.Coprime M
      rw [inv,DirichletChar.coprime_periodic]; exact unit
    have rlt : r<M := by have := Int.emod_lt_of_pos a (show 0<(M:Int) by omega); omega
    obtain ⟨c,value⟩ := eigen r (List.mem_filter.mpr ⟨List.mem_range.mpr rlt,decide_eq_true isUnit⟩)
    refine ⟨c,fun b => ?_⟩
    rw [←value,cast]
    exact f.mod_eq _ _ (Int.emod_mul_emod ..).symm
  by_cases zero : f.val 1 = 0
  · refine ⟨1, fun a => ?_⟩
    rw [zero,Semiring.zero_mul]
    by_cases unit : a.natAbs.Coprime M
    · obtain ⟨c,h⟩ := eval a unit
      simpa only [Int.mul_one,zero,Semiring.mul_zero] using h 1
    · exact f.zero a unit
  have mul (a b : Int) : f.val (a*b)/f.val 1 = (f.val a/f.val 1)*(f.val b/f.val 1) := by
    by_cases unit : a.natAbs.Coprime M
    · obtain ⟨c,h⟩ := eval a unit
      have atOne := h 1
      rw [Int.mul_one] at atOne
      rw [h,atOne]
      have := Field.mul_inv_cancel zero
      grind only [Field.div_eq_mul_inv]
    · have z := f.zero (a*b) (fun h => unit (Nat.coprime_mul_iff_left.mp (Int.natAbs_mul .. ▸ h)).1)
      rw [f.zero a unit,z]; grind only [Field.div_eq_mul_inv]
  let χ : DirichletChar M :=
    { toFun := fun a => f.val a / f.val 1
      map_one := by rw [Field.div_eq_mul_inv,Field.mul_inv_cancel zero]
      map_mul := mul
      periodic := fun a k => congrArg (fun t : Complex => t / f.val 1) (f.periodic a k)
      zero_of_nonunit := fun a h => by rw [f.zero a h]; grind only [Field.div_eq_mul_inv] }
  refine ⟨χ,fun a => ?_⟩
  change f.val a = f.val 1 * (f.val a / f.val 1)
  rw [CommSemiring.mul_comm,Field.div_mul_cancel zero]

/-- The delta function at the identity is a finite complex linear combination of characters.
The commuting translations are decomposed into their finite cyclic Fourier modes. -/
theorem exists_delta_expansion {M : Nat} (hM : 0<M) :
    ∃ F : List (DirichletChar M × Complex), ∀ n : Nat,
      listSum (fun e => e.2 * e.1 (n : Int)) F = (if n % M = 1 % M then 1 else 0) := by
  classical
  let units := (List.range M).filter (fun n => decide (n.Coprime M))
  obtain ⟨F,hEigen,sum⟩ := simultaneous_decomposition hM (residueDelta M) units
    (fun _ hu => of_decide_eq_true (List.mem_filter.mp hu).2)
  let chooseChar (f : ResidueFunction M) := if h : f∈F then
    (as_character hM f (hEigen f h)).choose else 1
  refine ⟨F.map (fun f => (chooseChar f, f.val 1)),fun n => ?_⟩
  rw [listSum_map]
  have val (f : ResidueFunction M) (hf : f∈F) :
      f.val 1*(chooseChar f) (n:Int) = f.val n := by
    dsimp only [chooseChar]; rw [dite_eq_left hf]; exact ((as_character hM f (hEigen f hf)).choose_spec n).symm
  rw [listSum_congr_on val,sum]
  change (if (n : Int)%M=1%(M:Int) then (1:Complex) else 0)=_
  rw [← Int.natCast_emod]
  norm_cast

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Kernel.Operators Complex

/-- An impulse at a represented residue contributes its value once in a complete period. -/
private theorem period_delta_sum {M : Nat} (hm : 0<M) (ψ : DirichletChar M) :
    listSum (fun n : Nat => (if n%M=1%M then 1 else 0)*conj (ψ n)) (List.range M)=1 := by
  let a := 1%M
  have one : ψ (a:Int)=1 := by
    dsimp [a]; rw [ψ.apply_emod,ψ.map_one]
  have row (n : Nat) (mem : n∈List.range M) :
      (if n%M=1%M then 1 else 0)*conj (ψ n) = if n=a then 1 else 0 := by
    rw [Nat.mod_eq_of_lt (List.mem_range.mp mem)]
    by_cases eq : n=a
    · subst n; rw [one,ite_eq_left rfl,Semiring.one_mul]; change conj 1=1; ton_prove
    · simp only [a] at eq; simp only [a,ite_eq_right eq,Semiring.zero_mul]
  rw [listSum_congr_on row]
  have pick (S : List Nat) (hd : S.Nodup) :
      listSum (fun i : Nat => if i=a then (1:Complex) else 0) S=if a∈S then 1 else 0 := by
    induction S with
    | nil => simp [listSum]
    | cons i S ih =>
      obtain ⟨no,unique⟩ := List.nodup_cons.mp hd
      rw [listSum,ih unique]
      by_cases eq : i=a
      · subst i; simp [no,Semiring.add_zero]
      · simp [eq,Ne.symm eq,AddCommMonoid.zero_add]
  rw [pick _ List.nodup_range,ite_eq_left (List.mem_range.mpr (Nat.mod_lt _ hm))]

/-- Taking the finite scalar product with ψ recovers the total weight of ψ in
    any Fourier expansion of the impulse at the identity. -/
private theorem delta_expansion_weight {M : Nat} (hm : 0<M) (F : List (DirichletChar M × Complex))
    (expansion : ∀ n : Nat, listSum (fun e => e.2*e.1 (n:Int)) F=if n%M=1%M then 1 else 0)
    (ψ : DirichletChar M) :
    open Classical in listSum (fun e => if ψ=e.1 then (totient M : Complex)*e.2 else 0) F=1 := by
  classical
  let T := fun (e : DirichletChar M × Complex) (n : Nat) => e.2*(e.1 (n:Int)*conj (ψ (n:Int)))
  have row (e : DirichletChar M × Complex) : listSum (T e) (List.range M)=
      if ψ=e.1 then (totient M : Complex)*e.2 else 0 := by
    unfold T
    rw [listSum_scale,DirichletChar.orthogonality hm]
    by_cases eq : ψ=e.1
    · rw [dite_eq_left eq.symm,ite_eq_left eq,CommSemiring.mul_comm]
    · rw [dite_eq_right (Ne.symm eq),ite_eq_right eq,Semiring.mul_zero]
  have col (n : Nat) : listSum (fun e => T e n) F=(if n%M=1%M then 1 else 0)*conj (ψ n) := by
    unfold T
    rw [show (fun e : DirichletChar M × Complex => e.2*(e.1 (n:Int)*conj (ψ n))) =
      fun e => conj (ψ n)*(e.2*e.1 (n:Int)) from funext (fun _ => by grind only),listSum_scale,expansion,
      CommSemiring.mul_comm]
  rw [← funext row,listSum_swap,funext col,period_delta_sum hm]

/-- Finite delta expansion plus ordinary character orthogonality yields the
    dual orthogonality relation, including the trivial modulus. -/
theorem character_sum_of_delta_expansion {M : Nat} (hm : 0<M) (F : List (DirichletChar M × Complex))
    (expansion : ∀ n : Nat, listSum (fun e => e.2*e.1 (n:Int)) F=if n%M=1%M then 1 else 0) (n : Nat) :
    tsum (fun χ : DirichletChar M => χ (n:Int)) = if n%M=1%M then (totient M : Complex) else 0 := by
  classical
  let φ := (totient M : Complex)
  let w := fun (e : DirichletChar M × Complex) (ψ : DirichletChar M) => if ψ=e.1 then φ*e.2 else 0
  have weight (ψ : DirichletChar M) := delta_expansion_weight hm F expansion ψ
  have impulse (e : DirichletChar M × Complex) :
      HasSum (fun ψ : DirichletChar M => ψ (n:Int)*w e ψ) (φ*(e.2*e.1 (n:Int))) := by
    have eq : (fun ψ : DirichletChar M => ψ (n:Int)*w e ψ) =
        fun ψ => if ψ=e.1 then φ*(e.2*e.1 (n:Int)) else 0 := by
      funext ψ; dsimp only [w]
      split <;> grind only
    rw [eq]; exact HasSum.single e.1 _
  have finite (L : List (DirichletChar M × Complex)) :
      HasSum (fun ψ : DirichletChar M => listSum (fun e => ψ (n:Int)*w e ψ) L)
        (listSum (fun e => φ*(e.2*e.1 (n:Int))) L) := by
    induction L with
    | nil => exact hasSum_zero
    | cons e L ih => exact (impulse e).add ih
  have sum := finite F
  have coeff (ψ : DirichletChar M) : listSum (fun e => ψ (n:Int)*w e ψ) F=ψ (n:Int) := by
    rw [listSum_scale,show listSum (fun e => w e ψ) F=1 from weight ψ,Semiring.mul_one]
  rw [funext coeff,listSum_scale,expansion] at sum
  by_cases yes : n%M=1%M
  · simpa only [ite_eq_left yes,Semiring.mul_one] using sum.tsum_eq
  · simpa only [ite_eq_right yes,Semiring.mul_zero] using sum.tsum_eq


/-- Orthogonality for the sum over all characters, including modulus one. -/
theorem DirichletChar.dual_orthogonality {M : Nat} (hM : 0<M) (n : Nat) :
    tsum (fun χ : DirichletChar M => χ (n : Int)) =
      if n % M = 1 % M then (totient M : Complex) else 0 := by
  obtain ⟨F,e⟩ := exists_delta_expansion hM
  exact character_sum_of_delta_expansion hM F e n

/-- A complete period of the character group, with each character occurring once. -/
theorem DirichletChar.exists_enumeration {M : Nat} (hM : 0<M) :
    ∃ U : List (DirichletChar M), U.Nodup ∧ ∀ χ, χ ∈ U := by
  classical
  obtain ⟨F,e⟩ := exists_delta_expansion hM
  obtain ⟨U,nd,sub⟩ := exists_nodup_cover (F.map Prod.fst)
  refine ⟨U,nd,fun χ => sub ?_⟩
  apply Classical.byContradiction
  intro miss
  have all (t : DirichletChar M × Complex) (ht : t ∈ F) :
      (if χ=t.1 then (totient M : Complex)*t.2 else 0) = 0 :=
    ite_eq_right (fun he => miss (List.mem_map.mpr ⟨t,ht,he.symm⟩))
  have weight := delta_expansion_weight hM F e χ
  rw [listSum_congr_on all, listSum_zero] at weight
  exact Field.zero_ne_one weight

theorem DirichletChar.hasSum_enum {M : Nat} {U : List (DirichletChar M)} (nd : U.Nodup)
    (all : ∀ χ, χ ∈ U) (f : DirichletChar M → Complex) :
    HasSum f (listSum f U) := by
  intro ε he
  refine ⟨U,fun J distinct covers => ?_⟩
  have perm := (List.perm_ext_iff_of_nodup distinct nd).mpr (fun χ => ⟨fun _ => all χ, fun hu => covers hu⟩)
  rw [sumOver, listSum_perm f perm, AddCommGroup.sub_self, cNorm_zero]
  exact he
end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

private theorem agree_of_residue {M : Nat} (χ : DirichletChar M) {x y : Int} (h : x%M=y%M) : χ x=χ y :=
  (χ.apply_emod x).symm.trans ((congrArg χ h).trans (χ.apply_emod y))

/-- A nontrivial Legendre factor at a fresh odd prime prevents a quadratic twist
from being principal, as seen at a simultaneous CRT lift. -/
theorem quadTwist_ne_one {M d : Nat} (χ : DirichletChar M) (hd : Near.IsPrime d)
    (odd : 2<d) (cop : M.Coprime d) : quadTwist χ d hd ≠ 1 := by
  obtain ⟨b,hb⟩ := exists_nonresidue odd
  let a := crtRepresentative M d 1 b
  obtain ⟨atM,atD⟩ := crtRepresentative_spec cop 1 b
  have value := (legendreSym_congr atD).trans hb
  have χa := (agree_of_residue χ atM).trans χ.map_one
  intro bad
  have e := congrArg (fun μ : DirichletChar (M*d) => μ a) bad
  change χ a * (legendreSym d a:Complex)=(1:DirichletChar (M*d)) a at e
  rw [χa,value,Semiring.one_mul,DirichletChar.one_apply] at e
  split at e <;> have neg := congrArg Complex.re e <;> change (-1:Real)=_ at neg <;> grind only

private theorem coprime_of_congr {M : Nat} {x y : Int} (h : x%M=y%M) :
    x.natAbs.Coprime M ↔ y.natAbs.Coprime M := by
  have cls (a : Int) : (a%M).natAbs.Coprime M ↔ a.natAbs.Coprime M := by
    have e := Int.emod_add_ediv_mul a M
    rw [show a%M=a+(-(a/M))*M by grind only,DirichletChar.coprime_periodic]
  rw [← cls x, ← cls y,h]

/-- Restriction along the CRT embedding of the first factor sends any inducing
level of a product character to its gcd with the first modulus. -/
private theorem admits_gcd_of_coprime_product {M N c : Nat} (mp : 0<M) (cop : M.Coprime N)
    (χ : DirichletChar M) (ψ : DirichletChar N) (hd : c∣M*N) (μ : DirichletChar c)
    (agree : ∀ z : Int, z.natAbs.Coprime (M*N) → χ z * ψ z=μ z) :
    χ.AdmitsLevel (c.gcd M) := by
  let g := c.gcd M
  have gd := Nat.gcd_dvd_right c M
  apply DirichletChar.admitsLevel_of_constant_on_fibers gd mp χ
  intro x y xu yu eq
  let lift (z : Int) := crtRepresentative M N z 1
  have rel (z : Int) := crtRepresentative_spec cop z 1
  have liftValue (z : Int) (zu : z.natAbs.Coprime M) : χ z = μ (lift z) := by
    have first := (rel z).1
    have second := (rel z).2
    have left := agree_of_residue χ first
    have right := (agree_of_residue ψ second).trans ψ.map_one
    have unit := Nat.coprime_mul_iff_right.mpr ⟨(coprime_of_congr first).mpr zu,
      (coprime_of_congr second).mpr (by simp)⟩
    have h := agree _ unit
    rwa [left,right,Semiring.mul_one] at h
  rw [liftValue x xu, liftValue y yu]
  apply agree_of_residue
  have gg : (g:Int)∣(lift x-lift y) := by
    have he (z : Int) : lift z%g=z%g := by
      have t := congrArg (· % (g:Int)) (rel z).1
      have div : (g:Int)∣(M:Int) := Int.ofNat_dvd.mpr gd
      change lift z%M%g=z%M%g at t
      rwa [Int.emod_emod_of_dvd _ div,Int.emod_emod_of_dvd _ div] at t
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ((he x).trans (eq.trans (he y).symm)))
  have nn : (N:Int)∣(lift x-lift y) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ((rel x).2.trans (rel y).2.symm))
  have both := (cop.coprime_dvd_left gd).mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp gg) (Int.ofNat_dvd_left.mp nn)
  have cg : c∣g*N := by
    rw [show g*N=(c*N).gcd (M*N) from (Nat.gcd_mul_right c N M).symm]
    exact Nat.dvd_gcd (Nat.dvd_mul_right c N) hd
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    (Int.ofNat_dvd_left.mpr (Nat.dvd_trans cg both)))

theorem legendreChar_isPrimitive {d : Nat} (hd : Near.IsPrime d) (odd : 2<d) : (legendreChar d hd).IsPrimitive := by
  intro c ⟨dvd,μ,induced⟩
  rcases hd.2 c dvd with one|e
  · subst c
    obtain ⟨b,hb⟩ := exists_nonresidue odd
    have eq := congrArg (fun χ : DirichletChar d => χ b) induced
    have x : μ b = 1 := (agree_of_residue μ (x:=b) (y:=1) (by simp)).trans μ.map_one
    change (DirichletChar.changeLevel dvd μ) b=(legendreSym d b:Complex) at eq
    rw [DirichletChar.changeLevel_apply,x,hb] at eq
    exfalso; split at eq <;> have bad := congrArg Complex.re eq <;> change _=(-1:Real) at bad <;> grind only
  · exact e

/-- A primitive character twisted by the quadratic character of a coprime odd
prime has full conductor at the product level. -/
theorem quadTwist_isPrimitive {M d : Nat} (mp : 0<M) (χ : DirichletChar M) (prim : χ.IsPrimitive)
    (hd : Near.IsPrime d) (odd : 2<d) (cop : M.Coprime d) : (quadTwist χ d hd).IsPrimitive := by
  intro c ⟨dvd,μ,induced⟩
  have agree (z : Int) (zu : z.natAbs.Coprime (M*d)) : χ z * legendreChar d hd z=μ z := by
    have e := congrArg (fun ζ : DirichletChar (M*d) => ζ z) induced
    change (DirichletChar.changeLevel dvd μ) z=χ z * legendreChar d hd z at e
    rw [DirichletChar.changeLevel_apply,ite_eq_left zu] at e; exact e.symm
  have lm := prim _ (admits_gcd_of_coprime_product mp cop χ (legendreChar d hd) dvd μ agree)
  have swap : c ∣ d*M := Nat.mul_comm M d ▸ dvd
  have ld := legendreChar_isPrimitive hd odd _ (admits_gcd_of_coprime_product (by omega) cop.symm (legendreChar d hd) χ swap μ
    (by intro z zu; rw [Nat.mul_comm d M] at zu; exact (CommSemiring.mul_comm ..).trans (agree z zu)))
  have lo := cop.mul_dvd_of_dvd_of_dvd (lm ▸ Nat.gcd_dvd_left c M) (ld ▸ Nat.gcd_dvd_left c d)
  exact Nat.dvd_antisymm dvd lo

end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators

/-- When the product of two positive integers is a square, their prime exponents have the
same parities. The two numbers share a squarefree part and their remaining factors are squares. -/
theorem square_pair_decomposition {x y : Nat} (hx : 0<x) (hy : 0<y) (sq : ∃ z : Nat, x*y=z*z) :
    ∃ a b u : Nat, 0<a ∧ 0<b ∧ 0<u ∧ x=a*(b*b) ∧ y=a*(u*u) := by
  obtain ⟨z,hz⟩ := sq
  have zp : 0<z := by
    have pos := Nat.mul_pos hx hy
    by_cases e : z=0 <;> simp_all <;> omega
  let ps := primesBelow (max x y+1)
  have prime (p : Nat) (h : p∈ps) := (mem_primesBelow.mp h).2
  let part (p : Nat) := padicValNat p x %2
  let root (n p : Nat) := padicValNat p n /2
  let a := primePowerProduct ps part
  let b := primePowerProduct ps (root x)
  let u := primePowerProduct ps (root y)
  have parity (p : Nat) (hp : Near.IsPrime p) : padicValNat p x%2=padicValNat p y%2 := by
    have e := congrArg (padicValNat p) hz
    rw [padicValNat_mul hp hx hy,padicValNat_mul hp zp zp] at e; omega
  have expansion (n : Nat) (hn : 0<n) (limit : n≤max x y)
      (pars : ∀ p∈ps, part p=padicValNat p n%2) :
      n=a*(primePowerProduct ps (root n)*primePowerProduct ps (root n)) := by
    have full := Kernel.Ledger.prime_power_product hn ps (primesBelow_nodup _) prime
      (fun p hp pd => mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_dvd hn pd) limit),hp⟩)
    have factor (L : List Nat) (sub : L⊆ps) :
        (L.map fun p => p^padicValNat p n).prod =
          primePowerProduct L part*(primePowerProduct L (root n)*primePowerProduct L (root n)) := by
      induction L with
      | nil => rfl
      | cons p L ih =>
        have e := pars p (sub (by simp : p∈p::L))
        have k : padicValNat p n=part p + (root n p + root n p) := by dsimp only [root]; omega
        change p^padicValNat p n * (L.map fun p => p^padicValNat p n).prod =
          (p^part p * primePowerProduct L part) *
            ((p^root n p * primePowerProduct L (root n)) * (p^root n p * primePowerProduct L (root n)))
        rw [k,Nat.pow_add,Nat.pow_add,ih (fun i hi => sub (List.mem_cons_of_mem p hi))]
        ac_rfl
    exact full.symm.trans (factor ps (fun _ h => h))
  exact ⟨a,b,u,primePowerProduct_pos ps prime _,primePowerProduct_pos ps prime _,primePowerProduct_pos ps prime _,
    expansion x hx (Nat.le_max_left ..) (fun _ _ => rfl),
    expansion y hy (Nat.le_max_right ..) (fun p h => parity p (prime p h))⟩
end RH.GRH
namespace RH.GRH
open Lean.Grind Kernel.Operators Complex

/-- Character correlation bound used in a quadratic-twist second moment. -/
noncomputable def jacobiCorrelationBound (X n : Nat) : Real := by
  classical
  exact if (∃ b : Nat, n=b*b) ∨ (∃ b : Nat, 2*n=b*b) then (X:Real)
    else 2*Real.sqrt (n:Real)*(1+Real.log (n:Real))

theorem jacobiCorrelation_le {n : Nat} (hn : 0<n) (X : Nat) :
    cNorm (listSum (fun i : Nat => (jacobiSym (-((i+1:Nat):Int)) n:Complex)) (List.range X)) ≤
      jacobiCorrelationBound X n := by
  classical
  unfold jacobiCorrelationBound
  split
  · have bound := norm_listSum_le (fun i : Nat => (jacobiSym (-((i+1:Nat):Int)) n:Complex))
        (fun _ => 1) (List.range X) (by
          intro i _
          change cNorm (ofReal (jacobiSym (-((i+1:Nat):Int)) n:Real)) ≤ 1
          rw [cNorm_ofReal]; exact abs_jacobiSym_le_one _ _)
    rwa [listSum_const,List.length_range,Semiring.mul_one] at bound
  · rename_i h
    exact norm_sum_jacobiSym_le hn (fun e=>h (.inl e)) (fun e=>h (.inr e)) X

/-- Expanding a finite quadratic-twist second moment pairs the coefficients at
n,m against their Jacobi correlation of modulus nm. -/
theorem finite_jacobi_second_moment_le (X : Nat) (L : List Nat) (pos : ∀ n∈L, 0<n) (f : Nat → Complex) :
    listSum (fun i : Nat =>
      (cNorm (listSum (fun n => f n * (jacobiSym (-((i+1:Nat):Int)) n:Complex)) L))^2) (List.range X) ≤
      listSum (fun n => listSum (fun m => cNorm (f n)*cNorm (f m)*jacobiCorrelationBound X (n*m)) L) L := by
  let V := List.range X
  let J (i n : Nat) : Complex := (jacobiSym (-((i+1:Nat):Int)) n:Complex)
  let C (i n : Nat) := f n * J i n
  let B (n m : Nat) := f n * conj (f m)
  let F (n m i : Nat) := B n m * J i (n*m)
  have row (i : Nat) (n m : Nat) (hn : 0<n) (hm : 0<m) : C i n * conj (C i m)=F n m i := by
    have realJ : conj (J i m) = J i m := by
      have c (r : Real) : conj (ofReal r)=ofReal r := by
        apply Complex.ext <;> simp only [conj,ofReal_re,ofReal_im] <;> grind only
      exact c _
    dsimp only [C,F,B]
    rw [conj_mul,realJ]
    dsimp only [J]; rw [jacobiSym_mul_right hn hm,Ring.intCast_mul]
    grind only
  have expand (i : Nat) : ofReal ((cNorm (listSum (C i) L))^2) =
      listSum (fun n => listSum (fun m => F n m i) L) L := by
    have mul (u : Nat→Complex) (z : Complex) :
        (listSum u L)*z=listSum (fun n => u n*z) L := by
      rw [CommSemiring.mul_comm,← listSum_scale]
      exact listSum_congr_on (fun n _ => CommSemiring.mul_comm _ _)
    rw [show ∀ x : Real, x^2=x*x by intro x; rw [Semiring.pow_succ,Semiring.pow_one],cNorm_sq,← mul_conj_eq_normSq,
      ← listSum_hom conj (by ton_prove) conj_add]
    rw [mul]
    apply listSum_congr_on; intro n hn
    rw [← listSum_scale]
    apply listSum_congr_on; intro m hm
    exact row i n m (pos n hn) (pos m hm)
  let Z := listSum (fun i => (cNorm (listSum (C i) L))^2) V
  have exch : ofReal Z = listSum (fun n => listSum (fun m => B n m * listSum (fun i => J i (n*m)) V) L) L := by
    dsimp only [Z]
    rw [← listSum_hom ofReal (by ton_prove) ofReal_add,listSum_congr_on (fun i _ => expand i)]
    rw [listSum_swap]
    apply listSum_congr_on; intro n _
    rw [listSum_swap]
    apply listSum_congr_on; intro m _
    exact listSum_scale _ _ _
  have estimate (n m : Nat) (hn : n∈L) (hm : m∈L) :
      cNorm (B n m * listSum (fun i => J i (n*m)) V) ≤ cNorm (f n)*cNorm (f m)*jacobiCorrelationBound X (n*m) := by
    dsimp only [B]
    rw [cNorm_mul,cNorm_mul,cNorm_conj]
    exact OrderedRing.mul_le_mul_of_nonneg_left (jacobiCorrelation_le (Nat.mul_pos (pos n hn) (pos m hm)) _)
      (OrderedRing.mul_nonneg (cNorm_nonneg _) (cNorm_nonneg _))
  have bound := norm_listSum_le _ _ L (fun n hn => norm_listSum_le _ _ L (fun m hm => estimate n m hn hm))
  rw [← exch] at bound
  have lower := (coordinates_le_cNorm (ofReal Z)).1.2
  exact Std.le_trans lower bound
end RH.GRH

namespace RH.GRH

/-- The second supplement to quadratic reciprocity, for every odd prime. -/
theorem legendreSym_two {p : Nat} (hp : Near.IsPrime p) (big : 2<p) :
    legendreSym p 2 = if p%8=1 ∨ p%8=7 then 1 else -1 := by
  have odd := prime_odd hp big
  rw [legendreSym_two_count hp big]
  let n := p/2-p/4
  change (-1:Int)^n=_
  by_cases plus : p%8=1 ∨ p%8=7
  · have even : n=2*(n/2) := by dsimp only [n]; omega
    rw [ite_eq_left plus,even,Int.pow_mul,show (-1:Int)^2=1 by decide,Int.one_pow]
  · have neg : n=2*(n/2)+1 := by dsimp only [n]; omega
    rw [ite_eq_right plus,neg,Int.pow_succ,Int.pow_mul,show (-1:Int)^2=1 by decide,Int.one_pow,Int.one_mul]

end RH.GRH

#print axioms RH.GRH.log_product_formula
#print axioms RH.GRH.legendreSym_two
