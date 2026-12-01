import FTN
import Kernel.Tactic

/-! Finite-prime valuations and the central-binomial budget for prime products. -/

set_option autoImplicit false
namespace Kernel.Ledger

/-- The multiplicity of `p` in `n`, extended by zero at `n = 0` and `p ≤ 1`. -/
def padicValNat (p n : Nat) : Nat :=
  if h : 1 < p ∧ 0 < n ∧ p ∣ n then padicValNat p (n / p) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.2.1 h.1

def padicValInt (p : Nat) (n : Int) : Nat := padicValNat p n.natAbs

def padicValRat (p : Nat) (q : Rat) : Int :=
  (padicValInt p q.num : Int) - (padicValNat p q.den : Int)

@[simp] theorem padicValNat_zero (p : Nat) : padicValNat p 0 = 0 := by rw [padicValNat]; simp

@[simp] theorem padicValNat_one (p : Nat) : padicValNat p 1 = 0 := by
  rw [padicValNat]
  split
  · rename_i h
    have := Nat.le_of_dvd (by decide : 0 < 1) h.2.2
    omega
  · rfl

theorem padicValNat_of_not_dvd {p n : Nat} (h : ¬ p ∣ n) : padicValNat p n = 0 := by
  rw [padicValNat]; simp [h]

@[ton_fold] theorem padicValNat_mul_self {p n : Nat} (hp : 1 < p) (hn : 0 < n) :
    padicValNat p (p*n) = padicValNat p n + 1 := by
  rw [padicValNat]
  simp [show p ∣ p*n from ⟨n, rfl⟩, hp, Nat.mul_pos (by omega : 0 < p) hn, Nat.mul_div_cancel_left _ (by omega : 0 < p)]

/-- Multiplying by a prime increments just its own coordinate in the prime basis. -/
theorem padicValNat_prime_mul {p q n : Nat} (hp : Near.IsPrime p) (hq : Near.IsPrime q)
    (hn : 0 < n) : padicValNat p (q*n) = (if p = q then 1 else 0) + padicValNat p n := by
  by_cases he : p = q
  · subst q
    simp [padicValNat_mul_self (by have := hp.1; omega : 1 < p) hn, Nat.add_comm]
  simp only [ite_eq_right he, Nat.zero_add]
  have hnd : ¬ p ∣ q := fun hd => (hq.2 p hd).elim (by have := hp.1; omega) he
  have hp2 := hp.1
  have hp0 : 0 < p := by have := hp.1; omega
  have hq0 : 0 < q := by have := hq.1; omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hpn : p ∣ n
    · have hfactor := Nat.mul_div_cancel' hpn
      have hsmall := Nat.div_lt_self hn (by have := hp.1; omega : 1 < p)
      have hpos : 0 < n/p := by
        by_cases he : n/p = 0
        · simp [he] at hfactor; omega
        · exact Nat.pos_of_ne_zero he
      have hprod : q*n = p*(q*(n/p)) := by conv => lhs; rw [← hfactor]; rw [Nat.mul_left_comm]
      rw [hprod, padicValNat_mul_self (by omega) (Nat.mul_pos hq0 hpos), ih _ hsmall hpos]
      conv => rhs; rw [← hfactor, padicValNat_mul_self (by omega) hpos]
    · rw [padicValNat_of_not_dvd hpn, padicValNat_of_not_dvd (fun h => (Near.prime_dvd_mul hp h).elim hnd hpn)]

@[ton_fold] theorem padicValNat_mul {p a b : Nat} (hp : Near.IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    padicValNat p (a*b) = padicValNat p a + padicValNat p b := by
  induction Near.primes_complete.mpr ha with
  | one => simp
  | @step q n hq hderive ih =>
    have hn := (Near.primes_complete.mp hderive)
    rw [Nat.mul_assoc, padicValNat_prime_mul hp hq (Nat.mul_pos hn hb), padicValNat_prime_mul hp hq hn, ih hn]
    omega

/-- The valuation is exactly the largest exponent whose power divides the natural number. -/
theorem prime_pow_dvd_iff_le_padicValNat {p n : Nat} (hp : 1 < p) (hn : 0 < n) (k : Nat) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    by_cases hdiv : p ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst m; simp at hn)
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_dvd_mul_iff_left (by omega), ih hm, padicValNat_mul_self hp hm]
      omega
    · rw [padicValNat_of_not_dvd hdiv]
      constructor
      · intro h
        exact False.elim (hdiv (Nat.dvd_trans (show p ∣ p^(k+1) by rw [Nat.pow_succ, Nat.mul_comm]; exact ⟨_, rfl⟩) h))
      · omega

/-- The maximal valuation power always divides a positive natural, including
the unit power supplied at the degenerate bases zero and one. -/
theorem padicValNat_pow_dvd (p n : Nat) (hn : 0 < n) : p ^ padicValNat p n ∣ n := by
  by_cases hp : 1 < p
  · exact (prime_pow_dvd_iff_le_padicValNat hp hn _).mpr (Nat.le_refl _)
  · rw [padicValNat, dite_eq_right (fun h => hp h.1), Nat.pow_zero]; exact Nat.one_dvd n

@[ton_fold] theorem padicValNat_pow {p n : Nat} (hp : Near.IsPrime p) (hn : 0 < n) (k : Nat) :
    padicValNat p (n ^ k) = k * padicValNat p n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, padicValNat_mul hp (Nat.pow_pos hn) hn, ih, Nat.succ_mul]

/-- Distinct prime divisors have product dividing the original integer. -/
theorem prime_product_dvd {ps : List Nat} {n : Nat}
    (hps : ∀ p ∈ ps, Near.IsPrime p ∧ p ∣ n) (hd : ps.Nodup) : ps.prod ∣ n := by
  induction ps generalizing n with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, q, rfl⟩ := hps p (by simp)
    apply Nat.mul_dvd_mul_left
    apply ih _ (List.nodup_cons.mp hd).2
    intro r hr
    obtain ⟨hprime, hdiv⟩ := hps r (List.mem_cons_of_mem p hr)
    refine ⟨hprime, (Near.prime_dvd_mul hprime hdiv).resolve_left ?_⟩
    intro h
    rcases hp.2 r h with one | same
    · have := hprime.1; omega
    · exact (List.nodup_cons.mp hd).1 (same ▸ hr)

/-- The product charged at the finite primes cannot exceed the size at infinity. -/
theorem no_arbitrage_prod_le (ps : List Nat) (n : Nat) (hn : 0 < n)
    (hps : ∀ p ∈ ps, Near.IsPrime p ∧ p ∣ n) (hd : ps.Nodup) : ps.prod ≤ n :=
  Nat.le_of_dvd hn (prime_product_dvd hps hd)

/-- Concrete Chebyshev 1-step trade: binomial coefficient `C(2n, n) ≤ 4^n`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_le_pow_two : ∀ n k, choose n k ≤ 2 ^ n
  | 0, 0 => by decide
  | 0, _ + 1 => Nat.zero_le _
  | n + 1, 0 => by
    simp only [choose]
    exact Nat.one_le_two_pow
  | n + 1, k + 1 => by
    simp only [choose, Nat.pow_succ]
    have h1 := choose_le_pow_two n k
    have h2 := choose_le_pow_two n (k + 1)
    omega

theorem central_binom_le_four_pow (n : Nat) : choose (2 * n) n ≤ 4 ^ n := by
  have h := choose_le_pow_two (2 * n) n
  have h4 : 2 ^ (2 * n) = 4 ^ n := by rw [Nat.pow_mul]
  exact h4 ▸ h

theorem choose_pos {n k : Nat} (hk : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact Nat.zero_lt_one
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k => exact Nat.add_pos_left (ih (by omega)) _

/-- Chebyshev's central-binomial budget bounds every selection of distinct prime divisors. -/
theorem chebyshev_no_arbitrage (n : Nat) (ps : List Nat)
    (hall : ∀ p ∈ ps, Near.IsPrime p ∧ p ∣ choose (2*n) n) (hdup : ps.Nodup) :
    ps.prod ≤ 4^n :=
  Nat.le_trans (no_arbitrage_prod_le ps _ (choose_pos (by omega)) hall hdup)
    (central_binom_le_four_pow n)

open Lean.Grind

/-- Common numerator/denominator factors discarded by rational normalization
make identical postings and hence cancel in every prime account. -/
@[ton_fold] theorem padicValRat_mul {p : Nat} (hp : Near.IsPrime p) {a b : Rat}
    (ha : a ≠ 0) (hb : b ≠ 0) : padicValRat p (a*b) = padicValRat p a + padicValRat p b := by
  obtain ⟨g, hg, hn, hd⟩ := Rat.normalize_num_den' (a.num*b.num) (a.den*b.den) (Nat.mul_ne_zero a.den_nz b.den_nz)
  rw [← Rat.mul_def] at hn hd
  have pos (q : Rat) (hq : q ≠ 0) : 0 < q.num.natAbs := by
    have nz := mt Rat.num_eq_zero.mp hq
    omega
  have hab : a*b ≠ 0 := fun h => (Field.of_mul_eq_zero h).elim ha hb
  have ng := Nat.pos_of_ne_zero hg
  have n := congrArg (fun z : Int => padicValNat p z.natAbs) hn
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at n
  rw [padicValNat_mul hp (pos a ha) (pos b hb), padicValNat_mul hp (pos _ hab) ng] at n
  have d := congrArg (padicValNat p) hd
  rw [padicValNat_mul hp (Nat.pos_of_ne_zero a.den_nz) (Nat.pos_of_ne_zero b.den_nz),
    padicValNat_mul hp (Nat.pos_of_ne_zero (a*b).den_nz) ng] at d
  unfold padicValRat padicValInt
  omega

@[simp, ton_fold] theorem padicValRat_one (p : Nat) : padicValRat p 1 = 0 := by
  change (padicValNat p 1 : Int) - padicValNat p 1 = 0
  omega

@[ton_fold] theorem padicValRat_inv {p : Nat} (hp : Near.IsPrime p) {q : Rat} (hq : q ≠ 0) :
    padicValRat p q⁻¹ = -padicValRat p q := by
  have h := padicValRat_mul hp hq (mt Field.inv_eq_zero_iff.mp hq)
  rw [Field.mul_inv_cancel hq, padicValRat_one] at h
  omega

@[ton_fold] theorem padicValRat_div {p : Nat} (hp : Near.IsPrime p) {a b : Rat}
    (ha : a ≠ 0) (hb : b ≠ 0) : padicValRat p (a/b) = padicValRat p a - padicValRat p b := by
  rw [Field.div_eq_mul_inv, padicValRat_mul hp ha (mt Field.inv_eq_zero_iff.mp hb), padicValRat_inv hp hb]
  omega

@[ton_fold] theorem padicValRat_pow {p : Nat} (hp : Near.IsPrime p) {q : Rat} (hq : q ≠ 0) (k : Nat) :
    padicValRat p (q ^ k) = (k : Int) * padicValRat p q := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, padicValRat_mul hp (mt (Field.of_pow_eq_zero q k) hq) hq, ih]
    simp [Int.add_mul]

/-- The full prime powers reconstruct a positive integer. Extra primes in
the index set contribute the unit, so one support can serve several integers. -/
theorem prime_power_product {n : Nat} (hn : 0 < n) (ps : List Nat) (hd : ps.Nodup)
    (primes : ∀ p ∈ ps, Near.IsPrime p)
    (complete : ∀ p, Near.IsPrime p → p ∣ n → p ∈ ps) :
    (ps.map fun p => p ^ padicValNat p n).prod = n := by
  induction Near.primes_complete.mpr hn with
  | one =>
    simp only [padicValNat_one, Nat.pow_zero]
    change (ps.map (Function.const Nat 1)).prod = 1
    simp [List.map_const, List.prod_replicate_nat]
  | @step q n hq hderive ih =>
    have hn' := Near.primes_complete.mp hderive
    have hin := complete q hq (Nat.dvd_mul_right q n)
    have rest := ih hn' (fun p hp h => complete p hp (Nat.dvd_trans h (Nat.dvd_mul_left n q)))
    let perm := List.perm_cons_erase hin
    conv => rhs; rw [← rest]
    rw [(perm.map (fun p => p ^ padicValNat p (q*n))).prod_nat,
      (perm.map (fun p => p ^ padicValNat p n)).prod_nat]
    simp only [List.map_cons, List.prod_cons, padicValNat_mul_self (by have := hq.1; omega : 1 < q) hn',
      Nat.pow_succ]
    have other : (ps.erase q).map (fun p => p ^ padicValNat p (q*n)) =
        (ps.erase q).map (fun p => p ^ padicValNat p n) := by
      apply List.map_congr_left
      intro p hp
      have hpq : p ≠ q := fun h => hd.not_mem_erase (h ▸ hp)
      rw [padicValNat_prime_mul (primes p (List.mem_of_mem_erase hp)) hq hn', ite_eq_right hpq, Nat.zero_add]
    rw [other]
    ac_rfl

/-- Decide primality by testing the bounded divisors appearing in its definition. -/
private instance (p : Nat) : Decidable (Near.IsPrime p) :=
  decidable_of_iff (2 ≤ p ∧ ∀ d : Fin (p+1), d.val ∣ p → d.val = 1 ∨ d.val = p) (by
    constructor
    · rintro ⟨hp, hd⟩
      exact ⟨hp, fun d h => hd ⟨d, by have := Nat.le_of_dvd (by omega : 0 < p) h; omega⟩ h⟩
    · rintro ⟨hp, hd⟩
      exact ⟨hp, fun d => hd d.val⟩)

/-- Every prime dividing the reduced numerator or denominator, enumerated once. -/
def rationalPrimeSupport (q : Rat) : List Nat :=
  (List.range (max q.num.natAbs q.den + 1)).filter fun p =>
    decide (Near.IsPrime p ∧ (p ∣ q.num.natAbs ∨ p ∣ q.den))

theorem mem_rationalPrimeSupport {q : Rat} (hq : q ≠ 0) (p : Nat) :
    p ∈ rationalPrimeSupport q ↔ Near.IsPrime p ∧ (p ∣ q.num.natAbs ∨ p ∣ q.den) := by
  simp only [rationalPrimeSupport, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h.2 with hn | hd
    · have z := mt Rat.num_eq_zero.mp hq
      have le := Nat.le_of_dvd (by omega : 0 < q.num.natAbs) hn
      omega
    · have le := Nat.le_of_dvd (Nat.pos_of_ne_zero q.den_nz) hd
      omega

/-- Normalized finite-place absolute value, extended by zero at zero. -/
def primeNorm (p : Nat) (q : Rat) : Rat := if q = 0 then 0 else (p : Rat) ^ (-padicValRat p q)

@[simp, ton_fold] theorem primeNorm_zero (p : Nat) : primeNorm p 0 = 0 := by simp [primeNorm]

@[ton_fold] theorem primeNorm_mul {p : Nat} (hp : Near.IsPrime p) {a b : Rat}
    : primeNorm p (a*b) = primeNorm p a * primeNorm p b := by
  have hp0 : (p : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by have := hp.1; omega))
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hab : a*b ≠ 0 := fun h => (Field.of_mul_eq_zero h).elim ha hb
  simp only [primeNorm, ite_eq_right ha, ite_eq_right hb, ite_eq_right hab, padicValRat_mul hp ha hb, Int.neg_add, Field.zpow_add hp0]

@[simp, ton_fold] theorem primeNorm_one (p : Nat) : primeNorm p 1 = 1 := by
  rw [primeNorm, ite_eq_right (by decide : (1 : Rat) ≠ 0), padicValRat_one, Int.neg_zero, Field.zpow_zero]

@[ton_fold] theorem primeNorm_pow {p : Nat} (hp : Near.IsPrime p) (q : Rat) (k : Nat) :
    primeNorm p (q ^ k) = (primeNorm p q) ^ k := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih => rw [Rat.pow_succ, primeNorm_mul hp, ih, Rat.pow_succ]

/-- A product of finite-place norms is the quotient of the corresponding
denominator prime powers by the numerator prime powers. -/
theorem primeNorm_prod {q : Rat} (hq : q ≠ 0) (ps : List Nat) (primes : ∀ p ∈ ps, Near.IsPrime p) :
    (ps.map fun p => primeNorm p q).prod =
      (((ps.map fun p => p ^ padicValNat p q.den).prod : Nat) : Rat) /
      (((ps.map fun p => p ^ padicValNat p q.num.natAbs).prod : Nat) : Rat) := by
  induction ps with
  | nil => change (1 : Rat) = 1 / 1; rw [Field.div_eq_mul_inv, Field.inv_one, Rat.one_mul]
  | cons p ps ih =>
    have hp := primes p (by simp)
    have hp0 : (p : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by have := hp.1; omega))
    have hpost : -padicValRat p q = (padicValNat p q.den : Int) + -(padicValNat p q.num.natAbs : Int) := by
      unfold padicValRat padicValInt
      omega
    simp only [List.map_cons, List.prod_cons, Rat.natCast_mul, Rat.natCast_pow]
    rw [ih (fun r hr => primes r (List.mem_cons_of_mem _ hr)), primeNorm, ite_eq_right hq, hpost, Field.zpow_add hp0, Field.zpow_neg, Field.zpow_natCast, Field.zpow_natCast]
    simp only [Field.div_eq_mul_inv, Field.inv_mul]
    grind only

/-- The Archimedean absolute value times all finite absolute values is exactly one. -/
@[ton_law] theorem outside_mul_inside_eq_one {q : Rat} (hq : q ≠ 0) :
    q.abs * ((rationalPrimeSupport q).map fun p => primeNorm p q).prod = 1 := by
  let ps := rationalPrimeSupport q
  have hmem := mem_rationalPrimeSupport hq
  have hd : ps.Nodup := List.nodup_range.filter _
  have primes : ∀ p ∈ ps, Near.IsPrime p := fun p h => ((hmem p).mp h).1
  have hnum : 0 < q.num.natAbs := by have := mt Rat.num_eq_zero.mp hq; omega
  have hden := Nat.pos_of_ne_zero q.den_nz
  have num := prime_power_product hnum ps hd primes (fun p h d => (hmem p).mpr ⟨h, .inl d⟩)
  have den := prime_power_product hden ps hd primes (fun p h d => (hmem p).mpr ⟨h, .inr d⟩)
  change q.abs * (ps.map fun p => primeNorm p q).prod = 1
  rw [primeNorm_prod hq _ primes, num, den]
  have hdpos := Rat.natCast_pos.mpr hden
  have hnpos := Rat.natCast_pos.mpr hnum
  have hquot : (q.num : Rat) / (q.den : Rat) = q := (Rat.mkRat_eq_div _ _).symm.trans (Rat.mkRat_self _)
  have habs : q.abs = (q.num.natAbs : Rat) / (q.den : Rat) := by
    change Kernel.Algebra.ratAbs q = _
    conv => lhs; rw [← hquot, Kernel.Algebra.ratAbs_div_pos hdpos]
    congr 1
    rcases Int.natAbs_eq q.num with h | h
    · rw [h]
      change (if 0 ≤ (q.num.natAbs : Rat) then _ else _) = _
      rw [ite_eq_left Rat.natCast_nonneg]
      rfl
    · conv => lhs; rw [h, Rat.intCast_neg, Kernel.Algebra.ratAbs_neg]
      change (if 0 ≤ (q.num.natAbs : Rat) then _ else _) = _
      rw [ite_eq_left Rat.natCast_nonneg]
      rfl
  rw [habs, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  calc _ = ((q.num.natAbs : Rat) * (q.num.natAbs : Rat)⁻¹) * ((q.den : Rat) * (q.den : Rat)⁻¹) := by grind only
       _ = 1 := by rw [Field.mul_inv_cancel (Rat.ne_of_gt hnpos), Field.mul_inv_cancel (Rat.ne_of_gt hdpos), Rat.one_mul]

end Kernel.Ledger
