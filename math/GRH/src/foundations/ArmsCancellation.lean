import SpinComposition
import DivisorSpin
import PrimeMatchingRigidity
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace FTM.ArmsCancellation

open Finset ArithmeticFunction
open scoped BigOperators

theorem rotate_value {n : ℕ} (i : Fin n) :
    ((FTM.SpinComposition.cycle n).forward i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    change (finRotate (n + 1) i).val = (i.val + 1) % (n + 1)
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · simp [h]
    · rw [ite_eq_right h, Nat.mod_eq_of_lt]
      exact Nat.succ_lt_succ (Fin.val_lt_last h)

theorem iterate_value {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((FTM.SpinComposition.cycle n).forward^[k] ⟨0, hn⟩).val = k % n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', rotate_value, ih, Nat.mod_add_mod]

theorem origin_iterate {n : ℕ} (hn : 0 < n) (x : Fin n) :
    (FTM.SpinComposition.cycle n).forward^[x.val] ⟨0, hn⟩ = x :=
  Fin.ext ((iterate_value hn x.val).trans (Nat.mod_eq_of_lt x.isLt))

theorem prime_ring_axioms {p : ℕ} (hp : p.Prime) :
    FTM.Axioms (FTM.SpinComposition.cycle p) := by
  have hp0 : 0 < p := hp.pos
  refine ⟨⟨⟨0, hp0⟩⟩, ?_, ?_⟩
  · intro x h
    have hv := congrArg Fin.val h
    rw [rotate_value] at hv
    have hx := x.isLt
    have h2 := hp.two_le
    by_cases hlast : x.val + 1 < p
    · rw [Nat.mod_eq_of_lt hlast] at hv
      omega
    · have hend : x.val + 1 = p := by omega
      rw [hend, Nat.mod_self] at hv
      omega
  · intro β other project represent inverse commutes
    let origin : Fin p := ⟨0, hp0⟩
    have semi : Function.Semiconj project (FTM.SpinComposition.cycle p).forward other.forward :=
      commutes
    have orbit : ∀ x : Fin p, project x = other.forward^[x.val] (project origin) := by
      intro x
      rw [← (semi.iterate_right x.val) origin, origin_iterate hp0 x]
    have periodic : Function.IsPeriodicPt other.forward p (project origin) := by
      have h := (semi.iterate_right p) origin
      have back : (FTM.SpinComposition.cycle p).forward^[p] origin = origin :=
        Fin.ext ((iterate_value hp0 p).trans (Nat.mod_self p))
      rw [back] at h
      exact h.symm
    rcases hp.eq_one_or_self_of_dvd _ periodic.minimalPeriod_dvd with h1 | hfull
    · left
      have fixed : other.forward (project origin) = project origin :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
      have all : ∀ y, y = project origin := by
        intro y
        rw [← inverse y, orbit (represent y), Function.iterate_fixed fixed]
      intro y z
      rw [all y, all z]
    · right
      have injective : ∀ x y : Fin p, project x = project y → x = y := by
        intro x y h
        rw [orbit x, orbit y] at h
        have hx : x.val ∈ Set.Iio (Function.minimalPeriod other.forward (project origin)) := by
          rw [Set.mem_Iio, hfull]
          exact x.isLt
        have hy : y.val ∈ Set.Iio (Function.minimalPeriod other.forward (project origin)) := by
          rw [Set.mem_Iio, hfull]
          exact y.isLt
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod hx hy h)
      exact ⟨{
        forward := project
        backward := represent
        backward_forward := fun x => injective _ _ (inverse (project x))
        forward_backward := inverse
        preserves_spin := commutes }, rfl, rfl⟩

theorem prime_ring {p : ℕ} (hp : p.Prime) : FTM.Theorems (FTM.SpinComposition.cycle p) :=
  .axioms _ (prime_ring_axioms hp)

def orbitAmplitude {K : Type*} (p : ℕ) (A B : K) (i : Fin p) : K :=
  if i.val = 0 then A else B

theorem origin_sum {K : Type*} [AddCommMonoid K] (p : ℕ) (hp : 0 < p) (x : K) :
    ∑ i : Fin p, (if i.val = 0 then x else 0) = x := by
  rw [Finset.sum_eq_single ⟨0, hp⟩]
  · simp
  · intro b _ hb
    have hb' : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [hb']
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem native_ring_difference {K : Type*} [Field K] (p : ℕ) (hp : 0 < p) (ω : K)
    (closed : ω ^ p = 1) (nontrivial : ω ≠ 1) (c A B : K) :
    ∑ i : Fin p, (c * ω ^ i.val) * orbitAmplitude p A B i = c * (A - B) := by
  have cycle := FTM.SpinComposition.cycle_sum_zero p ω closed nontrivial
  have term : ∀ i : Fin p, (c * ω ^ i.val) * orbitAmplitude p A B i =
      c * B * ω ^ i.val + (if i.val = 0 then c * (A - B) else 0) := by
    intro i
    by_cases h : i.val = 0
    · rw [orbitAmplitude, ite_eq_left h, ite_eq_left h, h, pow_zero]
      ring
    · rw [orbitAmplitude, ite_eq_right h, ite_eq_right h]
      ring
  rw [Finset.sum_congr rfl (fun i _ => term i), Finset.sum_add_distrib, ← Finset.mul_sum,
    cycle, mul_zero, zero_add, origin_sum p hp]

theorem pair_case (c A B : ℂ) : c * A + -(c * B) = c * (A - B) := by
  have h := native_ring_difference 2 (by norm_num) (-1 : ℂ) (by norm_num) (by norm_num) c A B
  rw [Fin.sum_univ_two] at h
  have e0 : orbitAmplitude 2 A B 0 = A := rfl
  have e1 : orbitAmplitude 2 A B 1 = B := rfl
  have v0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  rw [e0, e1, v0, v1, pow_zero, pow_one] at h
  linear_combination h

theorem generating_pull {K : Type*} [Field K] (p : ℕ) (hp : 0 < p) (ω : K)
    (closed : ω ^ p = 1) (nontrivial : ω ≠ 1) :
    ∑ i : Fin p, (if i.val = 0 then (0 : K) else ω ^ i.val) = -1 := by
  have h := native_ring_difference p hp ω closed nontrivial 1 0 1
  have e : ∀ i : Fin p, (1 * ω ^ i.val) * orbitAmplitude p (0 : K) 1 i =
      (if i.val = 0 then (0 : K) else ω ^ i.val) := by
    intro i
    by_cases hi : i.val = 0
    · rw [orbitAmplitude, ite_eq_left hi, ite_eq_left hi]
      ring
    · rw [orbitAmplitude, ite_eq_right hi, ite_eq_right hi]
      ring
  rw [Finset.sum_congr rfl (fun i _ => e i)] at h
  rw [h]
  ring

noncomputable def notch (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

theorem notch_primitive {p : ℕ} (hp : p.Prime) : IsPrimitiveRoot (notch p) p :=
  Complex.isPrimitiveRoot_exp p hp.ne_zero

theorem moebius_prime_pull {p : ℕ} (hp : p.Prime) :
    (moebius p : ℂ) = ∑ i : Fin p, (if i.val = 0 then (0 : ℂ) else notch p ^ i.val) := by
  rw [generating_pull p hp.pos (notch p) (notch_primitive hp).pow_eq_one
    ((notch_primitive hp).ne_one hp.one_lt), moebius_apply_prime hp]
  norm_num

theorem toggle_fiber {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (f : ℕ → ℂ) :
    (moebius m : ℂ) * f m + (moebius (p * m) : ℂ) * f (p * m) =
      (moebius m : ℂ) * (f m - f (p * m)) := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hm
  have hmul : (moebius (p * m) : ℂ) = (moebius m : ℂ) * (moebius p : ℂ) := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop]
    push_cast
    ring
  have expand : ∑ i : Fin p, ((moebius m : ℂ) * notch p ^ i.val) *
        orbitAmplitude p (f m) (f (p * m)) i =
      (moebius m : ℂ) * f m + (moebius m : ℂ) * f (p * m) *
        ∑ i : Fin p, (if i.val = 0 then (0 : ℂ) else notch p ^ i.val) := by
    rw [Finset.mul_sum, ← origin_sum p hp.pos ((moebius m : ℂ) * f m), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val = 0
    · rw [orbitAmplitude, ite_eq_left h, ite_eq_left h, ite_eq_left h, h, pow_zero]
      ring
    · rw [orbitAmplitude, ite_eq_right h, ite_eq_right h, ite_eq_right h]
      ring
  calc (moebius m : ℂ) * f m + (moebius (p * m) : ℂ) * f (p * m)
      = (moebius m : ℂ) * f m + (moebius m : ℂ) * f (p * m) *
          ∑ i : Fin p, (if i.val = 0 then (0 : ℂ) else notch p ^ i.val) := by
        rw [hmul, ← moebius_prime_pull hp]
        ring
    _ = ∑ i : Fin p, ((moebius m : ℂ) * notch p ^ i.val) *
          orbitAmplitude p (f m) (f (p * m)) i := expand.symm
    _ = (moebius m : ℂ) * (f m - f (p * m)) :=
        native_ring_difference p hp.pos (notch p) (notch_primitive hp).pow_eq_one
          ((notch_primitive hp).ne_one hp.one_lt) _ _ _

theorem toggle_sign {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    moebius (p * m) = -moebius m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  have hne : m ≠ p * m := by
    intro h
    have h1 : 1 * m = p * m := by rw [one_mul]; exact h
    exact hp.one_lt.ne (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm0) h1)
  have h := toggle_fiber hp hm (fun k => if k = p * m then (1 : ℂ) else 0)
  simp only [ite_eq_right hne, ↓reduceIte] at h
  have h' : (moebius (p * m) : ℂ) = -(moebius m : ℂ) := by linear_combination h
  exact_mod_cast h'

theorem cutoff_fiber {p m N : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    (moebius m : ℂ) * (if m ≤ N then 1 else 0) +
        (moebius (p * m) : ℂ) * (if p * m ≤ N then 1 else 0) =
      (moebius m : ℂ) * ((if m ≤ N then 1 else 0) - (if p * m ≤ N then 1 else 0)) :=
  toggle_fiber hp hm (fun k => if k ≤ N then 1 else 0)

def mertens (N : ℕ) : ℤ := ∑ n ∈ Ioc 0 N, (moebius n : ℤ)

theorem toggle_reduction {p : ℕ} (hp : p.Prime) (N : ℕ) (S : ℕ → Prop) [DecidablePred S]
    (closed : ∀ m, ¬ p ∣ m → (S (p * m) ↔ S m)) :
    ∑ n ∈ (Ioc 0 N).filter S, (moebius n : ℤ) =
      ∑ m ∈ (Ioc (N / p) N).filter (fun m => ¬ p ∣ m ∧ S m), (moebius m : ℤ) := by
  set F := (Ioc 0 N).filter (fun m => ¬ p ∣ m ∧ S m) with hF
  have hp0 : 0 < p := hp.pos
  have split : ∑ n ∈ (Ioc 0 N).filter S, (moebius n : ℤ) =
      ∑ m ∈ F, (moebius m : ℤ) +
        ∑ n ∈ (Ioc 0 N).filter (fun n => p ∣ n ∧ S n), (moebius n : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Ioc 0 N).filter S) (fun n => ¬ p ∣ n),
      Finset.filter_filter, Finset.filter_filter]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [hF, Finset.mem_filter]
      tauto
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter, not_not]
      tauto
  have shift : ∑ n ∈ (Ioc 0 N).filter (fun n => p ∣ n ∧ S n), (moebius n : ℤ) =
      ∑ m ∈ F, (if p * m ≤ N then (moebius (p * m) : ℤ) else 0) := by
    symm
    apply Finset.sum_bij_ne_zero (fun m _ _ => p * m)
    · intro m hm hne
      have hle : p * m ≤ N := by
        by_contra h
        exact hne (ite_eq_right h)
      simp only [hF, Finset.mem_filter, Finset.mem_Ioc] at hm
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨Nat.mul_pos hp0 hm.1.1, hle⟩, dvd_mul_right p m, (closed m hm.2.1).mpr hm.2.2⟩
    · intro a _ _ b _ _ h
      exact Nat.eq_of_mul_eq_mul_left hp0 h
    · intro n hn hne
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨hn0, hnN⟩, ⟨k, rfl⟩, hS⟩ := hn
      have hk : ¬ p ∣ k := by
        rintro ⟨j, rfl⟩
        apply hne
        apply moebius_eq_zero_of_not_squarefree
        intro hsq
        have hunit := hsq p ⟨j, by ring⟩
        exact hp.one_lt.ne' (Nat.isUnit_iff.mp hunit)
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, mul_zero] at hn0
          exact absurd hn0 (lt_irrefl 0)
        · exact h0
      refine ⟨k, ?_, ?_, rfl⟩
      · simp only [hF, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hk0, le_trans (Nat.le_mul_of_pos_left k hp0) hnN⟩, hk, (closed k hk).mp hS⟩
      · rw [ite_eq_left hnN]
        exact hne
    · intro m _ hne
      have hle : p * m ≤ N := by
        by_contra h
        exact hne (ite_eq_right h)
      rw [ite_eq_left hle]
  rw [split, shift, ← Finset.sum_add_distrib]
  have toggled : ∀ m ∈ F, (moebius m : ℤ) + (if p * m ≤ N then (moebius (p * m) : ℤ) else 0) =
      if N / p < m then (moebius m : ℤ) else 0 := by
    intro m hm
    simp only [hF, Finset.mem_filter] at hm
    rw [toggle_sign hp hm.2.1]
    have key : p * m ≤ N ↔ ¬ N / p < m := by
      rw [not_lt, Nat.le_div_iff_mul_le hp0, mul_comm]
    by_cases h : p * m ≤ N
    · rw [ite_eq_left h, ite_eq_right (key.mp h)]
      ring
    · rw [ite_eq_right h, ite_eq_left (not_not.mp (mt key.mpr h))]
      ring
  rw [Finset.sum_congr rfl toggled, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [hF, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨_, hmN⟩, hpm, hS⟩, hlt⟩
    exact ⟨⟨hlt, hmN⟩, hpm, hS⟩
  · rintro ⟨⟨hlt, hmN⟩, hpm, hS⟩
    exact ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hlt, hmN⟩, hpm, hS⟩, hlt⟩

theorem prime_spin_reduction {p : ℕ} (hp : p.Prime) (N : ℕ) :
    mertens N = ∑ m ∈ (Ioc (N / p) N).filter (fun m => ¬ p ∣ m), (moebius m : ℤ) := by
  have h := toggle_reduction hp N (fun _ => True) (fun _ _ => Iff.rfl)
  simpa [mertens] using h

theorem recovers_odd_shell (N : ℕ) :
    mertens N = ∑ n ∈ FTM.PrimeMatching.oddShell N, (moebius n : ℤ) := by
  rw [prime_spin_reduction Nat.prime_two]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [FTM.PrimeMatching.oddShell, Finset.mem_filter, Nat.odd_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

def smooth (N n : ℕ) : Prop := ∀ r ∈ n.primeFactors, r * r ≤ N

instance (N : ℕ) : DecidablePred (smooth N) := fun n => by
  unfold smooth
  infer_instance

def core (N : ℕ) : ℤ := ∑ n ∈ (Ioc 0 N).filter (smooth N), (moebius n : ℤ)

theorem smooth_toggle {p N m : ℕ} (hp : p.Prime) (hpN : p * p ≤ N) (hm : ¬ p ∣ m) :
    smooth N (p * m) ↔ smooth N m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  unfold smooth
  rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
  constructor
  · intro h r hr
    exact h r (Finset.mem_union_right _ hr)
  · intro h r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · rw [Finset.mem_singleton.mp hr]
      exact hpN
    · exact h r hr

theorem core_spin_reduction {p N : ℕ} (hp : p.Prime) (hpN : p * p ≤ N) :
    core N = ∑ m ∈ (Ioc (N / p) N).filter (fun m => ¬ p ∣ m ∧ smooth N m), (moebius m : ℤ) :=
  toggle_reduction hp N (smooth N) (fun _ hm => smooth_toggle hp hpN hm)

def armPrimes (N : ℕ) : Finset ℕ := (Ioc 0 N).filter (fun q => q.Prime ∧ N < q * q)

def arms (N : ℕ) : ℤ := ∑ q ∈ armPrimes N, mertens (N / q)

theorem arm_fiber {N q : ℕ} (hq : q ∈ armPrimes N) :
    ∑ n ∈ (Ioc 0 N).filter (fun n => q ∣ n), (moebius n : ℤ) = -mertens (N / q) := by
  simp only [armPrimes, Finset.mem_filter, Finset.mem_Ioc] at hq
  obtain ⟨⟨hq0, _⟩, hqp, hNq⟩ := hq
  have small : N / q < q := (Nat.div_lt_iff_lt_mul hq0).mpr hNq
  rw [mertens, ← Finset.sum_neg_distrib]
  symm
  apply Finset.sum_nbij' (fun m => q * m) (fun n => n / q)
  · intro m hm
    simp only [Finset.mem_Ioc] at hm
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨Nat.mul_pos hq0 hm.1, le_trans (Nat.mul_le_mul_left q hm.2) (Nat.mul_div_le N q)⟩,
      dvd_mul_right q m⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    simp only [Finset.mem_Ioc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hq0, Nat.div_le_div_right hn.1.2⟩
  · intro m _
    exact Nat.mul_div_cancel_left m hq0
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro m hm
    simp only [Finset.mem_Ioc] at hm
    have hlt : m < q := lt_of_le_of_lt hm.2 small
    rw [toggle_sign hqp (Nat.not_dvd_of_pos_of_lt hm.1 hlt)]

theorem arm_decomposition (N : ℕ) : mertens N = core N - arms N := by
  have per : ∀ n ∈ Ioc 0 N, ∑ q ∈ armPrimes N, (if q ∣ n then (moebius n : ℤ) else 0) =
      if ¬ smooth N n then (moebius n : ℤ) else 0 := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    by_cases hs : smooth N n
    · rw [ite_eq_right (not_not.mpr hs)]
      apply Finset.sum_eq_zero
      intro q hq
      simp only [armPrimes, Finset.mem_filter] at hq
      rw [ite_eq_right]
      intro hqn
      have hle := hs q (Nat.mem_primeFactors.mpr ⟨hq.2.1, hqn, hn.1.ne'⟩)
      exact lt_irrefl N (lt_of_lt_of_le hq.2.2 hle)
    · rw [ite_eq_left hs]
      unfold smooth at hs
      push Not at hs
      obtain ⟨r, hr, hNr⟩ := hs
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrn := Nat.dvd_of_mem_primeFactors hr
      have hrA : r ∈ armPrimes N := by
        simp only [armPrimes, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hrp.pos, le_trans (Nat.le_of_dvd hn.1 hrn) hn.2⟩, hrp, hNr⟩
      rw [Finset.sum_eq_single r]
      · rw [ite_eq_left hrn]
      · intro q hq hqr
        simp only [armPrimes, Finset.mem_filter] at hq
        rw [ite_eq_right]
        intro hqn
        have hcop : Nat.Coprime q r := (Nat.coprime_primes hq.2.1 hrp).mpr hqr
        have hqrN : q * r ≤ N :=
          le_trans (Nat.le_of_dvd hn.1 (hcop.mul_dvd_of_dvd_of_dvd hqn hrn)) hn.2
        have hNq := hq.2.2
        have h1 : q * r * (q * r) ≤ N * N := Nat.mul_le_mul hqrN hqrN
        nlinarith
      · intro h
        exact absurd hrA h
  have arms_eq : ∑ q ∈ armPrimes N, ∑ n ∈ (Ioc 0 N).filter (fun n => q ∣ n), (moebius n : ℤ) =
      -arms N := by
    rw [arms, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun q hq => arm_fiber hq)
  have swap : ∑ q ∈ armPrimes N, ∑ n ∈ (Ioc 0 N).filter (fun n => q ∣ n), (moebius n : ℤ) =
      ∑ n ∈ (Ioc 0 N).filter (fun n => ¬ smooth N n), (moebius n : ℤ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl per
  rw [mertens, ← Finset.sum_filter_add_sum_filter_not (Ioc 0 N) (smooth N), ← swap, arms_eq, core]
  ring

theorem rough_dilation (N : ℕ) : core N = mertens N + arms N := by
  rw [arm_decomposition]
  ring

theorem mertens_succ (n : ℕ) : mertens (n + 1) = mertens n + moebius (n + 1) := by
  rw [mertens, mertens, Finset.sum_Ioc_succ_top (Nat.zero_le n)]

theorem retirement_arms {q : ℕ} (hq : q.Prime) :
    arms (q * q - 1) = arms (q * q) + mertens (q - 1) := by
  have h2 := hq.two_le
  have hsq : 1 ≤ q * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq.ne_zero hq.ne_zero)
  have hqle : q ≤ q * q - 1 := by
    have h2q : 2 * q ≤ q * q := Nat.mul_le_mul_right q h2
    omega
  have notin : q ∉ armPrimes (q * q) := by
    simp [armPrimes]
  have hset : armPrimes (q * q - 1) = insert q (armPrimes (q * q)) := by
    ext r
    simp only [armPrimes, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hr0, hrN⟩, hrp, hlt⟩
      by_cases hrq : r = q
      · exact Or.inl hrq
      · right
        have hge : q * q ≤ r * r := by omega
        have hne : q * q ≠ r * r := fun h => hrq (Nat.mul_self_inj.mp h).symm
        exact ⟨⟨hr0, by omega⟩, hrp, lt_of_le_of_ne hge hne⟩
    · rintro (rfl | ⟨⟨hr0, hrN⟩, hrp, hlt⟩)
      · exact ⟨⟨hq.pos, hqle⟩, hq, by omega⟩
      · have hne : r ≠ q * q := fun h => Nat.not_prime_mul hq.ne_one hq.ne_one (h ▸ hrp)
        exact ⟨⟨hr0, by omega⟩, hrp, by omega⟩
  rw [arms, arms, hset, Finset.sum_insert notin, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro r hr
    simp only [armPrimes, Finset.mem_filter, Finset.mem_Ioc] at hr
    have hqr : q < r := by
      by_contra h
      push Not at h
      have hrr := Nat.mul_le_mul h h
      omega
    have hndvd : ¬ r ∣ q * q - 1 + 1 := by
      rw [Nat.sub_add_cancel hsq]
      intro hd
      rcases (Nat.Prime.dvd_mul hr.2.1).mp hd with h | h <;>
        exact absurd (Nat.le_of_dvd hq.pos h) (not_le.mpr hqr)
    have hdiv := Nat.succ_div_of_not_dvd hndvd
    rw [Nat.sub_add_cancel hsq] at hdiv
    rw [hdiv]
  · have lo : (q - 1) * q ≤ q * q - 1 := by
      rw [Nat.sub_mul, one_mul]
      omega
    have hi : q * q - 1 < (q - 1 + 1) * q := by
      rw [Nat.sub_add_cancel hq.one_le]
      omega
    rw [Nat.div_eq_of_lt_le lo hi]

theorem retirement_core {q : ℕ} (hq : q.Prime) :
    core (q * q) = core (q * q - 1) - mertens (q - 1) := by
  have hsq : 1 ≤ q * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq.ne_zero hq.ne_zero)
  have hM : mertens (q * q) = mertens (q * q - 1) := by
    have h := mertens_succ (q * q - 1)
    rw [Nat.sub_add_cancel hsq] at h
    rw [h, moebius_eq_zero_of_not_squarefree, add_zero]
    intro hs
    exact hq.one_lt.ne' (Nat.isUnit_iff.mp (hs q (dvd_refl _)))
  rw [rough_dilation, rough_dilation, hM, retirement_arms hq]
  ring

#print axioms prime_ring_axioms
#print axioms prime_ring
#print axioms native_ring_difference
#print axioms pair_case
#print axioms generating_pull
#print axioms moebius_prime_pull
#print axioms toggle_fiber
#print axioms toggle_sign
#print axioms cutoff_fiber
#print axioms toggle_reduction
#print axioms prime_spin_reduction
#print axioms recovers_odd_shell
#print axioms core_spin_reduction
#print axioms arm_fiber
#print axioms arm_decomposition
#print axioms rough_dilation
#print axioms retirement_arms
#print axioms retirement_core

end FTM.ArmsCancellation
