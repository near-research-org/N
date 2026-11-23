import ArmsCancellation
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

set_option autoImplicit false

namespace FTM.CountFiber

open Finset ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

/-- The twisted Möbius detector at the sharp cutoff `D` with the mask `S`. -/
def detector (ψ : ℕ → ℂ) (S : ℕ → Prop) (D : ℕ) : ℂ :=
  ∑ n ∈ (Ioc 0 D).filter S, (moebius n : ℂ) * ψ n

/-- Plain: masks that agree on positive integers give the same detector. -/
theorem detector_congr (ψ : ℕ → ℂ) {S S' : ℕ → Prop} (h : ∀ m, 0 < m → (S m ↔ S' m)) (D : ℕ) :
    detector ψ S D = detector ψ S' D := by
  unfold detector
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hD⟩, hS⟩
    exact ⟨⟨h0, hD⟩, (h m h0).mp hS⟩
  · rintro ⟨⟨h0, hD⟩, hS⟩
    exact ⟨⟨h0, hD⟩, (h m h0).mpr hS⟩

/-- N: the native toggle `m ↔ p m` flips μ and carries the phase `ψ p`. -/
theorem toggle_value {p : ℕ} (hp : p.Prime) (ψ : ℕ → ℂ) (hψ : ∀ m, 0 < m → ψ (p * m) = ψ p * ψ m)
    {m : ℕ} (hm0 : 0 < m) (hm : ¬ p ∣ m) :
    (moebius (p * m) : ℂ) * ψ (p * m) = -(ψ p * ((moebius m : ℂ) * ψ m)) := by
  rw [FTM.ArmsCancellation.toggle_sign hp hm, hψ m hm0]
  push_cast
  ring

/-- N: the fiber between detectors at the cutoffs `D` and `D / p`. The column at `D` is its `p`-free
part at `D` minus `ψ p` times its `p`-free part at `D / p`. -/
theorem twisted_fiber {p : ℕ} (hp : p.Prime) (ψ : ℕ → ℂ)
    (hψ : ∀ m, 0 < m → ψ (p * m) = ψ p * ψ m) (S : ℕ → Prop)
    (closed : ∀ m, 0 < m → ¬ p ∣ m → (S (p * m) ↔ S m)) (D : ℕ) :
    detector ψ S D = detector ψ (fun m => ¬ p ∣ m ∧ S m) D -
      ψ p * detector ψ (fun m => ¬ p ∣ m ∧ S m) (D / p) := by
  have hp0 : 0 < p := hp.pos
  have split : detector ψ S D = detector ψ (fun m => ¬ p ∣ m ∧ S m) D +
      ∑ n ∈ (Ioc 0 D).filter (fun n => p ∣ n ∧ S n), (moebius n : ℂ) * ψ n := by
    unfold detector
    rw [← Finset.sum_filter_add_sum_filter_not ((Ioc 0 D).filter S) (fun n => ¬ p ∣ n),
      Finset.filter_filter, Finset.filter_filter]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter]
      tauto
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter, not_not]
      tauto
  have shift : ∑ n ∈ (Ioc 0 D).filter (fun n => p ∣ n ∧ S n), (moebius n : ℂ) * ψ n =
      -(ψ p * detector ψ (fun m => ¬ p ∣ m ∧ S m) (D / p)) := by
    unfold detector
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    symm
    apply Finset.sum_bij_ne_zero (fun m _ _ => p * m)
    · intro m hm _
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
      have hle : m * p ≤ D := (Nat.le_div_iff_mul_le hp0).mp hm.1.2
      refine ⟨⟨Nat.mul_pos hp0 hm.1.1, by rw [mul_comm]; exact hle⟩, dvd_mul_right p m,
        (closed m hm.1.1 hm.2.1).mpr hm.2.2⟩
    · intro a _ _ b _ _ h
      exact Nat.eq_of_mul_eq_mul_left hp0 h
    · intro n hn hne
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨hn0, hnD⟩, ⟨k, rfl⟩, hS⟩ := hn
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, mul_zero] at hn0
          exact absurd hn0 (lt_irrefl 0)
        · exact h0
      have hk : ¬ p ∣ k := by
        rintro ⟨j, rfl⟩
        apply hne
        have hmu : moebius (p * (p * j)) = 0 := by
          apply moebius_eq_zero_of_not_squarefree
          intro hsq
          have hunit := hsq p ⟨j, by ring⟩
          exact hp.one_lt.ne' (Nat.isUnit_iff.mp hunit)
        rw [hmu]
        simp
      have hkD : k ≤ D / p := by
        rw [Nat.le_div_iff_mul_le hp0, mul_comm]
        exact hnD
      refine ⟨k, ?_, ?_, rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hk0, hkD⟩, hk, (closed k hk0 hk).mp hS⟩
      · rw [← toggle_value hp ψ hψ hk0 hk]
        exact hne
    · intro m hm _
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
      exact (toggle_value hp ψ hψ hm.1.1 hm.2.1).symm
  rw [split, shift]
  ring

/-- The `B`-rough mask: no prime ring of `B` divides `m`. -/
def rough (B : Finset ℕ) (m : ℕ) : Prop := ∀ p ∈ B, ¬ p ∣ m

theorem rough_insert (q : ℕ) (B : Finset ℕ) (m : ℕ) :
    rough (insert q B) m ↔ ¬ q ∣ m ∧ rough B m := by
  unfold rough
  simp only [Finset.mem_insert, forall_eq_or_imp]

theorem rough_closed {q : ℕ} (hq : q.Prime) {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (hqB : q ∉ B)
    (m : ℕ) : rough B (q * m) ↔ rough B m := by
  unfold rough
  constructor
  · intro h p hp hpm
    exact h p hp (dvd_mul_of_dvd_right hpm q)
  · intro h p hp hpqm
    rcases (Nat.Prime.dvd_mul (hB p hp)).mp hpqm with h1 | h1
    · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq (hB p hp) hq).mp h1
      exact hqB (hpq ▸ hp)
    · exact h p hp h1

/-- N: the whole family of cutoffs `D / b`, `b ∣ ∏ B`: one native toggle per prime ring of `B`, carried
down the tower. -/
theorem twisted_tower (ψ : ℕ → ℂ) (hψ1 : ψ 1 = 1)
    (hψ : ∀ a b, 0 < a → 0 < b → ψ (a * b) = ψ a * ψ b) :
    ∀ (B : Finset ℕ), (∀ p ∈ B, p.Prime) → ∀ D : ℕ,
      detector ψ (fun _ => True) D =
        ∑ T ∈ B.powerset, (-1 : ℂ) ^ T.card * ψ (∏ p ∈ T, p) *
          detector ψ (rough B) (D / ∏ p ∈ T, p) := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ D
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      Finset.prod_empty, Nat.div_one, one_mul, hψ1]
    apply detector_congr
    intro m _
    simp [rough]
  | insert q B hqB ih =>
    intro hB D
    have hq : q.Prime := hB q (Finset.mem_insert_self q B)
    have hB' : ∀ p ∈ B, p.Prime := fun p hp => hB p (Finset.mem_insert_of_mem hp)
    rw [ih hB' D, Finset.sum_powerset_insert hqB, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have hTB : T ⊆ B := Finset.mem_powerset.mp hT
    have hqT : q ∉ T := fun h => hqB (hTB h)
    have hTpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hB' p (hTB hp)).pos)
    have hfib := twisted_fiber hq ψ (fun m hm => hψ q m hq.pos hm) (rough B)
      (fun m _ _ => rough_closed hq hB' hqB m) (D / ∏ p ∈ T, p)
    have hmask : ∀ x, detector ψ (fun m => ¬ q ∣ m ∧ rough B m) x =
        detector ψ (rough (insert q B)) x := fun x =>
      detector_congr ψ (fun m _ => (rough_insert q B m).symm) x
    rw [hmask, hmask] at hfib
    rw [hfib, Finset.card_insert_of_notMem hqT, Finset.prod_insert hqT,
      hψ q _ hq.pos hTpos, mul_comm q, ← Nat.div_div_eq_div_mul, pow_succ]
    ring

/-- N: a whole turn of the row ring at every prime of `B` leaves only the rough mask. With the tower
this is the amplification identity: OAI (17.90) for the six-ring, Liu Lemma 9.2. -/
theorem whole_turn_amplification (ψ ψ' : ℕ → ℂ) (hψ1 : ψ 1 = 1)
    (hψ : ∀ a b, 0 < a → 0 < b → ψ (a * b) = ψ a * ψ b) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (hturn : ∀ n, 0 < n → ψ' n = if rough B n then ψ n else 0) (D : ℕ) :
    detector ψ (fun _ => True) D =
      ∑ T ∈ B.powerset, (-1 : ℂ) ^ T.card * ψ (∏ p ∈ T, p) *
        detector ψ' (fun _ => True) (D / ∏ p ∈ T, p) := by
  rw [twisted_tower ψ hψ1 hψ B hB D]
  apply Finset.sum_congr rfl
  intro T _
  congr 1
  unfold detector
  rw [Finset.sum_filter]
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
  rw [hturn n hn0]
  split_ifs <;> simp

/-- The quadratic row character `n ↦ J(u | n)`. -/
def jac (u : ℤ) (n : ℕ) : ℂ := (jacobiSym u n : ℂ)

theorem jac_one (u : ℤ) : jac u 1 = 1 := by
  simp [jac, jacobiSym.one_right]

theorem jac_mul (u : ℤ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : jac u (a * b) = jac u a * jac u b := by
  unfold jac
  rw [jacobiSym.mul_right' u ha.ne' hb.ne']
  push_cast
  ring

/-- N: the two-ring whole turn `a ^ 2`: the row `u a²` is the row `u` masked to the `a`-rough columns. -/
theorem jac_square_turn (u : ℤ) (a : ℕ) (ha : a ≠ 0) (n : ℕ) (hn : 0 < n) :
    jac (u * (a : ℤ) ^ 2) n = if rough a.primeFactors n then jac u n else 0 := by
  unfold jac
  rw [jacobiSym.mul_left, jacobiSym.pow_left]
  split_ifs with h
  · have hcop : Int.gcd (a : ℤ) (n : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      apply Nat.coprime_of_dvd
      intro k hk hka hkn
      exact h k (Nat.mem_primeFactors.mpr ⟨hk, hka, ha⟩) hkn
    rw [jacobiSym.sq_one hcop]
    push_cast
    ring
  · have hzero : jacobiSym (a : ℤ) n = 0 := by
      have : NeZero n := ⟨hn.ne'⟩
      rw [jacobiSym.eq_zero_iff_not_coprime]
      intro hg
      apply h
      intro p hp hpn
      have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      rw [Int.gcd_natCast_natCast] at hg
      have hp1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hpa hpn
      exact hpr.one_lt.ne' (Nat.eq_one_of_dvd_one hp1)
    rw [hzero]
    simp

/-- N: the quadratic amplification identity (the two-ring model of OAI (17.90)): the detector of the
row `u` is the alternating tower of the detectors of the row `u a²` at the cutoffs `D / b`, `b ∣ rad a`. -/
theorem jacobi_amplification (u : ℤ) (a : ℕ) (ha : a ≠ 0) (D : ℕ) :
    detector (jac u) (fun _ => True) D =
      ∑ T ∈ a.primeFactors.powerset, (-1 : ℂ) ^ T.card * jac u (∏ p ∈ T, p) *
        detector (jac (u * (a : ℤ) ^ 2)) (fun _ => True) (D / ∏ p ∈ T, p) :=
  whole_turn_amplification (jac u) _ (jac_one u) (jac_mul u) a.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (fun n hn => jac_square_turn u a ha n hn) D

theorem rough_primeFactors_iff {a : ℕ} (ha : a ≠ 0) (n : ℕ) :
    rough a.primeFactors n ↔ Nat.Coprime a n := by
  constructor
  · intro h
    exact Nat.coprime_of_dvd (fun k hk hka hkn => h k (Nat.mem_primeFactors.mpr ⟨hk, hka, ha⟩) hkn)
  · intro hc p hp hpn
    have hp1 : p ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpn
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.eq_one_of_dvd_one hp1)

/-- N: an order-`k` row symbol, multiplicative in the column, whose `k`-th power turn of the row is the
unit mask: the row `u a^k` is the row `u` masked to the `a`-rough columns, and the tower gives the
amplification identity. `k = 2` is `jacobi_amplification`; `k = 6` is the shape of OAI (17.90), where the
turn is `SixRingResonance.whole_turn_value`. -/
theorem order_k_amplification (k : ℕ) (sym : ℤ → ℕ → ℂ) (u : ℤ) (a : ℕ) (ha : a ≠ 0)
    (hone : sym u 1 = 1)
    (hcol : ∀ b c, 0 < b → 0 < c → sym u (b * c) = sym u b * sym u c)
    (hrow : ∀ n, 0 < n → sym (u * (a : ℤ) ^ k) n = sym u n * sym ((a : ℤ) ^ k) n)
    (hturn : ∀ n, 0 < n → sym ((a : ℤ) ^ k) n = if Nat.Coprime a n then 1 else 0) (D : ℕ) :
    detector (sym u) (fun _ => True) D =
      ∑ T ∈ a.primeFactors.powerset, (-1 : ℂ) ^ T.card * sym u (∏ p ∈ T, p) *
        detector (sym (u * (a : ℤ) ^ k)) (fun _ => True) (D / ∏ p ∈ T, p) := by
  apply whole_turn_amplification (sym u) _ hone hcol a.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  intro n hn
  rw [hrow n hn, hturn n hn]
  by_cases h : Nat.Coprime a n
  · simp [h, (rough_primeFactors_iff ha n).mpr h]
  · simp [h, mt (rough_primeFactors_iff ha n).mp h]

/-- Plain: the fiber term is at most `D / p` in size, so a large value of the detector at `D` stays on
its `p`-free part at the same cutoff. -/
theorem large_value_stays {p : ℕ} (hp : p.Prime) (ψ : ℕ → ℂ)
    (hψ : ∀ m, 0 < m → ψ (p * m) = ψ p * ψ m) (hψn : ∀ n, ‖ψ n‖ ≤ 1) (S : ℕ → Prop)
    (closed : ∀ m, 0 < m → ¬ p ∣ m → (S (p * m) ↔ S m)) (D : ℕ) :
    ‖detector ψ S D‖ - ((D / p : ℕ) : ℝ) ≤ ‖detector ψ (fun m => ¬ p ∣ m ∧ S m) D‖ := by
  have hfib := twisted_fiber hp ψ hψ S closed D
  have hshort : ‖ψ p * detector ψ (fun m => ¬ p ∣ m ∧ S m) (D / p)‖ ≤ ((D / p : ℕ) : ℝ) := by
    rw [norm_mul]
    have hd : ‖detector ψ (fun m => ¬ p ∣ m ∧ S m) (D / p)‖ ≤ ((D / p : ℕ) : ℝ) := by
      unfold detector
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans ?_
      · intro n _
        rw [norm_mul]
        have hmu : ‖(moebius n : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast abs_moebius_le_one
        calc
          _ ≤ 1 * 1 := mul_le_mul hmu (hψn n) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : ∀ (P : ℕ → Prop) (inst : DecidablePred P),
            (@Finset.filter ℕ P inst (Ioc 0 (D / p))).card ≤ D / p := fun P inst =>
          (@Finset.card_filter_le ℕ (Ioc 0 (D / p)) P inst).trans (by simp)
        exact_mod_cast hcard _ _
    calc
      _ ≤ 1 * ((D / p : ℕ) : ℝ) := mul_le_mul (hψn p) hd (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc
    ‖detector ψ S D‖ - ((D / p : ℕ) : ℝ) ≤
        ‖detector ψ S D‖ - ‖ψ p * detector ψ (fun m => ¬ p ∣ m ∧ S m) (D / p)‖ := by linarith
    _ ≤ ‖detector ψ S D + ψ p * detector ψ (fun m => ¬ p ∣ m ∧ S m) (D / p)‖ := by
      have := norm_sub_norm_le (detector ψ S D) (-(ψ p * detector ψ (fun m => ¬ p ∣ m ∧ S m) (D / p)))
      rw [sub_neg_eq_add, norm_neg] at this
      exact this
    _ = ‖detector ψ (fun m => ¬ p ∣ m ∧ S m) D‖ := by rw [hfib, sub_add_cancel]

end

#print axioms twisted_fiber
#print axioms twisted_tower
#print axioms whole_turn_amplification
#print axioms jac_square_turn
#print axioms jacobi_amplification
#print axioms order_k_amplification
#print axioms large_value_stays

end FTM.CountFiber
