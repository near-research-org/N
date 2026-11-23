import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! Artin up to any size y: infinitely many prime rings where 2 passes every digit
coming from glyphs up to y. The ◆ digit is away from home (2 is not a square), and no
odd glyph q ≤ y occurs in the word of p − 1, so those digits do not exist at all. -/

def oddProd (N : ℕ) : ℕ := ∏ k ∈ Finset.range N, (2 * k + 1)

theorem oddProd_odd (N : ℕ) : Odd (oddProd N) := by
  unfold oddProd
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact Odd.mul ih ⟨n, by ring⟩

theorem dvd_oddProd {N p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p ≤ N) : p ∣ oddProd N := by
  obtain ⟨k, hk⟩ : Odd p := hp.odd_of_ne_two hp2
  unfold oddProd
  rw [hk]
  exact Finset.dvd_prod_of_mem (fun k => 2 * k + 1) (Finset.mem_range.mpr (by omega))

theorem artin_up_to (y n : ℕ) :
    ∃ p > n, p.Prime ∧ ¬ IsSquare (2 : ZMod p) ∧
      ∀ q, q.Prime → q ≠ 2 → q ≤ y → ¬ q ∣ p - 1 := by
  set O := oddProd y with hOdef
  have hO : Odd O := oddProd_odd y
  obtain ⟨t, ht⟩ := hO
  have hcop : IsCoprime ((4 * O - 1 : ℤ)) (((8 * O : ℕ)) : ℤ) :=
    ⟨4 * O - 1, 1 - 2 * O, by push_cast; ring⟩
  obtain ⟨p, hpn, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq n (q := 8 * O) (by omega) hcop
  have h8 : (p : ℤ) % 8 = 3 := by
    have := Int.ModEq.of_dvd (show ((8 : ℕ) : ℤ) ∣ ((8 * O : ℕ) : ℤ) by push_cast; exact dvd_mul_right _ _) hmod
    unfold Int.ModEq at this
    push_cast at this
    rw [this, ht]; push_cast; omega
  have hp8 : p % 8 = 3 := by omega
  have hp2 : p ≠ 2 := by omega
  refine ⟨p, hpn, hp, ?_, ?_⟩
  · haveI := Fact.mk hp
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  · intro q hq hq2 hqy hqd
    have hqO : (q : ℤ) ∣ (O : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_oddProd hq hq2 hqy)
    have hmq := Int.ModEq.of_dvd (show (q : ℤ) ∣ ((8 * O : ℕ) : ℤ) by
      push_cast; exact Dvd.dvd.mul_left hqO 8) hmod
    -- p ≡ 4O − 1 ≡ −1 (mod q), so q ∣ p + 1
    have h1 : (q : ℤ) ∣ (p : ℤ) + 1 := by
      have : (q : ℤ) ∣ (p : ℤ) - (4 * O - 1) := (Int.ModEq.dvd hmq.symm)
      have h4 : (q : ℤ) ∣ 4 * (O : ℤ) := Dvd.dvd.mul_left hqO 4
      have hs := dvd_add this h4
      have e : (p : ℤ) - (4 * O - 1) + 4 * O = p + 1 := by ring
      rwa [e] at hs
    have h2 : (q : ℤ) ∣ (p : ℤ) - 1 := by
      have := Int.natCast_dvd_natCast.mpr hqd
      rwa [Nat.cast_sub hp.one_le, Nat.cast_one] at this
    have h3 : (q : ℤ) ∣ 2 := by
      have := dvd_sub h1 h2
      ring_nf at this
      exact this
    have := Int.le_of_dvd (by norm_num) h3
    have := hq.two_le
    have hq3 : 3 ≤ q := by omega
    omega

#print axioms artin_up_to
