import GeneralAssembly

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace PrimeSquare.General

theorem size_mono_first {a b q : ℕ} (h : a ≤ b) : size a q ≤ size b q := by
  have hs : a - 1 ≤ b - 1 := Nat.sub_le_sub_right h 1
  have hm := Nat.mul_le_mul_right (q - 1) hs
  unfold size
  omega

theorem hasLabeling_of_interval_primes {p q lower upper : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hlo : lower ≤ p) (hhi : p ≤ upper)
    (P : Finset ℕ)
    (hP : ∀ r ∈ P, r.Prime ∧ r ≤ size lower q ∧ size upper q < 2 * r)
    (hcount : min (q ^ 2 - 2) (upper + q - 3) ≤ P.card) : HasLabeling p q := by
  have hlo' := size_mono_first (q := q) hlo
  have hhi' := size_mono_first (q := q) hhi
  have hs : P ⊆ upperPrimes (size p q) := by
    intro r hr
    have hh := hP r hr
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨hh.2.1.trans hlo', hh.1⟩, ?_⟩
    omega
  apply hasLabeling_of_upperPrimes hp hq
  have hc := Finset.card_le_card hs
  omega

structure CoverInterval where
  q : ℕ
  lower : ℕ
  upper : ℕ
  first : ℕ
  count : ℕ
  deriving DecidableEq, Repr

def CoverInterval.Valid (pool : ℕ → ℕ) (poolSize : ℕ) (c : CoverInterval) : Prop :=
  2 ≤ c.q ∧ 2 ≤ c.lower ∧ c.lower ≤ c.upper ∧ 0 < c.count ∧
  c.first + c.count ≤ poolSize ∧
  min (c.q ^ 2 - 2) (c.upper + c.q - 3) ≤ c.count ∧
  size c.upper c.q < 2 * pool c.first ∧
  pool (c.first + c.count - 1) ≤ size c.lower c.q

instance (pool : ℕ → ℕ) (poolSize : ℕ) (c : CoverInterval) :
    Decidable (c.Valid pool poolSize) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem CoverInterval.hasLabeling {pool : ℕ → ℕ} {poolSize : ℕ} {c : CoverInterval}
    (hprime : ∀ i : Fin poolSize, Nat.Prime (pool i.val))
    (hstrict : StrictMono (fun i : Fin poolSize => pool i.val))
    (hvalid : c.Valid pool poolSize) {p : ℕ} (hlo : c.lower ≤ p) (hhi : p ≤ c.upper) :
    HasLabeling p c.q := by
  rcases hvalid with ⟨hq, hlower, hlu, hpos, hbound, hcount, hmin, hmax⟩
  let f (i : Fin c.count) : ℕ := pool (c.first + i.val)
  have hf : Function.Injective f := by
    intro i j hij
    have h := hstrict.injective (a₁ := ⟨c.first + i.val, by omega⟩)
      (a₂ := ⟨c.first + j.val, by omega⟩) hij
    have hv := congrArg Fin.val h
    apply Fin.ext
    dsimp at hv
    omega
  let P := Finset.univ.image f
  have hPcard : P.card = c.count := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  apply hasLabeling_of_interval_primes (by omega) hq hlo hhi P
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    have hi : c.first + i.val < poolSize := by omega
    have hf0 : c.first < poolSize := by omega
    have hlast : c.first + c.count - 1 < poolSize := by omega
    have hfirst : pool c.first ≤ f i := by
      exact hstrict.monotone (show (⟨c.first, hf0⟩ : Fin poolSize) ≤
        ⟨c.first + i.val, hi⟩ from by simp)
    have hlast' : f i ≤ pool (c.first + c.count - 1) := by
      exact hstrict.monotone (show (⟨c.first + i.val, hi⟩ : Fin poolSize) ≤
        ⟨c.first + c.count - 1, hlast⟩ from by simp; omega)
    exact ⟨hprime ⟨c.first + i.val, hi⟩, hlast'.trans hmax, by omega⟩
  · omega

end PrimeSquare.General
