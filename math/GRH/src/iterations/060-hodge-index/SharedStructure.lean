import SharedGlyphs

/-! **Shared structure is positive: glyphs, the chain, and both at once.**

N has two structures: the chain 𝒩 (word m is m steps along it) and the glyphs (word m is
a composition of glyphs). Two words share a prefix of the chain, of length min(m, n), and a
sub-word made of shared glyphs, gcd(m, n). Each gives an exact positive kernel, and so does
their product:

* glyphs:  gcd(m,n)^(2σ) (mn)^(−σ)       — every ring separately (`shared_glyph_nonneg`);
* chain:   min(m,n)^(2a) (mn)^(−a) = e^(−a |log m − log n|), the damping of 061;
* both:    gcd(m,n)^(2σ) min(m,n)^(2a) (mn)^(−σ−a), which couples the rings through the chain.

All three come from one lemma: a kernel that counts shared pieces with nonnegative weights is
a sum of squares. -/

open Finset

namespace N.Hodge

/-- **Counting shared pieces is positive.** -/
theorem shared_nonneg {ι : Type*} (S : Finset ℕ) (I : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ I, 0 ≤ c i)
    (u : ι → ℕ → ℝ) (b : ℕ → ℝ) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, b m * b n * ∑ i ∈ I, c i * u i m * u i n := by
  have : ∑ m ∈ S, ∑ n ∈ S, b m * b n * ∑ i ∈ I, c i * u i m * u i n =
      ∑ i ∈ I, c i * (∑ m ∈ S, b m * u i m) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [this]
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (sq_nonneg _)

/-- The chain prefix as shared pieces: min(m,n)^(2a) = Σ_{k < N} ((k+1)^(2a) − k^(2a)) [k<m][k<n]. -/
theorem min_pow_eq {a : ℝ} (ha : 0 < a) {N m n : ℕ} (hm : m ≤ N) :
    ((min m n : ℕ) : ℝ) ^ (2 * a) = ∑ k ∈ range N,
      (((k + 1 : ℕ) : ℝ) ^ (2 * a) - ((k : ℕ) : ℝ) ^ (2 * a)) *
        (if k < m then 1 else 0) * (if k < n then 1 else 0) := by
  have hfilt : (range N).filter (fun k => k < m ∧ k < n) = range (min m n) := by
    ext k; simp only [mem_filter, mem_range, lt_min_iff]; omega
  calc ((min m n : ℕ) : ℝ) ^ (2 * a)
      = ∑ k ∈ range (min m n), (((k + 1 : ℕ) : ℝ) ^ (2 * a) - ((k : ℕ) : ℝ) ^ (2 * a)) := by
        rw [Finset.sum_range_sub (fun k : ℕ => ((k : ℕ) : ℝ) ^ (2 * a))]
        simp [Real.zero_rpow (by positivity : (2 * a) ≠ 0)]
    _ = _ := by
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : k < m <;> by_cases h2 : k < n <;> simp [h1, h2]

theorem chain_weight_nonneg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 ≤ ((k + 1 : ℕ) : ℝ) ^ (2 * a) - ((k : ℕ) : ℝ) ^ (2 * a) :=
  sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ k) (by positivity))

/-- **Glyphs and chain together:** Σ a_m a_n gcd^(2σ) min^(2a) (mn)^(−σ−a) ≥ 0. -/
theorem chain_glyph_nonneg {σ a : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m ≠ 0) (b : ℕ → ℝ) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, b m * b n * (((Nat.gcd m n : ℕ) : ℝ) ^ (2 * σ) *
      ((min m n : ℕ) : ℝ) ^ (2 * a) * (m : ℝ) ^ (-(σ + a)) * (n : ℝ) ^ (-(σ + a))) := by
  set D := S.biUnion Nat.divisors
  set N := S.sup id
  set I := D ×ˢ range N
  set c : ℕ × ℕ → ℝ := fun i =>
    jordan (2 * σ) i.1 * (((i.2 + 1 : ℕ) : ℝ) ^ (2 * a) - ((i.2 : ℕ) : ℝ) ^ (2 * a))
  set u : ℕ × ℕ → ℕ → ℝ := fun i m => (if i.1 ∣ m then 1 else 0) * (if i.2 < m then 1 else 0)
  have hgcd : ∀ m ∈ S, ∀ n ∈ S, ((Nat.gcd m n : ℕ) : ℝ) ^ (2 * σ) =
      ∑ d ∈ D, jordan (2 * σ) d * (if d ∣ m then 1 else 0) * (if d ∣ n then 1 else 0) := by
    intro m hm n hn
    have hg : Nat.gcd m n ≠ 0 := Nat.gcd_ne_zero_left (hS m hm)
    rw [← jordan_sum (2 * σ) hg,
      ← Finset.sum_subset (s₁ := (Nat.gcd m n).divisors) (s₂ := D)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hdg : d ∣ Nat.gcd m n := Nat.dvd_of_mem_divisors hd
      rw [if_pos (hdg.trans (Nat.gcd_dvd_left m n)), if_pos (hdg.trans (Nat.gcd_dvd_right m n))]
      ring
    · intro d hd
      exact Finset.mem_biUnion.mpr ⟨m, hm, Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left m n), hS m hm⟩⟩
    · intro d _ hd
      by_cases h1 : d ∣ m
      · by_cases h2 : d ∣ n
        · exact absurd (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h1 h2, hg⟩) hd
        · simp [h2]
      · simp [h1]
  have key : ∀ m ∈ S, ∀ n ∈ S, ((Nat.gcd m n : ℕ) : ℝ) ^ (2 * σ) *
      ((min m n : ℕ) : ℝ) ^ (2 * a) = ∑ i ∈ I, c i * u i m * u i n := by
    intro m hm n hn
    rw [hgcd m hm n hn, min_pow_eq ha (N := N) (m := m) (n := n) (by simpa using Finset.le_sup (f := id) hm),
      Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [c, u]; ring
  have hc : ∀ i ∈ I, 0 ≤ c i := fun i _ =>
    mul_nonneg (jordan_nonneg (by linarith) _) (chain_weight_nonneg ha _)
  have h := shared_nonneg S I c hc u (fun m => b m * (m : ℝ) ^ (-(σ + a)))
  refine h.trans_eq (Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_)
  rw [← key m hm n hn]; ring

#print axioms shared_nonneg
#print axioms chain_glyph_nonneg

end N.Hodge
