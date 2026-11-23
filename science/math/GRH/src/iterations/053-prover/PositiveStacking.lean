import OneSided

/-! **One side survives the stacking.** L(N) = Σ_{UU ≤ N} M(N/UU) has every coefficient +1,
so an upper bound for the class walk passes straight to the direction walk. -/

open ArithmeticFunction Finset NoPriors

theorem L_stacks (N : ℕ) : L N = ∑ u ∈ Ioc 0 (Nat.sqrt N), M (N / (u * u)) := by
  simp only [L, M, Icc_one_eq_Ioc]
  exact walk_stacks_class_walks N

/-- One-sided class walk bound (the class walk never rises above C·x^(1/2+ε)). -/
def OneSidedClassBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → (M N : ℝ) ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

theorem oneSided_walk_of_class (h : OneSidedClassBound) : OneSidedWalkBound := by
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := h ε hε
  set a : ℝ := 1 / 2 + ε
  have ha : 0 < a := by positivity
  set C := max C₀ 0
  set S : ℝ := ∑' u : ℕ, ((u : ℝ) ^ (2 * a))⁻¹
  have hsum : Summable (fun u : ℕ => ((u : ℝ) ^ (2 * a))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by simp only [a]; linarith)
  refine ⟨C * S, fun N hN => ?_⟩
  rw [L_stacks, Int.cast_sum]
  calc ∑ u ∈ Ioc 0 (Nat.sqrt N), ((M (N / (u * u)) : ℤ) : ℝ)
      ≤ ∑ u ∈ Ioc 0 (Nat.sqrt N), C * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
        refine sum_le_sum fun u hu => ?_
        have hu0 : (0 : ℝ) < u := by simp at hu; exact_mod_cast hu.1
        have huN : u * u ≤ N := by
          have := (mem_Ioc.mp hu).2
          exact (Nat.le_sqrt).mp this
        have hupos : 0 < u := (mem_Ioc.mp hu).1
        have hm : 1 ≤ N / (u * u) := (Nat.one_le_div_iff (Nat.mul_pos hupos hupos)).mpr huN
        have hdiv : ((N / (u * u) : ℕ) : ℝ) ≤ (N : ℝ) / ((u : ℝ) * u) := by
          have := Nat.cast_div_le (α := ℝ) (m := N) (n := u * u)
          simpa using this
        have hpow : ((N / (u * u) : ℕ) : ℝ) ^ a ≤ (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
          calc ((N / (u * u) : ℕ) : ℝ) ^ a ≤ ((N : ℝ) / ((u : ℝ) * u)) ^ a :=
                Real.rpow_le_rpow (by positivity) hdiv ha.le
            _ = (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
                rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
                  ← sq, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
                norm_num [mul_comm]
        calc ((M (N / (u * u)) : ℤ) : ℝ) ≤ C₀ * ((N / (u * u) : ℕ) : ℝ) ^ a := hC₀ _ hm
          _ ≤ C * ((N / (u * u) : ℕ) : ℝ) ^ a :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ C * ((N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹) :=
              mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
          _ = C * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by ring
    _ = C * (N : ℝ) ^ a * ∑ u ∈ Ioc 0 (Nat.sqrt N), ((u : ℝ) ^ (2 * a))⁻¹ := by rw [mul_sum]
    _ ≤ C * (N : ℝ) ^ a * S := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsum.sum_le_tsum _ (fun u _ => by positivity)
    _ = C * S * (N : ℝ) ^ a := by ring

#print axioms oneSided_walk_of_class
