import PrimeNumberTheoremAnd.IEANTN.Kadiri

/-! Heights with no zero of `ζ` sitting exactly on them, and the filter `T → ∞` through them.
The rectangle decomposition (eq. 12) needs `T` off the zero ordinates; there are only finitely
many ordinates below any height, so `T → ∞` along the other heights is a genuine limit. -/

namespace Kadiri

open Filter Complex

/-- Heights `T` such that no zero of `ζ` has `|Im ρ| = T`: eq. (12)'s hypothesis `hT_noz`. -/
def offOrdinates : Set ℝ := {T : ℝ | ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T}

/-- `T → ∞` through the heights with no zero on them. -/
def atTopOffOrdinates : Filter ℝ := atTop ⊓ 𝓟 offOrdinates

lemma atTopOffOrdinates_le_atTop : atTopOffOrdinates ≤ atTop := inf_le_left

lemma eventually_offOrdinates :
    ∀ᶠ T in atTopOffOrdinates, ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T :=
  mem_inf_of_right (mem_principal_self _)

/-- Below the height `c` only finitely many heights carry a zero. -/
lemma ordinates_below_finite (c : ℝ) :
    {T : ℝ | 0 < T ∧ T < c ∧ ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ |ρ.im| = T}.Finite := by
  refine ((zeroes_rect_univ_positive_height_finite c).image Complex.im).subset ?_
  rintro T ⟨hT0, hTc, ρ, hρ, hρT⟩
  rcases abs_eq hT0.le |>.mp hρT with h | h
  · exact ⟨ρ, ⟨Set.mem_univ _, ⟨h ▸ hT0, h ▸ hTc⟩, hρ⟩, h⟩
  · refine ⟨(starRingEnd ℂ) ρ, ⟨Set.mem_univ _, ?_, ?_⟩, ?_⟩
    · simp only [Complex.conj_im, h, neg_neg]; exact ⟨hT0, hTc⟩
    · show riemannZeta ((starRingEnd ℂ) ρ) = 0
      rw [riemannZeta_conj, hρ, map_zero]
    · simp [Complex.conj_im, h]

/-- Above any height there is a height with no zero on it. -/
lemma exists_offOrdinates_ge (T₀ : ℝ) : ∃ T, T₀ ≤ T ∧ T ∈ offOrdinates := by
  set X := max T₀ 1
  have hX : 0 < X := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfin := ordinates_below_finite (X + 2)
  obtain ⟨T, hT, hTbad⟩ := ((Set.Icc_infinite (show X < X + 1 by linarith)).sdiff hfin).nonempty
  refine ⟨T, (le_max_left _ _).trans hT.1, fun ρ hρ hρT => hTbad ⟨?_, ?_, ρ, hρ, hρT⟩⟩
  · linarith [hT.1]
  · linarith [hT.2]

instance atTopOffOrdinates_neBot : atTopOffOrdinates.NeBot := by
  refine inf_principal_neBot_iff.mpr fun U hU => ?_
  obtain ⟨N, hN⟩ := mem_atTop_sets.mp hU
  obtain ⟨T, hT, hTo⟩ := exists_offOrdinates_ge N
  exact ⟨T, hN T hT, hTo⟩

end Kadiri

#print axioms Kadiri.atTopOffOrdinates_neBot
#print axioms Kadiri.eventually_offOrdinates
