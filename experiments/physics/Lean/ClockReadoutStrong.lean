import ClockReadout

/-!
Strengthens the readout nonuniqueness diagnostic without changing FTN.
The competing readout retains the same *least positive period*, not merely
period one. It is a convex mixture of the fundamental and third harmonics.
-/
namespace Physics.ClockReadoutStrong
open Physics.ClockReadout

noncomputable def blend (t : ℝ) : ℝ := (3 * chance t + thirdHarmonic t) / 4

theorem blend_admissible : Admissible blend := by
  obtain ⟨hb, hz, hh, hp, hc⟩ := third_admissible
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨hl, hu⟩ := chance_bounds t
    obtain ⟨h3l, h3u⟩ := hb t
    constructor <;> dsimp [blend] <;> linarith
  · simp [blend, chance_zero, hz]
    <;> norm_num
  · unfold blend
    rw [chance_half, hh]
    norm_num
  · intro t
    simp only [blend, chance_period, hp]
  · intro t
    have h1 := chance_complement t
    have h3 := hc t
    dsimp [blend]
    linarith

/-- The positive fundamental weight forces the original readout to be one
whenever the mixed readout is one. -/
theorem chance_one_of_blend_one {t : ℝ} (h : blend t = 1) : chance t = 1 := by
  have h1 := (chance_bounds t).2
  have h3 := (chance_bounds (3*t)).2
  dsimp [blend, thirdHarmonic] at h
  linarith

/-- A maximal reading of the fundamental clock occurs only at integer time. -/
theorem chance_one_iff_integer (t : ℝ) : chance t = 1 ↔ ∃ k : ℤ, t = k := by
  constructor
  · intro h
    have hre : (N.ball 1 t).re = 1 := by
      dsimp [chance] at h
      linarith
    have hi := Complex.sq_norm_sub_sq_re (N.ball 1 t)
    rw [N.norm_ball, hre] at hi
    have him : (N.ball 1 t).im = 0 := by nlinarith [sq_nonneg (N.ball 1 t).im]
    have he : N.ball 1 t = 1 := by
      apply Complex.ext <;> simp [hre,him]
    obtain ⟨k,hk⟩ := (N.ball_eq_one_iff (by decide) t).mp he
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k,rfl⟩
    have he : N.ball 1 (k : ℝ) = 1 :=
      (N.ball_eq_one_iff (by decide) (k : ℝ)).mpr ⟨k,by simp⟩
    simp [chance, he]
    <;> norm_num

def LeastPositivePeriodOne (P : ℝ → ℝ) : Prop :=
  Function.Periodic P 1 ∧
    ∀ δ : ℝ, 0 < δ → Function.Periodic P δ → 1 ≤ δ

private theorem period_lower_bound (P : ℝ → ℝ) (h0 : P 0 = 1)
    (hhome : ∀ t, P t = 1 → ∃ k : ℤ, t = k)
    (δ : ℝ) (hδ : 0 < δ) (hp : Function.Periodic P δ) : 1 ≤ δ := by
  have he : P δ = 1 := by simpa [h0] using hp 0
  obtain ⟨k,hk⟩ := hhome δ he
  rw [hk] at hδ ⊢
  have hki : (0 : ℤ) < k := by exact_mod_cast hδ
  have hki' : (1 : ℤ) ≤ k := by omega
  exact_mod_cast hki'

theorem chance_least_period : LeastPositivePeriodOne chance := by
  refine ⟨chance_period, ?_⟩
  exact period_lower_bound chance chance_zero (fun t ht => (chance_one_iff_integer t).mp ht)

theorem blend_least_period : LeastPositivePeriodOne blend := by
  obtain ⟨hb,h0,hh,hp,hc⟩ := blend_admissible
  refine ⟨hp, ?_⟩
  apply period_lower_bound blend h0
  intro t ht
  exact (chance_one_iff_integer t).mp (chance_one_of_blend_one ht)

theorem blend_differs : chance ≠ blend := by
  intro h
  apply third_differs
  funext t
  have ht := congrFun h t
  dsimp [blend] at ht
  linarith

/-- Even requiring the clock's exact least positive period leaves multiple
normalized readouts satisfying the same endpoint and reversal conditions. -/
theorem exact_period_does_not_select_readout :
    ∃ P Q, Admissible P ∧ Admissible Q ∧
      LeastPositivePeriodOne P ∧ LeastPositivePeriodOne Q ∧ P ≠ Q :=
  ⟨chance, blend, chance_admissible, blend_admissible,
    chance_least_period, blend_least_period, blend_differs⟩

end Physics.ClockReadoutStrong
#print axioms Physics.ClockReadoutStrong.blend_admissible
#print axioms Physics.ClockReadoutStrong.chance_one_iff_integer
#print axioms Physics.ClockReadoutStrong.chance_least_period
#print axioms Physics.ClockReadoutStrong.blend_least_period
#print axioms Physics.ClockReadoutStrong.exact_period_does_not_select_readout
