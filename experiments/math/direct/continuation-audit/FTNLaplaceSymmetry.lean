import FTNLaplaceGap
import FTNSpinSymmetry

/-!
# The Laplace equation is mirrored by reversing the turn

The first part of the integral is the same at `u` and at `-u`
(`FTNSpinSymmetry.part₁_neg`). So if it obeys the Laplace equation at a pair,
it obeys it at the pair with the turn reversed. No hypothesis is used.
-/
namespace FTNLaplaceSymmetry
open FTNSwayPDE FTNLaplaceGap

theorem part₁_reflect :
    (fun p : ℝ × ℝ => part₁ p.1 p.2) =
      (fun p : ℝ × ℝ => part₁ p.1 p.2) ∘ (fun p : ℝ × ℝ => (p.1, -p.2)) := by
  funext p
  simp [FTNSpinSymmetry.part₁_neg]

/-- The rate of the first part in `u` reverses sign when the turn is reversed. -/
theorem rate_neg (t y : ℝ) :
    deriv (fun z => part₁ t z) (-y) = -deriv (fun z => part₁ t z) y := by
  have he : (fun z => part₁ t z) = fun z => (fun w => part₁ t w) (-z) := by
    funext z
    exact (FTNSpinSymmetry.part₁_neg t z).symm
  have h := deriv_comp_neg (fun w => part₁ t w) y
  rw [← he] at h
  rw [h, neg_neg]

/-- The second rate of the first part in `u` is the same when the turn is reversed. -/
theorem second_rate_neg (t u : ℝ) :
    deriv (fun y => deriv (fun z => part₁ t z) y) (-u) =
      deriv (fun y => deriv (fun z => part₁ t z) y) u := by
  have he : (fun y => (fun w => deriv (fun z => part₁ t z) w) (-y)) =
      -(fun y => deriv (fun z => part₁ t z) y) := by
    funext y
    simp [rate_neg]
  have h := deriv_comp_neg (fun w => deriv (fun z => part₁ t z) w) u
  rw [he, deriv.neg] at h
  exact (neg_injective h).symm

/-- **Unconditional.** The Laplace equation at `u` gives it at `-u`. -/
theorem laplaceAt_neg {t u : ℝ} (h : LaplaceAt t u) : LaplaceAt t (-u) := by
  obtain ⟨hC, hE⟩ := h
  refine ⟨?_, ?_⟩
  · rw [part₁_reflect]
    have hR : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (p.1, -p.2)) (t, -u) :=
      (contDiff_fst.prodMk contDiff_snd.neg).contDiffAt
    have hC' : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => part₁ p.1 p.2)
        ((fun p : ℝ × ℝ => (p.1, -p.2)) (t, -u)) := by
      simpa using hC
    exact hC'.comp (t, -u) hR
  · have h1 : (fun y => part₁ y (-u)) = fun y => part₁ y u := by
      funext y
      exact FTNSpinSymmetry.part₁_neg y u
    rw [h1, second_rate_neg]
    exact hE

theorem laplaceAt_neg_iff (t u : ℝ) : LaplaceAt t (-u) ↔ LaplaceAt t u := by
  constructor
  · intro h
    have h' := laplaceAt_neg h
    rwa [neg_neg] at h'
  · exact laplaceAt_neg

end FTNLaplaceSymmetry
#print axioms FTNLaplaceSymmetry.laplaceAt_neg
