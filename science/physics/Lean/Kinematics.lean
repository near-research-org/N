import FTN

/-!
Exact mathematics of `physics/ToE/src/suite/lock.py` and the moving-clock
argument in `physics/ToE/src/force/README.md`. These calculations preserve
that model's premises. The all-phase constant-total-speed premise has not
been derived from FTN's norm-one individual circles.
-/
namespace Physics.Kinematics

/-- Squared speed of a circular turning velocity plus a fixed drift. The
first two drift coordinates lie in the circle's plane. -/
noncomputable def helixSpeedSq (a b v u θ : ℝ) : ℝ :=
  (a + u * Real.cos θ)^2 + (b + u * Real.sin θ)^2 + v^2

/-- The old paper step is valid: if adding the same drift preserves the total
speed at every phase, the drift has no component in the circle's plane. -/
theorem drift_perpendicular (a b v u c : ℝ) (hu : u ≠ 0)
    (h : ∀ θ, helixSpeedSq a b v u θ = c^2) : a = 0 ∧ b = 0 := by
  have h0 := h 0
  have hp := h Real.pi
  have hq := h (Real.pi / 2)
  have hn := h (-(Real.pi / 2))
  norm_num [helixSpeedSq] at h0 hp hq hn
  have hau : a * u = 0 := by nlinarith [h0, hp]
  have hbu : b * u = 0 := by nlinarith [hq, hn]
  exact ⟨(mul_eq_zero.mp hau).resolve_right hu, (mul_eq_zero.mp hbu).resolve_right hu⟩

/-- The constant total speed gives the familiar squared-speed relation, once
orthogonality has been established. -/
theorem speed_partition (a b v u c : ℝ) (hu : u ≠ 0)
    (h : ∀ θ, helixSpeedSq a b v u θ = c^2) : u^2 + v^2 = c^2 := by
  obtain ⟨ha,hb⟩ := drift_perpendicular a b v u c hu h
  simpa [helixSpeedSq, ha, hb] using h 0

/-- At fixed loop length, the rate ratio is u/c. The square-root expression
is a consequence of the speed partition, rather than another premise. -/
theorem clock_rate_ratio (u v c : ℝ) (hu : 0 ≤ u) (hc : 0 < c)
    (h : u^2 + v^2 = c^2) :
    u / c = Real.sqrt (1 - (v / c)^2) := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hs : (u / c)^2 = 1 - (v / c)^2 := by
    field_simp
    nlinarith
  rw [← hs, Real.sqrt_sq (div_nonneg hu hc.le)]

/-- Exact rational replay of the muon numerical line in lock.py.
Both rest lifetime and gamma are supplied experimental/model inputs. -/
theorem muon_storage_calculation :
    (21969811 / 10000000 : ℚ) * (293 / 10) = 6437154623 / 100000000 := by
  norm_num

/-- The old suite's 0.2% relative tolerance check, proved without rounding. -/
theorem muon_storage_model_agrees :
    |((21969811 / 10000000 : ℚ) * (293 / 10)) / (64378 / 1000) - 1| < 2 / 1000 := by
  norm_num

/-- No arbitrary drift can be added while retaining the same circular speed.
This is a counterexample to deriving the model's total-speed premise from
unit circular motion alone. It is not an empirical counterexample to FTN. -/
theorem constant_circle_does_not_supply_total_speed :
    helixSpeedSq 1 0 0 1 0 ≠ helixSpeedSq 1 0 0 1 Real.pi := by
  norm_num [helixSpeedSq]

end Physics.Kinematics
#print axioms Physics.Kinematics.drift_perpendicular
#print axioms Physics.Kinematics.speed_partition
#print axioms Physics.Kinematics.clock_rate_ratio
#print axioms Physics.Kinematics.muon_storage_calculation
#print axioms Physics.Kinematics.muon_storage_model_agrees
#print axioms Physics.Kinematics.constant_circle_does_not_supply_total_speed
