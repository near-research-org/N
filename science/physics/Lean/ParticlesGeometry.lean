import FTN

/-! Closed-form particle geometry from proton.py and proton2.py. This ports
model mathematics only: choosing three string arms, half a unit of spin,
the tension and charge distribution remains outside the current FTN proof. -/
namespace Physics.Particles.Geometry

/-- Natural units, matching the rotating three-arm model. -/
noncomputable def yEnergy (σ R : ℝ) : ℝ := (3/2) * Real.pi * σ * R
noncomputable def ySpin (σ R : ℝ) : ℝ := (3/4) * Real.pi * σ * R^2
noncomputable def ySlope (σ : ℝ) : ℝ := 1/(3*Real.pi*σ)
noncomputable def stringSlope (σ : ℝ) : ℝ := 1/(2*Real.pi*σ)

theorem y_mass_spin (σ R : ℝ) : yEnergy σ R ^ 2 = 3*Real.pi*σ*ySpin σ R := by
  unfold yEnergy ySpin
  ring

/-- At fixed positive tension the classical geometry permits every positive
angular momentum. Selecting the proton's half-unit spin is additional input,
not a consequence of this rotating-string calculation. -/
theorem every_positive_classical_spin (σ J : ℝ) (hσ : 0 < σ) (hJ : 0 < J) :
    ∃ R : ℝ, 0 < R ∧ ySpin σ R = J := by
  refine ⟨Real.sqrt (4*J/(3*Real.pi*σ)), ?_, ?_⟩
  · apply Real.sqrt_pos.2
    positivity
  · unfold ySpin
    rw [Real.sq_sqrt (by positivity : 0 ≤ 4*J/(3*Real.pi*σ))]
    field_simp [Real.pi_ne_zero, ne_of_gt hσ]
    <;> ring

theorem y_mass_slope (σ R : ℝ) (hσ : σ ≠ 0) :
    yEnergy σ R ^ 2 * ySlope σ = ySpin σ R := by
  rw [y_mass_spin]
  unfold ySlope
  field_simp [Real.pi_ne_zero]

theorem two_geometries_different_slopes (σ : ℝ) (hσ : σ ≠ 0) :
    ySlope σ = (2/3) * stringSlope σ := by
  unfold ySlope stringSlope
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- The same Y cannot have half-unit spin, mass at least .9 GeV and a Regge
slope at least .9 GeV^-2. Thus adjusting its tension cannot repair the old
simultaneous mass/slope comparison. This statement concerns the selected Y
formula, not an impossibility for QCD or for FTN. -/
theorem no_y_mass_and_slope_fit (σ R : ℝ) (hσ : σ ≠ 0)
    (hspin : ySpin σ R = 1/2) (hmass : 0.9 ≤ yEnergy σ R)
    (hslope : 0.9 ≤ ySlope σ) : False := by
  have h := y_mass_slope σ R hσ
  rw [hspin] at h
  have hm2 : 0.81 ≤ yEnergy σ R ^ 2 := by nlinarith
  have hp := mul_nonneg (sub_nonneg.mpr hm2) (sub_nonneg.mpr hslope)
  nlinarith

/-- Actual charge-weighted radius formulas of the quark/diquark model. -/
noncomputable def protonRadiusSq (d loop : ℝ) : ℝ := d^2/3 + loop^2
noncomputable def neutronRadiusSq (d : ℝ) : ℝ := -d^2/9

theorem proton_charge_sum (d loop : ℝ) :
    (2/3)*((2*d/3)^2+loop^2) + (1/3)*((d/3)^2+loop^2)
      = protonRadiusSq d loop := by
  unfold protonRadiusSq
  ring

theorem neutron_charge_sum (d loop : ℝ) :
    (-1/3)*((2*d/3)^2+loop^2) + (1/3)*((d/3)^2+loop^2)
      = neutronRadiusSq d := by
  unfold neutronRadiusSq
  ring

theorem radius_relation (d loop : ℝ) :
    protonRadiusSq d loop = loop^2 - 3*neutronRadiusSq d := by
  unfold protonRadiusSq neutronRadiusSq
  ring

theorem neutron_radius_strictly_negative {d : ℝ} (hd : d ≠ 0) : neutronRadiusSq d < 0 := by
  unfold neutronRadiusSq
  have := sq_pos_of_ne_zero hd
  linarith

/-- The old proton comparison uses measured neutron radius to select d. The
resulting proton radius is then fixed by that input and the selected loop. -/
theorem calibrated_proton_radius (d loop rNeutron : ℝ)
    (hcal : neutronRadiusSq d = rNeutron) :
    protonRadiusSq d loop = loop^2 - 3*rNeutron := by
  rw [radius_relation, hcal]

/-- The symmetric Y charge picture with equal squared radii has zero neutron
radius regardless of tension. The negative observed radius needs asymmetry. -/
theorem symmetric_neutron_radius_zero (radiusSq : ℝ) :
    (2/3)*radiusSq + (-1/3)*radiusSq + (-1/3)*radiusSq = 0 := by ring

end Physics.Particles.Geometry

#print axioms Physics.Particles.Geometry.y_mass_spin
#print axioms Physics.Particles.Geometry.every_positive_classical_spin
#print axioms Physics.Particles.Geometry.y_mass_slope
#print axioms Physics.Particles.Geometry.no_y_mass_and_slope_fit
#print axioms Physics.Particles.Geometry.proton_charge_sum
#print axioms Physics.Particles.Geometry.neutron_charge_sum
#print axioms Physics.Particles.Geometry.calibrated_proton_radius
#print axioms Physics.Particles.Geometry.symmetric_neutron_radius_zero
