import FTN

/-! Exact algebra of the existing `quarks.py`/`hadrons.py` particle model.
The masses, spin-pair values and interaction kernel below are model inputs.
These proofs do not assert that they have been derived from N.Isomorphism. -/
namespace Physics.Particles

noncomputable def hyperfine (κ m₁ m₂ spinPair : ℝ) : ℝ :=
  κ * spinPair / (m₁ * m₂)

/-- The old +1/4 and -3/4 pair values give exactly the supplied kernel strength. -/
theorem vector_minus_pseudoscalar (κ m₁ m₂ : ℝ) :
    hyperfine κ m₁ m₂ (1/4) - hyperfine κ m₁ m₂ (-3/4) = κ / (m₁*m₂) := by
  unfold hyperfine
  ring

/-- Reproducing the calibration splitting is guaranteed by its definition. -/
theorem calibration_gap (gap m₁ m₂ : ℝ) (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) :
    hyperfine (gap*m₁*m₂) m₁ m₂ (1/4) -
      hyperfine (gap*m₁*m₂) m₁ m₂ (-3/4) = gap := by
  rw [vector_minus_pseudoscalar]
  field_simp

/-- The splitting alone cannot set the mass scale: rescaling both masses and
the coupling this way preserves it. This is a model identifiability statement. -/
theorem hyperfine_scale (a κ m₁ m₂ s : ℝ)
    (ha : a ≠ 0) (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) :
    hyperfine (a^2*κ) (a*m₁) (a*m₂) s = hyperfine κ m₁ m₂ s := by
  unfold hyperfine
  field_simp
  <;> ring

def mesonGapQ (κ m₁ m₂ : ℚ) : ℚ := κ / (m₁*m₂)

theorem mesonGapQ_cast (κ m₁ m₂ : ℚ) :
    (mesonGapQ κ m₁ m₂ : ℝ) =
      hyperfine (κ : ℝ) m₁ m₂ (1/4) - hyperfine κ m₁ m₂ (-3/4) := by
  rw [vector_minus_pseudoscalar]
  simp [mesonGapQ]

/-- The exact inputs copied from hadrons.py, in GeV. They were previously fitted
by quarks.py; no new fitting or isolated particle simulation is done here. -/
def lightMass : ℚ := 277/1000
def strangeMass : ℚ := 395/1000
def charmMass : ℚ := 1519/1000
def bottomMass : ℚ := 4754/1000
def mesonCoupling : ℚ := (0.8917 - 0.4956) * lightMass * strangeMass

def mesonRows : List (String × ℚ × ℚ) :=
  [("rho - pi", mesonGapQ mesonCoupling lightMass lightMass, 0.7753-0.1380),
   ("K* - K [calibration]", mesonGapQ mesonCoupling lightMass strangeMass, 0.8917-0.4956),
   ("D* - D", mesonGapQ mesonCoupling lightMass charmMass, 2.0086-1.8672),
   ("Ds* - Ds", mesonGapQ mesonCoupling strangeMass charmMass, 2.1122-1.9683),
   ("B* - B", mesonGapQ mesonCoupling lightMass bottomMass, 5.3247-5.2794),
   ("Bs* - Bs", mesonGapQ mesonCoupling strangeMass bottomMass, 5.4154-5.3669),
   ("J/psi - eta_c", mesonGapQ mesonCoupling charmMass charmMass, 3.0969-2.9839),
   ("Upsilon - eta_b", mesonGapQ mesonCoupling bottomMass bottomMass, 9.4603-9.3987)]

/-- The actual old simple kernel undershoots the charm splitting by more than
fivefold. This refutes this input-calibrated formula, not FTN or improved kernels. -/
theorem charm_gap_less_than_one_fifth :
    mesonGapQ mesonCoupling charmMass charmMass < (3.0969-2.9839)/5 := by
  norm_num [mesonGapQ, mesonCoupling, lightMass, strangeMass, charmMass]

theorem bottom_gap_less_than_one_twentieth :
    mesonGapQ mesonCoupling bottomMass bottomMass < (9.4603-9.3987)/20 := by
  norm_num [mesonGapQ, mesonCoupling, lightMass, strangeMass, bottomMass]

/-- Baryon formulas exactly preserve the source's spin-pair conventions. -/
def spinDecuplet (a b c : ℚ) : ℚ := (1/4)/(a*b) + (1/4)/(a*c) + (1/4)/(b*c)
def spinOctetLike (a b c : ℚ) : ℚ := (1/4)/(a*b) + (-1/2)/(a*c) + (-1/2)/(b*c)
def spinSingletPair (a b : ℚ) : ℚ := (-3/4)/(a*b)
def nucleonSpin : ℚ := spinSingletPair lightMass lightMass
def deltaSpin : ℚ := spinDecuplet lightMass lightMass lightMass
def baryonCoupling : ℚ := (1.2320-0.9389)/(deltaSpin-nucleonSpin)
def baryonOffset : ℚ := 0.9389 - 3*lightMass - baryonCoupling*nucleonSpin
def baryonMass (a b c spinSum : ℚ) : ℚ := baryonOffset + a+b+c + baryonCoupling*spinSum

theorem baryon_calibration_exact :
    baryonMass lightMass lightMass lightMass nucleonSpin = 0.9389 ∧
    baryonMass lightMass lightMass lightMass deltaSpin = 1.2320 := by
  norm_num [baryonMass, baryonOffset, baryonCoupling, nucleonSpin, deltaSpin,
    spinSingletPair, spinDecuplet, lightMass]

def baryonRows : List (String × ℚ × ℚ) :=
  [("N [calibration]", baryonMass lightMass lightMass lightMass nucleonSpin, 0.9389),
   ("Delta [calibration]", baryonMass lightMass lightMass lightMass deltaSpin, 1.2320),
   ("Lambda", baryonMass lightMass lightMass strangeMass (spinSingletPair lightMass lightMass), 1.1157),
   ("Sigma", baryonMass lightMass lightMass strangeMass (spinOctetLike lightMass lightMass strangeMass), 1.1932),
   ("Sigma*", baryonMass lightMass lightMass strangeMass (spinDecuplet lightMass lightMass strangeMass), 1.3846),
   ("Xi", baryonMass strangeMass strangeMass lightMass (spinOctetLike strangeMass strangeMass lightMass), 1.3183),
   ("Xi*", baryonMass strangeMass strangeMass lightMass (spinDecuplet strangeMass strangeMass lightMass), 1.5334),
   ("Omega", baryonMass strangeMass strangeMass strangeMass (spinDecuplet strangeMass strangeMass strangeMass), 1.6725)]

end Physics.Particles

#print axioms Physics.Particles.vector_minus_pseudoscalar
#print axioms Physics.Particles.calibration_gap
#print axioms Physics.Particles.hyperfine_scale
#print axioms Physics.Particles.mesonGapQ_cast
#print axioms Physics.Particles.charm_gap_less_than_one_fifth
#print axioms Physics.Particles.bottom_gap_less_than_one_twentieth
#print axioms Physics.Particles.baryon_calibration_exact
