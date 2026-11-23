import Mathlib

/-!
Exact algebra for the four-coefficient liquid-drop fit in the historical
`nuclei.py` calculation. The Coulomb coefficient, geometry, pairing prescription
and measured response remain supplied model inputs. These results do not derive
this model or its fitted coefficients from FTN.
-/
namespace Physics.NuclearFit
noncomputable section

abbrev Coefficients := Fin 4 → ℝ

/-- The historical even-even / odd-odd / mixed pairing prescription. -/
def pairingSign (A Z : ℕ) : ℝ :=
  if Z % 2 = 0 ∧ (A - Z) % 2 = 0 then 1
  else if Z % 2 = 1 ∧ (A - Z) % 2 = 1 then -1 else 0

/-- The numerical electromagnetic and radius choices used by the old script. -/
def coulombCoefficient : ℝ := (3 / 5) * (35999 / 25000) / (129 / 100)

/-- Binding energy in MeV in the supplied liquid-drop model. The four fitted
entries are volume, surface, asymmetry and pairing, in that order. -/
def binding (p : Coefficients) (A Z : ℕ) : ℝ :=
  p 0 * A - p 1 * Real.rpow A (2 / 3 : ℝ) -
    coulombCoefficient * Z * (Z - 1 : ℝ) / Real.rpow A (1 / 3 : ℝ) -
    p 2 * (A - 2 * Z : ℝ) ^ 2 / A + p 3 / Real.sqrt A * pairingSign A Z

/-- The response actually fitted by the script: keV per nucleon. -/
def response (p : Coefficients) (A Z : ℕ) : ℝ := binding p A Z / A * 1000

def bindingFeatures (A Z : ℕ) : Coefficients :=
  ![(A : ℝ), -Real.rpow A (2 / 3 : ℝ),
    -(A - 2 * Z : ℝ) ^ 2 / A, pairingSign A Z / Real.sqrt A]

def responseFeatures (A Z : ℕ) (j : Fin 4) : ℝ :=
  bindingFeatures A Z j / A * 1000

def responseOffset (A Z : ℕ) : ℝ :=
  (-coulombCoefficient * Z * (Z - 1 : ℝ) / Real.rpow A (1 / 3 : ℝ)) / A * 1000

theorem response_affine (p : Coefficients) (A Z : ℕ) :
    response p A Z = responseOffset A Z + ∑ j, responseFeatures A Z j * p j := by
  simp [response, binding, responseOffset, responseFeatures, bindingFeatures,
    Fin.sum_univ_succ]
  ring

theorem responseFeatures_volume (A Z : ℕ) (hA : A ≠ 0) :
    responseFeatures A Z 0 = 1000 := by
  have h : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  simp [responseFeatures, bindingFeatures, h]

/-- A change of the volume coefficient shifts every positive-mass response by
the same number of keV per nucleon. This is a model sensitivity, not a prediction. -/
theorem volume_shift (p : Coefficients) (A Z : ℕ) (hA : A ≠ 0) (d : ℝ) :
    response (p + ![d, 0, 0, 0]) A Z = response p A Z + 1000 * d := by
  have h : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  simp [response, binding, Pi.add_apply]
  field_simp
  <;> ring

section LeastSquares

variable {ι : Type*} [Fintype ι]

/-- The four-column design action; rows can be the nine historical training
nuclei, or another explicitly supplied finite sample. -/
def design (X : ι → Coefficients) (p : Coefficients) (i : ι) : ℝ :=
  ∑ j, X i j * p j

def residual (X : ι → Coefficients) (offset observed : ι → ℝ)
    (p : Coefficients) (i : ι) : ℝ := offset i + design X p i - observed i

def squaredError (X : ι → Coefficients) (offset observed : ι → ℝ)
    (p : Coefficients) : ℝ := ∑ i, (residual X offset observed p i) ^ 2

/-- The actual four normal equations for this affine least-squares problem. -/
def NormalEquations (X : ι → Coefficients) (offset observed : ι → ℝ)
    (p : Coefficients) : Prop :=
  ∀ j, ∑ i, X i j * residual X offset observed p i = 0

theorem design_add (X : ι → Coefficients) (p d : Coefficients) (i : ι) :
    design X (p + d) i = design X p i + design X d i := by
  simp [design, mul_add, Finset.sum_add_distrib]

theorem design_zero (X : ι → Coefficients) : design X 0 = 0 := by
  funext i
  simp [design]

theorem residual_add (X : ι → Coefficients) (offset observed : ι → ℝ)
    (p d : Coefficients) (i : ι) :
    residual X offset observed (p + d) i =
      residual X offset observed p i + design X d i := by
  unfold residual
  rw [design_add]
  ring

theorem normal_cross_term (X : ι → Coefficients) (offset observed : ι → ℝ)
    (p d : Coefficients) (h : NormalEquations X offset observed p) :
    ∑ i, residual X offset observed p i * design X d i = 0 := by
  unfold design
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have term (j : Fin 4) :
      (∑ i, residual X offset observed p i * (X i j * d j)) = 0 := by
    calc
      _ = (∑ i, X i j * residual X offset observed p i) * d j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [h j]; ring
  simp_rw [term]
  simp

/-- Exact error decomposition. The cross term vanishes by the four normal
equations; the remaining error is precisely the squared design displacement. -/
theorem normal_error_decomposition (X : ι → Coefficients) (offset observed : ι → ℝ)
    (p d : Coefficients) (h : NormalEquations X offset observed p) :
    squaredError X offset observed (p + d) =
      squaredError X offset observed p + ∑ i, (design X d i) ^ 2 := by
  unfold squaredError
  simp_rw [residual_add]
  have expand (i : ι) :
      (residual X offset observed p i + design X d i) ^ 2 =
        (residual X offset observed p i) ^ 2 + (design X d i) ^ 2 +
          2 * (residual X offset observed p i * design X d i) := by ring
  simp_rw [expand, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [normal_cross_term X offset observed p d h]
  ring

/-- Any solution of the finite normal equations is a global least-squares
minimizer. No convergence or success of the numerical optimizer is assumed. -/
theorem normal_minimizes (X : ι → Coefficients) (offset observed : ι → ℝ)
    (p : Coefficients) (h : NormalEquations X offset observed p) (q : Coefficients) :
    squaredError X offset observed p ≤ squaredError X offset observed q := by
  have eqn := normal_error_decomposition X offset observed p (q - p) h
  have pq : p + (q - p) = q := by ext j; simp
  rw [pq] at eqn
  have nonneg : 0 ≤ ∑ i, (design X (q - p) i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith

/-- All minimizing parameter ambiguity is exactly a null direction of the
design. This distinguishes a fit's identifiability from its empirical accuracy. -/
theorem normal_equal_error_iff (X : ι → Coefficients) (offset observed : ι → ℝ)
    (p : Coefficients) (h : NormalEquations X offset observed p) (q : Coefficients) :
    squaredError X offset observed q = squaredError X offset observed p ↔
      design X (q - p) = 0 := by
  have eqn := normal_error_decomposition X offset observed p (q - p) h
  have pq : p + (q - p) = q := by ext j; simp
  rw [pq] at eqn
  have zeros : (∑ i, (design X (q - p) i) ^ 2) = 0 ↔
      design X (q - p) = 0 := by
    rw [Finset.sum_sq_eq_zero_iff]
    simp [funext_iff]
  constructor
  · intro heq
    apply zeros.mp
    linarith
  · intro hz
    have hz' := zeros.mpr hz
    linarith

/-- Full column rank makes a normal-equation solution the unique minimizer. -/
theorem normal_unique_minimizer (X : ι → Coefficients) (offset observed : ι → ℝ)
    (p : Coefficients) (h : NormalEquations X offset observed p)
    (injective : Function.Injective (design X)) (q : Coefficients)
    (hq : squaredError X offset observed q ≤ squaredError X offset observed p) : q = p := by
  have heq := le_antisymm hq (normal_minimizes X offset observed p h q)
  have hz := (normal_equal_error_iff X offset observed p h q).mp heq
  have zero : q - p = 0 := injective (hz.trans (design_zero X).symm)
  exact sub_eq_zero.mp zero

/-- Instantiating the design with the actual liquid-drop features gives exactly
the squared residual objective fitted in the historical script. -/
theorem liquidDrop_squaredError (mass charge : ι → ℕ) (observed : ι → ℝ)
    (p : Coefficients) :
    squaredError (fun i => responseFeatures (mass i) (charge i))
      (fun i => responseOffset (mass i) (charge i)) observed p =
        ∑ i, (response p (mass i) (charge i) - observed i) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [response_affine]
  rfl

/-- A volume-fit normal equation forces zero total training residual, because
the volume coefficient is an intercept in keV per nucleon. A good fitted mean
therefore supplies no independent evidence for the other physical terms. -/
theorem normal_volume_residual_sum (mass charge : ι → ℕ) (observed : ι → ℝ)
    (p : Coefficients) (positiveMass : ∀ i, mass i ≠ 0)
    (normal : NormalEquations (fun i => responseFeatures (mass i) (charge i))
      (fun i => responseOffset (mass i) (charge i)) observed p) :
    ∑ i, (response p (mass i) (charge i) - observed i) = 0 := by
  have first := normal 0
  have col (i : ι) : responseFeatures (mass i) (charge i) 0 = 1000 :=
    responseFeatures_volume (mass i) (charge i) (positiveMass i)
  simp_rw [col, ← Finset.mul_sum] at first
  have zero : (∑ i, residual (fun i => responseFeatures (mass i) (charge i))
      (fun i => responseOffset (mass i) (charge i)) observed p i) = 0 := by
    linarith
  convert zero using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [response_affine]
  rfl

end LeastSquares
end
end Physics.NuclearFit

#print axioms Physics.NuclearFit.response_affine
#print axioms Physics.NuclearFit.volume_shift
#print axioms Physics.NuclearFit.normal_error_decomposition
#print axioms Physics.NuclearFit.normal_minimizes
#print axioms Physics.NuclearFit.normal_equal_error_iff
#print axioms Physics.NuclearFit.normal_unique_minimizer
#print axioms Physics.NuclearFit.liquidDrop_squaredError
#print axioms Physics.NuclearFit.normal_volume_residual_sum
