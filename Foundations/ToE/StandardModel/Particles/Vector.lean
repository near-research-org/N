module

public import ToE.StandardModel.Photon.Isolated
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Vector polarizations along the z axis

Assume four-momentum (E, 0, 0, p), positive E and a polarization orthogonal
to this momentum. For massless fields identify potentials differing by a
multiple of the momentum. The field map below realizes this identification
and retains the longitudinal mode precisely off the light cone.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Vector

open Photon Module

noncomputable section

/-- Components in the order of time, transverse clock plane and z. -/
abbrev Potential := ℂ × Polarization × ℂ

/-- The allowed potential with transverse pair a and longitudinal coefficient b. -/
def mode (E p : ℝ) (a : Polarization) (b : ℂ) : Potential :=
  (p * b, a, E * b)

/-- Every transverse four-vector has the displayed form, even at rest. -/
theorem transverse (E p : ℝ) (hE : 0 < E) (A : Potential) :
    E * A.1 = p * A.2.2 ↔ ∃ a b, A = mode E p a b := by
  constructor
  · intro h
    refine ⟨A.2.1, A.2.2 / E, ?_⟩
    have ne : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
    unfold mode
    rw [mul_div_cancel₀ _ ne, ← mul_div_assoc, ← h, mul_div_cancel_left₀ _ ne]
  · rintro ⟨a, b, rfl⟩
    simp [mode, mul_left_comm]

/-- Read the transverse components and longitudinal field. -/
def field (E p : ℝ) (A : Potential) : Polarization × ℂ :=
  (A.2.1, E * A.2.2 - p * A.1)

/-- This readout loses exactly the component along the four-momentum. -/
theorem gauge (E p : ℝ) (hE : 0 < E) (A B : Potential) :
    field E p A = field E p B ↔
      ∃ c : ℂ, A = B + (E * c, (0 : Polarization), p * c) := by
  simp only [field, Prod.mk.injEq]
  constructor
  · rintro ⟨ht, hz⟩
    have ne : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
    refine ⟨(A.1 - B.1) / E, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [mul_div_cancel₀ _ ne]
    · simpa using ht
    · simp only [Prod.snd_add]
      apply mul_left_cancel₀ ne
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ ne]
      linear_combination hz
  · rintro ⟨c, rfl⟩
    simp
    ring

/-- The space of physical polarizations is the range of this linear map. -/
def readout (E p : ℝ) : Polarization × ℂ →ₗ[ℂ] Polarization × ℂ where
  toFun q := field E p (mode E p q.1 q.2)
  map_add' a b := by simp [field, mode, mul_add]; ring
  map_smul' c a := by simp [field, mode]; ring

/-- The image consists of precisely the fields of transverse four-vectors.
Every transverse clock plane amplitude can be prepared by the two clock
directions, with an independent longitudinal coefficient before projection. -/
theorem physical (E p : ℝ) (hE : 0 < E) (f : Polarization × ℂ) :
    f ∈ LinearMap.range (readout E p) ↔
      ∃ A : Potential, E * A.1 = p * A.2.2 ∧ field E p A = f := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨mode E p a b, (transverse E p hE _).mpr ⟨a, b, rfl⟩, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨a, b, rfl⟩ := (transverse E p hE _).mp hA
    exact ⟨(a, b), rfl⟩

/-- The coefficient multiplying the longitudinal mode is the mass squared. -/
theorem spectrum (E p : ℝ) (a : Polarization) (b : ℂ) :
    readout E p (a, b) = (a, ((E ^ 2 - p ^ 2 : ℝ) : ℂ) * b) := by
  simp [readout, field, mode]
  ring

/-- Off the light cone all three components are independent. -/
theorem massive (E p : ℝ) (h : E ^ 2 ≠ p ^ 2) :
    finrank ℂ (LinearMap.range (readout E p)) = 3 := by
  have ne : ((E ^ 2 - p ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h
  have surj : Function.Surjective (readout E p) := by
    rintro ⟨a, b⟩
    exact ⟨(a, b / ((E ^ 2 - p ^ 2 : ℝ) : ℂ)), by rw [spectrum, mul_div_cancel₀ _ ne]⟩
  rw [LinearMap.range_eq_top.mpr surj, finrank_top]
  simp [Photon.Polarization, Module.finrank_prod]

/-- Every surviving lightlike field has unique circular clock weights. -/
theorem circular_iff (E p : ℝ) (h : E ^ 2 = p ^ 2) (f : Polarization × ℂ) :
    f ∈ LinearMap.range (readout E p) ↔ ∃! a, (combine a, (0 : ℂ)) = f := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    rw [spectrum, h, sub_self, Complex.ofReal_zero, zero_mul]
    obtain ⟨c, hc⟩ := polarization_basis.2 a
    exact ⟨c, Prod.ext hc rfl,
      fun d hd => polarization_basis.1 ((congrArg Prod.fst hd).trans hc.symm)⟩
  · rintro ⟨a, rfl, _⟩
    exact ⟨(combine a, 0), by rw [spectrum, mul_zero]⟩

/-- On the light cone only the two circular polarizations survive. -/
theorem massless (E p : ℝ) (h : E ^ 2 = p ^ 2) :
    finrank ℂ (LinearMap.range (readout E p)) = 2 := by
  have image : readout E p = (LinearMap.inl ℂ Polarization ℂ).comp
      (LinearMap.fst ℂ Polarization ℂ) := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    rw [spectrum, h, sub_self]
    simp
  rw [image, LinearMap.range_comp, LinearMap.range_eq_top.mpr LinearMap.fst_surjective,
    Submodule.map_top, LinearMap.finrank_range_of_inj LinearMap.inl_injective]
  simp [Photon.Polarization, Module.finrank_prod]

end

end ToE.StandardModel.Particle.Vector
