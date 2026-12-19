module

public import ToE.StandardModel.Photon.Isolated
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Example of bosonic occupation

Photon.Clock derives the possible exchange weights before choosing a representation.
Here commutative polynomials select the symmetric case. Each variable labels a
directed mode. Powers count repeated occupations in the unnormalized basis.
-/

@[expose] public section

namespace ToE.StandardModel.Photon.Fock

open MvPolynomial Constants

noncomputable section

/-- Finite superpositions of occupations on a fixed ray. -/
abbrev State := MvPolynomial Mode ℂ

/-- Create one copy of a mode. The vacuum is the constant polynomial 1. -/
def create (m : Mode) (s : State) : State := X m * s

/-- Remove one copy, counting all the ways it could be removed. -/
def annihilate (m : Mode) (s : State) : State := pderiv m s

/-- Creation in either order gives the same state, with no sign change. -/
theorem create_commute (a b : Mode) (s : State) :
    create a (create b s) = create b (create a s) :=
  mul_left_comm _ _ _

/-- The commutator of annihilation and creation on the same mode is the identity. -/
theorem same_mode (a : Mode) (s : State) :
    annihilate a (create a s) = s + create a (annihilate a s) := by
  simp [annihilate, create, add_comm]

/-- Removing a different mode commutes with creation. -/
theorem independent {a b : Mode} (distinct : b ≠ a) (s : State) :
    annihilate a (create b s) = create b (annihilate a s) := by
  simp [annihilate, create, pderiv_X_of_ne distinct]

/-- Read a list of mode labels by removing them and taking the vacuum coefficient. -/
def amplitude (s : State) (modes : List Mode) : ℂ :=
  constantCoeff (modes.foldr annihilate s)

/-- Permuting any number of labels leaves the amplitude unchanged. -/
theorem exchange (s : State) {xs ys : List Mode} (perm : xs.Perm ys) :
    amplitude s xs = amplitude s ys := by
  have remove : xs.foldr annihilate s = ys.foldr annihilate s := by
    induction perm with
    | nil => rfl
    | cons x _ ih => exact congrArg (annihilate x) ih
    | swap x y tail => exact pderiv_comm y x (tail.foldr annihilate s)
    | trans _ _ first second => exact first.trans second
  exact congrArg (fun t : State => constantCoeff t) remove

/-- A pair of distinct modes has one matching removal order for each ordered readout. -/
theorem distinct_pair {a b : Mode} (distinct : b ≠ a) :
    amplitude (create a (create b 1)) [a, b] = 1 := by
  simp [amplitude, annihilate, create, pderiv_X_of_ne distinct.symm]

/-- Two copies in the same mode give two contributions with the same sign. -/
theorem same_pair (a : Mode) : amplitude (create a (create a 1)) [a, a] = 2 := by
  simp [amplitude, annihilate, create, ← one_add_one_eq_two]

/-- Read the occupied modes through one transverse component at a given tick. -/
def sample (component : Polarization → ℂ) (tick : ℕ) (s : State) : ℂ :=
  eval (fun m : Mode => component (m.amplitude tick)) s

/-- At every tick some transverse component survives any finite repetition. -/
theorem occupation_visible (a : Mode) (n tick : ℕ) :
    sample Prod.fst tick (X a ^ n) ≠ 0 ∨ sample Prod.snd tick (X a ^ n) ≠ 0 := by
  have nz := a.amplitude_ne_zero tick
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, not_and_or, Ne] at nz
  rcases nz with first | second
  · left
    simpa [sample] using pow_ne_zero n first
  · right
    simpa [sample] using pow_ne_zero n second

/-- Every finite occupation of a single mode gives a nonzero state. -/
theorem occupation_ne_zero (a : Mode) (n : ℕ) : (X a : State) ^ n ≠ 0 := by
  intro h
  have visible := occupation_visible a n 0
  rw [h] at visible
  simp [sample] at visible

/-- The free energy carried by the copies occupying one mode. -/
def modeEnergy (u : Units) (a : Mode) (s : State) : State :=
  (a.energy u : ℂ) • create a (annihilate a s)

/-- Creating one more copy raises that mode's energy by its Planck energy multiple. -/
theorem energy_step (u : Units) (a : Mode) (s : State) :
    modeEnergy u a (create a s) =
      create a (modeEnergy u a s) + (a.energy u : ℂ) • create a s := by
  rw [modeEnergy, same_mode, modeEnergy]
  simp [create, mul_add, smul_add, add_comm]

end

end ToE.StandardModel.Photon.Fock
