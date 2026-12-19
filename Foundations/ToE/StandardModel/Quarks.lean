module

public import ToE.StandardModel.Particles.Color
public import ToE.StandardModel.Particles.Matter

/-!
# Up, charm, top and down, strange, bottom

The two doublet positions use all three generation axes. Color and anticolor
are internal labels of the free quark fields. Confinement prevents treating
these as observable isolated asymptotic particles. Quark mass parameters
must be interpreted at a specified scale and in a specified scheme.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Quark

open Constants Photon

/-- The upper and lower positions in one quark doublet. -/
inductive Row where
  /-- Up-type. -/
  | upper
  /-- Down-type. -/
  | lower
  deriving DecidableEq

/-- The doublet position and generation specify a flavor. -/
abbrev Flavor := Row × Generation

/-- First upper member. -/
def up : Flavor := (.upper, .first)
/-- Second upper member. -/
def charm : Flavor := (.upper, .second)
/-- Third upper member. -/
def top : Flavor := (.upper, .third)
/-- First lower member. -/
def down : Flavor := (.lower, .first)
/-- Second lower member. -/
def strange : Flavor := (.lower, .second)
/-- Third lower member. -/
def bottom : Flavor := (.lower, .third)

/-- These six names exhaust the two rows. -/
theorem flavors (f : Flavor) : f = up ∨ f = charm ∨ f = top ∨
    f = down ∨ f = strange ∨ f = bottom := by
  rcases f with ⟨r, g⟩
  cases r <;> cases g <;> decide

/-- Combine the two spectral tables without adding a color-dependent parameter. -/
def sector : Row → Sector
  | .upper => .up
  | .lower => .down

/-- The dual index carries the opposite additive numbers. -/
abbrev Index := Color ⊕ Anticolor

/-- Exchange fundamental and dual color labels. -/
def dual : Index → Index
  | .inl i => .inr (Color.anti i)
  | .inr i => .inl (Color.anti.symm i)

/-- The relative sign is fixed by the color representation. -/
def anti : Index → Bool := Sum.elim (fun _ => false) (fun _ => true)

/-- Internal labels at a given momentum. -/
abbrev Label := Flavor × Index × Direction

/-- All colors of a fixed flavor share the same mass. -/
noncomputable def mass (s : Spectrum) (q : Label) : ℝ := s.mass (sector q.1.1) q.1.2

/-- Compare the state with its inverse clock in the dual representation. -/
def partner (q : Label) : Label :=
  (q.1, dual q.2.1, (Orientation.mk (anti q.2.1) q.2.2).partner.turn)

theorem reversal : ∀ l : Label, partner (partner l) = l :=
  fun ⟨_, i, d⟩ => by cases i <;> cases d <;> rfl

/-- Read the weights of the trial doublet. -/
def weight : Row → ℚ
  | .upper => Charge.upQuark
  | .lower => Charge.downQuark

/-- Electric charge derived from the two doublet weights. -/
def charge (q : Label) : ℚ :=
  signed (anti q.2.1) (weight q.1.1)

/-- Normalize a baryon number unit over the three color labels. -/
def baryon (q : Label) : ℚ := signed (anti q.2.1) (1 / Fintype.card Color)

/-- Reversing the label reverses both additive numbers at every mass and momentum. -/
theorem reverse_values (s : Spectrum) (q : Label) :
    charge (partner q) = -charge q ∧ baryon (partner q) = -baryon q ∧
      mass s (partner q) = mass s q ∧ Spin.half (partner q).2.2 = -Spin.half q.2.2 := by
  have h : anti (dual q.2.1) = !anti q.2.1 := by cases q.2.1 <;> rfl
  refine ⟨?_, ?_, rfl, (Orientation.mk (anti q.2.1) q.2.2).spin_reversal⟩
  · simp only [charge, partner, h, signed_reverse]
  · simp only [baryon, partner, h, signed_reverse]

/-- Each color contributes the same charges. -/
theorem weights (g : Generation) (i : Color) (d : Direction) :
    charge ((.upper, g), .inl i, d) = 2 / 3 ∧
    charge ((.lower, g), .inl i, d) = -1 / 3 ∧
    baryon ((.upper, g), .inl i, d) = 1 / 3 ∧ baryon ((.lower, g), .inl i, d) = 1 / 3 := by
  simp [charge, weight, baryon, anti, signed_particle, Charge.values.2.2.1, Charge.values.2.2.2]

/-- Color can distinguish two modes even when momentum, flavor and spin coincide. -/
theorem color_exclusion (f : Flavor) (i j : Color) (d : Direction) :
    (∃ pair : Label → Label → ℂ, Statistics.Exchange pair (-1) ∧
      pair (f, .inl i, d) (f, .inl j, d) ≠ 0) ↔ i ≠ j := by
  rw [Statistics.allowed_iff]
  simp

/-- For a fixed signed momentum, the same free spinor equation tests any color. -/
theorem free_iff (s : Spectrum) (q : Label) (f : Flow) :
    (∃ L R : ℂ, (L ≠ 0 ∨ R ≠ 0) ∧ Spinor.Dirac q.2.2 f.rate f.net (mass s q) L R) ↔
      f.rest = mass s q :=
  spinor_iff f q.2.2 (s.mass_pos _ _).le

end ToE.StandardModel.Particle.Quark
