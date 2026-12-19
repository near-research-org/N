module

public import ToE.StandardModel.Photon.Clock
import Mathlib.Tactic.Linarith

/-!
# Electric charge on the signed memory

An odd conserved reading vanishes at a memory fixed by reversal.
On a memory carrying one Planck modifier,
a conserved reading odd under reversal has exactly one free scale along
the clock orbit. The second part takes the Standard Model doublets, their
unit spacing, a neutral neutrino and cancellation of the generation trace
as inputs. It solves for the charge ratios in units of positive elementary
charge. The absolute scale and the number of colors remain independent inputs.

For the color dependence see U.-J. Wiese, The Standard Model of Particle
Physics, section 5.9, Electric Charges of Quarks and Baryons.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Charge

open Constants Photon Photon.Modifier

/-- Assign an arbitrary scale to the stored sign, independent of the phase. -/
noncomputable def reading (scale : ℝ) (s : PProd Modifier Phase) : ℝ :=
  coordinate s.1 * scale

/-- Every scale satisfies the same two tick laws, in either direction. -/
theorem conserved (d : Direction) (scale : ℝ) :
    SignedConserved d Photon.opposite (reading scale) := by
  refine ⟨fun _ => rfl, fun m _ => ?_⟩
  cases m <;> simp [reading, coordinate, Photon.opposite]

/-- A half-turn removes the clock component of a sign reversal. -/
theorem memory_reverse {d : Direction} {read : PProd Modifier Phase → ℝ}
    (law : SignedConserved d Photon.opposite read) (m : Modifier) (p : Phase) :
    read ⟨Photon.opposite m, p⟩ = -read ⟨m, p⟩ := by
  have h := law.2 m p
  rw [← half_turn d] at h
  exact (law.1 ⟨Photon.opposite m, p⟩).symm.trans
    ((law.1 ⟨Photon.opposite m, d.turn p⟩).symm.trans h)

/-- One calibration at θ fixes the charge on every reachable tick. -/
theorem calibrated {d : Direction} {read : PProd Modifier Phase → ℝ}
    (law : SignedConserved d Photon.opposite read) (m : Modifier) (n : ℕ) :
    read ⟨m, atTick d n⟩ = reading (read ⟨θ, start⟩) ⟨m, atTick d n⟩ := by
  induction n with
  | zero =>
    cases m
    · simp [atTick, reading, coordinate]
    · simpa [atTick, reading, coordinate] using law.zero (m := π) rfl start
    · simpa [atTick, reading, coordinate, Photon.opposite] using memory_reverse law θ start
  | succ n ih =>
    rw [atTick, Function.iterate_succ_apply']
    exact (law.1 ⟨m, atTick d n⟩).trans ih

/-! ## One generation -/

/-- The assumed lepton and quark doublet spacing and vanishing charge trace.
Each color contributes the same quark doublet. -/
def Fits (colors : ℕ) (nu lepton up down : ℚ) : Prop :=
  nu = 0 ∧ nu - lepton = 1 ∧ up - down = 1 ∧
    nu + lepton + colors * (up + down) = 0

/-- For any positive color count the constraints have exactly one solution. -/
theorem fits_iff {colors : ℕ} (positive : 0 < colors) (nu lepton up down : ℚ) :
    Fits colors nu lepton up down ↔
      nu = 0 ∧ lepton = -1 ∧ up = (1 + 1 / (colors : ℚ)) / 2 ∧
        down = (1 / (colors : ℚ) - 1) / 2 := by
  have nz : (colors : ℚ) ≠ 0 := by positivity
  constructor
  · rintro ⟨neutral, leptons, quarks, trace⟩
    have total : up + down = 1 / (colors : ℚ) := (eq_div_iff nz).mpr (by linarith)
    exact ⟨neutral, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, by norm_num, by ring, ?_⟩
    have h := (div_mul_cancel₀ (1 : ℚ) nz)
    linarith

/-- Neutrino charge fixed by the neutral entry in the lepton doublet. -/
def neutrino : ℚ := 0

/-- The lower lepton component lies one unit below the upper. -/
def chargedLepton : ℚ := neutrino - 1

/-- Upper quark weight for three colors. -/
def upQuark : ℚ := (1 + 1 / 3) / 2

/-- Lower quark weight for three colors. -/
def downQuark : ℚ := (1 / 3 - 1) / 2

/-- Electric reversal of any charge ratio. -/
def opposite (q : ℚ) : ℚ := -q

/-- Two reversals recover the original charge. -/
theorem opposite_twice (q : ℚ) : opposite (opposite q) = q := neg_neg q

/-- Charge reversal fixes exactly the electrically neutral entries. -/
theorem opposite_fixed (q : ℚ) : opposite q = q ↔ q = 0 := by
  unfold opposite
  constructor <;> intro h <;> linarith

/-- Three colors uniquely select both charge doublets. -/
theorem three_colors (nu lepton up down : ℚ) :
    Fits 3 nu lepton up down ↔
      nu = neutrino ∧ lepton = chargedLepton ∧ up = upQuark ∧ down = downQuark := by
  rw [fits_iff (by decide : 0 < 3)]
  norm_num [chargedLepton, neutrino, upQuark, downQuark]

/-- Conversely the observed fractional weights recover the color multiplicity. -/
theorem color_count (colors : ℕ) :
    Fits colors 0 (-1) (2 / 3) (-1 / 3) ↔ colors = 3 := by
  constructor
  · intro h
    have eq : (colors : ℚ) = 3 := by linarith [h.2.2.2]
    exact_mod_cast eq
  · rintro rfl
    norm_num [Fits]

/-- The positive weak vector carries the raising weight of a doublet. -/
def wPlus : ℚ := neutrino - chargedLepton

/-- The negative weak vector carries the lowering weight. -/
def wMinus : ℚ := opposite wPlus

/-- An electrically self-conjugate boson has the fixed weight of reversal. -/
def neutralBoson : ℚ := 0

/-- The same raising and lowering weights occur in the quark doublet. -/
theorem vector_weights :
    wPlus = upQuark - downQuark ∧ wMinus = downQuark - upQuark ∧
      wPlus = 1 ∧ wMinus = -1 ∧ opposite neutralBoson = neutralBoson := by
  norm_num [wPlus, wMinus, opposite, chargedLepton, neutrino, upQuark, downQuark, neutralBoson]

/-- Exact charges in units of positive elementary charge. -/
theorem values :
    neutrino = 0 ∧ chargedLepton = -1 ∧ upQuark = 2 / 3 ∧ downQuark = -1 / 3 := by
  norm_num [neutrino, chargedLepton, upQuark, downQuark]

/-- A ratio from the doublets fixes a conserved signed reading once the
elementary charge is supplied. The unit may be expressed in either convention. -/
theorem realize (q : ℚ) (unitCharge : ℝ) :
    ∃ read, (∀ d, SignedConserved d Photon.opposite read) ∧
      ∀ p, read ⟨θ, p⟩ = q * unitCharge ∧ read ⟨π, p⟩ = 0 ∧
        read ⟨τ, p⟩ = opposite q * unitCharge := by
  refine ⟨reading (q * unitCharge), fun d => conserved d _, fun p => ?_⟩
  simp [reading, coordinate, opposite]

/-! ## Weak quantum numbers of the chiral fields

Use Q = T₃ + Y, so an upper member has T₃ = 1/2. A common hypercharge
for each left doublet is equivalent to unit electric spacing. For a right
singlet T₃ is zero, so its hypercharge is its electric weight.
-/

/-- Recover both members of a doublet from a single hypercharge. -/
theorem doublet (upper lower : ℚ) :
    (∃! y : ℚ, upper = 1 / 2 + y ∧ lower = -1 / 2 + y) ↔ upper - lower = 1 := by
  constructor
  · rintro ⟨y, ⟨h, k⟩, _⟩
    linarith
  · intro spacing
    refine ⟨upper - 1 / 2, ⟨by ring, by linarith⟩, ?_⟩
    rintro y ⟨h, _⟩
    linarith

/-- Hypercharge of a left doublet, obtained by averaging away weak isospin. -/
def hypercharge (upper lower : ℚ) : ℚ := (upper + lower) / 2

/-- Recover the two left hypercharges and their cancellation with color multiplicity.
For the minimal matter fields the corresponding cubic trace also cancels. -/
theorem chiral_trace :
    let l := hypercharge neutrino chargedLepton
    let q := hypercharge upQuark downQuark
    l = -1 / 2 ∧ q = 1 / 6 ∧ l + 3 * q = 0 ∧
      2 * l ^ 3 + 6 * q ^ 3 = chargedLepton ^ 3 + 3 * (upQuark ^ 3 + downQuark ^ 3) := by
  norm_num [hypercharge, neutrino, chargedLepton, upQuark, downQuark]

/-- With three colors, two left doublets and no right neutrino, require
the left and right hypercharge traces to agree at powers one and three.
These are additional representation constraints. They suffice even if
neutrino neutrality and the electric trace in Fits are both left open. -/
theorem from_traces (nu lepton up down : ℚ)
    (lepton_gap : nu - lepton = 1) (quark_gap : up - down = 1)
    (linear : 2 * hypercharge nu lepton + 6 * hypercharge up down =
      lepton + 3 * (up + down))
    (cubic : 2 * hypercharge nu lepton ^ 3 + 6 * hypercharge up down ^ 3 =
      lepton ^ 3 + 3 * (up ^ 3 + down ^ 3)) :
    nu = neutrino ∧ lepton = chargedLepton ∧ up = upQuark ∧ down = downQuark := by
  apply (three_colors nu lepton up down).mp
  unfold hypercharge at linear cubic
  have hn : nu = 0 := by linarith only [linear]
  refine ⟨hn, lepton_gap, quark_gap, ?_⟩
  rw [hn, show lepton = -1 by linarith, show up = down + 1 by linarith] at cubic ⊢
  norm_num
  linarith only [cubic]

end ToE.StandardModel.Particle.Charge
