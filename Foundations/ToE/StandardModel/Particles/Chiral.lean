module

public import ToE.StandardModel.Particles

/-!
# Weak weights of the fermion fields

Assume the minimal left doublets and right singlets and use Q = T₃ + Y.
Conjugate components have opposite chirality. These are components of fields,
independent of the spin projection of a massive mode. Each doublet's
hypercharge will follow from its baryon and lepton numbers.
-/

@[expose] public section

namespace ToE.StandardModel.Particle

/-- The minimal spectrum contains no neutrino singlet. -/
inductive Chiral where
  /-- A left doublet member or its right conjugate. -/
  | doublet (f : Fermion)
  /-- The remaining charged lepton component. -/
  | leptonSinglet (l : ChargedLepton.Label)
  /-- The remaining quark component. -/
  | quarkSinglet (q : Quark.Label)

namespace Chiral

/-- Forget the weak representation. -/
def mode : Chiral → Fermion
  | .doublet f => f
  | .leptonSinglet l => .charged l
  | .quarkSinglet q => .quark q

/-- Use the same partner as the underlying fermion. -/
def partner : Chiral → Chiral
  | .doublet f => .doublet f.partner
  | .leptonSinglet l => .leptonSinglet (ChargedLepton.partner l)
  | .quarkSinglet q => .quarkSinglet (Quark.partner q)

/-- Left-handed particles occupy doublets. Conjugation interchanges chiralities. -/
def left : Chiral → Bool
  | .doublet (.neutrino _ anti) => !anti
  | .doublet (.charged l) => !l.2.anti
  | .doublet (.quark q) => !Quark.anti q.2.1
  | .leptonSinglet l => l.2.anti
  | .quarkSinglet q => Quark.anti q.2.1

/-- Conjugate field components belong to the opposite chirality. -/
theorem reverse_chirality (x : Chiral) : x.partner.left = !x.left := by
  rcases x with (l | ⟨g, anti⟩ | ⟨f, i, d⟩) | l | ⟨f, i, d⟩ <;> first | rfl | cases i <;> rfl

/-- Third component of weak isospin. The two rows carry opposite half weights. -/
def third : Chiral → ℚ
  | .doublet (.neutrino _ anti) => signed anti (1 / 2)
  | .doublet (.charged l) => signed l.2.anti (-1 / 2)
  | .doublet (.quark q) =>
    signed (Quark.anti q.2.1) (match q.1.1 with | .upper => 1 / 2 | .lower => -1 / 2)
  | .leptonSinglet _ | .quarkSinglet _ => 0

/-- Subtracting the weak weight from the measured electric weight fixes Y. -/
def hypercharge (x : Chiral) : ℚ := x.mode.numbers.1 - x.third

/-- Both rows give Y = (B − L) / 2 for every generation and color, with
the opposite result for the conjugate. -/
theorem doublet_weight (f : Fermion) :
    (doublet f).hypercharge = (f.numbers.2.2 - f.numbers.2.1) / 2 := by
  obtain ⟨nu, lepton, up, down⟩ := Charge.values
  rcases f with l | ⟨g, anti⟩ | ⟨⟨row, g⟩, i, d⟩
  · simp [hypercharge, third, mode, Fermion.numbers, ChargedLepton.charge,
      ChargedLepton.number, lepton, signed]
    ring
  · simp [hypercharge, third, mode, Fermion.numbers, nu, signed]
    ring
  · cases row <;> simp [hypercharge, third, mode, Fermion.numbers, Quark.charge,
      Quark.weight, Quark.baryon, up, down, signed] <;> ring

/-- Singlet hypercharges coincide with their electric weights. -/
theorem singlet_weights (l : ChargedLepton.Label) (q : Quark.Label) :
    (leptonSinglet l).hypercharge = ChargedLepton.charge l ∧
    (quarkSinglet q).hypercharge = Quark.charge q := by
  simp [hypercharge, third, mode, Fermion.numbers]

/-- Conjugation reverses both weak weights, including the neutral neutrino's. -/
theorem reverse_weights (x : Chiral) :
    x.partner.third = -x.third ∧ x.partner.hypercharge = -x.hypercharge := by
  have dual (i : Quark.Index) : Quark.anti (Quark.dual i) = !Quark.anti i := by
    cases i <;> rfl
  rcases x with (l | ⟨g, anti⟩ | q) | l | q <;>
    simp [hypercharge, partner, mode, third, Fermion.partner, Fermion.numbers,
      ChargedLepton.partner, ChargedLepton.charge, Orientation.partner, Quark.partner,
      Quark.charge, dual, signed_reverse, Charge.neutrino] <;> ring

end Chiral

end ToE.StandardModel.Particle
