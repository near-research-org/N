import ToN

/-!
# Why the colours repeat

The sign rows live in HurwitzMatter. The operations below act on those
rows. They describe algebraic symmetries, independent of the table's
display order or any proposal for dynamics in time.
-/
namespace ToN.RowCycles
open Particle.Charge FTN.Hamilton
open HurwitzMatter (encode chargeAxis)
open HurwitzFamily (permute)
attribute [local instance] ToN.Time.Glider.phaseDecEq
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

local instance {P : State → Prop} [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (∀ h r g b, P ⟨h,r,g,b⟩)
    ⟨fun f ⟨h,r,g,b⟩ => f h r g b, fun f h r g b => f ⟨h,r,g,b⟩⟩

-- One cyclic permutation of the imaginary signs, followed by the weak
-- partner operation. The composite is a proposed way to traverse the rows.
def visit (s : State) := partner (permute s)

theorem cycles : ∀ s,
    permute (partner s) = partner (permute s) ∧
    permute (permute (permute s)) = s ∧
    (permute s = s ↔ colour s = (false,false)) ∧
    visit (visit (visit s)) = partner s ∧
    visit (visit (visit (visit (visit (visit s))))) = s ∧
    visit s ≠ s ∧
    (visit (visit s) = s ↔ colour s = (false,false)) := by decide

-- Use each row itself to act by quaternion conjugation. The input and
-- rotor are doubled, so the result is four times the doubled output.
def turn4 (s t : State) :=
  mul (mul (encode s) (encode t)) (conj (encode s))

theorem rowRotors : ∀ t,
    turn4 empty t = scale 4 (encode (permute t)) ∧
    turn4 (anti empty) t = scale 4 (encode (permute t)) ∧
    turn4 (partner empty) t = scale 4 (encode (permute (permute t))) ∧
    turn4 (anti (partner empty)) t = scale 4 (encode (permute (permute t))) := by decide

-- HurwitzMatter.chargeProjection reads 2 * thirds t on encode t.
-- Compare the two projections at identical scale without division.
theorem chargeSymmetry : ∀ s,
    (∀ t, dot chargeAxis (turn4 s t) = dot chargeAxis (scale 4 (encode t))) ↔
    (s = empty ∨ s = partner empty ∨ s = anti empty ∨ s = anti (partner empty)) := by decide

theorem fixedRows : ∀ s,
    (∀ t, dot chargeAxis (turn4 s t) = dot chargeAxis (scale 4 (encode t))) ↔
    permute s = s := by decide

#print axioms cycles
#print axioms rowRotors
#print axioms chargeSymmetry
#print axioms fixedRows
end ToN.RowCycles
