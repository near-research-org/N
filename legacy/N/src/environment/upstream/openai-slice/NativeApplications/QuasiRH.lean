import Frontier.ZeroBridges
import OAI.NumberTheory.DirichletL.Nonvanishing

/-!
The actual pinned upstream zero-free theorem applied to the native completed
winding. The comparator challenge file with a placeholder proof is not imported.
-/
namespace Frontier.OpenAI
open ProofConstruction AllSyntax RHSerialization.Native ZeroBridges
noncomputable section

def sevenEighths (z : ℂ) : Construction z :=
  ⟨ofExpr (RationalNormalization.reify (7/8)), (7/8 : ℚ),
    legacy_derivation (RationalNormalization.reify_derives (7/8) z)⟩

theorem sevenEighths_value (z : ℂ) : (sevenEighths z).value.re = 7 / 8 := by
  norm_num [sevenEighths]

/-- The certified completed winding cannot be null in this portion of the strip. -/
theorem quasiRH_native {z : ℂ} (hs : (sevenEighths z).value.re < z.re)
    (hlt : z.re < 1) : ¬ NativeNull z := by
  rw [sevenEighths_value] at hs
  exact native_nonnull_of_zero_free (by linarith) hlt
    (OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs)

theorem native_zeros_re_le_seven_eighths {z : ℂ} (hpos : 0 < z.re)
    (hlt : z.re < 1) (hnull : NativeNull z) : z.re ≤ (sevenEighths z).value.re := by
  by_contra h
  exact quasiRH_native (lt_of_not_ge h) hlt hnull

#print axioms quasiRH_native
#print axioms native_zeros_re_le_seven_eighths

end
end Frontier.OpenAI
