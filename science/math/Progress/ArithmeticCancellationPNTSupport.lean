/-
Adapted from PrimeNumberTheoremAnd, Apache-2.0, by Alex Kontorovich and contributors.
Upstream baseline: c39a751132c88b6e8080b74c74023fd95b3d8be0.
Source: PrimeNumberTheoremAnd/Erdos970/Mathlib/Algebra/Notation/Support.lean
This is a previously adapted local namespaced source, not upstream verbatim.
Source SHA256: cae01d85a685b04574a3e7e973493583bdbde5d3fabd2b4dab07f88df49a00f1
Integration changes: import paths; Wiener/Consequences truncated after the needed theorem.
-/
import Mathlib.Algebra.Notation.Support

namespace Erdos970

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : _root_.Function.support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : _root_.Function.support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function

end Erdos970

#print axioms Erdos970.Function.support_id
