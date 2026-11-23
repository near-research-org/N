prelude
import Axioms

set_option autoImplicit false

namespace FTM

open scoped FTM.Notation

universe u

inductive Theorems : {α : Type u} → Spin α → Prop where
  | axioms {α : Type u} (spin : Spin α) (proof : Axioms spin) :
      Theorems spin
  | spin {α β : Type u} [DecidableEq α] {a : Spin α} {b : Spin β}
      (left : Theorems a) (right : Theorems b) (origin : α) :
      Theorems (a.together b origin)
  | isomorphism {α β : Type u} {s : Spin α} {t : Spin β}
      (iso : s ≅ t) (proof : Theorems s) :
      Theorems t

end FTM
