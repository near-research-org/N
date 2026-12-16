prelude
import Compiler

noncomputable section

namespace ToN

syntax (name := constructAngle) "construct " ident "(" ident ")" " where"
  "|" num "|" ident "/" num "|" ident "+" &"π" : command

private meta def requireToken (token : Lean.Syntax) (expected : Lean.Name)
    (message : String) (next : Lean.MacroM Lean.Syntax) : Lean.MacroM Lean.Syntax :=
  (token.tokenName.beq expected).casesOn (fun _ s => .error (.error token message) s) next

set_option hygiene false in
@[macro constructAngle] meta def expandAngle : Lean.Macro := fun stx =>
  let ty : Lean.TSyntax (.cons `ident .nil) := ⟨stx.arg 1⟩
  let var := (stx.arg 3).tokenName
  requireToken ((stx.arg 7).arg 0) (.mkStr1 "0") "expected 0" (
  requireToken (stx.arg 9) var "expected the bound angle" (
  requireToken ((stx.arg 11).arg 0) (.mkStr1 "2") "expected 2" (
  requireToken (stx.arg 13) var "expected the bound angle" (
    Bind.bind `(inductive $ty:ident where
      | zero
      | half (angle : $ty:ident)
      | opposite (angle : $ty:ident))
      (fun out => Pure.pure out.raw)))))

end ToN
