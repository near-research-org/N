prelude
import Compiler
import Prime

noncomputable section

namespace N

syntax (name := mathspaceHeader) "mathspace " ident : command

@[macro mathspaceHeader] meta def expandMathspace : Lean.Macro := fun stx =>
  let name : Lean.TSyntax (.cons `ident .nil) := ⟨stx.arg 1⟩
  Bind.bind `(noncomputable section) fun sectionCmd =>
    Bind.bind `(namespace $name:ident) fun namespaceCmd =>
      Pure.pure (Lean.Syntax.node2 .none `null sectionCmd.raw namespaceCmd.raw)

syntax (name := enumeratePolarity) "enumerate " ident ":"
  ppIndent(ppLine linebreak colGt withPosition("+" ppLine colEq "·" ppLine colEq "−")) : command

set_option hygiene false in
@[macro enumeratePolarity] meta def expandPolarity : Lean.Macro := fun stx =>
  let ty : Lean.TSyntax (.cons `ident .nil) := ⟨stx.arg 1⟩
  Bind.bind `(inductive $ty:ident where
    | positive
    | neutral
    | negative)
    (fun out => Pure.pure out.raw)

syntax (name := generateEnergy) "generate " ident ":"
  ppIndent(ppLine linebreak colGt withPosition(num ppLine colEq ident " × " &"p")) : command

set_option hygiene false in
@[macro generateEnergy] meta def expandEnergy : Lean.Macro := fun stx =>
  let ty : Lean.TSyntax (.cons `ident .nil) := ⟨stx.arg 1⟩
  let base := (stx.arg 3).arg 0
  let factor := stx.arg 4
  (base.tokenName.beq (.mkStr1 "1")).casesOn
    (fun _ s => .error (.error base "expected 1") s)
    ((factor.tokenName.beq ty.raw.tokenName).casesOn
      (fun _ s => .error (.error factor "expected the name of the type being constructed") s)
      (Bind.bind `(inductive $ty:ident where
        | unit
        | mul (energy : $ty:ident) (p : Nat) (prime : N.IsPrime p))
        (fun out => Pure.pure out.raw)))

end N
