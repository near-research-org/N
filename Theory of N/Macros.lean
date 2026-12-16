prelude
import Compiler

noncomputable section

namespace N

syntax (name := mathspaceHeader) "mathspace " ident : command

@[macro mathspaceHeader] meta def expandMathspace : Lean.Macro := fun stx =>
  let name : Lean.TSyntax (.cons `ident .nil) := ⟨stx.arg 1⟩
  Bind.bind `(noncomputable section) fun sectionCmd =>
    Bind.bind `(namespace $name:ident) fun namespaceCmd =>
      Pure.pure (Lean.Syntax.node2 .none `null sectionCmd.raw namespaceCmd.raw)

syntax polarityCases := withPosition("+" ppLine colEq "·" ppLine colEq "−")
syntax (name := enumeratePolarity) "enumerate " ident
  ppIndent(ppLine linebreak colGt polarityCases) : command
syntax (name := enumeratePolarityAs) "enumerate " ident " as " ident
  ppIndent(ppLine linebreak colGt polarityCases) : command

set_option hygiene false in
@[macro enumeratePolarity] meta def expandPolarity : Lean.Macro := fun stx =>
  let ty := Lean.TSyntax.mk `ident (stx.arg 1)
  Bind.bind `(inductive $ty:ident where
    | positive
    | neutral
    | negative)
    (fun out => Pure.pure out.raw)

@[macro enumeratePolarityAs] meta def expandPolarityAs : Lean.Macro := fun stx =>
  let ty := Lean.TSyntax.mk `ident (stx.arg 1)
  let symbol := Lean.TSyntax.mk `ident (stx.arg 3)
  Bind.bind (expandPolarity stx) fun decl =>
    Bind.bind `(def $symbol:ident := $ty:ident) fun aliasCmd =>
      Pure.pure (Lean.Syntax.node2 .none `null decl aliasCmd.raw)

private meta def polarityCell : Lean.ParserDescr :=
  let alt := Lean.ParserDescr.binary `orelse
  alt (.symbol "+") (alt (.symbol "·") (.symbol "−"))

syntax polarityRow := withPosition(polarityCell polarityCell)
syntax polarityRows := withPosition(polarityRow ppLine colEq polarityRow ppLine colEq polarityRow)
syntax (name := dynamizeAs) "dynamize " ident " as " ident
  ppIndent(ppLine linebreak colGt polarityRows) : command

set_option hygiene false in
private meta def polarityResult (rows : Lean.Syntax) (input : Lean.Name) :
    Lean.MacroM (Lean.TSyntax (.cons `term .nil)) :=
  let lookup (row : Lean.Syntax) (fallback : Lean.Name) : Lean.Name :=
    ((row.arg 0).tokenName.beq input).casesOn fallback (row.arg 1).tokenName
  let out := lookup (rows.arg 0) (lookup (rows.arg 1) (lookup (rows.arg 2) .anonymous))
  let missing : Lean.MacroM (Lean.TSyntax (.cons `term .nil)) :=
    fun _ s => .error (.error rows "expected one row for each input polarity") s
  let pos := (out.beq (.mkStr1 "+")).casesOn missing `(.positive)
  let mid := (out.beq (.mkStr1 "·")).casesOn pos `(.neutral)
  (out.beq (.mkStr1 "−")).casesOn mid `(.negative)

set_option hygiene false in
@[macro dynamizeAs] meta def expandDynamizeAs : Lean.Macro := fun stx =>
  let name := Lean.TSyntax.mk `ident (stx.arg 1)
  let symbol := Lean.TSyntax.mk `ident (stx.arg 3)
  let result := polarityResult (stx.arg 4)
  Bind.bind (result (.mkStr1 "+")) fun pos =>
    Bind.bind (result (.mkStr1 "·")) fun mid =>
      Bind.bind (result (.mkStr1 "−")) fun neg =>
        Bind.bind `(def $name:ident (p : _root_.N.Polarity) : _root_.N.Polarity :=
          p.recOn (motive := fun _ => _root_.N.Polarity) $pos $mid $neg) fun decl =>
          Bind.bind `(def $symbol:ident := $name:ident) fun aliasCmd =>
            Pure.pure (Lean.Syntax.node2 .none `null decl.raw aliasCmd.raw)

private meta def groupKeyword : Lean.ParserDescr :=
  .nonReservedSymbol "group " true

syntax (name := groupSpace) groupKeyword ident " into " ident " as " "▦" : command

set_option hygiene false in
@[macro groupSpace] meta def expandGroupSpace : Lean.Macro := fun stx =>
  let value := Lean.TSyntax.mk `ident (stx.arg 1)
  let space := Lean.TSyntax.mk `ident (stx.arg 3)
  Bind.bind `(def $space:ident (Axis : Type) := Axis → Axis → Axis → $value:ident) fun decl =>
    Bind.bind `(def «▦» := $space:ident) fun aliasCmd =>
      Pure.pure (Lean.Syntax.node2 .none `null decl.raw aliasCmd.raw)

syntax (name := spaceSymbol) "▦" : term

set_option hygiene false in
@[macro spaceSymbol] meta def expandSpaceSymbol : Lean.Macro := fun _ =>
  Bind.bind `(_root_.N.«▦») fun out => Pure.pure out.raw

syntax (name := groupDecl) groupKeyword ident " with " "⟪ " "⟫"
  ppIndent(ppLine linebreak colGt term) : command

set_option hygiene false in
@[macro groupDecl] meta def expandGroup : Lean.Macro := fun stx =>
  let ty := Lean.TSyntax.mk `ident (stx.arg 1)
  let body := Lean.TSyntax.mk `term (stx.arg 5)
  Bind.bind `(def group : ($ty:ident → $ty:ident → Bool → $ty:ident) →
      $ty:ident → $ty:ident → Nat → Bool → $ty:ident := $body)
    (fun out => Pure.pure out.raw)

private meta def groupOperand : Lean.ParserDescr :=
  let alt := Lean.ParserDescr.binary `orelse
  alt (.symbol "+") (alt (.symbol "·") (alt (.symbol "−") (.cat `term 0)))

syntax (name := groupTerm) "⟪" groupOperand ", " groupOperand "⟫" : term

set_option hygiene false in
private meta def expandOperand (operand : Lean.Syntax) : Lean.MacroM (Lean.TSyntax (.cons `term .nil)) :=
  let sym := operand.tokenName
  let raw := Pure.pure (Lean.TSyntax.mk `term operand)
  let pos := (sym.beq (.mkStr1 "+")).casesOn raw `(_root_.N.Polarity.positive)
  let mid := (sym.beq (.mkStr1 "·")).casesOn pos `(_root_.N.Polarity.neutral)
  (sym.beq (.mkStr1 "−")).casesOn mid `(_root_.N.Polarity.negative)

set_option hygiene false in
@[macro groupTerm] meta def expandGroupTerm : Lean.Macro := fun stx =>
  Bind.bind (expandOperand (stx.arg 1)) fun left =>
    Bind.bind (expandOperand (stx.arg 3)) fun right =>
      Bind.bind `((fun a b step => _root_.N.group step a b) $left $right)
        (fun out => Pure.pure out.raw)

private meta def checkRecursive (ty branch : Lean.Syntax) (next : Lean.MacroM Lean.Syntax) :
    Lean.MacroM Lean.Syntax :=
  (branch.tokenName.beq ty.tokenName).casesOn
    (fun _ s => .error (.error branch "expected the name of the type being built") s) next

private def divides (divisor n : Nat) : Bool :=
  divisor.casesOn (motive := fun _ => Bool) (n.casesOn true (fun _ => false)) fun reset =>
    let countdown := n.recOn (motive := fun _ => Nat) 0 fun _ left =>
      left.casesOn reset (fun k => k)
    countdown.casesOn true (fun _ => false)

def IsPrime (p : Nat) : Prop :=
  let reject : Prop := ∀ P : Prop, P
  p.casesOn (motive := fun _ => Prop) reject fun pred =>
    pred.casesOn (motive := fun _ => Prop) reject fun count =>
      count.recOn (motive := fun _ => Prop) PUnit.{0} fun k prior =>
        (divides k.succ.succ p).casesOn (motive := fun _ => Prop) prior reject

syntax (name := buildEnergy) "build " ident
  ppIndent(ppLine linebreak colGt withPosition(num ppLine colEq ident " × " &"p")) : command

set_option hygiene false in
@[macro buildEnergy] meta def expandEnergy : Lean.Macro := fun stx =>
  let ty : Lean.TSyntax (.cons `ident .nil) := ⟨stx.arg 1⟩
  let base := (stx.arg 2).arg 0
  let factor := stx.arg 3
  (base.tokenName.beq (.mkStr1 "1")).casesOn
    (fun _ s => .error (.error base "expected 1") s)
    (checkRecursive ty.raw factor
      (Bind.bind `(inductive $ty:ident where
        | unit
        | mul (energy : $ty:ident) (p : Nat) (prime : N.IsPrime p))
        (fun out => Pure.pure out.raw)))

private meta def recordField : Lean.ParserDescr :=
  let seq := Lean.ParserDescr.binary `andthen
  let name := Lean.ParserDescr.unary `atomic (seq (.const `nestedDeclModifiers) (.const `ident))
  let empty := Lean.ParserDescr.node `null 0 (.const `ppSpace)
  let separator := Lean.ParserDescr.node `null 0 (seq (.const `ws) (.const `lineEq))
  let spec := Lean.ParserDescr.node `Lean.Parser.Term.typeSpec 0 (seq separator (.cat `term 0))
  let signature := Lean.ParserDescr.node `Lean.Parser.Command.optDeclSig 0
    (seq empty (.node `null 0 spec))
  .node `Lean.Parser.Command.structSimpleBinder 0
    (seq name (seq signature empty))

syntax (name := structureBlock) "structure " ident
  ppIndent(linebreak colGt withPosition(many1(ppLine colEq withPosition(recordField)))) : command

@[macro structureBlock] meta def expandStructure : Lean.Macro := fun stx =>
  let ty := Lean.TSyntax.mk `ident (stx.arg 1)
  let body := Lean.TSyntax.mk `Lean.Parser.Command.structFields
    (Lean.Syntax.node1 .none `Lean.Parser.Command.structFields (stx.arg 2))
  Bind.bind `(structure $ty:ident where $body:structFields)
    (fun out => Pure.pure out.raw)

end N
