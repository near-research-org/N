noncomputable section

namespace N

private meta def tokenName : Lean.Syntax → Lean.Name
  | .atom _ text => .mkStr1 text
  | .ident _ _ name _ => name
  | _ => .anonymous

set_option hygiene false in
private meta def inN (expand : Lean.Macro) : Lean.Macro := fun stx => do
  let sectionCmd ← `(noncomputable section)
  let namespaceCmd ← `(namespace N)
  let decl ← expand stx
  let endNamespace ← `(end N)
  let endSection ← `(end)
  pure (Lean.mkNullNode #[sectionCmd.raw, namespaceCmd.raw, decl, endNamespace.raw, endSection.raw])

syntax polarityCases := withPosition("+" ppLine colEq "·" ppLine colEq "−")
syntax (name := enumeratePolarity) "enumerate " ident
  ppIndent(ppLine linebreak colGt polarityCases) : command
syntax (name := enumeratePolarityAs) "enumerate " ident " as " ident
  ppIndent(ppLine linebreak colGt polarityCases) : command

set_option hygiene false in
private meta def polarityDecl : Lean.Macro := fun stx =>
  let ty := Lean.TSyntax.mk (ks := [`ident]) (stx.getArg 1)
  Bind.bind `(inductive $ty:ident where
    | positive
    | neutral
    | negative)
    (fun out => Pure.pure out.raw)

@[macro enumeratePolarity] meta def expandPolarity : Lean.Macro := inN polarityDecl

@[macro enumeratePolarityAs] meta def expandPolarityAs : Lean.Macro := inN fun stx =>
  let ty := Lean.TSyntax.mk (ks := [`ident]) (stx.getArg 1)
  let symbol := Lean.TSyntax.mk (ks := [`ident]) (stx.getArg 3)
  Bind.bind (polarityDecl stx) fun decl =>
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
    ((tokenName (row.getArg 0)).beq input).casesOn fallback (tokenName (row.getArg 1))
  let out := lookup (rows.getArg 0) (lookup (rows.getArg 1) (lookup (rows.getArg 2) .anonymous))
  let missing : Lean.MacroM (Lean.TSyntax (.cons `term .nil)) :=
    Lean.Macro.throwErrorAt rows "expected one row for each input polarity"
  let pos := (out.beq (.mkStr1 "+")).casesOn missing `(.positive)
  let mid := (out.beq (.mkStr1 "·")).casesOn pos `(.neutral)
  (out.beq (.mkStr1 "−")).casesOn mid `(.negative)

set_option hygiene false in
@[macro dynamizeAs] meta def expandDynamizeAs : Lean.Macro := inN fun stx =>
  let name := Lean.TSyntax.mk (ks := [`ident]) (stx.getArg 1)
  let symbol := Lean.TSyntax.mk (ks := [`ident]) (stx.getArg 3)
  let result := polarityResult (stx.getArg 4)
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
@[macro groupSpace] meta def expandGroupSpace : Lean.Macro := inN fun stx =>
  let value := Lean.TSyntax.mk (ks := [`ident]) (stx.getArg 1)
  let space := Lean.TSyntax.mk (ks := [`ident]) (stx.getArg 3)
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
@[macro groupDecl] meta def expandGroup : Lean.Macro := inN fun stx =>
  let ty := Lean.TSyntax.mk (ks := [`ident]) (stx.getArg 1)
  let body := Lean.TSyntax.mk (ks := [`term]) (stx.getArg 5)
  Bind.bind `(def group : ($ty:ident → $ty:ident → Bool → $ty:ident) →
      $ty:ident → $ty:ident → Nat → Bool → $ty:ident := $body)
    (fun out => Pure.pure out.raw)

private meta def groupOperand : Lean.ParserDescr :=
  let alt := Lean.ParserDescr.binary `orelse
  alt (.symbol "+") (alt (.symbol "·") (alt (.symbol "−") (.cat `term 0)))

syntax (name := groupTerm) "⟪" groupOperand ", " groupOperand "⟫" : term

set_option hygiene false in
private meta def expandOperand (operand : Lean.Syntax) : Lean.MacroM (Lean.TSyntax (.cons `term .nil)) :=
  let sym := tokenName operand
  let raw := Pure.pure (Lean.TSyntax.mk (ks := [`term]) operand)
  let pos := (sym.beq (.mkStr1 "+")).casesOn raw `(_root_.N.Polarity.positive)
  let mid := (sym.beq (.mkStr1 "·")).casesOn pos `(_root_.N.Polarity.neutral)
  (sym.beq (.mkStr1 "−")).casesOn mid `(_root_.N.Polarity.negative)

set_option hygiene false in
@[macro groupTerm] meta def expandGroupTerm : Lean.Macro := fun stx =>
  Bind.bind (expandOperand (stx.getArg 1)) fun left =>
    Bind.bind (expandOperand (stx.getArg 3)) fun right =>
      Bind.bind `((fun a b step => _root_.N.group step a b) $left $right)
        (fun out => Pure.pure out.raw)

private meta def checkRecursive (ty branch : Lean.Syntax) (next : Lean.MacroM Lean.Syntax) :
    Lean.MacroM Lean.Syntax :=
  ((tokenName branch).beq (tokenName ty)).casesOn
    (Lean.Macro.throwErrorAt branch "expected the name of the type being built") next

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
@[macro buildEnergy] meta def expandEnergy : Lean.Macro := inN fun stx =>
  let ty : Lean.TSyntax (.cons `ident .nil) := ⟨stx.getArg 1⟩
  let base := (stx.getArg 2).getArg 0
  let factor := stx.getArg 3
  ((tokenName base).beq (.mkStr1 "1")).casesOn
    (Lean.Macro.throwErrorAt base "expected 1")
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

@[macro structureBlock] meta def expandStructure : Lean.Macro := inN fun stx =>
  let ty := Lean.TSyntax.mk (ks := [`ident]) (stx.getArg 1)
  let body := Lean.TSyntax.mk (ks := [`Lean.Parser.Command.structFields])
    (Lean.Syntax.node1 .none `Lean.Parser.Command.structFields (stx.getArg 2))
  Bind.bind `(structure $ty:ident where $body:structFields)
    (fun out => Pure.pure out.raw)

end N
