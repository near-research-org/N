module

import Verifier
public meta import Lean.Elab.Term
public meta import Lean.Elab.Command

/-!
# Custom syntax sugar for N

Import `N` for the selectors and this syntax. The macros refer directly to
the declarations in `Verifier` so Lean checks their names when building Sugar.
-/

namespace Sugarizer

public meta section

open Lean in
/-- Modules containing N declarations. Only N commands open these namespaces,
so a client importing a domain never acquires aliases in Lean's root scope. -/
private initialize domainModules : SimplePersistentEnvExtension Name NameSet ←
  let add := fun (s : NameSet) (n : Name) => s.insert n
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := mkStateFromImportedEntries add {} }

open Lean Elab Command in
/-- Put declarations in their defining module and preserve explicit nested
namespaces. A trace may expand into other N commands in this same scope. -/
private def inDomain (act : CommandElabM Unit) : CommandElabM Unit := do
  let main ← getMainModule
  let ns ← getCurrNamespace
  if main.isPrefixOf ns then return ← act
  let modules := domainModules.getState (← getEnv)
  unless modules.contains main do
    modifyEnv fun env => domainModules.addEntry env main
  let imports := modules.toList.filterMap fun m =>
    if m == main then none else some (OpenDecl.simple m [])
  withScope (fun scope => { scope with
    currNamespace := main ++ ns, openDecls := imports ++ scope.openDecls }) act

/-- Declare an explicit type (`def` whose codomain is `Sort <level>`). -/
syntax (name := typeDecl) declModifiers "type " declId " : " term " := " term : command

open Lean Elab Command in
elab_rules : command
  | `($mods:declModifiers type $id:declId : $ty:term := $val:term) => inDomain do
    elabCommand (← `(command| $mods:declModifiers def $id : $ty := $val))

/-- Declare an explicit function (`def` with zero pre-colon parameters). -/
syntax (name := functionDecl) declModifiers "function " declId " : " term " := " term : command

open Lean Elab Command in
elab_rules : command
  | `($mods:declModifiers function $id:declId : $ty:term := $val:term) => inDomain do
    elabCommand (← `(command| $mods:declModifiers def $id : $ty := $val))

/-- Symbolic variant glyph (balanced axes and legacy quarter turns). -/
declare_syntax_cat sugarVariantSym

/-- North (`+0°`) phase symbol. -/
syntax "↑" : sugarVariantSym
/-- Neutral polarity. -/
syntax "─" : sugarVariantSym
/-- Static evolution. -/
syntax "∅" : sugarVariantSym
/-- East (`+90°`) phase symbol. -/
syntax "→" : sugarVariantSym
/-- South (`+180°`) phase symbol. -/
syntax "↓" : sugarVariantSym
/-- West (`+270°`) phase symbol. -/
syntax "←" : sugarVariantSym
/-- Clockwise evolution symbol. -/
syntax "↻" : sugarVariantSym
/-- Anticlockwise evolution symbol. -/
syntax "↺" : sugarVariantSym

/-- Entry inside an `enumerate` block: `<VariantName> as <Sym>` or bare `<Sym>`. -/
declare_syntax_cat sugarEnumEntry

/-- A space or hyphen separates words within one entry. -/
declare_syntax_cat sugarWord
/-- Continuation word, with an optional hyphen. -/
syntax "-"? ident : sugarWord

/-- Named variant with a glyph alias. -/
syntax withPosition(ident (colGt sugarWord)*) " as " sugarVariantSym : sugarEnumEntry
/-- Named variant with a plain identifier alias. -/
syntax withPosition(ident (colGt sugarWord)*) " as " ident : sugarEnumEntry
/-- Bare symbol variant entry (`↑`). -/
syntax sugarVariantSym : sugarEnumEntry

/-- Superscript digit suffix (`⁰`–`⁹`) for Memory indices (`X¹`, `X₂²`, `X¹⁰`). -/
declare_syntax_cat sugarSup
/-- Superscript digits. -/
syntax "⁰" : sugarSup
/-- Superscript 1. -/
syntax "¹" : sugarSup
/-- Superscript 2. -/
syntax "²" : sugarSup
/-- Superscript 3. -/
syntax "³" : sugarSup
/-- Superscript 4. -/
syntax "⁴" : sugarSup
/-- Superscript 5. -/
syntax "⁵" : sugarSup
/-- Superscript 6. -/
syntax "⁶" : sugarSup
/-- Superscript 7. -/
syntax "⁷" : sugarSup
/-- Superscript 8. -/
syntax "⁸" : sugarSup
/-- Superscript 9. -/
syntax "⁹" : sugarSup

/-- Subscript digit suffix (`₀`–`₉`) for Time indices (`X₁`, `X₃¹`). -/
declare_syntax_cat sugarSub
/-- Subscript 0. -/
syntax "₀" : sugarSub
/-- Subscript 1. -/
syntax "₁" : sugarSub
/-- Subscript 2. -/
syntax "₂" : sugarSub
/-- Subscript 3. -/
syntax "₃" : sugarSub
/-- Subscript 4. -/
syntax "₄" : sugarSub
/-- Subscript 5. -/
syntax "₅" : sugarSub
/-- Subscript 6. -/
syntax "₆" : sugarSub
/-- Subscript 7. -/
syntax "₇" : sugarSub
/-- Subscript 8. -/
syntax "₈" : sugarSub
/-- Subscript 9. -/
syntax "₉" : sugarSub

/-- Axis aliases admit λ, ∇, ∫, Σ only in a type slot, leaving Lean's built-in syntax intact. -/
declare_syntax_cat sugarAxis
/-- Lean includes Time subscripts in the identifier. Memory superscripts follow. -/
syntax ident (noWs sugarSup)* : sugarAxis
/-- Lambda with optional Time and Memory indices. -/
syntax "λ" (noWs sugarSub)* (noWs sugarSup)* : sugarAxis
/-- Nabla with optional Time and Memory indices (`∇`, `∇₂`). -/
syntax "∇" (noWs sugarSub)* (noWs sugarSup)* : sugarAxis
/-- Integral as an axis name. -/
syntax "∫" : sugarAxis
/-- Summation with optional Time and Memory indices (`Σ`, `Σ₂²`, `Σ₃³`). -/
syntax "Σ" (noWs sugarSub)* (noWs sugarSup)* : sugarAxis

/-- Preserve out-of-order indices so the rank checker can diagnose them. -/
syntax (priority := low) ident (noWs (sugarSup <|> sugarSub))+ : sugarAxis
/-- Recover malformed nabla indices for the same diagnostic. -/
syntax (priority := low) "∇" (noWs (sugarSup <|> sugarSub))+ : sugarAxis
/-- Recover malformed summation indices for the same diagnostic. -/
syntax (priority := low) "Σ" (noWs (sugarSup <|> sugarSub))+ : sugarAxis

private def indexedName (base : Lean.Syntax) (digits : Array Lean.Syntax) : Lean.Name :=
  let name := if base.isIdent then base.getId else Lean.Name.mkSimple base.getAtomVal
  digits.foldl (fun acc d => acc.appendAfter d[0].getAtomVal) name

private def lowerDigits := "₀₁₂₃₄₅₆₇₈₉".toList
private def upperDigits := "⁰¹²³⁴⁵⁶⁷⁸⁹".toList

/-- The complete written rank, including subscripts lexed into an identifier. -/
def rankSuffix (alias : String) : List Char :=
  (alias.toList.reverse.takeWhile fun c => lowerDigits.contains c || upperDigits.contains c).reverse

private def checkIndices (ref : Lean.Syntax) (name : Lean.Name) : Lean.MacroM Unit := do
  let alias := name.eraseMacroScopes.getString!
  let suffix := rankSuffix alias
  -- Zero digits inside positive indices such as 10 and 20 are significant.
  if suffix.find? lowerDigits.contains == some '₀' || suffix.find? upperDigits.contains == some '⁰' then
    Lean.Macro.throwErrorAt ref
      "zero rank index is forbidden: omit a zero index"
  if (suffix.dropWhile lowerDigits.contains).any lowerDigits.contains then
    Lean.Macro.throwErrorAt ref
      s!"malformed rank for '{alias}': write time subscripts before memory superscripts (e.g. X_q^p)"

private def axisId (axis : Lean.TSyntax `sugarAxis) : Lean.MacroM Lean.Ident := do
  let digits := (axis.raw.getArgs.extract 1).flatMap Lean.Syntax.getArgs
  let name := indexedName axis.raw[0] digits
  checkIndices axis name
  if digits.isEmpty && axis.raw[0].isIdent then return ⟨axis.raw[0]⟩
  return Lean.mkIdentFrom axis name

/-- Leave plain identifiers to Lean's higher-priority term parser. -/
syntax:max (name := indexedTerm) (priority := low) ident (noWs sugarSup)* (atomic(noWs "." noWs ident))? : term

/-- Recover out-of-order indices to report the same diagnostic in terms. -/
syntax:max (name := malformedIndexedTerm) (priority := low - 1)
  ident (noWs (sugarSup <|> sugarSub))+ (atomic(noWs "." noWs ident))? : term

/-- Keep both indices in the same name component as the base symbol. -/
@[macro indexedTerm, macro malformedIndexedTerm] def expandIndexed : Lean.Macro := fun stx => do
  let name := indexedName stx[0] stx[1].getArgs
  checkIndices stx name
  let id := if stx[2].isNone then name else name ++ stx[2][1].getId
  return Lean.mkIdentFrom stx id

/-- Field entry inside a `structure` block: `<FieldName> as <TypeSym>` or bare `<TypeSym>`. -/
declare_syntax_cat sugarStructField

/-- Named field entry (`Phase as θ` or multi-word `<Words> as θ`). -/
syntax withPosition(ident (colGt sugarWord)*) " as " sugarAxis : sugarStructField
/-- A named field fixed at a selector of its axis. -/
syntax withPosition(ident (colGt sugarWord)*) " as " sugarVariantSym : sugarStructField
/-- Unnamed field type entry (`θ`). -/
syntax sugarAxis : sugarStructField

/-- Coupling line inside a `recurse` block (`A ⇄ B`, `A ⇅ B`, or single `A`). -/
declare_syntax_cat sugarCoupling

/-- Bidirectional coupling (`A ⇄ B` or `A ⇅ B`) or single component (`A`). -/
syntax ident (("⇄" <|> "⇅") ident)? : sugarCoupling

/-- Atomic value in a `dynamize` header or step row (symbol glyph or identifier). -/
declare_syntax_cat sugarDynAtom

/-- Symbolic variant glyph atom. -/
syntax sugarVariantSym : sugarDynAtom
/-- Identifier atom. -/
syntax ident : sugarDynAtom
/-- Lean stops an identifier before U+0304. Require the mark to touch its base. -/
syntax ident noWs "̄" : sugarDynAtom
/-- Refer to a projected crossing's implicit return in a containing product. -/
syntax ident noWs "′" : sugarDynAtom

open Lean Parser in
/-- Match the original token spelling, so e.g. `01` and `0x1` cannot denote the unit. -/
@[sugarDynAtom_parser] def dynIdentity := leading_parser
  numLit >> checkStackTop (fun n => n[0].getAtomVal == "0" || n[0].getAtomVal == "1")
    "expected state identity 0, 1 or 1̄" >>
  optional (atomic (checkNoWsBefore >> checkStackTop (fun n => n[0].getAtomVal == "1")
    "only 1 can carry a macron" >> "̄"))

private def barredId (stx : Lean.Syntax) : Lean.Ident :=
  Lean.mkIdentFrom stx (stx[0].getId.appendAfter "̄")

private def strokeId (stx : Lean.Syntax) : Lean.Ident :=
  Lean.mkIdentFrom stx (stx[0].getId.appendAfter "′")

/-- Refer to the same state in ordinary terms. -/
syntax:max (name := barredTerm) ident noWs "̄" : term
/-- The return projection generated from a named crossing. -/
syntax:max (name := strokeTerm) ident noWs "′" : term

/-- Initial-state tuple in `dynamize ... with <v1> and <v2> ...`. -/
declare_syntax_cat sugarDynInitTuple

/-- `and`-separated initial tuple (`↑ and ↻`). -/
-- A closing "and" is to the left of the first atom, even for a one-step halt.
syntax withPosition(sugarDynAtom (colGt "and" colGt sugarDynAtom)*) : sugarDynInitTuple

/-- A further header component can start with either comma spelling. -/
declare_syntax_cat sugarDynSeparator
/-- Accept both the concise comma and the original `, and with`. -/
syntax "," ("and" "with")? : sugarDynSeparator

/-- Row components and observations share the same tuple grammar. -/
declare_syntax_cat sugarDynStepTuple
/-- Keep both the optional conjunction and the following atom inside this row. -/
syntax sugarDynAtom (colGt "and"? colGt sugarDynAtom)* : sugarDynStepTuple

/-- A single indented row starts a new column scope. -/
declare_syntax_cat sugarDynStepRow

/-- A row symbol optionally follows a readable name. -/
declare_syntax_cat sugarRowLabel
/-- The short label is also the symbol displayed in a trace. -/
syntax sugarDynAtom : sugarRowLabel
/-- Both names refer to the same checked row (`as <Name> as <Sym>`). -/
syntax ident " as " sugarDynAtom : sugarRowLabel
/-- Both names refer to the same checked row (`as <Name> and <Sym>`). -/
syntax ident " and " sugarDynAtom : sugarRowLabel

/-- A readable name and a symbol for a single state (`as <Name> as <Sym>`). -/
syntax withPosition(sugarDynStepTuple colGt " as " colGt ident colGt " as " colGt sugarDynAtom) : sugarDynStepRow
/-- A readable name and a symbol for a single state (`as <Name> and <Sym>`). -/
syntax withPosition(sugarDynStepTuple colGt " as " colGt ident colGt " and " colGt sugarDynAtom) : sugarDynStepRow
/-- A single state may name an alias. Coupled tuples may append an observation. -/
syntax withPosition(
  sugarDynStepTuple (colGt "," colGt sugarDynStepTuple)* (colGt " as " colGt sugarDynStepTuple)?
) : sugarDynStepRow

/-- Join words only within the current entry, preserving the first word's source position. -/
private def entryName (first : Lean.Ident) (rest : Array (Lean.TSyntax `sugarWord)) : Lean.Ident :=
  let joined := rest.foldl (fun acc word =>
    acc ++ word.raw[1].getId.toString.capitalize) first.getId.toString
  Lean.mkIdentFrom first (Lean.Name.mkSimple joined)

/-- Axis glyphs can also be used directly in kernel terms such as `N.Counter ↑`. -/
syntax:max (name := glyphTerm) (priority := high) ("↑" <|> "─" <|> "↓" <|> "↻" <|> "∅" <|> "↺") : term

/-- Refer to the binding introduced by the enumeration. -/
@[macro glyphTerm] def expandGlyph : Lean.Macro := fun stx =>
  pure (Lean.mkIdentFrom stx (Lean.Name.mkSimple stx[0][0].getAtomVal))

/-- Extract canonical string for a `sugarVariantSym` syntax node. -/
private def variantSymStr (s : Lean.TSyntax `sugarVariantSym) : Lean.MacroM String :=
  match s.raw[0].getAtomVal with
  | "─" | "∅" | "↑" | "→" | "↓" | "←" | "↻" | "↺" => pure s.raw[0].getAtomVal
  | _ => Lean.Macro.throwError "unsupported symbolic variant"

/-- Default English name for a symbolic variant when omitted. -/
private def defaultVariantName (sym : String) (arity : Nat) : String :=
  match sym with
  | "─" => "Neutral"
  | "∅" => "Staticwise"
  | "↑" => "Up"
  | "→" => "Right"
  | "↓" => "Down"
  | "←" => "Left"
  | "↻" => "Clockwise"
  | "↺" => if arity == 3 then "CounterClockwise" else "Anticlockwise"
  | _ => "Variant"

/-- Sanitize a symbol/identifier for deterministic internal `dynamize` declaration names. -/
private def sanitizeAtomTag (s : String) : String :=
  match s with
  | "─" => "neutral"
  | "∅" => "static"
  | "↑" => "up"
  | "→" => "right"
  | "↓" => "down"
  | "←" => "left"
  | "↻" => "cw"
  | "↺" => "ccw"
  | other => s!"id{other.length}_{other}"

/-- Resolve a `sugarDynAtom` into its Lean identifier and canonical comparison key. -/
private def dynAtomToIdentAndKey (a : Lean.TSyntax `sugarDynAtom) :
    Lean.MacroM (Lean.Ident × String) := do
  if a.raw.isOfKind ``dynIdentity then
    let glyph := a.raw[0][0].getAtomVal ++ (if a.raw[1].isNone then "" else "̄")
    return (Lean.mkIdentFrom a (Lean.Name.mkSimple glyph), glyph)
  match a with
  | `(sugarDynAtom| $s:sugarVariantSym) => do
    let sym ← variantSymStr s
    pure (Lean.mkIdentFrom s (Lean.Name.mkSimple sym), sym)
  | `(sugarDynAtom| $_:ident̄) =>
    let id := barredId a
    pure (id, id.getId.toString)
  | `(sugarDynAtom| $_:ident′) =>
    let id := strokeId a
    pure (id, id.getId.toString)
  | `(sugarDynAtom| $id:ident) =>
    pure (id, id.getId.toString)
  | _ => Lean.Macro.throwError "expected symbolic variant or identifier in `dynamize`"

open Lean Elab Command in
/-- A plain import makes the kernel available only in private bodies. Keep the
generated family local in this case. A public import permits public expansion. -/
private def expandBlock (mods : TSyntax `Lean.Parser.Command.declModifiers)
    (expand : TSyntax `Lean.Parser.Command.declModifiers → MacroM Syntax) : CommandElabM Unit := do
  let exported := ((← getEnv).setExporting true).contains ``N.Product
  let mods := if !exported && mods.raw[2].isNone then
      ⟨mods.raw.setArg 2 (mkNullNode #[(Lean.Parser.Command.visibility.ofBool false).raw])⟩
    else mods
  let cmds ← liftMacroM (expand mods)
  withMacroExpansion (← getRef) cmds (elabCommand cmds)

/-- Helper: build the main `def <name> : Sort 1 := <body>` command from optional modifiers,
defaulting omitted visibility to `@[expose] public` while preserving explicit modifiers
and attaching a default doc comment when `linter.missingDocs` requires one. -/
private def mkMainTypeCmd
    (mods : Lean.TSyntax `Lean.Parser.Command.declModifiers)
    (defaultDoc : Lean.TSyntax `Lean.Parser.Command.docComment)
    (name : Lean.Ident)
    (body : Lean.Term) : Lean.MacroM (Bool × Lean.Command) := do
  let exposeTemplate ← `(command| @[expose] def _tmp : Sort 0 := Sort 0)
  let exposeAttrsNode := exposeTemplate.raw[0][1]
  let isPrivate :=
    !mods.raw[2].isNone && mods.raw[2][0].getKind == `Lean.Parser.Command.private
  let mainCmd : Lean.Command ←
    if mods.raw[2].isNone then
      if mods.raw[0].isNone then
        `(command|
          $defaultDoc:docComment
          @[expose] public def $name : Sort 1 := $body)
      else
        let userDoc : Lean.TSyntax `Lean.Parser.Command.docComment := ⟨mods.raw[0][0]⟩
        `(command|
          $userDoc:docComment
          @[expose] public def $name : Sort 1 := $body)
    else
      let mut raw := mods.raw
      if raw[0].isNone && !isPrivate then
        raw := raw.setArg 0 (Lean.mkNullNode #[defaultDoc.raw])
      if raw[1].isNone && !isPrivate then
        raw := raw.setArg 1 exposeAttrsNode
      let effMods : Lean.TSyntax `Lean.Parser.Command.declModifiers := ⟨raw⟩
      `(command| $effMods:declModifiers def $name : Sort 1 := $body)
  return (isPrivate, mainCmd)

/-- Give a new symbol the same type, constructor and coupled-state links
whether introduced by a structure or by a vertical trace. -/
private def productAlias (isPrivate : Bool) (a fullRef : Lean.Ident)
    (components : Nat) : Lean.MacroM (Array Lean.Command) := do
  let mut cmds := #[]
  let fullMkRef := Lean.mkIdentFrom fullRef (fullRef.getId ++ `mk)
  if isPrivate then
    cmds := cmds.push <| ← `(command| @[reducible] def $a : Sort 1 := $fullRef)
  else
    cmds := cmds.push <|
      ← `(command|
        /-- Symbolic alias for a `Sort 1` type declaration. -/
        @[expose, reducible] public def $a : Sort 1 := $fullRef)
  let aliasMkId := Lean.mkIdentFrom a (a.getId ++ `mk)
  if isPrivate then
    cmds := cmds.push <| ← `(command| def $aliasMkId := $fullMkRef)
  else
    cmds := cmds.push <| ← `(command|
      /-- Alias constructor in `Sort 1`. -/
      @[expose] public def $aliasMkId := $fullMkRef)
  for i in [:components] do
    let cName := s!"__c{i}"
    let aliasLinkId := Lean.mkIdentFrom a (Lean.Name.str a.getId cName)
    let linkId := Lean.mkIdentFrom fullRef (Lean.Name.str fullRef.getId cName)
    if isPrivate then
      cmds := cmds.push <| ← `(command| def $aliasLinkId := $linkId)
    else
      cmds := cmds.push <| ← `(command|
        /-- Alias component constructor binding for `dynamize` typechecking. -/
        @[expose] public def $aliasLinkId := $linkId)
  return cmds

/-- Helper: emit a pure `Sort 1` continuation-product type
`∀ (_ : ∀ (_ : T₁), ... ∀ (_ : Tₙ), Sort 0), Sort 0`, optional alias,
constructor `<Name>.mk` (and `<Alias>.mk`), named field eliminators, and
component constructor links for `recurse` / `dynamize`. -/
private def mkContProductBlock
    (mods : Lean.TSyntax `Lean.Parser.Command.declModifiers)
    (defaultDoc : Lean.TSyntax `Lean.Parser.Command.docComment)
    (name : Lean.Ident)
    (aliasName : Option Lean.Ident)
    (fields : Array (Option Lean.Ident × Lean.Ident))
    (emitComponentConstructors : Bool := false) : Lean.MacroM Lean.Syntax := do
  let fieldTypes := fields.map Prod.snd
  -- Continuation argument type: `∀ (_ : T₁), ... ∀ (_ : Tₙ), Sort 0`
  let mut kType : Lean.Term ← `(Sort 0)
  for ty in fieldTypes.reverse do
    kType ← `(∀ (_ : $ty), $kType)
  let prodBody : Lean.Term ←
    if let #[a, b] := fieldTypes then `(N.Pair $a $b)
    else `(N.Product $kType)
  let (isPrivate, mainCmd) ← mkMainTypeCmd mods defaultDoc name prodBody
  let baseId := name.getId
  let currNs ← Lean.Macro.getCurrNamespace
  let fullRef : Lean.Ident := Lean.mkIdentFrom name (currNs ++ baseId)
  let mkId : Lean.Ident := Lean.mkIdentFrom name (Lean.Name.str baseId "mk")
  let mut cmds : Array Lean.Command := #[mainCmd]
  -- `<Name>.mk : ∀ (_ : T₁), ... ∀ (_ : Tₙ), <Name>`
  let mut mkType : Lean.Term := fullRef
  for ty in fieldTypes.reverse do
    mkType ← `(∀ (_ : $ty), $mkType)
  let mkVal : Lean.Term ← do
    if let #[a, b] := fieldTypes then
      `(N.pair $a $b)
    else
      let kIdent := Lean.mkIdentFrom name `k
      let mut varIdents : Array Lean.Ident := #[]
      for i in [:fieldTypes.size] do
        varIdents := varIdents.push (Lean.mkIdentFrom name (Lean.Name.mkSimple s!"x{i}"))
      let mut appBody : Lean.Term := kIdent
      for v in varIdents do
        appBody ← `($appBody $v)
      let mut mkVal : Lean.Term ← `(fun ($kIdent : $kType) => $appBody)
      for i in [:fieldTypes.size] do
        let idx := fieldTypes.size - 1 - i
        let v := varIdents[idx]!
        let ty := fieldTypes[idx]!
        mkVal ← `(fun ($v : $ty) => $mkVal)
      pure mkVal
  if isPrivate then
    cmds := cmds.push <| ← `(command| def $mkId : $mkType := $mkVal)
  else
    cmds := cmds.push <|
      ← `(command|
        /-- Continuation-product constructor in `Sort 1`. -/
        @[expose] public def $mkId : $mkType := $mkVal)
  -- Named field eliminators (`<Name>.<FieldName> : ∀ (_ : <Name>), ∀ (_ : ∀ (_ : Tᵢ), Sort 0), Sort 0`)
  let pIdent := Lean.mkIdentFrom name `p
  let fIdent := Lean.mkIdentFrom name `f
  let vPick := Lean.mkIdentFrom name `v
  for i in [:fields.size] do
    let (mFieldName, fieldTy) := fields[i]!
    if let some fname := mFieldName then
      let projId : Lean.Ident := Lean.mkIdentFrom fname (Lean.Name.str baseId fname.getId.toString)
      let projection : Lean.Term ← do
        if let #[a, b] := fieldTypes then
          if i == 0 then `(N.first $a $b) else `(N.second $a $b)
        else
          let mut innerBody : Lean.Term ← `($fIdent $vPick)
          for j in [:fieldTypes.size] do
            let idx := fieldTypes.size - 1 - j
            let tj := fieldTypes[idx]!
            if idx == i then
              innerBody ← `(fun ($vPick : $tj) => $innerBody)
            else
              innerBody ← `(fun (_ : $tj) => $innerBody)
          `(fun ($pIdent : $fullRef) => fun ($fIdent : N.Product $fieldTy) =>
              $pIdent $innerBody)
      let projType ← `(∀ (_ : $fullRef), N.Product (N.Product $fieldTy))
      if isPrivate then
        cmds := cmds.push <| ← `(command| def $projId : $projType := $projection)
      else
        cmds := cmds.push <| ← `(command|
          /-- Continuation projection for a named field in `Sort 1`. -/
          @[expose] public def $projId : $projType := $projection)
  -- For `recurse`, link `<Name>.__c<i>` and `<Alias>.__c<i>` to each component's `.mk`
  -- so multi-component `dynamize` typechecks every tuple genuinely against each component.
  if emitComponentConstructors then
    for i in [:fieldTypes.size] do
      let cTy := fieldTypes[i]!
      let cMkRef : Lean.Ident := Lean.mkIdentFrom cTy (Lean.Name.str cTy.getId "mk")
      let cName := s!"__c{i}"
      let linkId : Lean.Ident := Lean.mkIdentFrom name (Lean.Name.str baseId cName)
      if isPrivate then
        cmds := cmds.push <| ← `(command| def $linkId := $cMkRef)
      else
        cmds := cmds.push <|
          ← `(command|
            /-- Component constructor binding for `dynamize` typechecking. -/
            @[expose] public def $linkId := $cMkRef)
  if let some a := aliasName then
    cmds := cmds ++ (← productAlias isPrivate a fullRef (if emitComponentConstructors then fields.size else 0))
  return Lean.mkNullNode cmds

open Lean in
/-- Selector definitions and their display glyphs in declaration order. -/
initialize axes : SimplePersistentEnvExtension (Name × Array (Name × String))
    (NameMap (Array (Name × String))) ←
  let add := fun (m : NameMap (Array (Name × String))) e => m.insert e.1 e.2
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := mkStateFromImportedEntries add {} }

open Lean in
/-- A presentation of a verified axis, indexed by orientation and gauge.
Selectors are stored in canonical order even for rotated source rows. -/
structure AxisView where
  /-- Time direction, determined by the cyclic order at the neutral crossing. -/
  orientation : Name
  /-- Zero-based index among presentations of that direction. -/
  gauge : Nat
  /-- Resolved symbolic alias of the shared carrier, if declared. -/
  alias : Option Name
  /-- Fully qualified selector names and corresponding glyphs. -/
  variants : Array (Name × String)
  deriving Inhabited

open Lean in
/-- All explicit views of a carrier. Only its first selector family belongs to `axes`. -/
initialize axisViews : SimplePersistentEnvExtension (Name × AxisView) (NameMap (Array AxisView)) ←
  let add := fun (m : NameMap (Array AxisView)) e => m.insert e.1 ((m.getD e.1 #[]).push e.2)
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := mkStateFromImportedEntries add {} }

open Lean in
/-- Look up an explicitly checked presentation of the given axis. All
gauges share one equilibrium. Missing presentations stay absent. -/
def axisView? (env : Environment) (owner orientation : Name) (gauge : Nat) : Option AxisView :=
  let slot := if orientation == `static then 0 else gauge
  ((axisViews.getState env).getD owner #[]).find? fun view =>
    view.orientation == orientation && view.gauge == slot

/-- Store resolved variants after their declarations. -/
syntax "sugarAxis% " ident "[" ident,* "]" "[" str,* "]" ("[" str num ("as" ident)? "]")? : command

open Lean Elab Command in
elab_rules : command
  | `(sugarAxis% $id:ident [$variants:ident,*] [$glyphs:str,*] $[ [$dir:str $gauge:num $[as $symbol:ident]?] ]?) => do
    let key ← resolveGlobalConstNoOverload id
    let names ← variants.getElems.mapM resolveGlobalConstNoOverload
    let entries := names.zip (glyphs.getElems.map (·.getString))
    if let (some dir, some gauge) := (dir, gauge) then
      let view : AxisView := {
        orientation := Name.mkSimple dir.getString
        gauge := gauge.getNat
        alias := ← symbol.join.mapM resolveGlobalConstNoOverload
        variants := entries }
      modifyEnv fun env => axisViews.addEntry env (key, view)
    unless (axes.getState (← getEnv)).contains key do
      modifyEnv fun env => axes.addEntry env (key, entries)

open Lean in
/-- Exact covariant and contravariant counts, keyed by the nominal carrier. -/
initialize tensorRanks : SimplePersistentEnvExtension (Name × Nat × Nat)
    (NameMap (Nat × Nat)) ←
  let add := fun (m : NameMap (Nat × Nat)) e => m.insert e.1 e.2
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := mkStateFromImportedEntries add {} }

open Lean in
/-- Collect each independent orbit once, even when the source also proves
its half-turned presentation. The static row can be supplied separately. -/
private structure TensorRows where
  symbol : Option Name
  cycles : Array (Array Expr) := #[]
  rest : Option Expr := none
  deriving Inhabited

open Lean in
private initialize localTensors : EnvExtension (NameMap TensorRows) ←
  registerEnvExtension (pure {})

open Lean Elab Command in
private def beginTensor (key : Name) (symbol : Option Ident)
    (cycles : Array (Array Expr) := #[]) (rest : Option Expr := none) : CommandElabM Unit := do
  let aliasKey ← symbol.mapM resolveGlobalConstNoOverload
  modifyEnv fun env => localTensors.setState env <|
    (localTensors.getState env).insert key ⟨aliasKey, cycles, rest⟩

open Lean in
private def updateTensor (env : Environment) (owner : Name) (f : TensorRows → TensorRows) : Environment :=
  let data := localTensors.getState env
  match data.find? owner with
  | none => env
  | some t => localTensors.setState env (data.insert owner (f t))

private def rankIndex (digits : List Char) (n : Nat) : String :=
  if n == 0 then ""
  else String.ofList ((toString n).toList.map fun c => digits[c.toNat - '0'.toNat]!)

open Lean Elab Command in
private def checkRank (symbol : Ident) (rank : Nat × Nat) : CommandElabM Unit := do
  let alias := symbol.getId.eraseMacroScopes.getString!
  let suffix := rankSuffix alias
  let (q, p) := rank
  if suffix.isEmpty then return
  let expected := rankIndex lowerDigits q ++ rankIndex upperDigits p
  unless String.ofList suffix == expected do
    let base := alias.dropEnd suffix.length
    throwErrorAt symbol "rank mismatch for '{alias}': carrier has {q} covariant and {p} contravariant slots. \
      Expected '{base}{expected}' (X_q^p)"

/-- Enumerate named or bare selectors, checking selector order independently of the variant names. -/
syntax (name := enumerateDecl)
  withPosition(declModifiers "enumerate " ident (" as " sugarAxis)? ":" many1(colGt sugarEnumEntry)) : command

private def expandEnumeration (mods : Lean.TSyntax `Lean.Parser.Command.declModifiers)
    (name : Lean.Ident) (aliasName : Option (Lean.TSyntax `sugarAxis))
    (entries : Array (Lean.TSyntax `sugarEnumEntry)) (fromLoop : Bool)
    (views? : Option (Array AxisView) := none) : Lean.Elab.Command.CommandElabM Unit :=
  expandBlock mods fun mods => do
    let mut parsed : Array (Lean.Ident × Lean.Syntax × String) := #[]
    for e in entries do
      match e with
      | `(sugarEnumEntry| $v0:ident $vrest:sugarWord* as $sym:sugarVariantSym) =>
        parsed := parsed.push (entryName v0 vrest, sym.raw, ← variantSymStr sym)
      | `(sugarEnumEntry| $v0:ident $vrest:sugarWord* as $sym:ident) =>
        if fromLoop then
          Lean.Macro.throwErrorAt sym "expected an axis state glyph in `dynamize`; couple two carriers with `dynamize A and B`"
        parsed := parsed.push (entryName v0 vrest, sym.raw, sym.getId.toString)
      | `(sugarEnumEntry| $sym:sugarVariantSym) =>
        let s ← variantSymStr sym
        let vname := Lean.mkIdentFrom sym (Lean.Name.mkSimple (defaultVariantName s entries.size))
        parsed := parsed.push (vname, sym.raw, s)
      | _ => Lean.Macro.throwError "invalid `enumerate` entry; expected `<Name> as <Sym>`"
    let n := parsed.size
    let isNeutralSym (s : String) : Bool := #["─", "∅"].contains s
    if n == 1 then
      unless fromLoop do Lean.Macro.throwError "`enumerate` block must declare at least 2 variants"
      unless isNeutralSym parsed[0]!.2.2 do
        Lean.Macro.throwErrorAt parsed[0]!.2.1 "a single-state axis requires a neutral glyph (─ or ∅)"
    let isPosSym (s : String) : Bool := #["↑", "↻"].contains s
    let triBalanced := fromLoop && n == 3 && parsed.any (fun p => isNeutralSym p.2.2)
    if n == 3 && !fromLoop && isNeutralSym parsed[1]!.2.2 then
      Lean.Macro.throwErrorAt parsed[2]!.1
        s!"incomplete cycle in `{name.getId}`: must return through `{parsed[1]!.1.getId} as {parsed[1]!.2.2}` to close the loop"
    let poleStart := n == 4 && isNeutralSym parsed[1]!.2.2
    let neutralStart := n == 4 && isNeutralSym parsed[0]!.2.2
    let cyclicBalanced := triBalanced || poleStart || neutralStart
    if fromLoop && n != 1 && !cyclicBalanced then
      Lean.Macro.throwErrorAt name "a dynamize axis requires a balanced cycle or a neutral singleton"
    let mut unique := parsed
    if cyclicBalanced then
      unless fromLoop do
        Lean.Macro.throwErrorAt name "balanced axes require a `dynamize` block"
      let (pA, mid, pB) ←
        if triBalanced then
          let midIdx := parsed.findIdx (fun p => isNeutralSym p.2.2)
          let rest := parsed.eraseIdx! midIdx
          unless rest.size == 2 && !isNeutralSym rest[0]!.2.2 && !isNeutralSym rest[1]!.2.2 do
            Lean.Macro.throwErrorAt name s!"balanced axis `{name.getId}` requires two opposite poles and one neutral"
          pure (rest[0]!, parsed[midIdx]!, rest[1]!)
        else if poleStart then
          unless parsed[3]!.1.getId == parsed[1]!.1.getId && parsed[3]!.2.2 == parsed[1]!.2.2 do
            Lean.Macro.throwErrorAt parsed[3]!.1
              s!"unclosed cycle in `{name.getId}`: fourth entry must return through `{parsed[1]!.1.getId} as {parsed[1]!.2.2}`"
          pure (parsed[0]!, parsed[1]!, parsed[2]!)
        else
          unless parsed[2]!.1.getId == parsed[0]!.1.getId && parsed[2]!.2.2 == parsed[0]!.2.2 do
            Lean.Macro.throwErrorAt parsed[2]!.1
              s!"unclosed cycle in `{name.getId}`: third entry must return through `{parsed[0]!.1.getId} as {parsed[0]!.2.2}`"
          pure (parsed[1]!, parsed[0]!, parsed[3]!)
      unique := if isPosSym pB.2.2 && !isPosSym pA.2.2 then #[pB, mid, pA] else #[pA, mid, pB]
    let u := unique.size
    if u == 3 then
      let symbols := unique.map (·.2.2)
      for glyphs in #[#["↑", "─", "↓"], #["↻", "∅", "↺"]] do
        if symbols.any glyphs.contains && symbols != glyphs then
          Lean.Macro.throwErrorAt name s!"balanced selectors require symbols in order {glyphs}"
    let views := views?.getD #[]
    let isView := views?.isSome && (triBalanced || u == 1)
    let mut baseId := name.getId
    let mut orientation := "static"
    if triBalanced then
      let mid := parsed.findIdx (fun p => isNeutralSym p.2.2)
      orientation := if isPosSym parsed[(mid + n - 1) % n]!.2.2 then "forward" else "backward"
    let prior := views.filter (·.orientation == Lean.Name.mkSimple orientation)
    if !views.isEmpty then
      let original := views[0]!.variants.map Prod.snd
      unless isView && original.size == 3 &&
          (if u == 1 then unique[0]!.2.2 == original[1]! else unique.map (·.2.2) == original) do
        Lean.Macro.throwErrorAt name "axis view must use the same balanced glyph family as its carrier"
      if prior.size >= u then
        Lean.Macro.throwErrorAt name s!"too many {orientation} views of `{name.getId}`"
      if prior.any fun view => view.variants.map (·.1.getString!) == unique.map (·.1.getId.getString!) then
        Lean.Macro.throwErrorAt name s!"duplicate {orientation} view of `{name.getId}`"
      baseId := Lean.Name.str baseId (if u == 1 then orientation else s!"{orientation}{prior.size}")
    -- Build `u`-channel selector type in `Sort 1`: `∀ (_ : Sort 0), ... (u times) ..., Sort 0`
    let mut body : Lean.Term ← `(Sort 0)
    match u with
    | 2 => body ← `(N.Binary)
    | 1 | 3 => body ← `(N.Ternary)
    | 4 => body ← `(N.Phase)
    | _ =>
      for _ in [:u] do
        body ← `(∀ (_ : Sort 0), $body)
    let defaultDoc ← `(docComment| /-- Symbolic enumeration type in `Sort 1`. -/)
    let (isPrivate, mainCmd) ← mkMainTypeCmd mods defaultDoc name body
    let currNs ← Lean.Macro.getCurrNamespace
    let fullRef : Lean.Ident := Lean.mkIdentFrom name (currNs ++ name.getId)
    let mut cmds : Array Lean.Command := if views.isEmpty then #[mainCmd] else #[]
    let aliasId ← aliasName.mapM axisId
    if let some a := aliasId.filter (fun _ => views.isEmpty) then
      let aliases := if cyclicBalanced then #[a, Lean.mkIdentFrom a (a.getId.appendAfter "̄")] else #[a]
      for id in aliases do
        if isPrivate then
          cmds := cmds.push <| ← `(command| @[reducible] def $id : Sort 1 := $fullRef)
        else
          cmds := cmds.push <| ← `(command|
            /-- Symbolic alias for an `enumerate` type. -/
            @[expose, reducible] public def $id : Sort 1 := $fullRef)
    let pickIdent := Lean.mkIdentFrom name `c
    for i in [:u] do
      let (vname, symStx, symStr) := unique[i]!
      let childId : Lean.Ident := Lean.mkIdentFrom vname (Lean.Name.str baseId vname.getId.toString)
      let childFullRef : Lean.Ident :=
        Lean.mkIdentFrom vname (Lean.Name.str (currNs ++ baseId) vname.getId.toString)
      let childSymId : Lean.Ident := Lean.mkIdentFrom symStx (Lean.Name.str baseId symStr)
      let topSymId : Lean.Ident := Lean.mkIdentFrom symStx (Lean.Name.mkSimple symStr)
      let lam : Lean.Term ← do
        if u == 1 then `(N.neutral)
        else if u == 3 then
          if i == 0 then `(N.positive)
          else if i == 1 then `(N.neutral)
          else
            let base := Lean.mkIdentFrom vname (currNs ++ baseId ++ unique[0]!.1.getId)
            `(N.Counter $base)
        else if u == 2 then
          if i == 0 then `(N.start) else `(N.flip N.start)
        else if u == 4 then
          let mut phase ← `(N.origin)
          for _ in [:i] do
            phase ← `(N.quarterTurn $phase)
          pure phase
        else
          let mut lam : Lean.Term := pickIdent
          for j in [:u] do
            let idx := u - 1 - j
            if idx == i then
              lam ← `(fun ($pickIdent : Sort 0) => $lam)
            else
              lam ← `(fun (_ : Sort 0) => $lam)
          pure lam
      -- Reused glyphs retain the original global binding. Tuples resolve
      -- the scoped variant from their own field type.
      let bindGlobal := views.isEmpty && (symStx.isIdent || (← Lean.Macro.resolveGlobalName topSymId.getId).isEmpty)
      if isPrivate then
        cmds := cmds.append #[
          ← `(command| def $childId : $fullRef := $lam),
          ← `(command| def $childSymId : $fullRef := $childFullRef)
        ]
        if bindGlobal then
          cmds := cmds.push (← `(command| def $topSymId : $fullRef := $childFullRef))
      else
        cmds := cmds.append #[
          ← `(command|
            /-- Enumeration variant in `Sort 1`. -/
            @[expose] public def $childId : $fullRef := $lam),
          ← `(command|
            /-- Namespaced symbolic variant alias in `Sort 1`. -/
            @[expose] public def $childSymId : $fullRef := $childFullRef)
        ]
        if bindGlobal then
          cmds := cmds.push (← `(command|
            /-- Symbolic variant binding in `Sort 1`. -/
            @[expose] public def $topSymId : $fullRef := $childFullRef))
    -- A static axis exposes just the middle selector of the ternary encoding.
    if u == 1 then
      let x := Lean.mkIdentFrom name (currNs ++ baseId ++ unique[0]!.1.getId)
      let id := Lean.mkIdentFrom name (baseId ++ `equilibrium)
      let ty ← `(N.Product (N.Product $fullRef))
      let witness ← `(N.closed $fullRef $x N.neutral (N.refl $fullRef $x)
        (N.Product $fullRef) (fun a _ k => k a))
      if isPrivate then
        cmds := cmds.push (← `(command| def $id : $ty := $witness))
      else
        cmds := cmds.push (← `(command|
          /-- The sole selector reduces to the neutral channel. -/
          @[expose] public def $id : $ty := $witness))
    -- Give each ternary variant a kernel-checked inversion identity, and verify the 4-step cycle.
    if u == 3 then
      for i in [:3] do
        let src := unique[i]!.1
        let dst := unique[2 - i]!.1
        let x := Lean.mkIdentFrom src (currNs ++ baseId ++ src.getId)
        let y := Lean.mkIdentFrom dst (currNs ++ baseId ++ dst.getId)
        let id := Lean.mkIdentFrom src (baseId ++ src.getId ++ `counter)
        let law ← `(N.Equal $fullRef (N.Counter $x) $y)
        let proof ← `(N.refl $fullRef $y)
        if isPrivate then
          cmds := cmds.push (← `(command| abbrev $id : $law := $proof))
        else
          cmds := cmds.push (← `(command|
            /-- Inversion of this selector, by reduction. -/
            public abbrev $id : $law := $proof))
      if cyclicBalanced then
        let s0 := Lean.mkIdentFrom unique[0]!.1 (currNs ++ baseId ++ unique[0]!.1.getId)
        let s1 := Lean.mkIdentFrom unique[1]!.1 (currNs ++ baseId ++ unique[1]!.1.getId)
        let s2 := Lean.mkIdentFrom unique[2]!.1 (currNs ++ baseId ++ unique[2]!.1.getId)
        for (suffix, phase, first, opposite) in
            #[(`cycle, ← `(N.origin), s0, s2), (`counterCycle, ← `(N.halfTurn N.origin), s2, s0)] do
          let cid := Lean.mkIdentFrom name (baseId ++ suffix)
          let cty ← `(N.Equal N.Phase (N.quarterTurn (N.quarterTurn (N.quarterTurn (N.quarterTurn $phase)))) $phase)
          let cval ← `(N.cycle $phase $first (N.refl $fullRef $first) $s1 (N.refl $fullRef $s1)
            $opposite (N.refl $fullRef $opposite) $s1 (N.refl $fullRef $s1)
            $first (N.refl $fullRef $first) (N.refl $fullRef $first))
          if isPrivate then
            cmds := cmds.push (← `(command| abbrev $cid : $cty := $cval))
          else
            cmds := cmds.push (← `(command|
              /-- Four-step cyclic closure of this axis, by reduction. -/
              public abbrev $cid : $cty := $cval))
    let variants := unique.map fun (v, _, _) => Lean.mkIdentFrom v (baseId ++ v.getId)
    let glyphs : Array Lean.StrLit := unique.map fun (_, _, g) => Lean.quote g
    if isView then
      let dir : Lean.StrLit := Lean.quote orientation
      let gauge : Lean.NumLit := Lean.quote prior.size
      cmds := cmds.push (← `(command| sugarAxis% $name [$variants,*] [$glyphs,*] [$dir $gauge $[as $aliasId]?]))
    else
      cmds := cmds.push (← `(command| sugarAxis% $name [$variants,*] [$glyphs,*]))
    return Lean.mkNullNode cmds

elab_rules : command
  | `($mods:declModifiers enumerate $name:ident $[as $aliasName:sugarAxis]? :
        $entries:sugarEnumEntry*) => inDomain (expandEnumeration mods name aliasName entries false)

/-- A vertical header selects a product type or names its opening state. -/
declare_syntax_cat sugarDynName
/-- A macron can follow an identifier or a reserved axis such as λ or ∇. -/
syntax sugarAxis (noWs "̄")? : sugarDynName

private def dynNameId (a : Lean.TSyntax `sugarDynName) : Lean.MacroM Lean.Ident := do
  let id ← axisId ⟨a.raw[0]⟩
  if a.raw[1].isNone then return id
  return Lean.mkIdentFrom a (id.getId.appendAfter "̄")

open Lean in
/-- Remember the forward spelling for an optional explicit anti-axis. -/
private initialize forwardAxes :
    EnvExtension (Array (Name × Option String × Array (Name × String))) ←
  registerEnvExtension (pure #[])

open Lean in
/-- A reused glyph keeps its original global binding. For a new carrier, prefer
the balanced axis most recently declared in the enclosing namespace. -/
private initialize localAxisTypes : EnvExtension (NameMap Name) ←
  registerEnvExtension (pure {})

/-- Cyclic `dynamize` axis loop: opens and closes with `loop` on the exact same state,
stepping through intermediate states with `then`. -/
syntax (name := dynamizeLoop) (priority := high)
  withPosition(declModifiers "dynamize " ident (" as " sugarDynName)?
    colGt "loop" sugarEnumEntry
    (colGt "then" sugarEnumEntry)*
    (colGt "loop" sugarEnumEntry)?) : command

/-- Unclosed loop diagnostic shared with nLint. -/
def unclosedLoopError : String :=
  "unclosed `loop`: close with `loop` returning to the opening state"

/-- Only a singleton equilibrium can omit the final conjunction. -/
def missingTraceEnd : String :=
  "finish a moving `dynamize` trace with `and` on its last explicit row"

/-- The fourth tick is derived for both projected and nested cycles. -/
def redundantReturnError : String :=
  "redundant return row: a period-four cycle closes from three rows"

private def enumEntryKey (e : Lean.TSyntax `sugarEnumEntry) : Lean.MacroM (Lean.Ident × String) :=
  match e with
  | `(sugarEnumEntry| $v0:ident $vrest:sugarWord* as $sym:sugarVariantSym) =>
    return (entryName v0 vrest, ← variantSymStr sym)
  | `(sugarEnumEntry| $v0:ident $vrest:sugarWord* as $sym:ident) =>
    return (entryName v0 vrest, sym.getId.toString)
  | `(sugarEnumEntry| $sym:sugarVariantSym) => do
    let s ← variantSymStr sym
    return (Lean.mkIdentFrom sym (Lean.Name.mkSimple s), s)
  | _ => Lean.Macro.throwError "invalid `dynamize` loop entry; expected `<Name> as <Sym>`"

open Lean Elab Command in
/-- Both surface syntaxes use the same canonical order as the generated selectors. -/
private def registerAxis (name : Ident) (aliasId : Option Ident) : CommandElabM Unit := do
  let key ← resolveGlobalConstNoOverload name
  let some variants := (axes.getState (← getEnv)).find? key
    | throwErrorAt name "missing selector declarations"
  let rank ← match variants.map Prod.snd with
    | #["↑", "─", "↓"] | #["─"] => pure (0, 1)
    | #["↻", "∅", "↺"] | #["∅"] => pure (1, 0)
    | _ => throwErrorAt name "a dynamize axis requires a balanced cycle or a neutral singleton"
  checkRank (aliasId.getD name) rank
  modifyEnv fun env => tensorRanks.addEntry env (key, rank)
  let rows := variants.map fun v => Lean.mkConst v.1
  let cycles := if rows.size == 3 then #[rows.push rows[1]!] else #[]
  beginTensor key aliasId cycles (some rows[rows.size / 2]!)
  let ns ← getCurrNamespace
  let ty := ns ++ (aliasId.getD name).getId
  modifyEnv fun env =>
    let types := variants.foldl (init := localAxisTypes.getState env) fun m (_, glyph) =>
      m.insert (Name.str ns glyph) ty
    let env := localAxisTypes.setState env types
    if variants.size == 1 then env else
      let fwd := variants.map fun (id, glyph) => (Name.mkSimple id.getString!, glyph)
      let entry := (ns ++ name.getId, aliasId.map (·.getId.getString!), fwd)
      forwardAxes.setState env ((forwardAxes.getState env).push entry)

/-- Concise `dynamize` axis listing its unique states with `with`, `or`, `and`. -/
syntax (name := dynamizeWithAxis) (priority := high)
  withPosition(declModifiers "dynamize " ident (" as " sugarDynName)?
    colGt "with" sugarEnumEntry
    (colGt "or" sugarEnumEntry)*
    (colGt "and" sugarEnumEntry)?) : command

open Lean Elab Command in
elab_rules : command
  | `($mods:declModifiers dynamize $name:ident $[as $aliasName:sugarDynName]?
        with $first:sugarEnumEntry $[or $mid:sugarEnumEntry]* $[and $last:sugarEnumEntry]?) => inDomain do
    let entries := (#[first] ++ mid) ++ last.toArray
    let aliasIdent? ← liftMacroM <| aliasName.mapM dynNameId
    if let some a := aliasIdent? then
      if a.getId.getString!.endsWith "̄" then
        throwErrorAt a s!"anti-axis `{a.getId}` is synthesized automatically from `{name.getId}`"
    let aliasAxis? : Option (TSyntax `sugarAxis) := aliasName.map fun a => ⟨a.raw[0]⟩
    let ns ← getCurrNamespace
    let full := ns ++ name.getId
    let key := ((← resolveGlobalName name.getId).find? fun (key, fields) =>
      fields.isEmpty && privateToUserName key == full).map Prod.fst
    let views := (axisViews.getState (← getEnv)).getD (key.getD full) #[]
    if let some first := views[0]? then
      unless (aliasIdent?.map (ns ++ ·.getId)) == first.alias.map privateToUserName do
        throwErrorAt name "axis view must use the same alias as its carrier"
    expandEnumeration mods name aliasAxis? entries true (some views)
    if views.isEmpty then registerAxis name aliasIdent?

open Lean Elab Command in
elab_rules : command
  | `($mods:declModifiers dynamize $name:ident $[as $aliasName:sugarDynName]?
        loop $first:sugarEnumEntry $[then $steps:sugarEnumEntry]* $[loop $close:sugarEnumEntry]?) => inDomain do
    let some close := close
      | throwErrorAt (steps.back?.getD first) unclosedLoopError
    let (openId, openSym) ← liftMacroM (enumEntryKey first)
    let (closeId, closeSym) ← liftMacroM (enumEntryKey close)
    unless openId.getId == closeId.getId && openSym == closeSym do
      throwErrorAt close
        s!"loop mismatch in `{name.getId}`: closing `loop` must return to `{openId.getId} as {openSym}`"
    let aliasIdent? ← liftMacroM <| aliasName.mapM dynNameId
    let ns ← getCurrNamespace
    let fullAxis := ns ++ name.getId
    let pending := forwardAxes.getState (← getEnv)
    if let some (_, expectedAlias?, fwd) := pending.find? (·.1 == fullAxis) then
      unless pending.back?.any (·.1 == fullAxis) do
        throwErrorAt name s!"orientations of `{name.getId}` must be declared immediately next to each other"
      -- Explicit dual block: check the spelling against the already verified counterCycle.
      let expected : Array (Name × String) := #[fwd[2]!, fwd[1]!, fwd[0]!, fwd[1]!]
      let actualEntries := #[first] ++ steps
      let mut actual : Array (Name × String) := #[]
      for e in actualEntries do
        let (vid, vsym) ← liftMacroM (enumEntryKey e)
        actual := actual.push (vid.getId, vsym)
      unless actual == expected do
        throwErrorAt first
          s!"invalid anti-cycle for `{name.getId}`: expected reversed cycle `{fwd[2]!.1} as {fwd[2]!.2}`, `{fwd[1]!.1} as {fwd[1]!.2}`, `{fwd[0]!.1} as {fwd[0]!.2}`, `{fwd[1]!.1} as {fwd[1]!.2}`"
      if let some baseAlias := expectedAlias? then
        let some a := aliasIdent? | throwErrorAt name s!"anti-axis must declare alias `as {baseAlias}̄`"
        unless a.getId.getString! == baseAlias ++ "̄" do
          throwErrorAt a s!"anti-axis alias must be `{baseAlias}̄`, got `{a.getId}`"
      else if let some a := aliasIdent? then
        -- An unnamed forward axis has no generated alias.
        let fullRef := mkIdentFrom name fullAxis
        expandBlock mods fun mods => do
          if !mods.raw[2].isNone && mods.raw[2][0].getKind == `Lean.Parser.Command.private then
            `(command| @[reducible] def $a : Sort 1 := $fullRef)
          else
            `(command|
              /-- Anti-axis alias in `Sort 1`. -/
              @[expose, reducible] public def $a : Sort 1 := $fullRef)
      modifyEnv fun env => forwardAxes.setState env (pending.filter (·.1 != fullAxis))
    else
      if let some a := aliasIdent? then
        if a.getId.getString!.endsWith "̄" then
          throwErrorAt a s!"anti-axis `{a.getId}` declared before its forward axis `{name.getId}`"
      let entries := #[first] ++ steps
      let aliasAxis? : Option (TSyntax `sugarAxis) := aliasName.map fun a => ⟨a.raw[0]⟩
      expandEnumeration mods name aliasAxis? entries true
      registerAxis name aliasIdent?

/-- Enumerate river: `with <v1> or <v2> [or <v3>]*`. Keep a trailing `and`
parseable so both Lean and the syntax linter diagnose the wrong connector cleanly. -/
syntax (name := enumerateRiver)
  withPosition(declModifiers "enumerate " ident (" as " sugarAxis)?
    colGt "with" sugarEnumEntry (colGt "or" sugarEnumEntry)*
    (colGt "and" sugarEnumEntry)?) : command

/-- Connector diagnostic shared with nLint. -/
def enumAndError : String :=
  "use `or` for every variant in `enumerate`; `and` is for `structure` fields"

macro_rules
  | `($mods:declModifiers enumerate $name:ident $[as $aliasName:sugarAxis]?
        with $first:sugarEnumEntry $[or $more:sugarEnumEntry]* $[and $bad:sugarEnumEntry]?) => do
    if let some bad := bad then
      Lean.Macro.throwErrorAt bad enumAndError
    let entries := #[first] ++ more
    `(command|
      $mods:declModifiers enumerate $name:ident $[as $aliasName:sugarAxis]? :
        $entries:sugarEnumEntry*)

/-- Subsequent colon fields may retain the original bare line separator. -/
declare_syntax_cat sugarNextField
/-- A field following the first, optionally joined with `and`. -/
syntax "and"? sugarStructField : sugarNextField

open Lean in
/-- A product field after resolving type aliases and any pinned selector. -/
structure FieldInfo where
  /-- Projection name, or a positional label for anonymous fields. -/
  label : String
  /-- Canonical axis or component type. -/
  owner : Name
  /-- Resolved value constraint. -/
  pin : Option Name
  deriving Inhabited

open Lean in
/-- Product layouts shared by the verifier and the native backend. -/
initialize products : SimplePersistentEnvExtension (Name × Array FieldInfo)
    (NameMap (Array FieldInfo)) ←
  let add := fun (m : NameMap (Array FieldInfo)) e => m.insert e.1 e.2
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := mkStateFromImportedEntries add {} }

open Lean Elab Command in
/-- Resolve the nominal owners and add their verified ranks. Definitional
equality of the underlying selector encodings cannot identify an axis. -/
private def resolveLayout (fields : Array (Option Ident × Ident)) :
    CommandElabM (Array FieldInfo × (Nat × Nat)) := do
  let ranks := tensorRanks.getState (← getEnv)
  let mut layout := #[]
  let mut rank := (0, 0)
  for (label, ty) in fields, i in [:fields.size] do
    let owner ← liftTermElabM do
      let t ← Term.elabType ty
      let some owner := (← Meta.withReducible (Meta.whnf t)).constName?
        | throwErrorAt ty "expected a verified axis or cyclic carrier"
      return owner
    let some (q, p) := ranks.find? owner
      | throwErrorAt ty "missing verified tensor rank for {owner}"
    rank := (rank.1 + q, rank.2 + p)
    let field := label.map (·.getId.toString) |>.getD s!"field{i}"
    layout := layout.push (FieldInfo.mk field owner none)
  return (layout, rank)

open Lean Elab Command in
private def recordProduct (name : Ident) (symbol : Option Ident) (layout : Array FieldInfo)
    (rank : Nat × Nat) : CommandElabM Unit := do
  let key ← resolveGlobalConstNoOverload name
  modifyEnv fun env => tensorRanks.addEntry (products.addEntry env (key, layout)) (key, rank)
  beginTensor key symbol

/-- Colon product, including inline and multiline conjunctions. -/
syntax (name := structureDecl) (priority := high)
  withPosition(declModifiers "structure " ident (" as " sugarAxis)? ":"
    colGt sugarStructField (colGt sugarNextField)*) : command

/-- A river starts with one field and joins any additional fields with `and`. -/
syntax (name := structureRiver) (priority := high)
  withPosition(declModifiers "structure " ident (" as " sugarAxis)?
    colGt "with" sugarStructField many(colGt "and" sugarStructField)) : command

elab_rules : command
  | `($_:declModifiers structure $name:ident $[as $_:sugarAxis]? :
        $_:sugarStructField $_:sugarNextField*) =>
    Lean.throwErrorAt name "`structure` has been removed; declare carriers directly with `dynamize`"
  | `($_:declModifiers structure $name:ident $[as $_:sugarAxis]?
        with $_:sugarStructField $[and $_:sugarStructField]*) =>
    Lean.throwErrorAt name "`structure` has been removed; declare carriers directly with `dynamize`"

/-- Indented `recurse <Name> [as <Alias>]:` block listing coupled components (`A ⇄ B`,
`A ⇅ B`, or single type `A`). Expands to a pure `Sort 1` continuation product, optional
alias, `<Name>.mk` / `<Alias>.mk`, and component constructor links for `dynamize`
(zero `inductive`, zero `Sort 2`, zero axioms). -/
syntax (name := recurseDecl)
  withPosition(declModifiers "recurse " ident (" as " ident)? ":" many1(colGt sugarCoupling)) : command

elab_rules : command
  | `($mods:declModifiers recurse $name:ident $[as $aliasName:ident]? :
        $couplings:sugarCoupling*) => inDomain do
    let mut parsed : Array (Option Lean.Ident × Lean.Ident) := #[]
    for c in couplings do
      match c with
      | `(sugarCoupling| $a:ident ⇄ $b:ident) =>
        parsed := parsed.push (none, a) |>.push (none, b)
      | `(sugarCoupling| $a:ident ⇅ $b:ident) =>
        parsed := parsed.push (none, a) |>.push (none, b)
      | `(sugarCoupling| $a:ident) =>
        parsed := parsed.push (none, a)
      | _ =>
        Lean.throwError "invalid `recurse` coupling line; expected `A ⇄ B`, `A ⇅ B`, or `A`"
    expandBlock mods fun mods => do
      let defaultDoc ← `(docComment| /-- Pure `Sort 1` recursive coupling type. -/)
      mkContProductBlock mods defaultDoc name aliasName parsed (emitComponentConstructors := true)
    let (layout, rank) ← resolveLayout parsed
    if let some symbol := aliasName then checkRank symbol rank
    recordProduct name aliasName layout rank

-- Enumerations of equal size have definitionally equal selector encodings.
-- Check names before unfolding selectors, allowing the generated reducible aliases.
open Lean Elab Term Meta in
/-- A reused selector is resolved in its declared enumeration, before
unfolding the axis to its common selector encoding. -/
private def axisGlyph? (ty : Expr) (glyph : Name) : TermElabM (Option Name) := do
  let some axis := (← withReducible (whnf ty)).constName? | return none
  let scopedId := axis ++ glyph
  return if (← getEnv).contains scopedId then some scopedId else none

open Lean in
/-- A named state remembers its phase even when the visible selector is neutral. -/
structure NamedState where
  /-- Elaborated polarity and evolution. -/
  fields : Array Expr
  /-- Full phase at the alias declaration. -/
  phase : Expr
  /-- Resolved declaration for the other direction, also across module boundaries. -/
  opposite : Name

open Lean in
/-- Index state information by resolved declaration name. -/
initialize stateAliases : SimplePersistentEnvExtension (Name × NamedState) (NameMap NamedState) ←
  let add := fun (m : NameMap NamedState) (e : Name × NamedState) => m.insert e.1 e.2
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := mkStateFromImportedEntries add {} }

open Lean in
/-- A coupled label retains the checked constructor application. Each child
keeps its own phase, including at a neutral crossing. -/
structure CoupledState where
  /-- The original row, with the component aliases still intact. -/
  value : Expr
  /-- The generated counter-state, or this label for a fixed point. -/
  opposite : Name

open Lean in
/-- Coupled states may themselves be components of an imported trace. -/
initialize coupledStates : SimplePersistentEnvExtension (Name × CoupledState) (NameMap CoupledState) ←
  let add := fun (m : NameMap CoupledState) (e : Name × CoupledState) => m.insert e.1 e.2
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := mkStateFromImportedEntries add {} }

-- Resolve a macron through its base declaration, even in the presence of a literal lookalike.
private def counterKey (base : Lean.Name) : Lean.Name := base.appendAfter "̄"

open Lean Elab Term in
private def elabStateId (id : Ident) (expected : Option Expr) : TermElabM Expr := do
  if let .str ns last := id.getId then
    let projection := !ns.isAnonymous && last == "counter"
    if projection || last.endsWith "̄" then
      let base := if projection then ns else Name.str ns (last.dropEnd 1).toString
      if let [(key, [])] ← resolveGlobalName base then
        let coupled := coupledStates.getState (← getEnv)
        if let some entry := coupled.find? key then
          if coupled.contains entry.opposite then return Lean.mkConst entry.opposite
        if let some entry := (stateAliases.getState (← getEnv)).find? key then
          if (stateAliases.getState (← getEnv)).contains entry.opposite then
            return Lean.mkConst entry.opposite
      -- Barred axis aliases are types, independent of the state registry.
      unless projection do
        if let [(key, [])] ← resolveGlobalName id.getId then
          if (← getConstInfo key).type.isSort then return Lean.mkConst key
      throwErrorAt id "unknown identifier {id}: no verified counter-state"
  elabTerm id expected

open Lean Elab Term in
/-- Ordinary terms use the same verified states as river rows. -/
@[term_elab barredTerm] def elabBarred : TermElab := fun stx expected =>
  elabStateId (barredId stx) expected

open Lean Elab Term in
/-- The same return reference is available in terms and as a trace operand. -/
@[term_elab strokeTerm] def elabStroke : TermElab := fun stx expected =>
  elabStateId (strokeId stx) expected

open Lean Elab Term Meta in
/-- Elaborate a constructor tuple with the exact number and types of fields. -/
elab "sugarTuple% " ctor:ident "[" args:ident,* "]" : term => do
  let mut value ← elabTerm ctor none
  let mut ty ← inferType value
  for arg in args.getElems do
    let .forallE _ field rest _ := ty
      | throwErrorAt arg "`dynamize` tuple has too many values"
    let mut id := arg
    if #["↑", "─", "↓", "↻", "∅", "↺", "→", "←"].any (Name.mkSimple · == arg.getId) then
      if let some scopedId ← axisGlyph? field arg.getId then
        id := mkIdentFrom arg scopedId
    let v ← elabStateId id none
    let actual ← inferType v
    unless ← withReducible (isDefEq actual field) do
      throwErrorAt arg "`dynamize` type mismatch: {arg} has type {actual}, expected {field}"
    value := mkApp value v
    ty := rest.instantiate1 v
  if ty.isForall then
    throwErrorAt ctor "`dynamize` tuple has too few values"
  return value

/-- Internal typed trace row, optionally paired with an observation. -/
declare_syntax_cat sugarTraceRow
/-- The observation has already been assigned the first component's constructor. -/
syntax term (" as " term)? : sugarTraceRow

open Lean Elab Term Meta in
/-- Recognize the evolution channel by type. Equal-size axes share
a kernel encoding, so comparing only to N.neutral would also accept ─. -/
private def isEvolution (channel : Expr) : TermElabM Bool := do
  let actual ← inferType channel
  let some sym ← axisGlyph? actual (Name.mkSimple "∅") | return false
  let staticValue := Lean.mkConst sym
  let expected ← inferType staticValue
  unless ← withReducible (isDefEq actual expected) do return false
  unless ← isDefEq staticValue (Lean.mkConst ``N.neutral) do return false
  return true

open Lean Elab Term Meta in
/-- Lift the first visible polarity, retaining legacy four-phase selectors. -/
private def initialPhase (p : Expr) : TermElabM Expr := do
  let ty ← inferType p
  if ← isDefEq ty (Lean.mkConst ``N.Phase) then return p
  unless ← isDefEq ty (Lean.mkConst ``N.Ternary) do throwError "expected polarity"
  return mkApp (Lean.mkConst ``N.initialPhase) p

open Lean Elab Term Meta in
/-- Unfold reducible product aliases, including aliases introduced by a trace. -/
private def pinsFor (state : Expr) : TermElabM (Array (Option Name)) := do
  let some key := (← withReducible (whnf (← inferType state))).constName? | return #[]
  return ((products.getState (← getEnv)).getD key #[]).map FieldInfo.pin

open Lean Elab Term in
/-- A pinned first selector leaves the second selector on a forward orbit.
Its middle crossings are visible values, never a command to halt. -/
private def traceAxes (fields : Array Expr) (pins : Array (Option Name)) :
    TermElabM (Expr × Expr) := do
  let #[left, right] := fields | throwError "expected two state fields"
  if let #[some _, none] := pins then
    return (right, Lean.mkConst ``N.positive)
  unless ← isEvolution right do throwError "expected an evolution channel"
  return (left, right)

open Lean Elab Term Meta in
/-- Keep the nominal axis on the result of Counter, whose kernel type is Ternary. -/
private def counterAxis (x : Expr) : TermElabM Expr := do
  let axis ← inferType x
  unless ← isDefEq axis (Lean.mkConst ``N.Ternary) do return x
  let typed := mkLambda `x .default axis (mkBVar 0)
  return mkApp typed (mkApp (Lean.mkConst ``N.Counter) x)

open Lean in
/-- A pinned turnaround advances with an implicit positive tick in both traces.
Inversion shifts it by two phases, including at a neutral opening. -/
def counterTurnaroundPhase (inverted : Expr) : Expr :=
  mkApp (Lean.mkConst ``N.halfTurn) (mkApp (Lean.mkConst ``N.initialPhase)
    (mkApp (Lean.mkConst ``N.Counter) inverted))

open Lean Elab Term Meta in
/-- Build the canonical kernel `N.Phase` for quarter-turn index `0..3`. -/
def phaseAt (k : Nat) : Expr :=
  match k % 4 with
  | 0 => Lean.mkConst ``N.origin
  | 1 => mkApp (Lean.mkConst ``N.quarterTurn) (Lean.mkConst ``N.origin)
  | 2 => mkApp (Lean.mkConst ``N.halfTurn) (Lean.mkConst ``N.origin)
  | _ => mkApp (Lean.mkConst ``N.quarterTurn) (mkApp (Lean.mkConst ``N.halfTurn) (Lean.mkConst ``N.origin))

open Lean in
/-- With constant direction, the next observation distinguishes the two
neutral starts. Only a neutral crossing may be omitted in concise syntax. -/
def findTickStart {m : Type → Type} [Monad m] (values : Array Expr) (direction : Expr)
    (equal : Expr → Expr → m Bool) (gap := 4) : m (Option Expr) := do
  if values.size != (if gap < 4 then 3 else 4) then return none
  for i in [:4] do
    let start := phaseAt i
    let mut phase := start
    let mut ok := true
    for k in [:4] do
      let visible := mkApp (Lean.mkConst ``N.polarity) phase
      let value := if k == gap then Lean.mkConst ``N.neutral else values[if k < gap then k else k - 1]!
      unless ← equal visible value do
        ok := false
        break
      phase := mkApp2 (Lean.mkConst ``N.tick) direction phase
    if ok && (← equal phase start) then return some start
  return none

open Lean Elab Term Meta in
/-- Recover the two quarter-turn starts. A compact source can omit one
projection, but witnesses and the native compiler always check all four. -/
def findQuadrature {m : Type → Type} [Monad m] (rows : Array (Expr × Expr))
    (equal : Expr → Expr → m Bool) (gap := 4) : m (Option (Nat × Nat)) := do
  if rows.size != (if gap < 4 then 3 else 4) then return none
  for s0 in [:4] do
    for s1 in [:4] do
      if s0 % 2 == s1 % 2 then continue
      let mut ok := true
      for (p, e) in rows, i in [:rows.size] do
        let k := if i < gap then i else i + 1
        let vp := mkApp (Lean.mkConst ``N.polarity) (phaseAt (s0 + k))
        let ve := mkApp (Lean.mkConst ``N.polarity) (phaseAt (s1 + k))
        unless (← equal vp p) && (← equal ve e) do
          ok := false
          break
      if ok then return some (s0, s1)
  return none

open Lean Elab Term Meta in
/-- Check imported alias metadata against the actual state definition. -/
private def stateFields (v : Expr) : TermElabM (Array Expr × Option Expr) := do
  let some key := v.consumeMData.constName? | return (v.consumeMData.getAppArgs, none)
  let some entry := (stateAliases.getState (← getEnv)).find? key
    | throwError "unregistered state alias {v}"
  let #[x, y] := entry.fields | throwError "expected polarity and evolution"
  let pair := mkApp4 (Lean.mkConst ``N.pair) (← inferType x) (← inferType y) x y
  unless ← isDefEq v pair do throwError "state metadata does not match {v}"
  return (entry.fields, some entry.phase)

open Lean Elab Term in
private def openingPhase (p e : Expr) (named : Option Expr) (pins : Array (Option Name))
    (counter : Bool) (parts : Array Expr) : TermElabM Expr := do
  if let some phase := named then return phase
  if counter then
    if let #[some _, none] := pins then return counterTurnaroundPhase p
  if parts.size == 4 && pins.all (·.isNone) && (← Meta.isDefEq p (Lean.mkConst ``N.neutral)) then
    let values ← parts.mapM fun part => do return (← stateFields part).1[0]!
    if let some phase ← findTickStart values e (fun x y => Meta.isDefEq x y) then
      return phase
  initialPhase p

open Lean Elab Term in
/-- Replay the checked trace from its opening, keeping the two neutral crossings distinct. -/
private def stateAt (rows : Array Expr) (offset : Nat) (opposite : Name) (counter : Bool) :
    TermElabM NamedState := do
  let some row := rows[offset]? | throwError "state label outside trace"
  let pins ← pinsFor rows[0]!
  if rows.size == 4 && pins.all (·.isNone) then
    let mut pairs := #[]
    let mut twoFields := true
    for r in rows do
      let args := r.consumeMData.getAppArgs
      if args.size == 2 then
        pairs := pairs.push (args[0]!, args[1]!)
      else
        twoFields := false
    if twoFields then
      if let some (s0, _) ← findQuadrature pairs (fun x y => Meta.isDefEq x y) then
        return ⟨row.consumeMData.getAppArgs, phaseAt (s0 + offset), opposite⟩
  if rows.size == 1 then
    let fields := row.consumeMData.getAppArgs
    return ⟨fields, ← initialPhase fields[0]!, opposite⟩
  let (p, e) ← traceAxes rows[0]!.consumeMData.getAppArgs pins
  let mut phase ← openingPhase p e none pins counter rows
  for _ in [:offset] do
    phase := mkApp2 (Lean.mkConst ``N.tick) e phase
  return ⟨row.consumeMData.getAppArgs, phase, opposite⟩

open Lean Elab Command in
/-- An explicit barred label must agree with the generated state, including its phase.
A halt can still declare its own explicit opposite. -/
private def recordState (id : Ident) (n : Name) (rows : Array Expr) (offset : Nat)
    (counter : Bool) : CommandElabM Unit := do
  let aliases := stateAliases.getState (← getEnv)
  let (entry, baseUpdate?) ← liftTermElabM do
    let entry ← stateAt rows offset (counterKey n) counter
    if let some prior := aliases.find? n then
      unless (← Meta.isDefEq (Lean.mkConst n) rows[offset]!) &&
          (← Meta.isDefEq prior.phase entry.phase) do
        throwErrorAt id "state alias `{n}` does not match its previously checked phase"
    if let .str ns s := n then
      if s.endsWith "̄" then
        let base := Name.str ns (s.dropEnd 1).toString
        let some forward := aliases.find? base
          | throwErrorAt id "anti-state `{id}` declared before its forward state `{base}`"
        let expected ← forward.fields.mapM counterAxis
        unless entry.fields.size == expected.size do
          throwErrorAt id "anti-state `{id}` has wrong arity for N.Counter of `{base}`"
        for x in entry.fields, y in expected do
          unless ← Meta.isDefEq x y do
            throwErrorAt id "anti-state `{id}` does not match N.Counter of `{base}`"
        let actual := Lean.mkConst n
        let row := rows[offset]!
        unless ← Meta.withReducible (Meta.isDefEq (← Meta.inferType actual) (← Meta.inferType row)) do
          throwErrorAt id "anti-state `{id}` belongs to a different product"
        unless ← Meta.isDefEq actual row do
          throwErrorAt id "anti-state `{id}` does not match the checked row"
        if let some generated := aliases.find? n then
          unless ← Meta.isDefEq entry.phase generated.phase do
            throwErrorAt id "anti-state `{id}` has the wrong neutral crossing for `{base}`"
        return ({ entry with opposite := base }, some (base, { forward with opposite := n }))
    -- Even a neutral pinned turnaround has two distinct phases.
    let selfDual ← if rows.size == 1 then
        entry.fields.allM fun x => do Meta.isDefEq x (← counterAxis x)
      else pure false
    return (if selfDual then { entry with opposite := n } else entry, none)
  if aliases.contains n then return
  modifyEnv fun env =>
    let env := stateAliases.addEntry env (n, entry)
    match baseUpdate? with
    | some pair => stateAliases.addEntry env pair
    | none => env

open Lean Elab Term Meta in
/-- Unpack one product layer without reducing away the component names. -/
private def componentArgs? (v : Expr) : TermElabM (Option (Array Expr)) := do
  let env ← getEnv
  let ty ← inferType v
  let some owner := (← withReducible (whnf ty)).constName? | return none
  let layouts := products.getState env
  let some fs := layouts.find? owner | return none
  unless !fs.isEmpty && fs.all (fun f => layouts.contains f.owner) do return none
  let value ← if let some key := v.consumeMData.constName? then do
      let some entry := (coupledStates.getState env).find? key
        | throwError "unregistered coupled state {v}"
      unless (← withReducible (isDefEq ty (← inferType entry.value))) && (← isDefEq v entry.value) do
        throwError "coupled state metadata does not match {v}"
      pure entry.value
    else pure v
  let args := value.consumeMData.getAppArgs
  unless args.size == fs.size do throwError "wrong component count for {owner}"
  return some args

open Lean Elab Term in
/-- Only the proof traverses the leaves. The witness keeps the original
product and its constructor so downstream traces can use the whole row. -/
private partial def stateLeaves (v : Expr) : TermElabM (Array Expr) := withIncRecDepth do
  let some args ← componentArgs? v | return #[v]
  args.flatMapM stateLeaves

open Lean Elab Term Meta in
/-- Check an observation against the actual pair. A direct halt consumes the
preceding pair and requires both sums to reduce to the middle selector. -/
private def checkedHalt (prev obs : Expr) (direct : Bool) : TermElabM (Array Expr) := do
  let #[a, b] := prev.consumeMData.getAppArgs | throwError "expected a pair of states"
  let left := (← stateFields a).1
  let right := (← stateFields b).1
  let observed := obs.consumeMData.getAppArgs
  unless observed.size == 2 do
    throwError "expected polarity and evolution"
  unless ← isEvolution observed[1]! do throwError "expected a static evolution"
  let mut sums := #[]
  for x in left, y in right, z in observed, i in [:2] do
    let expected ← inferType z
    -- Legacy four-phase observations have no ternary polarity sum.
    if !direct && i == 0 && !(← isDefEq expected (Lean.mkConst ``N.Ternary)) then
      continue
    unless ← withReducible (#[x, y].allM fun v => do isDefEq (← inferType v) expected) do
      throwError "incompatible axes in static halt"
    let sum := mkApp2 (Lean.mkConst ``N.combine) x y
    let neutral ← isDefEq z (Lean.mkConst ``N.neutral)
    unless (neutral || (!direct && i == 0)) && (← isDefEq sum z) do
      throwError "static halt rejected: {x} and {y} do not cancel to {z}"
    if neutral then sums := sums.push sum
  return sums

/-- Shared diagnostic for a moving singleton in source and elaborated traces. -/
def movingSingletonError : String :=
  "a single `dynamize` row requires static evolution (∅)"

open Lean in
/-- Each edge is checked by reduction and retained in the kernel witness. -/
private structure TraceCheck where
  axis : Expr
  expected : Expr
  actual : Expr
  proof : Option Expr := none

open Lean Elab Term Meta in
private def checkTick (expected actual : Expr) : TermElabM TraceCheck := do
  unless ← isDefEq expected actual do
    throwError "invalid `dynamize` step: expected one tick with unchanged direction, got {actual}"
  return ⟨← inferType expected, expected, actual, none⟩

open Lean in
/-- Every search result must supply equality evidence to the kernel. -/
private def closeTrace (kType : Expr) (states : Array Expr) (checks : Array TraceCheck)
    (halted : Array Expr := #[]) : Expr := Id.run do
  let mut trace := mkLambda `k .default kType (mkAppN (mkBVar 0) states)
  for channel in halted do
    let proof := mkApp2 (Lean.mkConst ``N.refl) (Lean.mkConst ``N.Ternary) channel
    trace := mkApp4 (Lean.mkConst ``N.halted) channel proof kType trace
  for ⟨axis, x, y, evidence⟩ in checks do
    let proof := evidence.getD (mkApp2 (Lean.mkConst ``N.refl) axis x)
    let build := mkLambda `x .default axis (mkLambda `y .default axis trace)
    trace := mkApp6 (Lean.mkConst ``N.closed) axis x y proof kType build
  return trace

open Lean Elab Term Meta in
/-- A difference anywhere in the two ordered component histories suffices.
Compare selectors, never their display names or the names of their carriers. -/
private def separationChecks (states : Array Expr) : TermElabM (Array TraceCheck) := do
  let some first ← componentArgs? states[0]! | return #[]
  let histories ← first.mapIdxM fun i _ => do
    states.flatMapM fun state => do
      let some args ← componentArgs? state | throwError "expected a coupled state"
      let leaves ← stateLeaves args[i]!
      leaves.flatMapM fun leaf => do return (← stateFields leaf).1
  let mut checks := #[]
  for i in [:histories.size] do
    for j in [i+1:histories.size] do
      let xs := histories[i]!
      let ys := histories[j]!
      if xs.size != ys.size then continue
      let mut apart := none
      for x in xs, y in ys do
        if ← isDefEq x y then continue
        let test := mkApp2 (Lean.mkConst ``N.phaseApart) (← initialPhase x) (← initialPhase y)
        if ← isDefEq test (Lean.mkConst ``N.start) then
          apart := some test
          break
      let some test := apart
        | throwError "invariant diagonal: components {i+1} and {j+1} are in-phase on every tick"
      checks := checks.push ⟨Lean.mkConst ``N.Binary, test, Lean.mkConst ``N.start, none⟩
  return checks

open Lean in
/-- Check the four projections, return projection and closure with N.cycle. -/
private def cycleCheck (start : Expr) (values : Array Expr) : TraceCheck := Id.run do
  let refl := mkApp (Lean.mkConst ``N.refl) (Lean.mkConst ``N.Ternary)
  let mut proof := mkApp (Lean.mkConst ``N.cycle) start
  let mut phase := start
  for value in values do
    proof := mkApp2 proof value (mkApp refl value)
    phase := mkApp (Lean.mkConst ``N.quarterTurn) phase
  let first := values[0]!
  proof := mkApp3 proof first (mkApp refl first) (mkApp refl first)
  return ⟨Lean.mkConst ``N.Phase, phase, start, some proof⟩

open Lean in
private structure Rotation where
  starts : Nat × Nat
  pairs : Array (Expr × Expr)
  names : Array (Option Expr)

open Lean Elab Term Meta in
/-- Recover the phases of every oscillator from the entire traversal. A
single opening selector cannot distinguish motion from a stationary axis. -/
private def rotations? (components : Array (Array Expr)) :
    TermElabM (Option (Array Rotation)) := do
  if components.size != 4 then return none
  let mut rotations := #[]
  for j in [:components[0]!.size] do
    let mut pairs := #[]
    let mut names := #[]
    for parts in components do
      let part := parts[j]!
      if (← pinsFor part).any (·.isSome) then return none
      let (fields, named) ← stateFields part
      let #[x, y] := fields | return none
      unless ← fields.allM (fun v => do isDefEq (← inferType v) (Lean.mkConst ``N.Ternary)) do
        return none
      pairs := pairs.push (x, y)
      names := names.push named
    let some starts ← findQuadrature pairs (fun x y => isDefEq x y) | return none
    rotations := rotations.push (Rotation.mk starts pairs names)
  return some rotations

open Lean Elab Term in
/-- Retain both cycles and their relative phase as kernel obligations. -/
private def quadratureChecks (rotations : Array Rotation) : TermElabM (Array TraceCheck) := do
  let mut checks := #[]
  for ⟨(a, b), pairs, names⟩ in rotations do
    let (early, late) := if (a + 1) % 4 == b then (a, b) else (b, a)
    checks := checks.push (← checkTick (mkApp (Lean.mkConst ``N.quarterTurn) (phaseAt early)) (phaseAt late))
    checks := checks.push (cycleCheck (phaseAt a) (pairs.map Prod.fst))
    checks := checks.push (cycleCheck (phaseAt b) (pairs.map Prod.snd))
    for named in names, i in [:names.size] do
      if let some phase := named then
        checks := checks.push (← checkTick (phaseAt (a + i)) phase)
  return checks

open Lean Elab Term Meta in
/-- Track the full phase of each component. Only project to polarity when
checking a visible row. Closure compares the phases themselves. -/
private def checkTrace (kType : Expr)
    (rows : Array (Syntax × Expr × Option Expr)) (direct : Option (Syntax × Expr))
    (counter := false) : TermElabM Expr := do
  let components ← rows.mapM fun (row, value, _) => withRef row (stateLeaves value)
  let numParts := components[0]!.size
  unless numParts > 0 && components.all (·.size == numParts) do
    throwError "inconsistent component count in trace"
  let values := rows.map (·.2.1)
  let mut checks ← if rows.size > 1 then withRef rows[0]!.1 (separationChecks values) else pure #[]
  if direct.isNone && rows.all (·.2.2.isNone) then
    if let some rotations ← rotations? components then
      return closeTrace kType values (checks ++ (← quadratureChecks rotations))
    if rows.size == 1 then
      let row := rows[0]!.1
      let neutral := Lean.mkConst ``N.neutral
      let mut halted := #[]
      for part in components[0]! do
        let (fields, _) ← stateFields part
        let #[p, e] := fields | throwErrorAt row "a static state needs two selectors"
        unless (← isDefEq p neutral) && (← isDefEq e neutral) do
          throwErrorAt row "a static self-loop requires every axis to be neutral (─ and ∅)"
        checks := checks.push (← checkTick neutral p)
        checks := checks.push (← checkTick neutral e)
        halted := halted.push e
      return closeTrace kType values checks halted
  let mut states := #[]
  let mut start := #[]
  let mut next := #[]
  let mut channels := #[]
  let mut halted : Array Expr := #[]
  let neutral := Lean.mkConst ``N.neutral
  for (row, value, output) in rows, parts in components do
    let initial := states.isEmpty
    if !initial && (← next.zip start |>.allM fun (x, y) => isDefEq x y) then
      if states.size > 1 then throwErrorAt row "cannot continue after cycle closure"
      if ← channels.allM (isDefEq · neutral) then
        throwErrorAt row "a static fixed point takes exactly one row"
    unless halted.isEmpty do
      throwErrorAt row "`dynamize` cannot continue after a static halt (∅)"
    for part in parts, i in [:parts.size] do
      let (fields, named) ← stateFields part
      let pins ← pinsFor part
      for pin in pins, actual in fields do
        if let some key := pin then
          let expected ← if counter then counterAxis (Lean.mkConst key) else pure (Lean.mkConst key)
          unless ← isDefEq expected actual do
            throwErrorAt row "pinned field must remain {expected}, got {actual}"
          checks := checks.push (← checkTick expected actual)
      let (p, e) ← withRef row (traceAxes fields pins)
      if initial then
        start := start.push (← openingPhase p e named pins counter (components.map (·[i]!)))
        channels := channels.push e
      else
        checks := checks.push (← withRef row (checkTick channels[i]! e))
      let phase := if initial then start[i]! else next[i]!
      if let some actual := named then
        checks := checks.push (← withRef row (checkTick phase actual))
      let visible := if ← isDefEq (← inferType p) (Lean.mkConst ``N.Phase) then phase
                     else mkApp (Lean.mkConst ``N.polarity) phase
      checks := checks.push (← withRef row (checkTick visible p))
    let current := if initial then start else next
    next := current.zipWith
      (fun phase e => mkApp2 (Lean.mkConst ``N.tick) e phase) channels
    states := states.push value
    if let some obs := output then
      if let some channel := obs.consumeMData.getAppArgs.back? then
        if (← isEvolution channel) && (← isDefEq channel neutral) then
          halted ← withRef row (checkedHalt value obs false)
    else if !initial && channels.size == 2 && parts.all (fun v => !v.isConst) then
      -- An unannotated pair of explicit tuples observes their combined evolution.
      let result := mkApp2 (Lean.mkConst ``N.combine) channels[0]! channels[1]!
      if ← isDefEq result neutral then halted := #[result]
  if let some (stop, obs) := direct then
    let allStatic ← if ← channels.allM (isDefEq · neutral) then
      start.allM fun ph => isDefEq (mkApp (Lean.mkConst ``N.polarity) ph) neutral
    else pure false
    unless halted.isEmpty && !allStatic do
      throwErrorAt stop "`dynamize` cannot continue after a static halt (∅)"
    halted ← withRef stop (checkedHalt states.back! obs true)
  if halted.isEmpty then
    for phase in next, first in start do
      unless ← isDefEq phase first do
        if states.size == 1 then
          if let #[some _, none] ← pinsFor states[0]! then
            throwErrorAt rows[0]!.1 "pinned first axis requires a complete turnaround cycle"
          throwErrorAt rows[0]!.1 movingSingletonError
        throwErrorAt rows.back!.1 "`dynamize` cycle is not closed: the final tick must return to the first row"
      checks := checks.push (← checkTick phase first)
    if ← channels.allM (isDefEq · neutral) then halted := channels
  return closeTrace kType states checks halted

open Lean in
/-- A trace is indexed by its actual kernel witness. The rows and halt predicates
come from the checked continuation. The return tick is proved without an extra row. -/
structure Orbit where
  /-- Declaration containing the reduction proofs. -/
  witness : Name
  /-- Canonical product type. -/
  owner : Name
  /-- Whether the product contains several oscillators. -/
  coupled : Bool
  /-- Checked state applications in order. -/
  rows : Array Expr
  /-- Names introduced by this orbit, indexed by row. -/
  labels : Array (Nat × Name)
  /-- Terminal expressions proved equal to the neutral selector. Empty for cycles. -/
  halts : Array Expr
  /-- Explicit final result, if supplied. -/
  observation : Option Expr
  /-- Generated traces check the Counter image of each fixed selector. -/
  counter : Bool

open Lean in
/-- Preserve trace order in the compiled module. -/
initialize orbits : SimplePersistentEnvExtension Orbit Unit ←
  registerSimplePersistentEnvExtension { addEntryFn := fun _ _ => (), addImportedFn := fun _ => () }

open Lean in
/-- Source labels for checked explicit companions of synthesized orbits. -/
initialize explicitOrbits : SimplePersistentEnvExtension Orbit Unit ←
  registerSimplePersistentEnvExtension { addEntryFn := fun _ _ => (), addImportedFn := fun _ => () }

open Lean in
/-- The state two ticks ahead in a checked traversal. A pinned coordinate
is unchanged by this operation, even when its counter would differ. -/
private initialize halfTurns : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  let add := fun (m : NameMap Name) (e : Name × Name) => m.insert e.1 e.2
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := mkStateFromImportedEntries add {} }

open Lean in
private def indexTurns (env : Environment) (labels : Array (Nat × Name)) : Environment :=
  labels.foldl (init := env) fun env (i, name) =>
    match labels.find? (·.1 == (i + 2) % 4) with
    | some (_, other) => halfTurns.addEntry env (name, other)
    | none => env

open Lean in
/-- Decode the exact witness produced by sugarTrace%, without reducing away the proofs. -/
partial def traceBody (value : Expr) : Option (Array Expr × Array Expr) := do
  let mut body := value.consumeMData
  let mut halts := #[]
  guard (body.isAppOfArity ``N.closed 6)
  while body.isAppOfArity ``N.closed 6 do
    let .lam _ _ (.lam _ _ trace _) _ := body.appArg! | failure
    body := trace.consumeMData
  while body.isAppOfArity ``N.halted 4 do
    halts := halts.push body.getAppArgs[0]!
    body := body.appArg!.consumeMData
  guard (body.isLambda && body.bindingBody!.getAppFn == .bvar 0)
  return (body.bindingBody!.getAppArgs, halts.reverse)

-- A simultaneous change of opening tick preserves the orbit. Retain
-- absolute starts separately when matching an explicit counter-trace.
private inductive OrbitSignature where
  | cycles (starts : Array (Nat × Nat))
  | ticks (phases : Array (Nat × Nat))
  deriving BEq

private def OrbitSignature.normalized : OrbitSignature → OrbitSignature
  | .cycles starts =>
    let origin := starts[0]!.1
    .cycles (starts.map fun (p, e) => ((p + 4 - origin) % 4, (e + 4 - origin) % 4))
  | .ticks phases => .ticks phases

open Lean in
/-- Allow one explicit confirmation of each generated dual in this module. -/
private initialize generatedDuals : EnvExtension (Array (Name × OrbitSignature)) ←
  registerEnvExtension (pure #[])

open Lean in
private initialize orbitSignatures : SimplePersistentEnvExtension (Name × OrbitSignature)
    (NameMap (Array OrbitSignature)) ←
  let add := fun (m : NameMap (Array OrbitSignature)) e => m.insert e.1 ((m.getD e.1 #[]).push e.2)
  registerSimplePersistentEnvExtension { addEntryFn := add, addImportedFn := mkStateFromImportedEntries add {} }

open Lean Elab Term Meta in
private def phaseNumber (p : Expr) : TermElabM Nat := do
  let mut phase := Lean.mkConst ``N.origin
  for i in [:4] do
    if ← isDefEq p phase then return i
    phase := mkApp (Lean.mkConst ``N.quarterTurn) phase
  throwError "invalid phase {p}"

open Lean Elab Term in
private def orbitSignature (rows : Array Expr) (counter : Bool) : TermElabM OrbitSignature := do
  let parts ← rows.mapM stateLeaves
  if let some rotations ← rotations? parts then
    return .cycles (rotations.map Rotation.starts)
  let mut signature := #[]
  let mut shift := none
  for part in parts[0]!, i in [:parts[0]!.size] do
    let (fields, named) ← stateFields part
    let pins ← pinsFor part
    let (p, e) ← traceAxes fields pins
    if let #[some _, none] := pins then
      -- The stationary coordinate distinguishes opposite pinned turnarounds.
      if ← Meta.isDefEq (← Meta.inferType fields[0]!) (Lean.mkConst ``N.Ternary) then
        signature := signature.push (← phaseNumber (← initialPhase fields[0]!), 0)
    let phase ← phaseNumber (← openingPhase p e named pins counter (parts.map (·[i]!)))
    let step ← phaseNumber (mkApp2 (Lean.mkConst ``N.tick) e (Lean.mkConst ``N.origin))
    if shift.isNone && step != 0 then shift := some (phase * step)
    signature := signature.push (phase, step)
  return .ticks (signature.map fun (phase, step) => ((phase + 4 - (shift.getD 0 * step) % 4) % 4, step))

open Lean Elab Term in
/-- Elaborate source rows before running the common witness builder. -/
elab "sugarTrace% " ty:ident k:term:max "[" rows:sugarTraceRow,* "]" "[" direct:term,* "]" : term => do
  let stateType ← elabType ty
  let kType ← elabType k
  let values ← rows.getElems.mapM fun (row : TSyntax `sugarTraceRow) => do
    let `(sugarTraceRow| $state:term $[as $output:term]?) := row
      | throwErrorAt row "invalid trace row"
    let value ← elabTermEnsuringType state stateType
    return (row.raw, value, ← output.mapM (elabTerm · none))
  let stop ← direct.getElems[0]?.mapM fun (t : Term) => do return (t.raw, ← elabTerm t none)
  -- Invert pins only on the matching, explicitly supplied return orbit.
  let owner := (← Meta.withReducible (Meta.whnf stateType)).constName?
  let pending := (generatedDuals.getState (← getEnv)).filter (some ·.1 == owner)
  let mut counter := false
  if !pending.isEmpty && stop.isNone && values.size > 1 then
    let signature ← orbitSignature (values.map (·.2.1)) false
    counter := pending.any (·.2 == signature)
  checkTrace kType values stop counter

open Lean Elab Term Meta in
/-- A legacy four-phase selector runs its rows in reverse order. -/
private def reversePhase (part : Expr) : TermElabM Bool := do
  let (fields, _) ← stateFields part
  return ← isDefEq (← inferType fields[0]!) (Lean.mkConst ``N.Phase)

open Lean Elab Term Meta in
/-- Invert a product without losing its nesting or any component's phase. -/
private partial def counterPart (part reversed : Expr) : TermElabM Expr := withIncRecDepth do
  let env ← getEnv
  if let some key := part.consumeMData.constName? then
    if let some entry := (coupledStates.getState env).find? key then
      unless (coupledStates.getState env).contains entry.opposite do
        throwError "no verified counter-state for {key}"
      return Lean.mkConst entry.opposite
  if let some children ← componentArgs? part then
    let some back ← componentArgs? reversed | throwError "expected a coupled state"
    let args ← (children.zip back).mapM fun (x, y) => counterPart x y
    return mkAppN part.consumeMData.getAppFn args
  let leaf := (if ← reversePhase part then reversed else part).consumeMData
  if let some key := leaf.constName? then
    let some entry := (stateAliases.getState env).find? key | throwError "unregistered state alias {key}"
    unless (stateAliases.getState env).contains entry.opposite do
      throwError "no verified counter-state for {key}"
    return Lean.mkConst entry.opposite
  return mkAppN leaf.getAppFn (← leaf.getAppArgs.mapM counterAxis)

open Lean Elab Term in
private def counterRows (o : Orbit) : TermElabM (Array Expr × Array (Nat × Name)) := do
  let back := fun i => (o.rows.size - i) % o.rows.size
  let rows ← o.rows.mapIdxM fun i row => counterPart row o.rows[back i]!
  let reverse ← if o.coupled then pure false else reversePhase o.rows[0]!
  let labels := o.labels.map fun (i, name) => (if reverse then back i else i, counterKey name)
  return (rows, labels)

open Lean Elab Command in
/-- A product label denotes its checked row. A repeated barred declaration must
also preserve the hidden phases of its component labels. -/
private def recordCoupled (id : Ident) (name : Name) (row : Expr) (fixed : Bool) :
    CommandElabM Unit := do
  let entries := coupledStates.getState (← getEnv)
  let .defnInfo state ← getConstInfo name | throwErrorAt id "expected a state definition"
  liftTermElabM do
    unless (← Meta.withReducible (Meta.isDefEq state.type (← Meta.inferType row))) &&
        (← Meta.isDefEq state.value row) do
      throwErrorAt id "coupled state {name} does not match the checked row"
    if let some entry := entries.find? name then
      for x in ← stateLeaves entry.value, y in ← stateLeaves row do
        let (_, a) ← stateFields x
        let (_, b) ← stateFields y
        match a, b with
        | some p, some q => unless ← Meta.isDefEq p q do
            throwErrorAt id "counter-state {name} has a different component phase"
        | none, none => pure ()
        | _, _ => throwErrorAt id "counter-state {name} has inconsistent component labels"
    else if name.getString!.endsWith "̄" then
      throwErrorAt id "no generated counter-state for {name}"
  unless entries.contains name do
    let opposite := if fixed then name else counterKey name
    modifyEnv fun env => coupledStates.addEntry env (name, ⟨row, opposite⟩)

open Lean Elab Command in
/-- Use the same kernel checks for both traces. An optional explicit dual already
has its own checked witness, so it must not add a third orbit to the compiler. -/
private def registerOrbit (o : Orbit) (info : DefinitionVal) (ref : Syntax)
    (ids : Array Ident) : CommandElabM Unit := do
  let signature ← if o.halts.isEmpty then liftTermElabM (orbitSignature o.rows false)
    else pure (.ticks #[])
  let pending := generatedDuals.getState (← getEnv)
  let explicitDual := pending.contains (o.owner, signature)
  let fixed ← if o.coupled && o.rows.size == 1 && !o.halts.isEmpty then
    liftTermElabM do
      (← stateLeaves o.rows[0]!).allM fun leaf => do
        let (fields, _) ← stateFields leaf
        fields.allM fun x => Meta.isDefEq x (Lean.mkConst ``N.neutral)
    else pure false
  for id in ids, (i, n) in o.labels do
    if o.coupled then recordCoupled id n o.rows[i]! fixed
    else recordState id n o.rows i explicitDual
  unless o.halts.isEmpty do
    if o.rows.size == 1 && o.observation.isNone then
      modifyEnv fun env => updateTensor env o.owner fun t => { t with rest := o.rows[0]? }
    modifyEnv fun env => orbits.addEntry env o
    return
  let known := (orbitSignatures.getState (← getEnv)).getD o.owner #[]
  if !explicitDual && known.contains signature.normalized then throwErrorAt ref s!"duplicate orbit for `{o.owner}`"
  let (rows, labels) ← liftTermElabM (counterRows o)
  -- An explicit companion may introduce its own names on the omitted
  -- stroke. Register their counters as well, for use in larger products.
  for (_, base) in o.labels, (i, alias) in labels do
    if explicitDual && ((← getEnv).contains alias || base.getString!.endsWith "̄") then continue
    let .defnInfo state ← getConstInfo base | throwErrorAt ref "expected a state definition"
    liftCoreM <| addDecl (.defnDecl { state with name := alias, value := rows[i]!, all := [alias] })
      (forceExpose := true)
    if o.coupled then
      modifyEnv fun env => coupledStates.addEntry env (alias, ⟨rows[i]!, base⟩)
    else
      let entry ← liftTermElabM (stateAt rows i base true)
      modifyEnv fun env => stateAliases.addEntry env (alias, entry)
  if o.rows.size == 4 then
    modifyEnv fun env => indexTurns (indexTurns env o.labels) labels
  if explicitDual then
    modifyEnv fun env =>
      let env := explicitOrbits.addEntry env { o with counter := true }
      generatedDuals.setState env (pending.erase (o.owner, signature))
    return
  let opposite ← liftTermElabM (orbitSignature rows true)
  let value ← liftTermElabM <| checkTrace info.type.consumeMData.appArg!
    (rows.map fun row => (ref, row, none)) none (counter := true)
  let name := counterKey o.witness
  liftCoreM <| addDecl (.defnDecl { info with name, value, all := [name] }) (forceExpose := true)
  let dual := { o with witness := name, rows, labels, observation := none, counter := true }
  modifyEnv fun env =>
    let env := updateTensor env o.owner fun t =>
      let cycles := t.cycles.push o.rows
      { t with cycles := if opposite.normalized == signature.normalized then cycles else cycles.push rows }
    let env := orbits.addEntry (orbits.addEntry env o) dual
    let env := orbitSignatures.addEntry env (o.owner, signature.normalized)
    let env := if opposite.normalized == signature.normalized then env
      else orbitSignatures.addEntry env (o.owner, opposite.normalized)
    generatedDuals.setState env (pending.push (o.owner, opposite))

open Lean Elab Command in
/-- Index a checked witness after its named rows are defined. -/
elab "sugarOrbit% " id:ident ty:ident "[" ids:ident,* "]" "[" offsets:num,* "]"
    "[" obs:term,* "]" : command => do
  let witness ← resolveGlobalConstNoOverload id
  let .defnInfo info ← getConstInfo witness | throwErrorAt id "expected a trace definition"
  let some (rows, halts) := traceBody info.value | throwErrorAt id "invalid trace witness"
  let (owner, observation) ← liftTermElabM do
    let some key := (← Meta.withReducible (Meta.whnf (← Term.elabType ty))).constName?
      | throwErrorAt ty "expected a product"
    let output ← obs.getElems[0]?.mapM fun (t : Term) => Term.elabTerm t none
    return (key, output)
  let coupled ← liftTermElabM do return (← componentArgs? rows[0]!).isSome
  let mut labels := #[]
  for id in ids.getElems, offset in offsets.getElems do
    let name ← resolveGlobalConstNoOverload id
    if labels.any (·.2 == name) then throwErrorAt id "duplicate row alias `{name}`"
    labels := labels.push (offset.getNat, name)
  let entry : Orbit := ⟨witness, owner, coupled, rows, labels, halts, observation, false⟩
  registerOrbit entry info ty ids.getElems

/-- Trait-like `dynamize <Type> with <v1> and <v2> [, [and with] <v3> and <v4>]*:` block
with indented step rows (`─ and ↻` or `→ ↻, → ↻`). A coupled row can append
`as → ↻` to bind a typed observation as `output<i>` at zero-based row i.
Single states may name identifiers or the identities `0`, `1`. Moving cycles supply their barred forms.
A pair of aliases supplies both
fields directly, with an optional final `─ and ∅` checked against the preceding pair.

Performs genuine compile-time verification:
1. Typechecks every symbol in the `with ...` header and every step row against the
   exact field/component types of `<Type>` (via `<Type>.mk` and `<Type>.__c<i>`).
2. Checks each tick, including the implicit return, or verifies a static halt (∅).
3. Emits a deterministic uniquely named zero-axiom `Sort 1` trace witness so multiple
   `dynamize` blocks on different initial states never collide. -/
syntax (name := dynamizeDecl)
  withPosition(
    declModifiers
    "dynamize " ident
    " with " sugarDynInitTuple
    (sugarDynSeparator sugarDynInitTuple)* (" as " sugarRowLabel)?
    ":"
    many(colGt sugarDynStepRow)
  ) : command

private def parseInitTuple (t : Lean.TSyntax `sugarDynInitTuple) :
    Lean.MacroM (Array (Lean.Ident × String)) :=
  match t with
  | `(sugarDynInitTuple| $head:sugarDynAtom $[and $tail:sugarDynAtom]*) =>
    (#[head] ++ tail).mapM dynAtomToIdentAndKey
  | _ => Lean.Macro.throwError "invalid opening tuple in `dynamize`"

private def parseStepTuple (t : Lean.TSyntax `sugarDynStepTuple) :
    Lean.MacroM (Array (Lean.Ident × String)) := do
  -- Each repetition contains the optional conjunction followed by the value.
  let atoms := #[t.raw[0]] ++ t.raw[1].getArgs.map (·[1])
  atoms.mapM fun a => dynAtomToIdentAndKey ⟨a⟩

/-- Keep the symbol first for the native trace display. -/
private def rowLabels (label : Lean.TSyntax `sugarRowLabel) : Lean.MacroM (Array Lean.Ident) := do
  match label with
  | `(sugarRowLabel| $name:ident as $sym:sugarDynAtom) =>
    return #[(← dynAtomToIdentAndKey sym).1, name]
  | `(sugarRowLabel| $name:ident and $sym:sugarDynAtom) =>
    return #[(← dynAtomToIdentAndKey sym).1, name]
  | `(sugarRowLabel| $sym:sugarDynAtom) => return #[(← dynAtomToIdentAndKey sym).1]
  | _ => Lean.Macro.throwErrorAt label "invalid row label"

private def parseStepRow (r : Lean.TSyntax `sugarDynStepRow) :
    Lean.MacroM (Array (Array (Lean.Ident × String)) × Option (Array Lean.Ident) × Bool) :=
  match r with
  | `(sugarDynStepRow| $row:sugarDynStepTuple as $name:ident as $sym:sugarDynAtom) => do
    let ids := #[(← dynAtomToIdentAndKey sym).1, name]
    return (#[← parseStepTuple row], some ids, true)
  | `(sugarDynStepRow| $row:sugarDynStepTuple as $name:ident and $sym:sugarDynAtom) => do
    let ids := #[(← dynAtomToIdentAndKey sym).1, name]
    return (#[← parseStepTuple row], some ids, true)
  | `(sugarDynStepRow| $first:sugarDynStepTuple $[, $rest:sugarDynStepTuple]* $[as $out:sugarDynStepTuple]?) => do
    let tuples ← (#[first] ++ rest).mapM parseStepTuple
    let output ← out.mapM fun o => return (← parseStepTuple o).map Prod.fst
    pure (tuples, output, false)
  | _ => Lean.Macro.throwError "invalid step row in `dynamize`"

elab_rules : command
  | `($mods:declModifiers dynamize $ty:ident with $init0:sugarDynInitTuple $[$_:sugarDynSeparator $initRest:sugarDynInitTuple]* $[as $initialAlias:sugarRowLabel]? :
        $rows:sugarDynStepRow*) => inDomain do
    let env ← Lean.getEnv
    let carrier ← Lean.resolveGlobalConstNoOverload ty
    expandBlock mods fun mods => do
      let initTuples ← (#[init0] ++ initRest).mapM parseInitTuple
      let numComponents := initTuples.size
      -- A unary recurse still wraps its component. The number of tuples supplied by
      -- the caller cannot distinguish that case from a plain structure.
      let hasComponent (i : Nat) : Lean.MacroM Bool := do
        let links ← Lean.Macro.resolveGlobalName (Lean.Name.str ty.getId s!"__c{i}")
        return links.any (fun (_, projections) => projections.isEmpty)
      let coupled ← hasComponent 0
      -- A single tuple of state symbols applies the outer constructor directly.
      let flat := coupled && numComponents == 1 && (← hasComponent 1)
      let firstLabels ← initialAlias.toArray.flatMapM rowLabels
      if initialAlias.isSome && coupled && !flat then
        Lean.Macro.throwErrorAt init0 "only a single state can introduce a row alias"
      if coupled && !flat then
        if !(← hasComponent (numComponents - 1)) || (← hasComponent numComponents) then
          Lean.Macro.throwErrorAt ty s!"`dynamize` component count mismatch: got {numComponents} tuple(s)"
      else if numComponents != 1 then
        Lean.Macro.throwErrorAt ty "`dynamize` expects one tuple for a structure"
      let mut stepRows : Array (Array (Array (Lean.Ident × String))) := #[]
      let mut outputs : Array (Option Lean.Term) := #[none]
      let initKeys := initTuples.map (·.map Prod.snd)
      let mut aliases := firstLabels.map fun id => (0, id)
      let mut direct : Array Lean.Term := #[]
      for r in rows, index in [:rows.size] do
        let (parsedRow, output, named) ← parseStepRow r
        let closing := index + 1 == rows.size
        let keys := parsedRow.map (·.map Prod.snd)
        if flat && closing && keys == #[#["─", "∅"]] then
          if output.isSome then Lean.Macro.throwErrorAt r "unexpected output on a direct halt"
          let ctor := Lean.mkIdentFrom ty (ty.getId ++ `__c0)
          let args := parsedRow[0]!.map Prod.fst
          direct := #[← `(sugarTuple% $ctor [$args,*])]
          continue
        -- A pair of named states can label the whole row. A two-value
        -- observation still uses the first component's constructor.
        if !coupled || (flat && (named || output.any (·.size == 1))) then
          if let some ids := output then
            unless named || ids.size == 1 do Lean.Macro.throwErrorAt r "expected a single state alias"
            aliases := aliases ++ ids.map fun id => (index + 1, id)
          outputs := outputs.push none
        else if let some args := output then
          if named then Lean.Macro.throwErrorAt r "only a single state can introduce a row alias"
          let ctor := Lean.mkIdentFrom ty (Lean.Name.str ty.getId "__c0")
          outputs := outputs.push (some (← `(sugarTuple% $ctor [$args,*])))
        else
          outputs := outputs.push none
        if parsedRow.size != numComponents then
          Lean.Macro.throwErrorAt r
            s!"`dynamize` step row has {parsedRow.size} component tuple(s), expected {numComponents}"
        for i in [:numComponents] do
          let expected := initTuples[i]!.size
          if parsedRow[i]!.size != expected then
            Lean.Macro.throwErrorAt r
              s!"`dynamize` tuple {i + 1} has {parsedRow[i]!.size} values, expected {expected}"
        stepRows := stepRows.push parsedRow
      -- Build state term for one row (`<Type>.mk a0 a1 ...` for a structure, or
      -- `<Type>.mk (<Type>.__c0 ...) (<Type>.__c1 ...) ...` for a recurse block).
      let mkStateTerm (row : Array (Array (Lean.Ident × String))) : Lean.MacroM Lean.Term := do
        let tyMk : Lean.Ident := Lean.mkIdentFrom ty (Lean.Name.str ty.getId "mk")
        if !coupled || flat then
          let args := row[0]!.map Prod.fst
          `(sugarTuple% $tyMk [$args,*])
        else
          let mut t : Lean.Term := tyMk
          for ci in [:numComponents] do
            let cMk : Lean.Ident := Lean.mkIdentFrom ty (Lean.Name.str ty.getId s!"__c{ci}")
            let args := row[ci]!.map Prod.fst
            t ← `($t (sugarTuple% $cMk [$args,*]))
          pure t
      let mut stateTerms : Array Lean.Term := #[← mkStateTerm initTuples]
      for row in stepRows do
        stateTerms := stateTerms.push (← mkStateTerm row)
      -- Deterministic unique declaration name from `<Type>` + initial state atoms.
      let tagParts : List String := initKeys.toList.map fun tuple =>
        String.intercalate "_" (tuple.toList.map sanitizeAtomTag)
      let declSuffix := "dynamize_" ++ String.intercalate "__" tagParts
      let declName : Lean.Ident := Lean.mkIdentFrom ty (Lean.Name.str ty.getId declSuffix)
      -- Pure `Sort 1` continuation tuple checking every state term against `<Type>`.
      let mut kType : Lean.Term ← `(Sort 0)
      for _ in [:stateTerms.size] do
        kType ← `(∀ (_ : $ty), $kType)
      let dynType : Lean.Term ← `(N.Product $kType)
      let mut traceRows := #[]
      for state in stateTerms, obs in outputs, i in [:stateTerms.size] do
        let ref := if i == 0 then init0.raw else rows[i - 1]!.raw
        traceRows := traceRows.push (← Lean.withRef ref `(sugarTraceRow| $state:term $[as $obs:term]?))
      let dynVal ← `(sugarTrace% $ty ($kType) [$traceRows,*] [$direct,*])
      let isPrivate :=
        !mods.raw[2].isNone && mods.raw[2][0].getKind == `Lean.Parser.Command.private
      let cycleCmd ← if isPrivate then
        `(command| def $declName : $dynType := $dynVal)
      else
        `(command|
          /-- Verified periodic or halted trace in `Sort 1`. -/
          @[expose] public def $declName : $dynType := $dynVal)

      let mut cmds : Array Lean.Command := #[cycleCmd]
      let mut seenAliases : Array (Lean.Name × Lean.Name) := #[]
      let mut rowIds : Array (Nat × Lean.Ident) := #[]
      for (offset, id) in aliases do
        if let some (_, key) := seenAliases.find? (·.1 == id.getId) then
          rowIds := rowIds.push (offset, Lean.mkIdentFrom id key)
          continue
        let value := stateTerms[offset]!
        -- A companion reuses the checked poles. Validate their values and
        -- hidden phases at registration, without shadowing them on the carrier.
        let existing ← Lean.Macro.resolveGlobalName id.getId
        if existing.any fun (n, projs) =>
            projs.isEmpty && ((stateAliases.getState env).contains n || (coupledStates.getState env).contains n) &&
            (env.find? n).any (·.type.constName? == some carrier) then
          rowIds := rowIds.push (offset, id)
          seenAliases := seenAliases.push (id.getId, id.getId)
          continue
        -- Only a declaration in this namespace can occupy the local row name.
        let localName := (← Lean.Macro.getCurrNamespace) ++ id.getId
        let taken := existing.any fun (key, rest) => rest.isEmpty && Lean.privateToUserName key == localName
        let declId :=
          if taken && !id.getId.getString!.endsWith "̄" then
            Lean.mkIdentFrom id (ty.getId ++ id.getId)
          else
            id
        rowIds := rowIds.push (offset, declId)
        seenAliases := seenAliases.push (id.getId, declId.getId)
        if isPrivate then
          cmds := cmds.push (← `(command| def $declId : $ty := $value))
        else
          cmds := cmds.push (← `(command|
            /-- Transparent state of a checked trace. -/
            @[expose] public def $declId : $ty := $value))
      -- Each optional observation uses the first component's constructor. Keep
      -- its value under the trace name without changing the trace's arity.
      for i in [:stepRows.size] do
        let some value := outputs[i + 1]! | continue
        let id := Lean.mkIdentFrom ty (Lean.Name.str declName.getId s!"output{i}")
        if isPrivate then
          cmds := cmds.push (← `(command| def $id := $value))
        else
          cmds := cmds.push (← `(command|
            /-- Observed component state of the coupled trace. -/
            @[expose] public def $id := $value))
      let ids := rowIds.map Prod.snd
      let offsets : Array Lean.NumLit := rowIds.map fun (i, _) => Lean.quote i
      let obs := if direct.isEmpty then outputs.back!.toArray else direct
      cmds := cmds.push (← `(command| sugarOrbit% $declName $ty [$ids,*] [$offsets,*] [$obs,*]))
      return Lean.mkNullNode cmds

/-- A binary digit, distinct from the ternary polarity glyphs in ordinary terms. -/
declare_syntax_cat sugarBit
/-- High bit. -/
syntax "↑" : sugarBit
/-- Low bit. -/
syntax "↓" : sugarBit
/-- A named octet in decreasing order of significance. -/
declare_syntax_cat sugarByte
/-- Punctuation uses Lean's escaped identifiers. Space has a visible token. -/
syntax (ident <|> "␣") "as" sugarBit sugarBit sugarBit sugarBit
  sugarBit sugarBit sugarBit sugarBit : sugarByte

/-- A complete ASCII table with an explicit final row. -/
syntax (name := encodeRiver) withPosition("encode " ident "as" ident
  colGt "with" sugarByte (colGt "or" sugarByte)* colGt "and" sugarByte) : command

/-- Names of the 128 ASCII constants, including the C0 controls. -/
def asciiKey (i : Nat) : String :=
  let controls := #["NUL", "SOH", "STX", "ETX", "EOT", "ENQ", "ACK", "BEL",
    "BS", "HT", "LF", "VT", "FF", "CR", "SO", "SI", "DLE", "DC1", "DC2",
    "DC3", "DC4", "NAK", "SYN", "ETB", "CAN", "EM", "SUB", "ESC", "FS",
    "GS", "RS", "US", "Space"]
  if i < controls.size then controls[i]!
  else if i == 127 then "DEL"
  else String.singleton (Char.ofNat i)

open Lean in
private def byteTerm (bits : Array Term) : MacroM Term := do
  let mut layer := bits
  for ctor in [`QPair.mk, `QNibble.mk, `QByte.mk] do
    let mut next := #[]
    for i in [:layer.size / 2] do
      next := next.push (← `($(mkIdent ctor) $(layer[2*i]!) $(layer[2*i+1]!)))
    layer := next
  return layer[0]!

open Lean in
/-- Tables produced by checked encode blocks, grouped by their defining module. -/
initialize encodedTables : SimplePersistentEnvExtension Name Unit ←
  registerSimplePersistentEnvExtension { addEntryFn := fun _ _ => (), addImportedFn := fun _ => () }

open Lean in
private def expandTable (table a : Ident) (rows : Array (TSyntax `sugarByte)) : MacroM Syntax := do
  unless table.getId == `ASCII && rows.size == 128 do
    Macro.throwErrorAt table "expected ASCII with exactly 128 rows"
  let ty := mkIdent `QByte
  let mut cmds : Array Command := #[← `(command|
    /-- Collapsed QByte representation of an ASCII code point. -/
    @[reducible] def $a : Sort 1 := $ty)]
  for row in rows, i in [:rows.size] do
    let key := row.raw[0]
    let label := asciiKey i
    let valid := if i == 32 then (key.find? (fun s => s.isAtom && s.getAtomVal == "␣")).isSome
      else key.getId == Name.mkSimple label
    unless valid do
      Macro.throwErrorAt key s!"expected {label} at ASCII index {i}"
    let id := mkIdentFrom key (Name.str table.getId label)
    let proof := mkIdentFrom key (id.getId ++ `verified)
    let mut bits := #[]
    let mut expected := #[]
    for j in [:8] do
      let bit := row.raw[2+j]
      let high := bit[0].getAtomVal == "↑"
      unless high == i.testBit (7-j) do
        Macro.throwErrorAt bit s!"incorrect bit {7-j} for ASCII {label}"
      bits := bits.push (mkIdentFrom bit (if high then `Qubit.One else `Qubit.Zero) : Term)
      expected := expected.push (← if i.testBit (7-j) then `(N.positive) else `(N.Counter N.positive))
    let value ← byteTerm bits
    let canonical ← byteTerm expected
    cmds := cmds.push (← `(command|
      /-- ASCII byte in high-to-low order. -/
      def $id : $a := $value))
    cmds := cmds.push (← `(command|
      /-- The declared octet reduces to the binary expansion of its index. -/
      abbrev $proof : N.Equal $ty $id $canonical := N.refl $ty $id))
  return mkNullNode cmds

open Lean Elab Command in
elab_rules : command
  | `(encode $table:ident as $a:ident with $first:sugarByte $[or $more:sugarByte]* and $last:sugarByte) => inDomain do
    let rows := (#[first] ++ more).push last
    let cmds ← liftMacroM (expandTable table a rows)
    withMacroExpansion (← getRef) cmds (elabCommand cmds)
    let key := (← getCurrNamespace) ++ table.getId
    modifyEnv fun env => encodedTables.addEntry env key

open Lean Elab Command in
private def checkProductAlias (name aliasId : Ident) : CommandElabM Unit := do
  liftTermElabM do
    let expected ← Term.elabType name
    let actual ← Term.elabType aliasId
    unless ← Meta.withReducible (Meta.isDefEq expected actual) do
      throwErrorAt aliasId "`dynamize` alias {aliasId} does not refer to {name}"

open Lean in
/-- The witness and canonical owners recorded for a reversible transaction. -/
structure Reversible where
  /-- Declaration containing the three checked rows. -/
  witness : Name
  /-- Product constructed in each row. -/
  owner : Name
  /-- First field's axis. -/
  polarity : Name
  /-- Second field's axis. -/
  evolution : Name

open Lean in
/-- Preserve transaction order within each module. -/
initialize reversibles : SimplePersistentEnvExtension Reversible Unit ←
  registerSimplePersistentEnvExtension { addEntryFn := fun _ _ => (), addImportedFn := fun _ => () }

open Lean in
/-- Names needed to construct all three states of a reversible product. -/
structure ReversibleLayout where
  /-- Resolved product constructor. -/
  ctor : Name
  /-- First field's axis. -/
  polarity : Name
  /-- Second field's axis. -/
  evolution : Name
  /-- Fixed value of the first field. -/
  neutral : Name
  /-- Forward evolution selector. -/
  forward : Name
  /-- Static evolution selector. -/
  idle : Name
  /-- Reverse evolution selector. -/
  reverse : Name

open Lean in
/-- Resolve the same field constraints during elaboration and after kernel replay.
Equal-size axes share an encoding, so check the glyphs in each owner's table. -/
def reversibleLayout (env : Environment) (axis : Name → Option (Array (Name × String)))
    (owner : Name) (fields : Array FieldInfo) : Except String ReversibleLayout := do
  let #[a, b] := fields | throw "reversible transactions require exactly two fields"
  -- A private product can have a public constructor under its source name.
  let ctor := owner ++ `mk
  let ctor := if env.contains ctor then ctor else privateToUserName ctor
  unless env.contains ctor do throw s!"missing constructor for {owner}"
  let some #[(_, "↑"), (center, "─"), (_, "↓")] := axis a.owner
    | throw "first field must be a ternary polarity axis (↑ ─ ↓)"
  let neutral := a.pin.getD center
  unless Kernel.isDefEqGuarded env {} (mkConst neutral) (mkConst ``N.neutral) do
    throw "first field must be unpinned or pinned to neutral"
  if b.pin.isSome then throw "evolution field must be unpinned"
  let some #[(input, "↻"), (idle, "∅"), (out, "↺")] := axis b.owner
    | throw "second field must be a ternary evolution axis (↻ ∅ ↺)"
  return ⟨ctor, a.owner, b.owner, neutral, input, idle, out⟩

/-- A contiguous neutral segment, measured in characters. -/
declare_syntax_cat sugarBars
/-- Whitespace starts a new segment. -/
syntax "─" (noWs "─")* : sugarBars

/-- A reversible transaction through the neutral crossing. -/
syntax (name := reversibleRiver) (priority := high)
  withPosition("dynamize " ident (" as " sugarAxis)?
    colGt "with" "↑" noWs ident (colGt "␣" colGt ident)* colGt "and" "↻"
    colGt "then" sugarBars (colGt sugarBars)* colGt "and" "∅"
    colGt "and" "↓" noWs ident (colGt "␣" colGt ident)* colGt "and" "↺") : command

open Lean Elab Command in
elab_rules : command
  | `(dynamize $name:ident $[as $aliasName:sugarAxis]?
        with ↑$first:ident $[␣ $rest:ident]* and ↻
        then $bar:sugarBars $bars:sugarBars* and ∅
        and ↓$last:ident $[␣ $tail:ident]* and ↺) => inDomain do
    let words := #[first] ++ rest
    let output := #[last] ++ tail
    unless words.map (·.getId) == output.map (·.getId) do
      throwErrorAt last "reversible output must match the input word for word"
    let mut widths := #[]
    let mut bytes : Array Ident := #[]
    for word in words do
      let text := word.getId.toString (escape := false)
      if text.isEmpty || !text.toList.all (fun c => 33 ≤ c.toNat && c.toNat ≤ 126) then
        throwErrorAt word "expected a printable ASCII word"
      if bytes.isEmpty then
        widths := #[text.length + 1]
      else
        widths := (widths.push 1).push text.length
        bytes := bytes.push (mkIdentFrom word `ASCII.Space)
      for c in text.toList do
        bytes := bytes.push (mkIdentFrom word (Name.str `ASCII (asciiKey c.toNat)))
    let segments := #[bar] ++ bars
    unless segments.size == widths.size do
      throwErrorAt bar "wrong number of neutral segments"
    for segment in segments, width in widths do
      unless segment.raw[1].getNumArgs + 1 == width do
        throwErrorAt segment "wrong neutral width: expected {width} bars"
    -- A locally shadowed name must never stand in for a verified table entry.
    let env ← getEnv
    for b in bytes do
      let entry ← resolveGlobalConstNoOverload b
      let some idx := env.getModuleIdxFor? entry
        | throwErrorAt b "expected a verified ASCII entry"
      unless (encodedTables.getModuleEntries env idx.toNat).contains entry.getPrefix &&
          env.getModuleIdxFor? (entry ++ `verified) == some idx do
        throwErrorAt b "expected a verified ASCII entry"
    let tag := String.intercalate "_" (words.toList.map fun w =>
      sanitizeAtomTag (w.getId.toString (escape := false)))
    -- A declared alias selects a product in this family. A fresh alias
    -- names the witness, preserving the original named-output syntax.
    let mut target := name
    let mut witness := none
    if let some aliasId ← liftMacroM (aliasName.mapM axisId) then
      if (← resolveGlobalName aliasId.getId).isEmpty then
        witness := some aliasId
      else
        checkProductAlias name aliasId
        target := aliasId
    let owner ← liftTermElabM do
      let some key := (← Meta.withReducible (Meta.whnf (← Term.elabType target))).constName?
        | throwErrorAt target "expected a product"
      return key
    let some fields := (products.getState env).find? owner
      | throwErrorAt target "expected a declared product"
    let layout ←
      match reversibleLayout env (axes.getState env).find? owner fields with
      | .ok layout => pure layout
      | .error msg => throwErrorAt target msg
    let id := witness.getD (mkIdentFrom first (Name.str target.getId s!"output_{tag}"))
    let byte := mkIdent `QByte
    let product := mkCIdentFrom target owner
    let ctor := mkCIdentFrom target layout.ctor
    let fixed := mkCIdentFrom target layout.neutral
    let input := mkCIdentFrom target layout.forward
    let idle := mkCIdentFrom target layout.idle
    let out := mkCIdentFrom target layout.reverse
    let counter := mkIdent `QByte.counter
    let mapBits := mkIdent `QByte.map
    let cancel := mkIdent `QByte.cancel
    let zero := mkIdent `QByte.idle
    let sink ← `(∀ (_ : $byte), ∀ (_ : Sort 0), Sort 0)
    let seqTy ← `(∀ (_ : $sink), ∀ (_ : Sort 0), Sort 0)
    let sequence (transform : Ident → CommandElabM Term) : CommandElabM Term := do
      let emit := mkIdent `emit
      let stop := mkIdent `stop
      let mut body : Term := stop
      for b in bytes.reverse do
        body ← `($emit $(← transform b) $body)
      `(fun ($emit : $sink) => fun ($stop : Sort 0) => $body)
    let positive ← sequence fun b => pure b
    let neutral ← sequence fun _ => pure zero
    let cancelled ← sequence fun b => `($cancel $b)
    let negative ← sequence fun b => `($counter $b)
    let restored ← sequence fun b => `($mapBits N.Counter ($counter $b))
    -- Identity transport checks cancellation and reversal over the whole
    -- Church sequence. Keep all three rows in the resulting continuation.
    let k ← `(∀ (_ : $product), ∀ (_ : $seqTy), ∀ (_ : $product), ∀ (_ : $seqTy),
      ∀ (_ : $product), ∀ (_ : $seqTy), Sort 0)
    let cmd ← `(command|
      /-- Kernel-checked reversible transaction, including the neutral crossing. -/
      def $id : N.Product $k :=
        N.closed N.Ternary (N.Counter $input) $out (N.refl N.Ternary $out) $k
          (fun _ _ => N.closed N.Ternary (N.combine $input $out) $idle (N.refl N.Ternary $idle) $k
          (fun _ _ => N.closed $seqTy $cancelled $neutral (N.refl $seqTy $neutral) $k
          (fun _ _ => N.closed $seqTy $restored $positive (N.refl $seqTy $positive) $k
          (fun _ _ => fun run => run ($ctor $fixed $input) $positive
            ($ctor $fixed $idle) $neutral ($ctor $fixed $out) $negative)))))
    withMacroExpansion (← getRef) cmd (elabCommand cmd)
    let key ← resolveGlobalConstNoOverload id
    modifyEnv fun env => reversibles.addEntry env ⟨key, owner, layout.polarity, layout.evolution⟩

/-- Vertical cancellation steps end with `and`. -/
declare_syntax_cat sugarVerticalSteps
/-- Explicitly mark the last step in a cancellation sequence. -/
syntax many(colGt "then" sugarDynStepRow) colGt "and" sugarDynStepRow : sugarVerticalSteps

open Lean Elab Command in
private def namesType (id : Ident) : CommandElabM Bool := do
  let candidates ← resolveGlobalName id.getId
  liftTermElabM <| candidates.anyM fun (key, projections) => do
    unless projections.isEmpty do return false
    Meta.isType (← Meta.mkConstWithFreshMVarLevels key)

open Lean Elab Command in
/-- Keep the operand's nominal type for the constructor and use its canonical
owner for the projection name. Equal-sized axes share a kernel encoding. -/
private def inferLoopField (arg : Ident) (axis : Option Ident) : CommandElabM (Name × Ident) := do
  let types := localAxisTypes.getState (← getEnv)
  let rec localType (ns : Name) : Option Name :=
    match types.find? (ns ++ arg.getId), ns with
    | some ty, _ => some ty
    | none, .str parent _ | none, .num parent _ => localType parent
    | none, .anonymous => none
  let localTy := localType (← getCurrNamespace)
  liftTermElabM do
    if let some id := axis then
      let declared ← Term.elabType id
      let some owner := (← Meta.withReducible (Meta.whnf declared)).constName?
        | throwErrorAt id "expected an axis or product type"
      let target := (← axisGlyph? declared arg.getId).map (mkIdentFrom arg ·) |>.getD arg
      let actual ← elabStateId target (some declared)
      let ty ← Meta.inferType actual
      unless (← Meta.withReducible (Meta.whnf ty)).constName? == some owner do
        throwErrorAt arg "`dynamize` axis mismatch: {arg} has type {ty}, expected {id}"
      return (Name.mkSimple owner.getString!, id)
    let ty ← match localTy with
      | some key => Term.elabType (mkIdentFrom arg (`_root_ ++ key))
      | none => Meta.inferType (← elabStateId arg none)
    let some nominal := ty.constName?
      | throwErrorAt arg "expected a selector or named state for the inferred carrier"
    let some owner := (← Meta.withReducible (Meta.whnf ty)).constName?
      | throwErrorAt arg "expected an axis or product type"
    return (Name.mkSimple owner.getString!, mkIdentFrom arg (`_root_ ++ privateToUserName nominal))

open Lean Elab Command in
/-- Elaborate the opening pair as ordinary unpinned structure fields. Two
states of the same product need distinct projection names. -/
private def inferLoopCarrier (mods : TSyntax `Lean.Parser.Command.declModifiers)
    (name : Ident) (aliasName : TSyntax `sugarAxis) (opening : Array (Array (Ident × String)))
    (components : Option (Ident × Ident)) :
    CommandElabM Unit := do
  let #[#[(lhs, _), (rhs, _)]] := opening
    | throwErrorAt name "expected two opening operands for the `dynamize` carrier"
  let (left, a) ← inferLoopField lhs (components.map Prod.fst)
  let (right, b) ← inferLoopField rhs (components.map Prod.snd)
  let sym ← liftMacroM (axisId aliasName)
  let (left, right) := if left == right then (`First, `Second) else (left, right)
  let fields := #[(some (mkIdentFrom lhs left), a), (some (mkIdentFrom rhs right), b)]
  let (layout, rank) ← resolveLayout fields
  checkRank sym rank
  let localName := (← getCurrNamespace) ++ name.getId
  let env ← getEnv
  if env.contains localName || env.contains (mkPrivateName env localName) then
    let key ← liftTermElabM do
      return (← Meta.withReducible (Meta.whnf (← Term.elabType sym))).constName?
    unless (key.bind (products.getState (← getEnv)).find?).any
        (fun fs => fs.map FieldInfo.owner == layout.map FieldInfo.owner) do
      throwErrorAt name "`dynamize` axes do not match the existing carrier"
    return
  withRef sym <| checkNotAlreadyDeclared ((← getCurrNamespace) ++ sym.getId)
  let products := products.getState (← getEnv)
  let coupled := layout.all fun field => products.contains field.owner
  expandBlock mods fun mods => do
    let doc ← `(docComment| /-- Verified pair of cyclic carriers. -/)
    mkContProductBlock mods doc name (some sym) fields coupled
  recordProduct name (some sym) layout rank

/-- A loop can infer its axes or specify them in operand order. -/
declare_syntax_cat sugarLoopHeader
/-- Original trace header. -/
syntax ident (" as " sugarDynName)? : sugarLoopHeader
/-- Explicit pair of component types, carrier name, and symbol (`as <Name> as <Sym>`). -/
syntax sugarAxis " and " sugarAxis " as " ident " as " sugarDynName : sugarLoopHeader
/-- Explicit pair of component types, carrier name, and symbol (`as <Name> and <Sym>`). -/
syntax sugarAxis " and " sugarAxis " as " ident " and " sugarDynName : sugarLoopHeader

open Lean Elab Term Meta in
/-- Recover a missing projection from the two phase starts or a fixed direction. -/
private def projectedReturn (pairs : Array (Expr × Expr)) :
    TermElabM (Nat × Expr × Expr) := do
  -- Keep the first written row fixed. Rotating the source can move the
  -- unwritten tick to either internal gap instead of the final one.
  for gap in [1:4] do
    if let some (p, q) ← findQuadrature pairs (fun a b => isDefEq a b) gap then
      let outward := (gap + 2) % 4
      let project := fun start => mkApp (Lean.mkConst ``N.returnStroke) (phaseAt (start + outward))
      return (gap, project p, project q)
  -- A constant direction advances only the other selector. Match the
  -- observed projections against N.tick, including a neutral opening.
  let direction := pairs[0]!.2
  if (← isEvolution direction) && !(← isDefEq direction (Lean.mkConst ``N.neutral)) &&
      (← pairs.allM fun (_, e) => isDefEq e direction) then
    for gap in [1:4] do
      if let some start ← findTickStart (pairs.map Prod.fst) direction (fun x y => isDefEq x y) gap then
        let phase := (List.range gap).foldl (fun ph _ => mkApp2 (Lean.mkConst ``N.tick) direction ph) start
        return (gap, mkApp (Lean.mkConst ``N.polarity) phase, direction)
  throwError "invalid three-row cycle: the projections do not follow the phase law"

open Lean Elab Term Meta in
/-- In a triple of full states exactly one pair is separated by two
ticks. Find that pair across *all* leaves, including the hidden phases
of neutral crossings. The remaining state determines the omitted tick.
The ordinary trace checker verifies the completed order and closure. -/
private def coupledReturn (states : Array Expr) : TermElabM (Nat × Ident × Ident) := do
  let phases ← states.mapM fun row => do
    (← stateLeaves row).mapM fun leaf => do
      let (_, some phase) ← stateFields leaf
        | throwError "a coupled cycle requires named component phases"
      pure phase
  let turns := halfTurns.getState (← getEnv)
  let turn := fun (v : Expr) => do
    let some key := v.consumeMData.constName? | throwError "expected a named component"
    let other ← match turns.find? key with
      | some name => pure name
      | none => do
        let some name := (← counterPart v v).constName?
          | throwError "missing checked half-turn of {v}"
        pure name
    return mkIdent (`_root_ ++ privateToUserName other)
  for gap in [1:4] do
    let other := (gap + 2) % 4
    let index := if other < gap then other else other - 1
    let a := phases[(index + 1) % 3]!
    let b := phases[(index + 2) % 3]!
    if ← (a.zip b).allM fun (p, q) => isDefEq (mkApp (Lean.mkConst ``N.halfTurn) p) q then
      let #[lhs, rhs] := states[index]!.consumeMData.getAppArgs | throwError "expected a pair of states"
      return (gap, ← turn lhs, ← turn rhs)
  throwError "invalid three-row cycle: no simultaneous half-turn of the component phases"

open Lean Elab Command in
/-- Complete a concise oscillator before assigning row offsets. Select the
nominal variants by reduction, then feed the result through the same typed
tuple builder, N.cycle proofs and dual verification as a full traversal. -/
private def completeRows (ty : Ident) (opening : TSyntax `sugarDynInitTuple)
    (label : Option (TSyntax `sugarRowLabel)) (rows : Array (TSyntax `sugarDynStepRow)) :
    CommandElabM (Array (TSyntax `sugarDynStepRow)) := do
  unless rows.size == 2 || rows.size == 3 do return rows
  let env ← getEnv
  let owner ← liftTermElabM do
    return (← Meta.withReducible (Meta.whnf (← Term.elabType ty))).constName?
  let layouts := products.getState env
  let some #[left, right] := owner.bind layouts.find? | return rows
  let selectors := axes.getState env
  let nested := layouts.contains left.owner && layouts.contains right.owner
  let xs := selectors.getD left.owner #[]
  let ys := selectors.getD right.owner #[]
  unless nested || (xs.size == 3 && ys.size == 3) do return rows
  let mut operands := #[(← liftMacroM (parseInitTuple opening)).map Prod.fst]
  let mut labels := #[← liftMacroM (label.toArray.flatMapM rowLabels)]
  for row in rows do
    let (tuples, output, named) ← liftMacroM (parseStepRow row)
    let #[tuple] := tuples | return rows
    if !named && output.any (·.size > 1) then return rows
    operands := operands.push (tuple.map Prod.fst)
    labels := labels.push (output.getD #[])
  let ctor := mkIdentFrom ty (ty.getId ++ `mk)
  let (gap, x, y) ← liftTermElabM do
    let states ← operands.mapM fun (args : Array Ident) => do
      Term.elabTerm (← `(sugarTuple% $ctor [$args,*])) none
    if states.size == 4 then
      throwErrorAt rows.back! redundantReturnError
    if nested then return ← withRef ty (coupledReturn states)
    let pairs ← states.mapM fun value => do
      let #[p, e] := value.consumeMData.getAppArgs | throwErrorAt ty "expected two selectors"
      pure (p, e)
    let (gap, p, e) ← withRef ty (projectedReturn pairs)
    let select := fun (variants : Array (Name × String)) (target : Expr) => do
      for (key, _) in variants do
        if ← Meta.isDefEq (Lean.mkConst key) target then
          return mkIdentFrom ty (`_root_ ++ privateToUserName key)
      throwErrorAt ty "the return selector is missing from its declared axis"
    return (gap, ← select xs p, ← select ys e)
  let opposite := (gap + 2) % 4
  let ids := labels[if opposite < gap then opposite else opposite - 1]!
  let derived := ids.map fun id => mkIdentFrom id (id.getId.appendAfter "′")
  let stroke ← match derived with
    | #[sym, name] => `(sugarDynStepRow| $x:ident and $y:ident as $name:ident and $sym:ident)
    | #[sym] => `(sugarDynStepRow| $x:ident and $y:ident as $sym:ident)
    | _ => `(sugarDynStepRow| $x:ident and $y:ident)
  return rows.insertIdx! (gap - 1) stroke

/-- Cyclic vertical trace: opens and closes with `loop` on the exact same tuple,
stepping through intermediate states with `then`. -/
syntax (name := dynamizeTraceLoop)
  withPosition(declModifiers "dynamize " sugarLoopHeader ":"?
    colGt "loop" sugarDynInitTuple (sugarDynSeparator sugarDynInitTuple)*
    (colGt " as " colGt sugarRowLabel)?
    many(colGt "then" sugarDynStepRow)
    (colGt "loop" sugarDynStepRow)?) : command

open Lean Elab Command in
elab_rules : command
  | `($mods:declModifiers dynamize $header:sugarLoopHeader $[:]?
        loop $first:sugarDynInitTuple $[$sep:sugarDynSeparator $rest:sugarDynInitTuple]*
        $[as $initialAlias:sugarRowLabel]?
        $[then $rows:sugarDynStepRow]* $[loop $close:sugarDynStepRow]?) => inDomain do
    let some close := close
      | throwErrorAt (rows.back?.map (·.raw) |>.getD first.raw) unclosedLoopError
    let (name, aliasName, components) ← liftMacroM do
      match header with
      | `(sugarLoopHeader| $a:sugarAxis and $b:sugarAxis as $n:ident as $sym:sugarDynName) =>
        return (n, some sym, some (← axisId a, ← axisId b))
      | `(sugarLoopHeader| $a:sugarAxis and $b:sugarAxis as $n:ident and $sym:sugarDynName) =>
        return (n, some sym, some (← axisId a, ← axisId b))
      | `(sugarLoopHeader| $n:ident $[as $sym:sugarDynName]?) => return (n, sym, none)
      | _ => Lean.Macro.throwErrorAt header "invalid trace header"
    -- Compare parsed atoms, including every component. Reprinting also
    -- includes trailing comments and can obscure a valid closing row.
    let opening ← liftMacroM <| (#[first] ++ rest).mapM parseInitTuple
    let matchesOpening ← liftMacroM do
      let (closing, output, named) ← parseStepRow close
      let names := (← initialAlias.toArray.flatMapM rowLabels).map (·.getId)
      return opening.map (·.map Prod.snd) == closing.map (·.map Prod.snd) &&
        output.all (fun ids => ids.map (·.getId) == (if named then names else names.take 1))
    unless matchesOpening do
      throwErrorAt close s!"loop mismatch in `{name.getId}`: closing `loop` must return to the opening row"
    if let some alias := aliasName then
      if components.isSome || (← resolveGlobalName name.getId).isEmpty then
        unless alias.raw[1].isNone do throwErrorAt alias "a new carrier requires an unbarred alias"
        inferLoopCarrier mods name ⟨alias.raw[0]⟩ opening components
    let aliasName ← liftMacroM <| aliasName.mapM dynNameId
    let mut ty := name
    let mut initialAlias := initialAlias
    if let some aliasId := aliasName then
      if let some rank := (tensorRanks.getState (← getEnv)).find? (← resolveGlobalConstNoOverload name) then
        checkRank aliasId rank
      if ← namesType aliasId then
        checkProductAlias name aliasId
        ty := aliasId
      else if (← resolveGlobalName (name.getId ++ `__c0)).any (·.2.isEmpty) then
        let components ← liftTermElabM do
          let ctor ← Term.elabTerm (mkIdentFrom name (name.getId ++ `mk)) none
          return (← Meta.inferType ctor).getForallArity
        expandBlock mods fun mods => do
          let isPrivate := !mods.raw[2].isNone && mods.raw[2][0].getKind == `Lean.Parser.Command.private
          return mkNullNode (← productAlias isPrivate aliasId name components)
        ty := aliasId
      else
        if initialAlias.isSome then throwErrorAt aliasId "opening state already has an alias"
        initialAlias := some (← `(sugarRowLabel| $aliasId:ident))
    -- A closing loop repeats the opening. The independent rows of a
    -- coupled header follow the same rule as the concise spelling.
    let rows ← if components.isSome && rest.isEmpty then
        completeRows ty first initialAlias rows
      else pure rows
    let cmd ← `(command|
      $mods:declModifiers dynamize $ty:ident with
        $first:sugarDynInitTuple $[$sep:sugarDynSeparator $rest:sugarDynInitTuple]* $[as $initialAlias:sugarRowLabel]? :
        $rows:sugarDynStepRow*)
    withMacroExpansion (← getRef) cmd (elabCommand cmd)

/-- Concise traces list three moving rows, a static equilibrium or a cancellation. -/
syntax (name := dynamizeWithTrace) (priority := high)
  withPosition(declModifiers "dynamize " sugarLoopHeader ":"?
    colGt "with" withPosition(sugarDynAtom colGt "and" colGt sugarDynAtom (colGt "and" colGt sugarDynAtom)*)
    (colGt " as " colGt sugarRowLabel)?
    many(colGt "or" sugarDynStepRow)
    (colGt "and" sugarDynStepRow)?) : command

open Lean Elab Command in
elab_rules : command
  | `($mods:declModifiers dynamize $header:sugarLoopHeader $[:]?
        with $head:sugarDynAtom and $second:sugarDynAtom $[and $tail:sugarDynAtom]*
        $[as $initialAlias:sugarRowLabel]?
        $[or $mid:sugarDynStepRow]* $[and $last:sugarDynStepRow]?) => inDomain do
    if !mid.isEmpty && last.isNone then throwErrorAt mid.back! missingTraceEnd
    let restAtoms := #[second] ++ tail
    let first ← liftMacroM `(sugarDynInitTuple| $head:sugarDynAtom $[and $restAtoms:sugarDynAtom]*)
    let rows := mid ++ last.toArray
    let (name, aliasName, components) ← liftMacroM do
      match header with
      | `(sugarLoopHeader| $a:sugarAxis and $b:sugarAxis as $n:ident as $sym:sugarDynName) =>
        return (n, some sym, some (← axisId a, ← axisId b))
      | `(sugarLoopHeader| $a:sugarAxis and $b:sugarAxis as $n:ident and $sym:sugarDynName) =>
        return (n, some sym, some (← axisId a, ← axisId b))
      | `(sugarLoopHeader| $n:ident $[as $sym:sugarDynName]?) => return (n, sym, none)
      | _ => Lean.Macro.throwErrorAt header "invalid trace header"
    let opening ← liftMacroM <| #[first].mapM parseInitTuple
    if let some alias := aliasName then
      if components.isSome || (← resolveGlobalName name.getId).isEmpty then
        unless alias.raw[1].isNone do throwErrorAt alias "a new carrier requires an unbarred alias"
        inferLoopCarrier mods name ⟨alias.raw[0]⟩ opening components
    let aliasName ← liftMacroM <| aliasName.mapM dynNameId
    let mut ty := name
    let mut initialAlias := initialAlias
    if let some aliasId := aliasName then
      if let some rank := (tensorRanks.getState (← getEnv)).find? (← resolveGlobalConstNoOverload name) then
        checkRank aliasId rank
      if ← namesType aliasId then
        checkProductAlias name aliasId
        ty := aliasId
      else if (← resolveGlobalName (name.getId ++ `__c0)).any (·.2.isEmpty) then
        let components ← liftTermElabM do
          let ctor ← Term.elabTerm (mkIdentFrom name (name.getId ++ `mk)) none
          return (← Meta.inferType ctor).getForallArity
        expandBlock mods fun mods => do
          let isPrivate := !mods.raw[2].isNone && mods.raw[2][0].getKind == `Lean.Parser.Command.private
          return mkNullNode (← productAlias isPrivate aliasId name components)
        ty := aliasId
      else
        if initialAlias.isSome then throwErrorAt aliasId "opening state already has an alias"
        initialAlias := some (← `(sugarRowLabel| $aliasId:ident))
    let rows ← completeRows ty first initialAlias rows
    let cmd ← `(command|
      $mods:declModifiers dynamize $ty:ident with
        $first:sugarDynInitTuple $[as $initialAlias:sugarRowLabel]? :
        $rows:sugarDynStepRow*)
    withMacroExpansion (← getRef) cmd (elabCommand cmd)

/-- Vertical cancellation traces end in `and`. -/
syntax (name := dynamizeRiver)
  withPosition(declModifiers "dynamize " ident (" as " sugarDynName)? ":"?
    colGt "with" sugarDynInitTuple (sugarDynSeparator sugarDynInitTuple)*
    (colGt " as " colGt sugarDynAtom)? colGt sugarVerticalSteps) : command

open Lean Elab Command in
elab_rules : command
  | `($mods:declModifiers dynamize $name:ident $[as $aliasName:sugarDynName]? $[:]?
        with $first:sugarDynInitTuple $[$sep:sugarDynSeparator $rest:sugarDynInitTuple]*
        $[as $initialAlias:sugarDynAtom]? $steps:sugarVerticalSteps) => inDomain do
    let aliasName ← liftMacroM <| aliasName.mapM dynNameId
    let rows ← match steps with
      | `(sugarVerticalSteps| $[then $rows:sugarDynStepRow]* and $last:sugarDynStepRow) =>
        pure (rows.push last)
      | _ => throwErrorAt steps "expected vertical `dynamize` cancellation ending in `and`"
    let mut ty := name
    let mut initialAlias := initialAlias
    if let some aliasId := aliasName then
      if let some rank := (tensorRanks.getState (← getEnv)).find? (← resolveGlobalConstNoOverload name) then
        checkRank aliasId rank
      if ← namesType aliasId then
        checkProductAlias name aliasId
        ty := aliasId
      else if (← resolveGlobalName (name.getId ++ `__c0)).any (·.2.isEmpty) then
        -- Coupled products cannot introduce row aliases. Keep their constructor links.
        let components ← liftTermElabM do
          let ctor ← Term.elabTerm (mkIdentFrom name (name.getId ++ `mk)) none
          return (← Meta.inferType ctor).getForallArity
        expandBlock mods fun mods => do
          let isPrivate := !mods.raw[2].isNone && mods.raw[2][0].getKind == `Lean.Parser.Command.private
          return mkNullNode (← productAlias isPrivate aliasId name components)
        ty := aliasId
      else
        if initialAlias.isSome then throwErrorAt aliasId "opening state already has an alias"
        initialAlias := some (← `(sugarDynAtom| $aliasId:ident))
    let cmd ← `(command|
      $mods:declModifiers dynamize $ty:ident with
        $first:sugarDynInitTuple $[$sep:sugarDynSeparator $rest:sugarDynInitTuple]* $[as $initialAlias:sugarDynAtom]? :
        $rows:sugarDynStepRow*)
    withMacroExpansion (← getRef) cmd (elabCommand cmd)

open Lean Elab Command in
/-- Reconstruct the neutral product when a moving trace has no named
equilibrium. Leaves come from the same selector tables as the trace. -/
private partial def tensorRest (env : Environment) (owner : Name) : CommandElabM Expr :=
    withIncRecDepth do
  if let some selectors := (axes.getState env).find? owner then
    return Lean.mkConst selectors[selectors.size / 2]!.1
  let some fields := (products.getState env).find? owner
    | throwError "missing tensor layout for {owner}"
  let args ← fields.mapM fun f => tensorRest env f.owner
  return mkAppN (Lean.mkConst (owner ++ `mk)) args

open Lean Elab Command in
private def exportTensor (owner : Name) (data : TensorRows) : CommandElabM Unit := do
  let env ← getEnv
  let some (q, p) := (tensorRanks.getState env).find? owner
    | throwError "missing tensor rank for {owner}"
  let ty := Lean.mkConst owner
  let rest ← match data.rest with
    | some value => pure value
    | none => tensorRest env owner
  let cycles ← data.cycles.toList.mapM fun rows => do
    unless rows.size == 4 do throwError "expected four verified phases of {owner}"
    return mkAppN (mkApp (Lean.mkConst ``N.CyclicTensor.cycle) ty) rows
  let table ← liftTermElabM do
    let domain ← mkArrow (mkApp (Lean.mkConst ``Fin) (mkRawNatLit 4)) ty
    Meta.mkListLit domain cycles
  let descriptorTy := mkApp (Lean.mkConst ``N.CyclicTensor) ty
  let value := mkApp5 (Lean.mkConst ``N.CyclicTensor.mk) ty (mkRawNatLit q) (mkRawNatLit p) rest table
  let emit := fun (name : Name) (body : Expr) => liftCoreM do
    let decl := Declaration.defnDecl {
      name, levelParams := [], «type» := descriptorTy, value := body, hints := .abbrev, safety := .safe }
    addDecl decl (forceExpose := true)
    compileDecl decl
  let key := owner ++ `exportCyclicTensor
  emit key value
  if let some sym := data.symbol then
    if sym != owner then emit (sym ++ `exportCyclicTensor) (Lean.mkConst key)

open Lean Elab Command in
/-- Finalize only this module's carriers after all generations and their
optional common equilibrium have been checked. -/
@[command_elab Lean.Parser.Command.eoi] def exportTensors : CommandElab := fun _ => do
  -- The extension initializes when the syntax is imported.
  if ((← getEnv).getModuleIdxFor? ``tensorRanks).isNone then return
  let tensors := localTensors.getState (← getEnv)
  for (owner, data) in tensors do exportTensor owner data

end

end Sugarizer
