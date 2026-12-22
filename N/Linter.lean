import Lean
import Sugarizer

/-!
# Custom zero-sugar allowlist linter for N

Custom `lintDriver` for `lake lint`. Parses Lean source files with Lean's own parser
and enforces a strict kernel-only allowlist (default-deny for all Lean syntactic sugar):

Header:
- All files require `prelude`. Clients importing only `N` or an audited domain module may omit `module`.
- `Verifier` requires `module` and only `public import CyclicTensor`.
- `N` re-exports `Verifier` and the compile-time syntax from `Sugar`.

Commands (allowlist only):
- `namespace <id>`, `end <id>`, module doc comments (`/-! ... -/`).
- `encode` ASCII tables, `enumerate`, `structure`, `recurse`, and `dynamize` indented blocks, `type` (codomain must be
  `Sort <level>`), and `function` (codomain must not be `Sort`), from `Sugar`, with explicit
  `public` or `private` visibility on `type`/`function` declarations (optional on indented
  `enumerate`/`structure`/`recurse`/`dynamize` blocks, optional `protected`, optional `@[expose]`
  only), zero parameters before `:`, explicit `: <type>`, and `:= <term>` (raw `def`, `theorem`,
  `inductive`, Lean `structure ... where`, `class`, `abbrev`, `instance`, `section`, `open`,
  `variable`, `noncomputable`, `where`, `deriving` are all forbidden).
- The verifier file `Verifier` alone may use `def` with the same explicit signature
  and term restrictions as `type` and `function`.

Terms (allowlist only):
- Identifiers, superscript-indexed names, derived return strokes, macron-suffixed states,
  axis glyphs and explicit universes (`ident.{...}`).
- `Sort <level>` with explicit level (`0`, `1`, or universe variables/offsets; no `Prop`,
  no `Type`, no bare `Sort`, no constant levels `≥ 2`, no constant arithmetic, no `_`).
- Single-binder `∀ (<name|_> : <type>), <body>` (no `→`, no multi-binder `∀`, no implicit
  binders).
- Single-binder `fun (<name|_> : <type>) => <body>` (no multi-binder `fun`, no untyped
  binders, no pattern-matching `fun`).
- Function application and parentheses.
-/

open Lean Parser

private def verifierFile := "N/Verifier.lean"
private def axesFile := "N/Primes.lean"

private def asciiFile := "ComputerScience/String/ASCII.lean"
private def processFile := "ComputerScience/Process.lean"
private def modelRoot := "StandardModel.lean"
private def computerScienceFiles := ["ComputerScience/IO.lean", processFile, "ComputerScience/QByte.lean", asciiFile]
private def clientModules (models : Array Name) : Array Name := models ++ #[
  `N.Primes, `ComputerScience.IO, `ComputerScience.Process, `ComputerScience.QByte, `ComputerScience.String.ASCII,
  `StandardModel,
  `Langlands.Tensors, `Langlands.Lattice, `Langlands.Calculus]
private def defaultFiles (models : List String) :=
  [verifierFile, axesFile, modelRoot] ++ computerScienceFiles ++ models ++
  ["Langlands/Tensors.lean", "Langlands/Lattice.lean", "Langlands/Calculus.lean",
   "Langlands/Trigonometry.lean", "Langlands/Primes.lean", "Langlands/Lagrangian.lean",
   "Experimental/Hello.lean", "Experimental/UNSAT.lean"]

/-- Format a source position for diagnostics. -/
private def fmtPos (ictx : InputContext) (stx : Syntax) : String :=
  match stx.getPos? with
  | some pos =>
    let p := ictx.fileMap.toPosition pos
    s!"{ictx.fileName}:{p.line}:{p.column}"
  | none => ictx.fileName

/-- Return true when a universe level syntax is purely constant (contains no universe variable). -/
private partial def isConstantLevel (stx : Syntax) : Bool :=
  match stx.getKind with
  | `num => true
  | ``Level.paren => isConstantLevel stx[1]
  | ``Level.addLit => isConstantLevel stx[0]
  | ``Parser.Level.max | ``Parser.Level.imax => stx[1].getArgs.all isConstantLevel
  | _ => false

/-- Check a universe level syntax: allow `0`, `1`, universe variables, and offsets on
variables; reject constant levels `≥ 2`, constant offsets (like `0 + 1`), and `_` holes. -/
private partial def checkLevel (ictx : InputContext) (stx : Syntax) (errs : Array String) :
    Array String := Id.run do
  let mut errs := errs
  let k := stx.getKind
  if k == `num then
    let val := stx.isNatLit?.getD 0
    if val > 1 then
      errs := errs.push
        s!"{fmtPos ictx stx}: constant universe level `{val}` is forbidden; only `0`, `1`, or variable offsets like `𝒫 + {val}` are allowed"
  else if k == ``Level.hole then
    errs := errs.push s!"{fmtPos ictx stx}: implicit universe hole `_` is forbidden"
  else if k == ``Level.paren then
    errs := checkLevel ictx stx[1] errs
  else if k == ``Level.addLit then
    let base := stx[0]
    if isConstantLevel base then
      errs := errs.push
        s!"{fmtPos ictx stx}: constant universe offset is forbidden; use a universe variable like `𝒫 + 1`"
    else
      errs := checkLevel ictx base errs
  else if k == ``Parser.Level.max || k == ``Parser.Level.imax then
    for arg in stx[1].getArgs do
      errs := checkLevel ictx arg errs
  else if k != `ident then
    errs := errs.push s!"{fmtPos ictx stx}: disallowed universe level syntax `{k}`"
  return errs

/-- Check whether a binder variable node is a plain identifier or `_`. -/
private def isBinderVar (stx : Syntax) : Bool :=
  stx.isIdent || stx.getKind == ``Term.hole

/-- Strict allowlist check on a term syntax tree. -/
private partial def checkTerm (ictx : InputContext) (stx : Syntax) (errs : Array String) :
    Array String := Id.run do
  let mut errs := errs
  if stx.isIdent || #[``Sugarizer.glyphTerm, ``Sugarizer.barredTerm, ``Sugarizer.strokeTerm,
      ``Sugarizer.indexedTerm].contains stx.getKind then
    return errs
  let k := stx.getKind
  if k == ``Term.sort then
    if stx[1].isNone then
      errs := errs.push s!"{fmtPos ictx stx}: bare `Sort` omits explicit universe level"
    else
      errs := checkLevel ictx stx[1][0] errs
  else if k == ``Term.explicitUniv then
    if !stx[0].isIdent then
      errs := errs.push s!"{fmtPos ictx stx[0]}: expected identifier before explicit universe parameters"
    for lvl in stx[2].getSepArgs do
      errs := checkLevel ictx lvl errs
  else if k == ``Term.paren then
    errs := checkTerm ictx stx[1] errs
  else if k == ``Term.app then
    errs := checkTerm ictx stx[0] errs
    for arg in stx[1].getArgs do
      errs := checkTerm ictx arg errs
  else if k == ``Term.forall then
    let binders := stx[1].getArgs
    if binders.size != 1 then
      errs := errs.push
        s!"{fmtPos ictx stx}: multi-binder `∀` is forbidden; nest single-binder `∀ (x : T), ...`"
    else
      let b := binders[0]!
      if b.getKind != ``Term.explicitBinder then
        errs := errs.push
          s!"{fmtPos ictx b}: `∀` binder must be explicit `(x : T)` (found `{b.getKind}`)"
      else
        let vars := b[1].getArgs
        if vars.size != 1 then
          errs := errs.push
            s!"{fmtPos ictx b}: grouped binder variables are forbidden; use one binder `(x : T)` per `∀`"
        else if !isBinderVar vars[0]! then
          errs := errs.push
            s!"{fmtPos ictx vars[0]!}: `∀` binder name must be an identifier or `_`"
        if b[2].isNone then
          errs := errs.push
            s!"{fmtPos ictx b}: `∀` binder omits explicit `: <type>`"
        else
          errs := checkTerm ictx b[2][1] errs
        if !b[3].isNone then
          errs := errs.push
            s!"{fmtPos ictx b[3]}: default binder values are forbidden"
    if !stx[2].isNone then
      errs := errs.push
        s!"{fmtPos ictx stx[2]}: bare `∀ x : T, ...` sugar is forbidden; use `∀ (x : T), ...`"
    errs := checkTerm ictx stx[4] errs
  else if k == ``Term.fun then
    let bf := stx[1]
    if bf.getKind != ``Term.basicFun then
      errs := errs.push
        s!"{fmtPos ictx stx}: pattern-matching `fun` is forbidden; use `fun (x : T) => ...`"
    else
      let binders := bf[0].getArgs
      if binders.size != 1 then
        errs := errs.push
          s!"{fmtPos ictx stx}: multi-binder `fun` is forbidden; nest single-binder `fun (x : T) => ...`"
      else
        let b := binders[0]!
        if b.getKind != ``Term.typeAscription then
          errs := errs.push
            s!"{fmtPos ictx b}: `fun` binder must be explicitly typed `(x : T)` (found `{b.getKind}`)"
        else
          if !isBinderVar b[1] then
            errs := errs.push
              s!"{fmtPos ictx b[1]}: `fun` binder name must be an identifier or `_`"
          if b[3].isNone then
            errs := errs.push
              s!"{fmtPos ictx b}: `fun` binder omits explicit `: <type>`"
          else
            errs := checkTerm ictx b[3][0] errs
      if !bf[1].isNone then
        errs := errs.push
          s!"{fmtPos ictx bf[1]}: return-type ascription on `fun` is forbidden"
      errs := checkTerm ictx bf[3] errs
  else if k == ``Term.arrow then
    errs := errs.push
      s!"{fmtPos ictx stx}: arrow sugar `→` is forbidden; use `∀ (_ : A), B`"
  else if k == ``Term.prop then
    errs := errs.push
      s!"{fmtPos ictx stx}: `Prop` sugar is forbidden; use `Sort 0`"
  else if k == ``Term.type then
    errs := errs.push
      s!"{fmtPos ictx stx}: `Type` sugar is forbidden; use `Sort 1`"
  else
    errs := errs.push
      s!"{fmtPos ictx stx}: disallowed term syntax `{k}` (no sugar allowed)"
  return errs

/-- Validate declaration modifiers: only optional doc comment, optional `@[expose]`,
mandatory (unless `requireVisibility := false`) `public` or `private`, and optional `protected`. -/
private def checkDeclModifiers (ictx : InputContext) (mods : Syntax) (errs : Array String)
    (requireVisibility : Bool := true) : Array String := Id.run do
  let mut errs := errs
  if !mods[1].isNone then
    let attrs := mods[1][0][1].getSepArgs
    for attr in attrs do
      let kind := attr[0]
      let body := attr[1]
      if !kind[0].isNone then
        errs := errs.push s!"{fmtPos ictx kind}: scoped/local attribute modifiers are forbidden"
      if body.getKind != ``Attr.simple || body[0].getId != `expose || !body[1].isNone then
        errs := errs.push
          s!"{fmtPos ictx attr}: attribute `{attr.reprint.getD ""}` is forbidden; only `@[expose]` is allowed"
  if requireVisibility && mods[2].isNone then
    errs := errs.push
      s!"{fmtPos ictx mods}: declaration omits explicit visibility modifier (`public` or `private`)"
  if !mods[4].isNone then
    errs := errs.push s!"{fmtPos ictx mods[4]}: `noncomputable` is forbidden"
  if !mods[5].isNone then
    errs := errs.push s!"{fmtPos ictx mods[5]}: `unsafe` is forbidden"
  if !mods[6].isNone then
    errs := errs.push s!"{fmtPos ictx mods[6]}: `partial`/`nonrec`/`meta` modifiers are forbidden"
  return errs

/-- Return the final codomain of a term after unwrapping `∀` binders and parentheses. -/
private partial def codomain (stx : Syntax) : Syntax :=
  match stx.getKind with
  | ``Term.forall => codomain stx[4]
  | ``Term.paren => codomain stx[1]
  | _ => stx

/-- Strict allowlist check on a top-level command. -/
private def checkCommand (isKernel : Bool) (ictx : InputContext) (stx : Syntax) (errs : Array String) :
    Array String := Id.run do
  let mut errs := errs
  let k := stx.getKind
  if k == ``Command.namespace || k == ``Command.end || k == ``Command.moduleDoc ||
      k == ``Sugarizer.encodeRiver || k == ``Sugarizer.reversibleRiver then
    return errs
  else if #[``Sugarizer.enumerateDecl, ``Sugarizer.enumerateRiver, ``Sugarizer.structureDecl,
      ``Sugarizer.structureRiver, ``Sugarizer.recurseDecl, ``Sugarizer.dynamizeDecl,
      ``Sugarizer.dynamizeRiver, ``Sugarizer.dynamizeLoop, ``Sugarizer.dynamizeTraceLoop,
      ``Sugarizer.dynamizeWithAxis, ``Sugarizer.dynamizeWithTrace].contains k then
    errs := checkDeclModifiers ictx stx[0] errs (requireVisibility := false)
    if k == ``Sugarizer.enumerateRiver && !stx.getArgs.back!.isNone then
      errs := errs.push s!"{fmtPos ictx stx}: {Sugarizer.enumAndError}"
    if (k == ``Sugarizer.dynamizeLoop || k == ``Sugarizer.dynamizeTraceLoop) && stx.getArgs.back!.isNone then
      errs := errs.push s!"{fmtPos ictx stx}: {Sugarizer.unclosedLoopError}"
    if k == ``Sugarizer.dynamizeWithAxis || k == ``Sugarizer.dynamizeLoop then
      let entries := #[stx[5]] ++ stx[6].getArgs.map (·[1]) ++ stx[7].getArgs.extract 1
      for entry in entries do
        if entry.getArgs.back?.any Syntax.isIdent then
          errs := errs.push s!"{fmtPos ictx entry}: expected a state glyph, not a field type in `dynamize`"
    -- The fourth tick is implicit even when the components are products.
    if k == ``Sugarizer.dynamizeWithTrace && !stx[10].getArgs.isEmpty && stx[11].isNone then
      errs := errs.push s!"{fmtPos ictx stx[10].getArgs.back!}: {Sugarizer.missingTraceEnd}"
    else if k == ``Sugarizer.dynamizeWithTrace && stx[10].getArgs.size > 1 then
      errs := errs.push s!"{fmtPos ictx stx[11]}: {Sugarizer.redundantReturnError}"
    -- Both dynamize forms end in the optional step sequence. Catch literal
    -- moving singletons here. Named phases and closure need elaboration.
    if (k == ``Sugarizer.dynamizeRiver || k == ``Sugarizer.dynamizeDecl) &&
        stx.getArgs.back!.getArgs.isEmpty then
      if let some moving := stx.find? (fun s => s.isAtom && (s.getAtomVal == "↻" || s.getAtomVal == "↺")) then
        errs := errs.push s!"{fmtPos ictx moving}: {Sugarizer.movingSingletonError}"
  else if k == `Sugarizer.typeDecl then
    let mods := stx[0]
    let ty := stx[4]
    let val := stx[6]
    errs := checkDeclModifiers ictx mods errs
    if (codomain ty).getKind != ``Term.sort then
      errs := errs.push
        s!"{fmtPos ictx ty}: `type` must declare a type returning `Sort <level>`; use `function` for values"
    errs := checkTerm ictx ty errs
    errs := checkTerm ictx val errs
  else if k == `Sugarizer.functionDecl then
    let mods := stx[0]
    let ty := stx[4]
    let val := stx[6]
    errs := checkDeclModifiers ictx mods errs
    if (codomain ty).getKind == ``Term.sort then
      errs := errs.push
        s!"{fmtPos ictx ty}: `function` must not return `Sort <level>`; use `type` to declare a type"
    errs := checkTerm ictx ty errs
    errs := checkTerm ictx val errs
  else if k == ``Command.declaration then
    if isKernel then
      if let `($mods:declModifiers def $_:ident : $ty:term := $val:term) := stx then
        errs := checkDeclModifiers ictx mods errs
        errs := checkTerm ictx ty errs
        return checkTerm ictx val errs
    let decl := stx[1]
    errs := errs.push
      s!"{fmtPos ictx decl}: `{decl.getKind}` is forbidden; use `type` or `function` from `Sugarizer`"
  else
    errs := errs.push
      s!"{fmtPos ictx stx}: disallowed command `{k}` (no sugar allowed)"
  return errs

/-- Resolve a repo-relative path from either repo root or `Flake/Lean`. -/
private def resolvePath (rel : String) : IO System.FilePath := do
  let direct : System.FilePath := rel
  if ← direct.pathExists then
    return direct
  let fromFlake : System.FilePath := s!"../../{rel}"
  if ← fromFlake.pathExists then
    return fromFlake
  return direct

/-- The same source tree supplies the lint targets and the allowed model imports.
Do not follow symlinks when adding modules to the allowlist. -/
private partial def discoverModules (dir : System.FilePath) (parent : Name) :
    IO (Array (System.FilePath × Name)) := do
  let mut modules := #[]
  for entry in (← dir.readDir).qsort (fun a b => a.fileName < b.fileName) do
    match (← entry.path.symlinkMetadata).type with
    | .dir =>
      modules := modules ++ (← discoverModules entry.path (Name.str parent entry.fileName))
    | .file =>
      if entry.path.extension == some "lean" then
        if let some stem := entry.path.fileStem then
          modules := modules.push (entry.path, Name.str parent stem)
    | _ => pure ()
  return modules

/-- Extract the carrier name from a `sugarLoopHeader` node. -/
private def loopHeaderName (hdr : Syntax) : Option Name :=
  let args := hdr.getArgs
  if args.size >= 5 then some args[4]!.getId
  else if args.size >= 1 then some args[0]!.getId
  else none

/-- Return true if a `sugarDynStepRow` declares an `as` alias. -/
private def stepRowHasAlias (stx : Syntax) : Bool :=
  (stx.find? fun s => s.isAtom && s.getAtomVal == "as").isSome

/-- A single pair, either concise or written as a closed self-loop. -/
private def singletonPair? (stx : Syntax) : Option (Syntax × Syntax) := do
  if stx.getKind == ``Sugarizer.dynamizeWithTrace then
    guard (stx[8].getArgs.isEmpty && stx[10].getArgs.isEmpty && stx[11].isNone)
    return (stx[5], stx[7])
  guard (stx.getKind == ``Sugarizer.dynamizeTraceLoop)
  let pair := stx[5]
  guard (stx[6].getArgs.isEmpty && stx[8].getArgs.isEmpty && !stx[9].isNone &&
    pair[1].getArgs.size == 1)
  return (pair[0], pair[1][0][1])

/-- A checked singleton is its own counter-state. Read only the imported
metadata, without executing module initializers or elaborating the source. -/
private def importedEquilibria (allowed : Array Name) (imports : Array Import) (cmds : Array Syntax) : IO NameSet := do
  unless cmds.any (fun cmd => (singletonPair? cmd).any fun (a, b) => a[0].isIdent || b[0].isIdent) do
    return {}
  let deps := imports.filter fun i => !i.isMeta && allowed.contains i.module
  if deps.isEmpty then return {}
  let env ← importModules deps {} (trustLevel := 0) (loadExts := false)
  let mut fixed : NameSet := {}
  for i in [:env.header.modules.size] do
    let source := env.header.modules[i]!.module
    for (name, state) in Sugarizer.stateAliases.getModuleEntries env i do
      if state.opposite == name then fixed := fixed.insert (name.replacePrefix source .anonymous)
    for (name, state) in Sugarizer.coupledStates.getModuleEntries env i do
      if state.opposite == name then fixed := fixed.insert (name.replacePrefix source .anonymous)
  return fixed

private def isEquilibrium (stx : Syntax) (fixed : NameSet) : Bool :=
  let glyph := fun (s : Syntax) (g : String) =>
    (s.find? fun t => t.isAtom && t.getAtomVal == g).isSome
  let named := fun (s : Syntax) => s.getNumArgs == 1 && s[0].isIdent && fixed.contains s[0].getId
  let neutral := fun s => glyph s "─" || glyph s "∅" || named s
  (singletonPair? stx).any fun (a, b) => neutral a && neutral b

/-- The two input axes can carry indices of their own. Inspect only the
declared symbol, including digits lexed as part of the identifier. -/
private def missingRank? (stx : Syntax) : Option Syntax := do
  let k := stx.getKind
  let (name, alias) ←
    if k == ``Sugarizer.dynamizeWithTrace || k == ``Sugarizer.dynamizeTraceLoop then
      let hdr := stx[2]
      if hdr.getNumArgs == 7 then some (hdr[4], hdr[6])
      else some (hdr[0], hdr[1][1])
    else if #[``Sugarizer.dynamizeLoop, ``Sugarizer.dynamizeWithAxis,
        ``Sugarizer.dynamizeRiver, ``Sugarizer.dynamizeDecl].contains k then
      some (stx[2], stx[3][1])
    else none
  let symbol := if alias.isMissing then name else alias[0]
  let base := if symbol.isIdent then symbol else symbol[0]
  guard (symbol.isIdent || (symbol.getArgs.extract 1).all (fun digits => digits.getArgs.isEmpty))
  guard (!base.isIdent || (Sugarizer.rankSuffix base.getId.getString!).isEmpty)
  return symbol

/-- A macron can be a separate token (including in `barredTerm`) or part of a
quoted identifier. Inspect source leaves only, excluding comments and literals. -/
private def macronWarnings (ictx : InputContext) (stx : Syntax) : Array String := Id.run do
  let mut warnings := #[]
  for token in stx.topDown (firstChoiceOnly := true) do
    let text := match token with
      | .atom _ "̄" => "̄"
      | .ident _ raw .. => raw.toString
      | _ => ""
    unless text.contains '̄' do continue
    let some start := token.getPos? | continue
    let mut pos := start
    for c in text.toList do
      if c == '̄' then
        let p := ictx.fileMap.toPosition pos
        warnings := warnings.push
          s!"{ictx.fileName}:{p.line}:{p.column}: warning: explicit macron (U+0304), use backward time for antiparticles"
      pos := pos.increaseBy c.utf8Size
  return warnings

/-- Consecutive moving traces of one carrier can share one trailing equilibrium.
Check aliases per trace, and require the equilibrium if any trace in the run is named. -/
private def checkCommandWarnings (ictx : InputContext) (cmds : Array Syntax) (fixed : NameSet) :
    Array String := Id.run do
  let mut warns : Array String := #[]
  let mut pending : Option (Name × Syntax) := none
  let mut equilibria := fixed
  -- The sentinel closes a run at end of input.
  for stx in cmds.push Syntax.missing do
    if let some symbol := missingRank? stx then
      warns := warns.push s!"{fmtPos ictx symbol}: warning: missing explicit tensor rank on `dynamize` header (subscript q, superscript p)"
    let isWith := stx.getKind == ``Sugarizer.dynamizeWithTrace
    let isTrace := isWith || stx.getKind == ``Sugarizer.dynamizeTraceLoop
    let carrier := if isTrace then loopHeaderName stx[2] else none
    let midIdx := if isWith then 10 else 8
    let midRows := if isTrace then stx[midIdx].getArgs.map (·[1]) else #[]
    let extraRows := if isWith && !stx[11].isNone then midRows.push stx[11][1] else midRows
    if let some (name, origin) := pending then
      if carrier != some name || extraRows.isEmpty then
        unless carrier == some name && isEquilibrium stx equilibria do
          warns := warns.push
            s!"{fmtPos ictx origin}: warning: missing static `(─, ∅)` equilibrium for `{name}`"
        pending := none
    if isTrace then
      if isEquilibrium stx equilibria then
        -- Both the readable name and the symbol can feed later products in this file.
        let label := if isWith then stx[9] else stx[7]
        for token in label.topDown (firstChoiceOnly := true) do
          if token.isIdent then equilibria := equilibria.insert token.getId
      let openHas := if isWith then !stx[9].isNone else !stx[7].isNone
      let anyNamed := openHas || extraRows.any stepRowHasAlias
      if anyNamed then
        if !openHas then
          warns := warns.push s!"{fmtPos ictx stx[5]}: warning: missing row alias in named `dynamize` block"
        for r in extraRows do
          if !stepRowHasAlias r then
            warns := warns.push s!"{fmtPos ictx r}: warning: missing row alias in named `dynamize` block"
        if !extraRows.isEmpty then
          pending := carrier.map fun name => (name, stx)
  return warns

/-- Lint one Lean source file using Lean's parser. -/
private def lintFile (env : Environment) (models : Array (System.FilePath × Name))
    (path : System.FilePath) : IO (Array String × Array String) := do
  let input ← IO.FS.readFile path
  let ictx := mkInputContext input path.toString
  let (hdr, ps, msgs) ← parseHeader ictx
  let mut ps := ps
  let mut msgs := msgs
  let mut errs : Array String := #[]
  let mut warns := macronWarnings ictx hdr.raw
  if msgs.hasErrors then
    for m in msgs.toList do
      errs := errs.push (← m.toString)
    return (errs, warns)
  let file ← IO.FS.realPath path
  let isVerifier := file == (← IO.FS.realPath (← resolvePath verifierFile))
  let modelNames := models.map Prod.snd
  let allowed := clientModules modelNames
  let imports := Lean.Elab.HeaderSyntax.imports hdr false
  if hdr.raw[1].isNone then
    errs := errs.push s!"{path}: missing `prelude` header"
  if isVerifier then
    if hdr.raw[0].isNone || imports != #[{ module := `CyclicTensor, isExported := true }] then
      errs := errs.push s!"{path}: verifier requires `module` and only `public import CyclicTensor`"
  else if file == (← IO.FS.realPath (← resolvePath axesFile)) then
    let expected : Array Import := #[
      { module := `Verifier, isExported := true },
      { module := `Sugarizer, isMeta := true, isExported := true }]
    if hdr.raw[0].isNone || imports != expected then
      errs := errs.push s!"{path}: expected `module`, `public import Verifier` and `public meta import Sugarizer`"
  else if file == (← IO.FS.realPath (← resolvePath "ComputerScience/QByte.lean")) then
    unless !hdr.raw[0].isNone && imports == #[{ module := `N.Primes, isExported := true }] do
      errs := errs.push s!"{path}: expected `module`, `prelude` and `public import N.Primes`"
  else if file == (← IO.FS.realPath (← resolvePath asciiFile)) then
    unless hdr.raw[0].isNone && imports.size == 1 && imports[0]!.module == `ComputerScience.QByte &&
        !imports[0]!.isMeta do
      errs := errs.push s!"{path}: expected `prelude` followed by `import ComputerScience.QByte`"
  else if file == (← IO.FS.realPath (← resolvePath processFile)) then
    unless hdr.raw[0].isNone && imports.size == 1 && imports[0]!.module == `ComputerScience.IO &&
        !imports[0]!.isMeta do
      errs := errs.push s!"{path}: expected `prelude` followed by `import ComputerScience.IO`"
  else if file == (← IO.FS.realPath (← resolvePath modelRoot)) then
    unless hdr.raw[0].isNone && !imports.isEmpty &&
        imports.all (fun i => !i.isMeta && modelNames.contains i.module) do
      errs := errs.push s!"{path}: expected imports of discovered StandardModel modules"
  else if let some (_, owner) := models.find? (·.1 == file) then
    unless hdr.raw[0].isNone && !imports.isEmpty && imports.all (fun i =>
        !i.isMeta && i.module != owner && (i.module == `N.Primes || modelNames.contains i.module)) do
      errs := errs.push s!"{path}: expected imports of `N.Primes` or other StandardModel modules"
  else if ← computerScienceFiles.anyM fun f => do return file == (← IO.FS.realPath (← resolvePath f)) then
    unless hdr.raw[0].isNone && imports.size == 1 && imports[0]!.module == `N.Primes && !imports[0]!.isMeta do
      errs := errs.push s!"{path}: expected `prelude` followed by `import N.Primes`"
  else if hdr.raw[0].isNone || imports.any (fun i => (`StandardModel).isPrefixOf i.module) then
    unless !imports.isEmpty && imports.all (fun i => !i.isMeta && allowed.contains i.module) do
      errs := errs.push s!"{path}: expected imports of `N.Primes` or audited domain modules"
  let pmctx := { env, options := {} }
  let mut parsedCmds : Array Syntax := #[]
  while true do
    let (stx, ps', msgs') := parseCommand ictx pmctx ps msgs
    ps := ps'
    msgs := msgs'
    if isTerminalCommand stx then
      break
    parsedCmds := parsedCmds.push stx
    warns := warns ++ macronWarnings ictx stx
    errs := checkCommand isVerifier ictx stx errs
  warns := warns ++ checkCommandWarnings ictx parsedCmds (← importedEquilibria allowed imports parsedCmds)
  -- A recovered command can still have an allowed outer kind.
  for m in msgs.toList do
    if m.severity == .error then
      errs := errs.push (← m.toString)
  return (errs, warns)

/-- Entry point for `lake lint`: enforces zero-sugar kernel allowlist and mandatory `prelude`. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Sugarizer, isMeta := true }] {} (loadExts := true)
  let models ← discoverModules (← IO.FS.realPath (← resolvePath "StandardModel")) `StandardModel
  let targets := if args.isEmpty then defaultFiles (models.toList.map (·.1.toString)) else args
  let mut totalErrors : Nat := 0
  let mut totalWarnings : Nat := 0
  for raw in targets do
    let path ← resolvePath raw
    if !(← path.pathExists) then
      IO.eprintln s!"n-lint: file not found: {raw}"
      totalErrors := totalErrors + 1
      continue
    let (errs, warns) ← lintFile env models path
    for e in errs do
      IO.eprintln e
    for w in warns do
      IO.eprintln w
    totalErrors := totalErrors + errs.size
    totalWarnings := totalWarnings + warns.size
  if totalErrors == 0 then
    IO.println s!"n-lint: checked {targets.length} file(s); 0 violation(s), {totalWarnings} warning(s)."
    return 0
  else
    IO.eprintln s!"n-lint: found {totalErrors} violation(s)."
    return 1
