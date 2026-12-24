import Lean
import Sugarizer

/-!
# Custom zero-sugar allowlist linter for N

Custom `lintDriver` for `lake lint`. Parses Lean source files with Lean's own parser
and enforces a strict kernel-only allowlist (default-deny for all Lean syntactic sugar):

Header:
- All files require `prelude`.
- `N/Verifier.lean` requires `module`, `prelude`, and only `public import Init`.
- `Math/FTN.lean` requires `module`, `prelude`, `public import Verifier`, and
  `public meta import Sugarizer`.
- Domain files require `prelude` and non-meta imports of `Math.FTN` or other
  audited N modules discovered from `Flake/Lean/lakefile.toml`.

Commands (allowlist only):
- `namespace <id>`, `end <id>`, module doc comments (`/-! ... -/`).
- `dynamize` (`with / or / and`) from `Sugarizer`. Legacy `structure`, `enumerate`,
  `recurse`, `loop`, `type`, `function`, explicit overbars (`U+0304`), and unranked
  `dynamize` headers are rejected uniformly across all domain files.
- `N/Verifier.lean` alone may use `def` with explicit signatures and bare kernel terms.
-/

open Lean Parser

private def verifierRel := "N/Verifier.lean"
private def axesRel := "Math/FTN.lean"
private def lakefileRel := "Flake/Lean/lakefile.toml"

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
  if stx.isIdent || #[``Sugarizer.glyphTerm, ``Sugarizer.strokeTerm,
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

/-- Strict allowlist check on a top-level command. -/
private def checkCommand (isKernel : Bool) (ictx : InputContext) (stx : Syntax) (errs : Array String) :
    Array String := Id.run do
  let mut errs := errs
  let k := stx.getKind
  if k == ``Command.namespace || k == ``Command.end || k == ``Command.moduleDoc then
    return errs
  else if #[``Sugarizer.dynamizeDecl, ``Sugarizer.dynamizeRiver, ``Sugarizer.dynamizeUniverse,
      ``Sugarizer.dynamizeWithAxis, ``Sugarizer.dynamizeWithTrace].contains k then
    errs := checkDeclModifiers ictx stx[0] errs (requireVisibility := false)
    if k == ``Sugarizer.dynamizeWithAxis then
      let entries := #[stx[5]] ++ stx[6].getArgs.map (·[1]) ++ stx[7].getArgs.extract 1
      for entry in entries do
        if entry.getArgs.back?.any Syntax.isIdent then
          errs := errs.push s!"{fmtPos ictx entry}: expected a state glyph, not a field type in `dynamize`"
    if k == ``Sugarizer.dynamizeWithTrace && !stx[10].getArgs.isEmpty && stx[11].isNone then
      errs := errs.push s!"{fmtPos ictx stx[10].getArgs.back!}: {Sugarizer.missingTraceEnd}"
    -- Catch literal moving singletons here. Named phases and closure need elaboration.
    if (k == ``Sugarizer.dynamizeRiver || k == ``Sugarizer.dynamizeDecl) &&
        stx.getArgs.back!.getArgs.isEmpty then
      if let some moving := stx.find? (fun s => s.isAtom && (s.getAtomVal == "↻" || s.getAtomVal == "↺")) then
        errs := errs.push s!"{fmtPos ictx moving}: {Sugarizer.movingSingletonError}"
  else if k == ``Sugarizer.structureDecl || k == ``Sugarizer.structureRiver then
    errs := errs.push s!"{fmtPos ictx stx}: `structure` is forbidden; declare carriers with `dynamize`"
  else if k == ``Sugarizer.dynamizeLoop || k == ``Sugarizer.dynamizeTraceLoop then
    errs := errs.push s!"{fmtPos ictx stx}: `loop` is forbidden; use `dynamize` with `with` / `or` / `and`"
  else if k == ``Sugarizer.enumerateDecl || k == ``Sugarizer.enumerateRiver then
    errs := errs.push s!"{fmtPos ictx stx}: `enumerate` is forbidden; declare axes with `dynamize`"
  else if k == ``Sugarizer.recurseDecl then
    errs := errs.push s!"{fmtPos ictx stx}: `recurse` is forbidden; declare coupled carriers with `dynamize`"
  else if k == ``Sugarizer.typeDecl then
    errs := errs.push s!"{fmtPos ictx stx}: `type` is forbidden in domain files; declare carriers with `dynamize`"
  else if k == ``Sugarizer.functionDecl then
    errs := errs.push s!"{fmtPos ictx stx}: `function` is forbidden in domain files; keep kernel primitives in `N/Verifier.lean`"
  else if k == ``Command.declaration then
    if isKernel then
      if let `($mods:declModifiers def $_:ident : $ty:term := $val:term) := stx then
        errs := checkDeclModifiers ictx mods errs
        errs := checkTerm ictx ty errs
        return checkTerm ictx val errs
    let decl := stx[1]
    errs := errs.push
      s!"{fmtPos ictx decl}: `{decl.getKind}` is forbidden in domain files; declare carriers with `dynamize`"
  else
    errs := errs.push
      s!"{fmtPos ictx stx}: disallowed command `{k}` (no sugar allowed)"
  return errs

/-- Locate the repository root from either repo root or `Flake/Lean`. -/
private def findRepoRoot : IO System.FilePath := do
  if ← (verifierRel : System.FilePath).pathExists then
    return "."
  let up : System.FilePath := "../.."
  if ← (up / verifierRel).pathExists then
    return up
  return "."

/-- Resolve a path relative to the current directory or the discovered repo root. -/
private def resolvePath (root : System.FilePath) (raw : String) : IO System.FilePath := do
  let direct : System.FilePath := raw
  if ← direct.pathExists then
    return direct
  let fromRoot := root / raw
  if ← fromRoot.pathExists then
    return fromRoot
  return direct

/-- Map a Lean module name to its source file under `root` (checking both `<root>` and `<root>/N`). -/
private def moduleToFile (root : System.FilePath) (mod : Name) : IO System.FilePath := do
  let rel : System.FilePath := String.intercalate "/" (mod.components.map (·.toString))
  let direct : System.FilePath := root / s!"{rel}.lean"
  if ← direct.pathExists then
    return direct
  let inN : System.FilePath := root / "N" / s!"{rel}.lean"
  if ← inN.pathExists then
    return inN
  return direct

/-- Extract the quoted string entries of a TOML array assigned to `key`. -/
private def parseTomlStringArray (content key : String) : Array String := Id.run do
  let mut collecting := false
  let mut out : Array String := #[]
  for rawLine in content.splitOn "\n" do
    let line := match rawLine.splitOn "#" with
      | h :: _ => h
      | [] => ""
    let mut scan := line
    if !collecting then
      match line.splitOn key with
      | _ :: rest :: _ =>
        match rest.splitOn "[" with
        | _ :: afterBracket :: _ =>
          collecting := true
          scan := afterBracket
        | _ => continue
      | _ => continue
    if collecting then
      let mut inStr := false
      let mut cur := ""
      let mut done := false
      for c in scan.toList do
        if inStr then
          if c == '"' then
            out := out.push cur
            cur := ""
            inStr := false
          else
            cur := cur.push c
        else if c == '"' then
          inStr := true
        else if c == ']' then
          done := true
          break
      if done then break
  return out

/-- Discover all audited N modules and their files directly from `Flake/Lean/lakefile.toml`. -/
private def discoverAuditedModules (root : System.FilePath) :
    IO (Array (System.FilePath × Name)) := do
  let toml ← IO.FS.readFile (root / lakefileRel)
  let names := parseTomlStringArray toml "testDriverArgs"
  let mut result : Array (System.FilePath × Name) := #[]
  for raw in names do
    let mod := raw.toName
    -- The proof suite imports the domain examples. It is audited by Lake,
    -- but must never be available as a dependency of a domain declaration.
    if mod == `EncounterTest || mod == `WorldInvariant then continue
    let path ← moduleToFile root mod
    let real ← if ← path.pathExists then IO.FS.realPath path else pure path
    result := result.push (real, mod)
  return result

/-- Extract the carrier name from a `sugarLoopHeader` node. -/
private def loopHeaderName (hdr : Syntax) : Option Name :=
  let args := hdr.getArgs
  if args.size >= 7 then some args[args.size - 3]!.getId
  else if args.size >= 1 then some args[0]!.getId
  else none

/-- Return true if a `sugarDynStepRow` declares an `as` alias. -/
private def stepRowHasAlias (stx : Syntax) : Bool :=
  (stx.find? fun s => s.isAtom && s.getAtomVal == "as").isSome

/-- A single static tuple in a concise `dynamize` block. -/
private def singletonTuple? (stx : Syntax) : Option (Array Syntax) := do
  guard (stx.getKind == ``Sugarizer.dynamizeWithTrace)
  guard (stx[10].getArgs.isEmpty && stx[11].isNone)
  let tail := stx[8].getArgs.map (·[1])
  return #[stx[5], stx[7]] ++ tail

/-- Extract the resolved name of a `sugarDynAtom` (identifier or numeric state identity like `0`). -/
private def dynAtomName? (s : Syntax) : Option Name :=
  if s.getKind == ``Sugarizer.dynIdentity then
    if s[1].isNone then some (Name.mkSimple s[0][0].getAtomVal) else none
  else if s.getNumArgs == 1 then
    if s[0].isIdent then some s[0].getId
    else if s[0].getKind == ``Sugarizer.dynIdentity && s[0][1].isNone then
      some (Name.mkSimple s[0][0][0].getAtomVal)
    else none
  else none

/-- Return `(stx, name)` when a row has a capitalized readable name without a short alias. -/
private def missingShortAlias? (label : Syntax) : Option (Syntax × Name) := do
  if label.getNumArgs == 1 then
    let name ← dynAtomName? label[0]
    let s := name.getString!
    guard (!s.isEmpty && s.front.isUpper)
    return (label[0], name)
  else none

private def stepRowMissingShortAlias? (r : Syntax) : Option (Syntax × Name) := do
  guard (r.getNumArgs == 3 && !r[2].isNone)
  let outTuple := r[2][1]
  guard (outTuple.getNumArgs >= 2 && outTuple[1].getArgs.isEmpty)
  let name ← dynAtomName? outTuple[0]
  let s := name.getString!
  guard (!s.isEmpty && s.front.isUpper)
  return (outTuple[0], name)

/-- Read equilibrium states once across all audited modules (without executing initializers). -/
private def loadEquilibria (audited : Array (System.FilePath × Name)) :
    IO (Std.HashMap Name NameSet) := do
  let deps := audited.filterMap fun (_, m) =>
    if m == `Verifier then none else some ({ module := m } : Import)
  if deps.isEmpty then return {}
  let env ← importModules deps {} (trustLevel := 0) (loadExts := false)
  let mut byMod : Std.HashMap Name NameSet := {}
  for i in [:env.header.modules.size] do
    let source := env.header.modules[i]!.module
    let mut fixed := byMod.getD source {}
    for (name, state) in Sugarizer.stateAliases.getModuleEntries env i do
      if state.opposite == name then fixed := fixed.insert (name.replacePrefix source .anonymous)
    for (name, state) in Sugarizer.coupledStates.getModuleEntries env i do
      if state.opposite == name then fixed := fixed.insert (name.replacePrefix source .anonymous)
    byMod := byMod.insert source fixed
  return byMod

private def importedEquilibria (byMod : Std.HashMap Name NameSet)
    (allowed : Array Name) (imports : Array Import) : NameSet := Id.run do
  let mut fixed : NameSet := {}
  for i in imports do
    if !i.isMeta && allowed.contains i.module then
      for n in byMod.getD i.module {} do
        fixed := fixed.insert n
  return fixed

private def isEquilibrium (stx : Syntax) (fixed : NameSet) : Bool :=
  let glyph := fun (s : Syntax) (g : String) =>
    (s.find? fun t => t.isAtom && t.getAtomVal == g).isSome
  let named := fun (s : Syntax) => (dynAtomName? s).any fixed.contains
  let neutral := fun s => glyph s "─" || glyph s "∅" || named s
  (singletonTuple? stx).any fun atoms => atoms.all neutral

/-- Input axes can carry indices of their own. Inspect only the
declared symbol, including digits lexed as part of the identifier. -/
private def missingRank? (stx : Syntax) : Option Syntax := do
  let k := stx.getKind
  let (name, alias) ←
    if k == ``Sugarizer.dynamizeWithTrace then
      let hdr := stx[2]
      let args := hdr.getArgs
      if args.size >= 7 then some (args[args.size - 3]!, args[args.size - 1]!)
      else some (hdr[0], hdr[1][1])
    else if #[``Sugarizer.dynamizeWithAxis, ``Sugarizer.dynamizeRiver,
        ``Sugarizer.dynamizeDecl].contains k then
      some (stx[2], stx[3][1])
    else none
  let symbol := if alias.isMissing then name else alias[0]
  let base := if symbol.isIdent then symbol else symbol[0]
  guard (symbol.isIdent || (symbol.getArgs.extract 1).all (fun digits => digits.getArgs.isEmpty))
  guard (!base.isIdent || (Sugarizer.rankSuffix base.getId.getString!).isEmpty)
  return symbol

/-- Reject explicit macrons (`U+0304`) in source tokens (excluding comments and literals). -/
private def macronViolations (ictx : InputContext) (stx : Syntax) : Array String := Id.run do
  let mut errs := #[]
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
        errs := errs.push
          s!"{ictx.fileName}:{p.line}:{p.column}: explicit overbar (U+0304) is forbidden; use backward time for dual states"
      pos := pos.increaseBy c.utf8Size
  return errs

/-- Consecutive moving traces of one carrier can share one trailing equilibrium.
Check explicit tensor ranks as errors, and check aliases/equilibria per trace. -/
private def checkCommandChecks (ictx : InputContext) (cmds : Array Syntax) (fixed : NameSet) :
    Array String × Array String := Id.run do
  let mut errs : Array String := #[]
  let mut warns : Array String := #[]
  let mut pending : Option (Name × Syntax) := none
  let mut equilibria := fixed
  -- The sentinel closes a run at end of input.
  for stx in cmds.push Syntax.missing do
    if let some symbol := missingRank? stx then
      errs := errs.push s!"{fmtPos ictx symbol}: missing explicit tensor rank on `dynamize` header (subscript q, superscript p)"
    let isWith := stx.getKind == ``Sugarizer.dynamizeWithTrace
    let carrier := if isWith then loopHeaderName stx[2] else none
    let midRows := if isWith then stx[10].getArgs.map (·[1]) else #[]
    let extraRows := if isWith && !stx[11].isNone then midRows.push stx[11][1] else midRows
    if let some (name, origin) := pending then
      if carrier != some name || extraRows.isEmpty then
        unless carrier == some name && isEquilibrium stx equilibria do
          warns := warns.push
            s!"{fmtPos ictx origin}: warning: missing static `(─, ∅)` equilibrium for `{name}`"
        pending := none
    if isWith then
      if isEquilibrium stx equilibria then
        -- Both the readable name and the symbol can feed later products in this file.
        for token in stx[9].topDown (firstChoiceOnly := true) do
          if token.isIdent then equilibria := equilibria.insert token.getId
          else if let some id := dynAtomName? token then equilibria := equilibria.insert id
      let openHas := !stx[9].isNone
      let anyNamed := openHas || extraRows.any stepRowHasAlias
      if anyNamed then
        if !openHas then
          warns := warns.push s!"{fmtPos ictx stx[5]}: warning: missing row alias in named `dynamize` block"
        else if let some (pos, name) := missingShortAlias? stx[9][1] then
          warns := warns.push s!"{fmtPos ictx pos}: warning: missing short alias for `{name}`"
        for r in extraRows do
          if !stepRowHasAlias r then
            warns := warns.push s!"{fmtPos ictx r}: warning: missing row alias in named `dynamize` block"
          else if let some (pos, name) := stepRowMissingShortAlias? r then
            warns := warns.push s!"{fmtPos ictx pos}: warning: missing short alias for `{name}`"
        if !extraRows.isEmpty then
          pending := carrier.map fun name => (name, stx)
  return (errs, warns)

/-- Lint one Lean source file using Lean's parser. -/
private def lintFile (env : Environment) (root : System.FilePath)
    (audited : Array (System.FilePath × Name)) (byMod : Std.HashMap Name NameSet)
    (path : System.FilePath) :
    IO (Array String × Array String) := do
  let input ← IO.FS.readFile path
  let ictx := mkInputContext input path.toString
  let (hdr, ps, msgs) ← parseHeader ictx
  let mut ps := ps
  let mut msgs := msgs
  let mut errs := macronViolations ictx hdr.raw
  let mut warns : Array String := #[]
  if msgs.hasErrors then
    for m in msgs.toList do
      errs := errs.push (← m.toString)
    return (errs, warns)
  let file ← IO.FS.realPath path
  let verifierPath ← IO.FS.realPath (root / verifierRel)
  let axesPath ← IO.FS.realPath (root / axesRel)
  let isVerifier := file == verifierPath
  let isAxes := file == axesPath
  let selfMod := (audited.find? (·.1 == file)).map Prod.snd
  let allowed := (audited.map Prod.snd).filter (· != `Verifier)
  let imports := Lean.Elab.HeaderSyntax.imports hdr false
  let expectedAxesImports : Array Import := #[
    { module := `Verifier, isExported := true },
    { module := `Sugarizer, isMeta := true, isExported := true }]
  if hdr.raw[1].isNone then
    errs := errs.push s!"{path}: missing `prelude` header"
  if isVerifier then
    if hdr.raw[0].isNone || imports != #[{ module := `Init, isExported := true }] then
      errs := errs.push s!"{path}: verifier requires `module` and only `public import Init`"
  else if isAxes then
    if hdr.raw[0].isNone || imports != expectedAxesImports then
      errs := errs.push s!"{path}: expected `module`, `public import Verifier` and `public meta import Sugarizer`"
  else
    let isStandaloneAxes := !hdr.raw[0].isNone && imports == expectedAxesImports
    unless isStandaloneAxes do
      if !hdr.raw[0].isNone then
        errs := errs.push s!"{path}: `module` is forbidden in domain files; start with `prelude`"
      unless !imports.isEmpty && imports.all (fun i =>
          !i.isMeta && some i.module != selfMod && allowed.contains i.module) do
        errs := errs.push s!"{path}: expected non-meta imports of `Math.FTN` or audited N modules"
  let pmctx := { env, options := {} }
  let mut parsedCmds : Array Syntax := #[]
  let mut inCyclicTensor := false
  while true do
    let (stx, ps', msgs') := parseCommand ictx pmctx ps msgs
    ps := ps'
    msgs := msgs'
    if isTerminalCommand stx then
      break
    parsedCmds := parsedCmds.push stx
    errs := errs ++ macronViolations ictx stx
    let rep := stx.reprint.getD ""
    if isVerifier && ((rep.splitOn "structure CyclicTensor").length > 1 || (rep.splitOn "namespace CyclicTensor").length > 1) then
      inCyclicTensor := true
    unless isVerifier && inCyclicTensor do
      errs := checkCommand isVerifier ictx stx errs
    if isVerifier && (rep.splitOn "end CyclicTensor").length > 1 then
      inCyclicTensor := false
  let (cmdErrs, cmdWarns) := checkCommandChecks ictx parsedCmds (importedEquilibria byMod allowed imports)
  errs := errs ++ cmdErrs
  warns := warns ++ cmdWarns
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
  let root ← findRepoRoot
  let audited ← discoverAuditedModules root
  let byMod ← loadEquilibria audited
  let targets : List System.FilePath ←
    if args.isEmpty then
      -- World is a Lean implementation module checked by the axiom auditor.
      -- The syntax allowlist applies to its clients, like Physics.Encounter.
      pure ((audited.toList.filter (·.2 != `World)).map Prod.fst)
    else
      args.mapM (resolvePath root)
  let mut totalErrors : Nat := 0
  let mut totalWarnings : Nat := 0
  for path in targets do
    if !(← path.pathExists) then
      IO.eprintln s!"n-lint: file not found: {path}"
      totalErrors := totalErrors + 1
      continue
    let (errs, warns) ← lintFile env root audited byMod path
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
