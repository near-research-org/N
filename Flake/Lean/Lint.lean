import Lean
import Sugar

/-!
# Custom zero-sugar allowlist linter for N

Custom `lintDriver` for `lake lint`. Parses Lean source files with Lean's own parser
and enforces a strict kernel-only allowlist (default-deny for all Lean syntactic sugar):

Header:
- All files require `prelude`. Clients importing only `N` or an audited domain module may omit `module`.
- `Verifier` requires `module` and no imports.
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
- Identifiers, superscript-indexed names, macron-suffixed states, axis glyphs and explicit universes (`ident.{...}`).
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
private def higgsFile := "StandardModel/Higgs.lean"
private def photonFile := "StandardModel/Photon.lean"
private def computerScienceFiles := ["ComputerScience/IO.lean", processFile, "ComputerScience/QByte.lean", asciiFile]
private def standardModelFiles := ["StandardModel/Constants.lean", higgsFile, photonFile]
private def domainFiles := computerScienceFiles ++ standardModelFiles
private def defaultFiles := [verifierFile, axesFile] ++ domainFiles ++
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
  if stx.isIdent || #[``Sugar.glyphTerm, ``Sugar.barredTerm, ``Sugar.indexedTerm].contains stx.getKind then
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
      k == ``Sugar.encodeRiver || k == ``Sugar.reversibleRiver then
    return errs
  else if #[``Sugar.enumerateDecl, ``Sugar.enumerateRiver, ``Sugar.structureDecl,
      ``Sugar.structureRiver, ``Sugar.recurseDecl, ``Sugar.dynamizeDecl,
      ``Sugar.dynamizeRiver, ``Sugar.dynamizeLoop, ``Sugar.dynamizeTraceLoop].contains k then
    errs := checkDeclModifiers ictx stx[0] errs (requireVisibility := false)
    if k == ``Sugar.enumerateRiver && !stx.getArgs.back!.isNone then
      errs := errs.push s!"{fmtPos ictx stx}: {Sugar.enumAndError}"
    if (k == ``Sugar.dynamizeLoop || k == ``Sugar.dynamizeTraceLoop) && stx.getArgs.back!.isNone then
      errs := errs.push s!"{fmtPos ictx stx}: {Sugar.unclosedLoopError}"
    -- Both dynamize forms end in the optional step sequence. Catch literal
    -- moving singletons here. Named phases and closure need elaboration.
    if (k == ``Sugar.dynamizeRiver || k == ``Sugar.dynamizeDecl) &&
        stx.getArgs.back!.getArgs.isEmpty then
      if let some moving := stx.find? (fun s => s.isAtom && (s.getAtomVal == "↻" || s.getAtomVal == "↺")) then
        errs := errs.push s!"{fmtPos ictx moving}: {Sugar.movingSingletonError}"
  else if k == `Sugar.typeDecl then
    let mods := stx[0]
    let ty := stx[4]
    let val := stx[6]
    errs := checkDeclModifiers ictx mods errs
    if (codomain ty).getKind != ``Term.sort then
      errs := errs.push
        s!"{fmtPos ictx ty}: `type` must declare a type returning `Sort <level>`; use `function` for values"
    errs := checkTerm ictx ty errs
    errs := checkTerm ictx val errs
  else if k == `Sugar.functionDecl then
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
      s!"{fmtPos ictx decl}: `{decl.getKind}` is forbidden; use `type` or `function` from `Sugar`"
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

/-- Lint one Lean source file using Lean's parser. -/
private def lintFile (env : Environment) (path : System.FilePath) : IO (Array String) := do
  let input ← IO.FS.readFile path
  let ictx := mkInputContext input path.toString
  let (hdr, ps, msgs) ← parseHeader ictx
  let mut ps := ps
  let mut msgs := msgs
  let mut errs : Array String := #[]
  if msgs.hasErrors then
    for m in msgs.toList do
      errs := errs.push (← m.toString)
    return errs
  let file ← IO.FS.realPath path
  let isVerifier := file == (← IO.FS.realPath (← resolvePath verifierFile))
  let imports := Lean.Elab.HeaderSyntax.imports hdr false
  if hdr.raw[1].isNone then
    errs := errs.push s!"{path}: missing `prelude` header"
  if isVerifier then
    if hdr.raw[0].isNone || !imports.isEmpty then
      errs := errs.push s!"{path}: verifier requires `module` and no imports"
  else if file == (← IO.FS.realPath (← resolvePath axesFile)) then
    let expected : Array Import := #[
      { module := `Verifier, isExported := true },
      { module := `Sugar, isMeta := true, isExported := true }]
    if hdr.raw[0].isNone || imports != expected then
      errs := errs.push s!"{path}: expected `module`, `public import Verifier` and `public meta import Sugar`"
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
  else if file == (← IO.FS.realPath (← resolvePath higgsFile)) ||
      file == (← IO.FS.realPath (← resolvePath photonFile)) then
    unless hdr.raw[0].isNone && imports.size == 1 && imports[0]!.module == `StandardModel.Constants &&
        !imports[0]!.isMeta do
      errs := errs.push s!"{path}: expected `prelude` followed by `import StandardModel.Constants`"
  else if ← domainFiles.anyM fun f => do return file == (← IO.FS.realPath (← resolvePath f)) then
    unless hdr.raw[0].isNone && imports.size == 1 && imports[0]!.module == `N.Primes && !imports[0]!.isMeta do
      errs := errs.push s!"{path}: expected `prelude` followed by `import N.Primes`"
  else if hdr.raw[0].isNone then
    let allowed : Array Name := #[
      `N.Primes, `ComputerScience.IO, `ComputerScience.Process, `ComputerScience.QByte, `ComputerScience.String.ASCII,
      `StandardModel.Constants, `StandardModel.Higgs, `StandardModel.Photon,
      `Langlands.Tensors, `Langlands.Lattice, `Langlands.Calculus]
    unless !imports.isEmpty && imports.all (fun i => !i.isMeta && allowed.contains i.module) do
      errs := errs.push s!"{path}: expected imports of `N.Primes` or audited domain modules"
  let pmctx := { env, options := {} }
  while true do
    let (stx, ps', msgs') := parseCommand ictx pmctx ps msgs
    ps := ps'
    msgs := msgs'
    if isTerminalCommand stx then
      break
    errs := checkCommand isVerifier ictx stx errs
  -- A recovered command can still have an allowed outer kind.
  for m in msgs.toList do
    if m.severity == .error then
      errs := errs.push (← m.toString)
  return errs

/-- Entry point for `lake lint`: enforces zero-sugar kernel allowlist and mandatory `prelude`. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Sugar, isMeta := true }] {} (loadExts := true)
  let targets := if args.isEmpty then defaultFiles else args
  let mut totalErrors : Nat := 0
  for raw in targets do
    let path ← resolvePath raw
    if !(← path.pathExists) then
      IO.eprintln s!"n-lint: file not found: {raw}"
      totalErrors := totalErrors + 1
      continue
    let errs ← lintFile env path
    for e in errs do
      IO.eprintln e
    totalErrors := totalErrors + errs.size
  if totalErrors == 0 then
    IO.println s!"n-lint: checked {targets.length} file(s); 0 violation(s)."
    return 0
  else
    IO.eprintln s!"n-lint: found {totalErrors} violation(s)."
    return 1
