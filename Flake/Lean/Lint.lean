import Lean

/-!
# Custom linter for N

Custom `lintDriver` for `lake lint`. Parses Lean source files with Lean's own parser
and rejects:
1. Any `def` without an explicit `: <type>` return type signature.
2. Any `theorem`, `inductive`, `structure`, `class`, `abbrev`, or `instance` declaration
   (use pure functions with explicit `def` and explicit modifiers only).
3. Any parameterized `Type <level>` (use bare `Type` for `π = 1` or `Sort <level>` for ticks),
   bare `Sort`, or `_` universe hole.
4. Any constant universe level `≥ 2` (such as `Sort 2`, `Sort 4`, `max ... 4`, or `.{2}`)
   or constant universe arithmetic (such as `0 + 1`). Only `0`, `1`, and offsets on universe
   variables (`𝒫 + 1`, `𝒫 + 4`, ...) are allowed.
5. Any `noncomputable` declaration or section-level modifier (`public section`,
   `@[expose] section`, `noncomputable section`, `meta section`).
6. Any `def`, `opaque`, or `axiom` without an explicit visibility modifier
   (`public` or `private`).
7. Any `prelude` header outside `Foundations/ToN/` and `Foundations/Lean/`.
-/

open Lean Parser

private def defaultFiles : List String :=
  [ "Foundations/ToN/FTN.lean" ]

/-- Return the final codomain of an arrow or forall type. -/
private partial def codomain (stx : Syntax) : Syntax :=
  match stx.getKind with
  | ``Term.arrow => codomain (stx.getArg 2)
  | ``Term.forall => codomain (stx.getArg 3)
  | ``Term.depArrow => codomain (stx.getArg 2)
  | _ => stx

/-- Check whether a term syntax is an explicit universe (`Prop`, bare `Type`, or `Sort <level>`). -/
private def isExplicitUniverse (stx : Syntax) : Bool :=
  stx.getKind == ``Term.prop ||
  (stx.getKind == ``Term.type && stx[1].isNone) ||
  (stx.getKind == ``Term.sort && !stx[1].isNone)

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
  return errs

/-- Walk a syntax tree collecting lint violations. -/
private partial def walk (ictx : InputContext) (stx : Syntax) (errs : Array String) :
    Array String := Id.run do
  let mut errs := errs
  let k := stx.getKind
  if k == ``Command.structure then
    let kindStr := if stx[0].getKind == ``Command.classTk then "class" else "structure"
    let name := stx[1][0].getId.toString
    errs := errs.push
      s!"{fmtPos ictx stx}: `{kindStr}` `{name}` is forbidden; use pure functions (`def`) directly"
  else if k == ``Command.inductive then
    let name := stx[1][0].getId.toString
    errs := errs.push
      s!"{fmtPos ictx stx}: `inductive` `{name}` is forbidden; use pure functions (`def`) directly"
  else if k == ``Command.theorem then
    let name := stx[1][0].getId.toString
    errs := errs.push
      s!"{fmtPos ictx stx}: `theorem` `{name}` is forbidden; use explicit `def` directly"
  else if k == ``Command.abbrev then
    let name := stx[1][0].getId.toString
    errs := errs.push
      s!"{fmtPos ictx stx}: `abbrev` `{name}` is forbidden; use `def` with explicit attributes (e.g. `@[reducible, expose] def`)"
  else if k == ``Command.instance then
    errs := errs.push
      s!"{fmtPos ictx stx}: `instance` is forbidden; use `def` with explicit attributes directly"
  else if k == ``Command.definition then
    let name := stx[1][0].getId.toString
    let optSig := stx[2]
    let optTypeSpec := optSig[1]
    if optTypeSpec.isNone then
      errs := errs.push s!"{fmtPos ictx stx}: `def` `{name}` omits explicit `: <type>` signature"
  else if k == ``Command.declaration then
    let mods := stx[0]
    let decl := stx[1]
    let dk := decl.getKind
    if dk == ``Command.definition || dk == ``Command.opaque || dk == ``Command.axiom then
      if mods[2].isNone then
        let name := decl[1][0].getId.toString
        let kindStr :=
          if dk == ``Command.definition then "def"
          else if dk == ``Command.opaque then "opaque"
          else "axiom"
        errs := errs.push
          s!"{fmtPos ictx decl}: `{kindStr}` `{name}` omits explicit visibility modifier (`public` or `private`)"
  else if k == ``Command.noncomputable then
    errs := errs.push s!"{fmtPos ictx stx}: `noncomputable` is forbidden; all constructions must be computable"
  else if k == ``Command.sectionHeader then
    if !stx[0].isNone then
      errs := errs.push s!"{fmtPos ictx stx[0]}: `@[expose] section` is forbidden; declare modifiers explicitly on each declaration"
    if !stx[1].isNone then
      errs := errs.push s!"{fmtPos ictx stx[1]}: `public section` is forbidden; declare `public` or `private` explicitly on each declaration"
    if !stx[2].isNone then
      errs := errs.push s!"{fmtPos ictx stx[2]}: `noncomputable section` is forbidden; all constructions must be computable"
    if !stx[3].isNone then
      errs := errs.push s!"{fmtPos ictx stx[3]}: `meta section` is forbidden; declare modifiers explicitly on each declaration"
  else if k == ``Term.type then
    if !stx[1].isNone then
      errs := errs.push
        s!"{fmtPos ictx stx}: parameterized `Type <level>` is forbidden; use bare `Type` (`π = 1`) or `Sort <level>` for ticks"
  else if k == ``Term.sort then
    if stx[1].isNone then
      errs := errs.push s!"{fmtPos ictx stx}: bare `Sort` omits explicit universe level"
    else
      errs := checkLevel ictx stx[1][0] errs
  else if k == ``Term.explicitUniv then
    for lvl in stx[2].getSepArgs do
      errs := checkLevel ictx lvl errs
  for arg in stx.getArgs do
    errs := walk ictx arg errs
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

/-- Only files under `Foundations/ToN/` or `Foundations/Lean/` may use `prelude`. -/
private def allowsPrelude (path : System.FilePath) : Bool :=
  let s := s!"/{path.toString}"
  (s.splitOn "/Foundations/ToN/").length > 1 ||
  (s.splitOn "/Foundations/Lean/").length > 1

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
  let optPrelude := hdr.raw[1]
  if !optPrelude.isNone && !allowsPrelude path then
    errs := errs.push
      s!"{fmtPos ictx optPrelude}: `prelude` is only allowed under `Foundations/ToN/` and `Foundations/Lean/`"
  let pmctx := { env, options := {} }
  while true do
    let (stx, ps', msgs') := parseCommand ictx pmctx ps msgs
    ps := ps'
    msgs := msgs'
    if isTerminalCommand stx then
      break
    errs := walk ictx stx errs
  return errs

/-- Entry point for `lake lint`: enforces pure explicit `def` and explicit universes. -/
def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[] {}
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
