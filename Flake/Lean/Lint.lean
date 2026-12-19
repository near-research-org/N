import Lean

/-!
# Explicit-universe linter for N

Custom `lintDriver` for `lake lint`. Parses Lean source files with Lean's own parser
and rejects:
1. Any `inductive` or `structure` without an explicit `: Sort <level>` resulting type.
2. Any implicit `Type`, `Prop`, bare `Sort`, or `_` universe hole.
3. Any constant universe level `≥ 2` (such as `Sort 2`, `Sort 4`, `max ... 4`, or `.{2}`)
   or constant universe arithmetic (such as `0 + 1`). Only `0`, `1`, and offsets on universe
   variables (`𝒩 + 1`, `𝒩 + 4`, ...) are allowed.
-/

open Lean Parser

private def defaultFiles : List String :=
  [ "Foundations/ToN/N.lean" ]

/-- Return the final codomain of an arrow or forall type. -/
private partial def codomain (stx : Syntax) : Syntax :=
  match stx.getKind with
  | ``Term.arrow => codomain (stx.getArg 2)
  | ``Term.forall => codomain (stx.getArg 3)
  | ``Term.depArrow => codomain (stx.getArg 2)
  | _ => stx

/-- Check whether a term syntax is an explicit `Sort <level>` (not bare `Sort`). -/
private def isExplicitSort (stx : Syntax) : Bool :=
  stx.getKind == ``Term.sort && !stx[1].isNone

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
        s!"{fmtPos ictx stx}: constant universe level `{val}` is forbidden; only `0`, `1`, or variable offsets like `𝒩 + {val}` are allowed"
  else if k == ``Level.hole then
    errs := errs.push s!"{fmtPos ictx stx}: implicit universe hole `_` is forbidden"
  else if k == ``Level.paren then
    errs := checkLevel ictx stx[1] errs
  else if k == ``Level.addLit then
    let base := stx[0]
    if isConstantLevel base then
      errs := errs.push
        s!"{fmtPos ictx stx}: constant universe offset is forbidden; use a universe variable like `𝒩 + 1`"
    else
      errs := checkLevel ictx base errs
  else if k == ``Parser.Level.max || k == ``Parser.Level.imax then
    for arg in stx[1].getArgs do
      errs := checkLevel ictx arg errs
  return errs

/-- Walk a syntax tree collecting explicit-universe violations. -/
private partial def walk (ictx : InputContext) (stx : Syntax) (errs : Array String) :
    Array String := Id.run do
  let mut errs := errs
  let k := stx.getKind
  if k == ``Command.inductive || k == ``Command.structure then
    let kindStr := if k == ``Command.inductive then "inductive" else "structure"
    let name := stx[1][0].getId.toString
    let optSig := stx[2]
    let optTypeSpec := optSig[1]
    if optTypeSpec.isNone then
      errs := errs.push s!"{fmtPos ictx stx}: {kindStr} `{name}` omits explicit `: Sort <level>`"
    else
      let resultTy := codomain optTypeSpec[0][1]
      if !isExplicitSort resultTy then
        errs := errs.push
          s!"{fmtPos ictx resultTy}: {kindStr} `{name}` must end in explicit `Sort <level>`"
  else if k == ``Term.type then
    errs := errs.push s!"{fmtPos ictx stx}: implicit `Type` is forbidden; use explicit `Sort <level>`"
  else if k == ``Term.prop then
    errs := errs.push s!"{fmtPos ictx stx}: `Prop` alias is forbidden; use explicit `Sort 0`"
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

/-- Lint one Lean source file using Lean's parser. -/
private def lintFile (env : Environment) (path : System.FilePath) : IO (Array String) := do
  let input ← IO.FS.readFile path
  let ictx := mkInputContext input path.toString
  let (_, ps, msgs) ← parseHeader ictx
  let mut ps := ps
  let mut msgs := msgs
  let mut errs : Array String := #[]
  if msgs.hasErrors then
    for m in msgs.toList do
      errs := errs.push (← m.toString)
    return errs
  let pmctx := { env, options := {} }
  while true do
    let (stx, ps', msgs') := parseCommand ictx pmctx ps msgs
    ps := ps'
    msgs := msgs'
    if isTerminalCommand stx then
      break
    errs := walk ictx stx errs
  return errs

/-- Entry point for `lake lint`: checks explicit universes in default or supplied files. -/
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
    IO.println s!"n-lint: checked {targets.length} file(s); all universes explicit."
    return 0
  else
    IO.eprintln s!"n-lint: found {totalErrors} explicit-universe violation(s)."
    return 1
