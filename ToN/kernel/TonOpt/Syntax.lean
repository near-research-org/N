module

public import Lean

public section

namespace TonOpt

open Lean

/-- Half-open byte ranges in the original parser input. Trailing trivia belongs
to the surrounding file. A command-scoped `in` belongs to its declaration. -/
structure DeclSite where
  commandStart : String.Pos.Raw
  commandStop : String.Pos.Raw
  /-- Starts after command-scoped `in` wrappers, before any declaration modifiers. -/
  declarationStart : String.Pos.Raw
  keywordStart : String.Pos.Raw
  keywordStop : String.Pos.Raw
  assignmentStart : String.Pos.Raw
  proofStart : String.Pos.Raw
  proofStop : String.Pos.Raw
  name : Name
  isPrivate : Bool
  hasAssignment : Bool
  deriving Inhabited, Repr

/-- Lean parses LF text. Map a parser offset back to the caller's original
UTF-8 bytes, including any CR in a CRLF line ending. -/
def originalPos (original parsed : FileMap) (p : String.Pos.Raw) : String.Pos.Raw :=
  if original.source.utf8ByteSize == parsed.source.utf8ByteSize then p
  else original.ofPosition (parsed.toPosition p)

def DeclSite.toOriginal (site : DeclSite) (original parsed : FileMap) : DeclSite :=
  let pos := originalPos original parsed
  { site with
    commandStart := pos site.commandStart, commandStop := pos site.commandStop
    declarationStart := pos site.declarationStart
    keywordStart := pos site.keywordStart, keywordStop := pos site.keywordStop
    assignmentStart := pos site.assignmentStart, proofStart := pos site.proofStart
    proofStop := pos site.proofStop }

private partial def scopedDeclaration (cmd : Syntax) : Syntax :=
  if cmd.isOfKind ``Parser.Command.in then scopedDeclaration cmd[2] else cmd

/-- The right-hand side and the token that introduces it. Keep any trailing
`where` declarations or termination clauses outside the editable proof. -/
private def proofParts? (args : Array Syntax) : Option (Syntax × Syntax × Bool) := do
  for (arg, i) in args.zipIdx do
    if arg.isOfKind ``Parser.Command.declValSimple then
      return (arg[0], arg[1], true)
    if arg.isOfKind ``Parser.Command.declValEqns then
      let alts := arg[0][0]
      return (alts, alts, false)
    if arg.isOfKind ``Parser.Command.whereStructInst then
      let fields := arg[1]
      return (arg[0], if fields.getTailPos?.isSome then fields else arg[0], false)
    -- External command macros can spell `":=" term` directly.
    if arg.getAtomVal == ":=" then
      let body ← args[i+1]?
      return (arg, body, true)
  none

private def makeSite? (cmd inner keyword ident : Syntax)
    (assignmentStart proofStart proofStop : String.Pos.Raw) (hasAssignment : Bool) : Option DeclSite := do
  guard ident.isIdent
  let mods? := inner.getArgs.find? (·.isOfKind ``Parser.Command.declModifiers)
  let isPrivate := mods?.any fun mods => mods[2][0].isOfKind ``Parser.Command.private
  return {
    commandStart := ← cmd.getPos?, commandStop := ← cmd.getTailPos?
    declarationStart := ← inner.getPos?
    keywordStart := ← keyword.getPos?, keywordStop := ← keyword.getTailPos?
    assignmentStart, proofStart, proofStop, name := ident.getId, isPrivate, hasAssignment }

/-- Read the parsed command itself. An unrelated binder, tactic quotation or
comment containing the same keyword can never introduce a candidate. -/
def declSite? (cmd : Syntax) : Option DeclSite := do
  let inner := scopedDeclaration cmd
  let decl := if inner.isOfKind ``Parser.Command.declaration then inner[1] else inner
  let args := decl.getArgs
  let i ← args.findIdx? fun arg => ["theorem", "lemma"].contains arg.getAtomVal
  let keyword ← args[i]?
  let declId ← args[i+1]?
  let ident := if declId.isOfKind ``Parser.Command.declId then declId[0] else declId
  let (assign, body, hasAssignment) ← proofParts? (args.extract (i+2) args.size)
  makeSite? cmd inner keyword ident (← assign.getPos?)
    (← (if hasAssignment then body else assign).getPos?) (← body.getTailPos?) hasAssignment

/-- A ToN law already uses the prover. Its empty proof range identifies the
declaration for kernel caller analysis without treating it as a Pass A candidate. -/
def lawSite? (cmd : Syntax) : Option DeclSite := do
  let inner := scopedDeclaration cmd
  guard (inner.isOfKind `ToNDSL.tonLawCmd0 || inner.isOfKind `ToNDSL.tonLawCmd1)
  let stop ← inner.getTailPos?
  makeSite? cmd inner inner[1] inner[2] stop stop stop false

/-- A mutual block is one parser command, but each declaration still has an
individual source range. Descend only through command grammar nodes. -/
partial def declSites (cmd : Syntax) : Array DeclSite :=
  let inner := scopedDeclaration cmd
  if inner.isOfKind ``Parser.Command.mutual then
    inner[1].getArgs.flatMap declSites
  else
    (declSite? cmd).toArray

/-- Preserve the original theorem header, including whitespace before its proof. -/
def proofCommand (source : String) (site : DeclSite) : String :=
  site.commandStart.extract source site.proofStart ++
    (if site.hasAssignment then "by ton_prove" else ":= by ton_prove") ++
    site.proofStop.extract source site.commandStop

/-- The original declaration is the template for the law. Its parser and
elaborator decide whether the original signature and attributes are supported. -/
def lawCommand (source : String) (site : DeclSite) : String :=
  site.commandStart.extract source site.keywordStart ++ "law" ++
    (site.keywordStop.extract source site.assignmentStart).trimAsciiEnd.toString ++
    site.proofStop.extract source site.commandStop

end TonOpt
